//! Differential test against OPA: every compiled decision must agree with `opa eval` on the
//! same module, `input` and `data`, including missing fields and missing table keys.
//!
//! Needs the `opa` binary, from `$OPA` or the `PATH`
//! (https://www.openpolicyagent.org/docs/latest/#running-opa).

use std::{collections::BTreeMap, env, fmt::Write, fs, path::PathBuf, process::Command};

use serde_json::{Map, Value as Json, json};
use zkopa_ir::{FieldType, Policy, Schema, Value};

const SCHEMA: [&str; 3] = ["income", "kyc_level", "country"];

const CASES_PER_MODULE: usize = 300;

/// Modules covering every construct the compiler accepts.
const MODULES: [&str; 6] = [
    r#"
package affordability

default allow := false

allow if {
    input.request.amount <= input.subject.income * 3 / 10
    input.subject.kyc_level >= 2
    input.request.to != "mallory"
}
"#,
    r#"
package missing

compare if not input.request.m > 1

unify if not input.request.m == 1

flag if not input.request.f

differs if input.request.m != 3

bound if {
    m := input.request.m
    not m > 3
}

other_type if input.request.m == "x"

other_type if input.request.m == 2

not_other_type if {
    not input.request.m == "x"
    input.request.f
}
"#,
    r#"
package arithmetic

even if input.request.a % 2 == 0

spread if (input.request.a + input.subject.income) % 7 < 3

fractions if input.request.a / 3 > input.request.b / 4

difference if input.request.a - input.request.b >= 2

negative if -input.request.a < -5

wide if input.subject.income * 1000 % 18446744073709551557 > input.request.a
"#,
    r#"
package membership

currency if input.request.currency in {"BRL", "USD"}

amount if input.request.amount in [5, 10, input.subject.income]

small if input.request.amount in {1, 2, 3}

not_small if not input.request.amount in {1, 2}
"#,
    r#"
package rules

default allow := false

verified if input.subject.kyc_level >= 2

domestic if input.subject.country == 76

allow if {
    verified
    domestic
    input.request.amount <= 1000
}

allow if {
    verified
    not domestic
    limit := input.subject.income / 10
    input.request.amount <= limit
}
"#,
    r#"
package state

allow if input.request.amount <= data.limits[input.request.account]

not_fifty if not data.limits[input.request.account] == 50

risky if data.risk.score[input.subject.income] > 3

not_above if not data.limits[input.request.account] > 5
"#,
];

/// splitmix64: deterministic test values with no dependency.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// Mostly small values, near the module's constants, sometimes edges of 64 bits.
    fn int(&mut self) -> u64 {
        match self.below(10) {
            0 => [u64::MAX, u64::MAX - 1, 1 << 63][self.below(3) as usize],
            1 => self.below(2000),
            _ => self.below(12),
        }
    }
}

/// One generated case: the `input` fields (absent ones missing), the attributes, and the state
/// tables by name.
struct Case {
    fields: BTreeMap<String, Value<'static>>,
    attributes: [u64; 3],
    tables: BTreeMap<String, BTreeMap<u64, u64>>,
}

fn opa() -> PathBuf {
    if let Some(path) = env::var_os("OPA") {
        return path.into();
    }
    let found = env::var_os("PATH").and_then(|paths| {
        env::split_paths(&paths)
            .map(|dir| dir.join("opa"))
            .find(|path| path.is_file())
    });
    found.expect("this test needs the `opa` binary: set $OPA or put it on the PATH")
}

fn case(rng: &mut Rng, policies: &[Policy]) -> Case {
    let mut fields = BTreeMap::new();
    for field in policies.iter().flat_map(Policy::inputs) {
        if fields.contains_key(&field.name) || rng.below(4) == 0 {
            continue;
        }
        let value = match field.ty {
            FieldType::U64 => Value::U64(rng.int()),
            FieldType::Bool => Value::Bool(rng.below(2) == 1),
            FieldType::Bytes => {
                let words = ["BRL", "USD", "x", "mallory", "bob"];
                Value::Bytes(words[rng.below(words.len() as u64) as usize].as_bytes())
            }
        };
        fields.insert(field.name.clone(), value);
    }
    let attributes = [rng.int(), rng.below(4), [76, 1][rng.below(2) as usize]];
    let mut tables = BTreeMap::new();
    for name in policies.iter().flat_map(Policy::tables) {
        let table = (0..20)
            .filter_map(|key| {
                let value = [50, rng.below(100)][rng.below(2) as usize];
                (rng.below(3) != 0).then_some((key, value))
            })
            .collect();
        tables.entry(name.clone()).or_insert(table);
    }
    Case {
        fields,
        attributes,
        tables,
    }
}

fn eval(policy: &Policy, case: &Case) -> bool {
    let inputs: Vec<_> = policy
        .inputs()
        .iter()
        .map(|field| case.fields.get(&field.name).copied())
        .collect();
    let tables = policy.tables();
    policy
        .eval_with(&inputs, &case.attributes, |table, key| {
            case.tables[&tables[table as usize]].get(&key).copied()
        })
        .unwrap()
}

/// The case's `input` document: fields under their dotted names, the attributes under
/// `subject`.
fn input_json(case: &Case) -> Json {
    let mut input = Map::new();
    for (name, value) in &case.fields {
        let mut parts: Vec<&str> = name.split('.').collect();
        let last = parts.pop().unwrap();
        let mut object = &mut input;
        for part in parts {
            object = object
                .entry(part)
                .or_insert_with(|| json!({}))
                .as_object_mut()
                .unwrap();
        }
        let value = match *value {
            Value::U64(v) => json!(v),
            Value::Bool(v) => json!(v),
            Value::Bytes(v) => json!(str::from_utf8(v).unwrap()),
        };
        object.insert(last.to_owned(), value);
    }
    let subject = SCHEMA.iter().zip(case.attributes);
    input.insert(
        "subject".into(),
        subject
            .map(|(name, v)| (name.to_string(), json!(v)))
            .collect(),
    );
    Json::Object(input)
}

/// A Rego object with integer keys, which JSON cannot write.
fn table_rego(table: &BTreeMap<u64, u64>) -> String {
    let entries: Vec<String> = table.iter().map(|(k, v)| format!("{k}: {v}")).collect();
    format!("{{{}}}", entries.join(", "))
}

/// For each decision, the indices of the cases where OPA decides `true`.
fn opa_results(module: &str, policies: &[Policy], cases: &[Case]) -> BTreeMap<String, Vec<usize>> {
    let dir = tempfile::tempdir().unwrap();
    let mut rego = String::from("package zkopa_cases\n\ncases := [\n");
    for case in cases {
        let tables: Vec<String> = case
            .tables
            .iter()
            .map(|(name, table)| format!("\"{name}\": {}", table_rego(table)))
            .collect();
        writeln!(
            rego,
            "  {{\"input\": {}, \"tables\": {{{}}}}},",
            input_json(case),
            tables.join(", ")
        )
        .unwrap();
    }
    rego.push_str("]\n");
    // A rule per decision; `with` inside a comprehension is not applied, inside a rule it is.
    for policy in policies {
        let path = policy.path().replace('/', ".");
        let name = policy.path().replace('/', "_");
        let withs: String = policy
            .tables()
            .iter()
            .map(|t| format!(" with data.{t} as c.tables[\"{t}\"]"))
            .collect();
        writeln!(
            rego,
            "\n{name} contains i if {{\n  some i, c in cases\n  data.{path} == true with input as c.input{withs}\n}}"
        )
        .unwrap();
    }
    fs::write(dir.path().join("policy.rego"), module).unwrap();
    fs::write(dir.path().join("cases.rego"), rego).unwrap();
    let out = Command::new(opa())
        .args(["eval", "--format", "json", "-d"])
        .arg(dir.path())
        .arg("data.zkopa_cases")
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "opa eval failed:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let result: Json = serde_json::from_slice(&out.stdout).unwrap();
    let value = &result["result"][0]["expressions"][0]["value"];
    policies
        .iter()
        .map(|policy| {
            let name = policy.path().replace('/', "_");
            let indices = value[&name]
                .as_array()
                .map(|a| a.iter().map(|i| i.as_u64().unwrap() as usize).collect())
                .unwrap_or_default();
            (policy.path().to_owned(), indices)
        })
        .collect()
}

#[test]
fn every_decision_agrees_with_opa() {
    let schema = Schema::new(SCHEMA.map(String::from).to_vec()).unwrap();
    let mut rng = Rng(2026);
    for module in MODULES {
        let policies = zkopa_policy::compile(module, &schema).unwrap();
        let cases: Vec<Case> = (0..CASES_PER_MODULE)
            .map(|_| case(&mut rng, &policies))
            .collect();
        let expected = opa_results(module, &policies, &cases);
        for policy in &policies {
            let allowed = &expected[policy.path()];
            for (i, case) in cases.iter().enumerate() {
                assert_eq!(
                    eval(policy, case),
                    allowed.contains(&i),
                    "{}: input {}, tables {:?}",
                    policy.path(),
                    input_json(case),
                    case.tables
                );
            }
            // Both outcomes occur, so the comparison says something.
            assert!(
                !allowed.is_empty() && allowed.len() < cases.len(),
                "{}: OPA allows {} of {} cases",
                policy.path(),
                allowed.len(),
                cases.len()
            );
        }
    }
}
