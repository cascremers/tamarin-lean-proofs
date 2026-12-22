import TamarinCert.Builder

set_option autoImplicit false

/-! Each format-5 test input in `TamarinTests/certs` contains its own theory.
    Decoding these records is local to the regression tests. -/

namespace CertFixtures
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder
open Lean (Json)

-- Format 5 writes a null caseId for precomputation branches. The current
-- reader distinguishes source applications by the presence of that field.
private def normalizeSource (src : Json) : Json :=
  match (src.getObjValAs? (Array Json) "pruned").toOption with
  | none => src
  | some xs => src.setObjVal! "pruned" (.arr (xs.map fun
    | .obj fields => if fields.get? "caseId" == some .null then .obj (fields.erase "caseId") else .obj fields
    | other => other))

-- Derive `byLast` from the recorded reasons for the atom valuation.
private partial def restoreLast : Json → Json
  | .obj kvs => .obj (kvs.foldl (init := {}) fun acc k v =>
      if k == "valuation" then
        let last := (v.getArr?.toOption.getD #[]).any fun x =>
          ((x.getObjVal? "why").toOption.bind fun w => (w.getObjValAs? String "rule").toOption).any
            (["lastBefore", "lastNonUnifiable", "isLast", "after", "lastAtomNonUnifiable"].contains ·)
        acc.insert "byLast" (.bool last)
      else acc.insert k (restoreLast v))
  | .arr xs => .arr (xs.map restoreLast)
  | x => x

private def fixture (T : Theory) (L : Lemma) (json : String) (extra : List GF) :
    Except String Built := do
  let j ← Json.parse json
  if (j.getObjValAs? Nat "version").toOption != some 5 then throw "expected a format-5 test fixture"
  let j := if json.contains "\"valuation\"" then restoreLast j else j
  let srcs := (j.getObjValAs? (Array Json) "sources").toOption.getD #[]
  let get (id : Nat) := match srcs.find? (fun x => (x.getObjValAs? Nat "id").toOption == some id) with
    | some s => Except.ok (normalizeSource s)
    | none => Except.error s!"the fixture has no source {id}"
  (buildRead (benvOf T false false) T L j get extra {}).1

def buildFixture (T : Theory) (L : Lemma) (json : String) (extra : List GF := []) :
    Except String (GF × List SrcCert × Cert) := do
  (← fixture T L json extra).notInduction

def buildInductionFixture (T : Theory) (L : Lemma) (json : String) (extra : List GF := []) :
    Except String (GF × List SrcCert × LCert × TimepointVar) := do
  (← fixture T L json extra).induction

#guard (readExport (Lean.Json.mkObj [("version", Lean.toJson 5)]) none).isOk == false

end CertFixtures
