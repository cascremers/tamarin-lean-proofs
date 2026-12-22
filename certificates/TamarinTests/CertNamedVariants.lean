import TamarinCert.Builder

set_option autoImplicit false

namespace TamarinTests.CertNamedVariants

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder

private def actions (ns : List String) : List (Tamarin.Semantics.Fact TheoryTerm) :=
  ns.map fun n => ⟨n, false, []⟩

private def v (name : String) (ns : List String) : Tamarin.Semantics.Rule :=
  ⟨name, [], actions ns, []⟩

private def T : Theory := ⟨{}, [
  v "R" ["One", "Two"],
  v "R" ["AUTO_IN_A", "One", "Two"],
  v "R___VARIANT_2" ["Other"],
  v "R___VARIANT_2___AUTO_1" ["Reserved"]], [], []⟩

private def lookup (name : String) (as : List String) : BM (RuleRef × Nat) := do
  let r : TRule := ⟨name, "proto", [], actions as, [], none⟩
  let (_, nr) ← ruleCaseOf T r 0 ⟨"i"⟩
  return (nr.ref, ← actionIndex nr.ref nr.rule.actions 0)

private def trial {α : Type} (p : BM α) : Option α :=
  (((p.run (benvOf T false false)).run {}).toOption.map Prod.fst)

#guard trial (lookup "R___VARIANT_2" ["Other"]) == some (.proto "R___VARIANT_2", 0)
#guard trial (lookup "R___VARIANT_2___AUTO_1" ["Reserved"]) == some (.proto "R___VARIANT_2___AUTO_1", 0)
#guard trial (lookup "R___VARIANT_1" ["One", "Two"]) == some (.proto "R", 0)
#guard trial (lookup "R___VARIANT_0" ["One", "Two"]) == none
#guard trial (lookup "R___VARIANT_bad" ["One", "Two"]) == none
#guard trial (lookup "R___VARIANT_2" ["Unrelated"]) == none
#guard trial (lookup "R" ["Two", "One"]) == some (.proto "R", 1)
#guard trial (do
    let _ ← lookup "R" ["Two", "One"]
    lookup "R___VARIANT_2" ["AUTO_IN_A", "One", "Two"]) == some (.proto "R", 0)

end TamarinTests.CertNamedVariants
