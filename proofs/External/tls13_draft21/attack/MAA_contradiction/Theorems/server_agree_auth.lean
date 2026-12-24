import External.tls13_draft21.attack.MAA_contradiction.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Mutual_Authentication_Agreement.server_agree_auth` of `corpus-large/tls13-draft21/attack/MAA-contradiction.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.attack.MAA_contradiction.server_agree_auth.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Mutual_Authentication_Agreement.deep _root_.Mutual_Authentication_Agreement.server_agree_auth.deep :=
  Mutual_Authentication_Agreement.server_agree_auth.refutation
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.attack.MAA_contradiction.server_agree_auth.fails via Mutual_Authentication_Agreement.server_agree_auth.refutation
