import External.tls13_draft21.attack.MAA_contradiction.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Mutual_Authentication_Agreement.one_S3_cert_per_tid` of `corpus-large/tls13-draft21/attack/MAA-contradiction.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.attack.MAA_contradiction.one_S3_cert_per_tid.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Mutual_Authentication_Agreement.deep _root_.Mutual_Authentication_Agreement.one_S3_cert_per_tid.deep :=
  Mutual_Authentication_Agreement.one_S3_cert_per_tid.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.attack.MAA_contradiction.one_S3_cert_per_tid.holds via Mutual_Authentication_Agreement.one_S3_cert_per_tid.proof
