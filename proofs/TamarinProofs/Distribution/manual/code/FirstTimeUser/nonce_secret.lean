import Distribution.manual.code.FirstTimeUser.Proofs
import Generated.Correspondence.Distribution.manual.code.FirstTimeUser.Theory
import TamarinDyLean.SemanticsHolds

/-- `FirstTimeUser.nonce_secret` of `manual/code/FirstTimeUser.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.FirstTimeUser.nonce_secret.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.FirstTimeUser.deep _root_.FirstTimeUser.nonce_secret.deep :=
  FirstTimeUser.nonce_secret.semantics_iff.2 FirstTimeUser.nonce_secret_proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.FirstTimeUser.nonce_secret.holds via FirstTimeUser.nonce_secret_proof
