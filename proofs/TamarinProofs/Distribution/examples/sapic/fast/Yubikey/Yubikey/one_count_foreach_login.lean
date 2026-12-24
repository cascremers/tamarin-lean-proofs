import Distribution.examples.sapic.fast.Yubikey.Yubikey.SapicSYubikeyProofs
import Generated.Correspondence.Distribution.examples.sapic.fast.Yubikey.Yubikey.SapicRYubikey
import TamarinDyLean.SemanticsHolds

/-- `Yubikey.one_count_foreach_login` of `examples/sapic/fast/Yubikey/Yubikey.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.Yubikey.Yubikey.one_count_foreach_login.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.one_count_foreach_login.deep :=
  Yubikey.one_count_foreach_login.semantics_iff.2 Yubikey.one_count_foreach_login_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.Yubikey.Yubikey.one_count_foreach_login.holds via Yubikey.one_count_foreach_login_proof
