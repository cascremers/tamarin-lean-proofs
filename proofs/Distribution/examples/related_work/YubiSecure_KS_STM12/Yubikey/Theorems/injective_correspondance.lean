import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.YubikeyDYProofs
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.injective_correspondance` of `examples/related_work/YubiSecure_KS_STM12/Yubikey.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.injective_correspondance.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.injective_correspondance.deep :=
  Yubikey.injective_correspondance.semantics_iff.2 Yubikey.injective_correspondance_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.injective_correspondance.holds via Yubikey.injective_correspondance_proof
