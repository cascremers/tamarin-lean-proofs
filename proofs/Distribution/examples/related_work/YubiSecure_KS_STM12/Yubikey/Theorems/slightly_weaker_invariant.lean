import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.YubikeyProofs
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.slightly_weaker_invariant` of `examples/related_work/YubiSecure_KS_STM12/Yubikey.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.slightly_weaker_invariant.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.slightly_weaker_invariant.deep :=
  Yubikey.slightly_weaker_invariant.semantics_iff.2 Yubikey.slightly_weaker_invariant_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.slightly_weaker_invariant.holds via Yubikey.slightly_weaker_invariant_proof
