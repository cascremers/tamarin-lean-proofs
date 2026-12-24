import Distribution.examples.sapic.fast.Yubikey.Yubikey.SapicSYubikeyProofs
import Generated.Correspondence.Distribution.examples.sapic.fast.Yubikey.Yubikey.SapicRYubikey
import TamarinDyLean.SemanticsHolds

/-- `Yubikey.injective_correspondance` of `examples/sapic/fast/Yubikey/Yubikey.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.Yubikey.Yubikey.injective_correspondance.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.injective_correspondance.deep :=
  Yubikey.injective_correspondance.semantics_iff.2 Yubikey.injective_correspondance_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.Yubikey.Yubikey.injective_correspondance.holds via Yubikey.injective_correspondance_proof
