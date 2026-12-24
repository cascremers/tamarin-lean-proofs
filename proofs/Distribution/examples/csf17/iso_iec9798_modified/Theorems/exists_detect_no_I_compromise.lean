import Distribution.examples.csf17.iso_iec9798_modified.Replay.exists_detect_no_I_compromise
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ISO_IEC9798_3_3_Modified.exists_detect_no_I_compromise` of `examples/csf17/iso-iec9798-modified.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.iso_iec9798_modified.exists_detect_no_I_compromise.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ISO_IEC9798_3_3_Modified.deep _root_.ISO_IEC9798_3_3_Modified.exists_detect_no_I_compromise.deep :=
  ISO_IEC9798_3_3_Modified.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.iso_iec9798_modified.exists_detect_no_I_compromise.holds via ISO_IEC9798_3_3_Modified.Replay.proof
