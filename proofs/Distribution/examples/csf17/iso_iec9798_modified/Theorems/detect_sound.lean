import Distribution.examples.csf17.iso_iec9798_modified.Csf17Iso9798DYProofs
import Distribution.examples.csf17.iso_iec9798_modified.Correspondence.DyLeanTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ISO_IEC9798_3_3_Modified.detect_sound` of `examples/csf17/iso-iec9798-modified.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.iso_iec9798_modified.detect_sound.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ISO_IEC9798_3_3_Modified.deep _root_.ISO_IEC9798_3_3_Modified.detect_sound.deep :=
  ISO_IEC9798_3_3_Modified.detect_sound.semantics_iff.2 ISO_IEC9798_3_3_Modified.detect_sound_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.iso_iec9798_modified.detect_sound.holds via ISO_IEC9798_3_3_Modified.detect_sound_proof
