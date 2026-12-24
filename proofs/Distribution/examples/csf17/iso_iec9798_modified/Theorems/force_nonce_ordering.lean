import Distribution.examples.csf17.iso_iec9798_modified.Csf17Iso9798DYProofs
import Distribution.examples.csf17.iso_iec9798_modified.Correspondence.DyLeanTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ISO_IEC9798_3_3_Modified.force_nonce_ordering` of `examples/csf17/iso-iec9798-modified.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.iso_iec9798_modified.force_nonce_ordering.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ISO_IEC9798_3_3_Modified.deep _root_.ISO_IEC9798_3_3_Modified.force_nonce_ordering.deep :=
  ISO_IEC9798_3_3_Modified.force_nonce_ordering.semantics_iff.2 ISO_IEC9798_3_3_Modified.force_nonce_ordering_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.iso_iec9798_modified.force_nonce_ordering.holds via ISO_IEC9798_3_3_Modified.force_nonce_ordering_proof
