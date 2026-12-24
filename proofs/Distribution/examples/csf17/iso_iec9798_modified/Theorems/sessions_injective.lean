import Distribution.examples.csf17.iso_iec9798_modified.Csf17Iso9798InjProofs
import Distribution.examples.csf17.iso_iec9798_modified.Correspondence.Theory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ISO_IEC9798_3_3_Modified.sessions_injective` of `examples/csf17/iso-iec9798-modified.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.iso_iec9798_modified.sessions_injective.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ISO_IEC9798_3_3_Modified.deep _root_.ISO_IEC9798_3_3_Modified.sessions_injective.deep :=
  ISO_IEC9798_3_3_Modified.sessions_injective.semantics_iff.2 ISO_IEC9798_3_3_Modified.sessions_injective_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.iso_iec9798_modified.sessions_injective.holds via ISO_IEC9798_3_3_Modified.sessions_injective_proof
