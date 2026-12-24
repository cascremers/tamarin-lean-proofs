import Distribution.examples.csf17.iso_iec9798_modified.Csf17Iso9798Proofs
import Distribution.examples.csf17.iso_iec9798_modified.Correspondence.Theory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ISO_IEC9798_3_3_Modified.sent_commit_implies_generated` of `examples/csf17/iso-iec9798-modified.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.iso_iec9798_modified.sent_commit_implies_generated.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ISO_IEC9798_3_3_Modified.deep _root_.ISO_IEC9798_3_3_Modified.sent_commit_implies_generated.deep :=
  ISO_IEC9798_3_3_Modified.sent_commit_implies_generated.semantics_iff.2 ISO_IEC9798_3_3_Modified.sent_commit_implies_generated_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.iso_iec9798_modified.sent_commit_implies_generated.holds via ISO_IEC9798_3_3_Modified.sent_commit_implies_generated_proof
