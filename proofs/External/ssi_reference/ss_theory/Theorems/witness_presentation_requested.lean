import External.ssi_reference.ss_theory.Replay.witness_presentation_requested
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.witness_presentation_requested` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.witness_presentation_requested.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.witness_presentation_requested.deep :=
  Reference_SSI.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.witness_presentation_requested.holds via Reference_SSI.Replay.proof
