import Distribution.examples.sapic.fast.basic.design_choices.Proofs
import Distribution.examples.sapic.fast.basic.design_choices.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DesignChoices.visit_once` of `examples/sapic/fast/basic/design-choices.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.design_choices.visit_once.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DesignChoices.deep _root_.DesignChoices.visit_once.deep :=
  DesignChoices.visit_once.semantics_iff.2 DesignChoices.visit_once_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.design_choices.visit_once.holds via DesignChoices.visit_once_proof
