import External.ssi_reference.ss_theory.CS25_4_attributes_are_selected_before_item_is_added
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.CS25_4_attributes_are_selected_before_item_is_added` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.CS25_4_attributes_are_selected_before_item_is_added.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.CS25_4_attributes_are_selected_before_item_is_added.deep :=
  Reference_SSI.CS25_4_attributes_are_selected_before_item_is_added.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.CS25_4_attributes_are_selected_before_item_is_added.holds via Reference_SSI.CS25_4_attributes_are_selected_before_item_is_added.proof
