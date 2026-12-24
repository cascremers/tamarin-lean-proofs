import Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_selectionphase_malS.ACAletheaSelectionMalSEnv1Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_selectionphase_malS.functional_env1` of `examples/csf26-ac/multiset-UD/csf18-alethea/alethea_selectionphase_malS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_selectionphase_malS.functional_env1.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_selectionphase_malS.deep _root_.alethea_selectionphase_malS.functional_env1.deep :=
  alethea_selectionphase_malS.Environment1.functional_env1_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_selectionphase_malS.functional_env1.holds via alethea_selectionphase_malS.Environment1.functional_env1_proof
