import Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_selectionphase_malS.ACAletheaSelMalSProofs
import Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_selectionphase_malS.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_selectionphase_malS.establishedIK` of `examples/csf26-ac/multiset-UD/csf18-alethea/alethea_selectionphase_malS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_selectionphase_malS.establishedIK.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_selectionphase_malS.deep _root_.alethea_selectionphase_malS.establishedIK.deep :=
  alethea_selectionphase_malS.establishedIK.semantics_iff.2 alethea_selectionphase_malS.establishedIK_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_selectionphase_malS.establishedIK.holds via alethea_selectionphase_malS.establishedIK_proof
