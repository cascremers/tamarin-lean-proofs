import Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_votingphase_malS.BeyondCsf26AcAletheaVotingphaseMalSAutoSrcProofs
import Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_votingphase_malS.Correspondence.BeyondCsf26AcAletheaVotingphaseMalS
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_votingphase_malS.functional` of `examples/csf26-ac/multiset-UD/csf18-alethea/alethea_votingphase_malS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_votingphase_malS.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_votingphase_malS.deep _root_.alethea_votingphase_malS.functional.deep :=
  alethea_votingphase_malS.functional.semantics_iff.2 alethea_votingphase_malS.functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_votingphase_malS.functional.holds via alethea_votingphase_malS.functional_proof
