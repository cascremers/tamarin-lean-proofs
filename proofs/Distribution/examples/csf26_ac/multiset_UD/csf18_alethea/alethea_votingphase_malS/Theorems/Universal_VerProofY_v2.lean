import Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_votingphase_malS.ACAletheaVotMalSProofs
import Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_votingphase_malS.Correspondence.ACAletheaVotMalS
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_votingphase_malS.Universal_VerProofY_v2` of `examples/csf26-ac/multiset-UD/csf18-alethea/alethea_votingphase_malS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_votingphase_malS.Universal_VerProofY_v2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_votingphase_malS.deep _root_.alethea_votingphase_malS.Universal_VerProofY_v2.deep :=
  alethea_votingphase_malS.Universal_VerProofY_v2.semantics_iff.2 alethea_votingphase_malS.Universal_VerProofY_v2_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_votingphase_malS.Universal_VerProofY_v2.holds via alethea_votingphase_malS.Universal_VerProofY_v2_proof
