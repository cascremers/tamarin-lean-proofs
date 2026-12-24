import Distribution.examples.csf18_alethea.alethea_votingphase_malS_abstain.Proofs
import Distribution.examples.csf18_alethea.alethea_votingphase_malS_abstain.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_votingphase_malS_abstain.indivVerif` of `examples/csf18-alethea/alethea_votingphase_malS_abstain.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf18_alethea.alethea_votingphase_malS_abstain.indivVerif.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_votingphase_malS_abstain.deep _root_.alethea_votingphase_malS_abstain.indivVerif.deep :=
  alethea_votingphase_malS_abstain.indivVerif.semantics_iff.2 alethea_votingphase_malS_abstain.indivVerif_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf18_alethea.alethea_votingphase_malS_abstain.indivVerif.holds via alethea_votingphase_malS_abstain.indivVerif_proof
