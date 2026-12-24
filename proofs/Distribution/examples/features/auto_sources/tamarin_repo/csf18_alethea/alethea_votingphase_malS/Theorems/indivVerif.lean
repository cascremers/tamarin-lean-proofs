import Distribution.examples.features.auto_sources.tamarin_repo.csf18_alethea.alethea_votingphase_malS.AletheaVotMalSProofs
import Distribution.examples.features.auto_sources.tamarin_repo.csf18_alethea.alethea_votingphase_malS.Correspondence.AletheaVotMalS
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_votingphase_malS.indivVerif` of `examples/features/auto-sources/tamarin-repo/csf18-alethea/alethea_votingphase_malS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.csf18_alethea.alethea_votingphase_malS.indivVerif.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_votingphase_malS.deep _root_.alethea_votingphase_malS.indivVerif.deep :=
  alethea_votingphase_malS.indivVerif.semantics_iff.2 alethea_votingphase_malS.indivVerif_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.csf18_alethea.alethea_votingphase_malS.indivVerif.holds via alethea_votingphase_malS.indivVerif_proof
