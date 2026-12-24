import Distribution.examples.features.auto_sources.tamarin_repo.csf18_alethea.alethea_votingphase_malS.BeyondAletheaVotingphaseMalSAutoSrcProofs
import Generated.Correspondence.Distribution.examples.features.auto_sources.tamarin_repo.csf18_alethea.alethea_votingphase_malS.BeyondAletheaVotingphaseMalS
import TamarinDyLean.SemanticsHolds

/-- `alethea_votingphase_malS.functional` of `examples/features/auto-sources/tamarin-repo/csf18-alethea/alethea_votingphase_malS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.csf18_alethea.alethea_votingphase_malS.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_votingphase_malS.deep _root_.alethea_votingphase_malS.functional.deep :=
  alethea_votingphase_malS.functional.semantics_iff.2 alethea_votingphase_malS.functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.csf18_alethea.alethea_votingphase_malS.functional.holds via alethea_votingphase_malS.functional_proof
