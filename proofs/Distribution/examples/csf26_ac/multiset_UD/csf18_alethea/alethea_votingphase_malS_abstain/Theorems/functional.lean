import Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_votingphase_malS_abstain.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_votingphase_malS_abstain.functional` of `examples/csf26-ac/multiset-UD/csf18-alethea/alethea_votingphase_malS_abstain.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_votingphase_malS_abstain.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_votingphase_malS_abstain.deep _root_.alethea_votingphase_malS_abstain.functional.deep :=
  alethea_votingphase_malS_abstain.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_votingphase_malS_abstain.functional.holds via alethea_votingphase_malS_abstain.Replay.proof
