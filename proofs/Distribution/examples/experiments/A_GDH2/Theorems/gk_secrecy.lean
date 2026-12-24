import Distribution.examples.experiments.A_GDH2.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `A_GDH_2.gk_secrecy` of `examples/experiments/A-GDH2.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.A_GDH2.gk_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.A_GDH_2.deep _root_.A_GDH_2.gk_secrecy.deep :=
  A_GDH_2.Replay.gk_secrecy_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.A_GDH2.gk_secrecy.fails via A_GDH_2.Replay.gk_secrecy_refutation
