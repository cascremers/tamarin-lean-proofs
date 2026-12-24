import Distribution.examples.csf26_ac.multiset_UD.multiset.minimal_multiset.Replay.Reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `minimal_multiset.Reachable` of `examples/csf26-ac/multiset-UD/multiset/minimal_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.multiset.minimal_multiset.Reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.minimal_multiset.deep _root_.minimal_multiset.Reachable.deep :=
  minimal_multiset.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.multiset.minimal_multiset.Reachable.holds via minimal_multiset.Replay.proof
