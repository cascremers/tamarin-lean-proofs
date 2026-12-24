import Distribution.examples.regression.trace.auto_sources_rule_name_collision.Replay.reserved
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AutoSourcesRuleNameCollision.reserved` of `examples/regression/trace/auto-sources-rule-name-collision.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.auto_sources_rule_name_collision.reserved.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AutoSourcesRuleNameCollision.deep _root_.AutoSourcesRuleNameCollision.reserved.deep :=
  AutoSourcesRuleNameCollision.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.auto_sources_rule_name_collision.reserved.holds via AutoSourcesRuleNameCollision.Replay.proof
