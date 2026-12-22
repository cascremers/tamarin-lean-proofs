-- The theory of `examples/regression/trace/soundness-partial-evaluation-variants.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-partial-evaluation-variants.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessPartialEvaluationVariants
begin

functions: c/1, d/1
equations: d(c(x)) = x

rule Seed:
  [ ] --> [ State('ok') ]

// The abstract interpreter must start from the compiled E-variant. Its old
// AC-only refinement did not see that this premise is State('ok') modulo E.
rule UseModuloE:
  [ State(d(c('ok'))) ]
  --[ UsedModuloE() ]->
  [ ]
  variants
  // Partial evaluation must also preserve this imported variant and its added
  // action instead of recomputing variants from the original E-rule.
  rule (modulo AC) UseModuloE___VARIANT_1:
    [ State('ok') ]
    --[ UsedModuloE(), UsedImportedVariant() ]->
    [ ]

lemma e_variant_reachable:
  exists-trace
  "Ex #i. UsedModuloE() @ #i"

lemma e_variant_not_unreachable:
  all-traces
  "not (Ex #i. UsedModuloE() @ #i)"

lemma imported_variant_reachable:
  exists-trace
  "Ex #i. UsedImportedVariant() @ #i"

lemma imported_variant_not_unreachable:
  all-traces
  "not (Ex #i. UsedImportedVariant() @ #i)"

end
#end_spthy

#tamarin_dylean SoundnessPartialEvaluationVariants.deep as SoundnessPartialEvaluationVariants.Replay
