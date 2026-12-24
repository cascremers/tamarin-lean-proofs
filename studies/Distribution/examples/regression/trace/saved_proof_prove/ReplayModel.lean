-- The theory of `examples/regression/trace/saved-proof-prove.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `saved-proof-prove.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SavedProofProve
begin

builtins: symmetric-encryption

rule Key:
  [ Fr(~k) ] --> [ !Key(~k), Out(~k) ]

rule R:
  [ In(x), In(y), !Key(k) ] --[ Got(y), UsesKey(k) ]-> [ Out(sdec(x,k)) ]

// A saved proof, as written by --prove --output. It keeps only the branch
// that leads to the trace, so checking it leaves sorry steps in the other
// branches. Once the trace is found these need no proof, and the proof
// search in some of them does not terminate.
lemma got_enc:
  exists-trace "Ex k #i. Got(senc('m',k))@i & UsesKey(k)@i"
simplify
solve( !Key( k ) ▶₂ #i )
  case Key
  solve( splitEqs(0) )
    case split_case_1
    solve( !KU( senc('m', ~k) ) @ #vk.1 )
      case c_senc
      solve( !KU( ~k ) @ #vk.3 )
        case Key
        SOLVED // trace found
      qed
    qed
  qed
qed

end
#end_spthy

#tamarin_dylean SavedProofProve.deep as SavedProofProve.Replay
