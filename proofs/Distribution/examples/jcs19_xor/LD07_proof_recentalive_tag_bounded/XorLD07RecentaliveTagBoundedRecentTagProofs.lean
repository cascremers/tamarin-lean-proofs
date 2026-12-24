import Distribution.Shared.RFID.ChallengeOrder
import Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.XorLD07RecentaliveTagBounded
import Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.XorLD07RecentaliveTagBoundedAliveProofs
import Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.BeyondXorLD07RecentaliveTagBoundedProofs

open DY Tamarin
open Tamarin.Notation

namespace LD07_proof_recentalive_tag_bounded.Alive

private theorem after_challenge {tr : ExecTrace} (hr : tr.Reachable transition) {i j : Nat} {k r : Bytes}
    (ch : ActionAt tr i (.user (Action.Ch r))) (reply : ActionAt tr j (.user (Action.Response k (pub "Tag"))))
    (born : ∀ t, r = freshAt t → t < j) :
    ∃ c, ActionAt tr c (.user (Action.ChallengeReader r)) ∧ c < j := by
  obtain ⟨es,rfl,hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pre,σ,hs,st,hf⟩ := ch_step hes trace_disjoint ch
  apply st.challenge_before trace_disjoint rfl (tag := Action.Response k (pub "Tag")) _ _ reply (born pre.length hf)
  · have v := freshVec_get pre.length reader1.nFresh 0 (by decide)
    simp [reader1,hf]
    exact v.symm
  · simp [reader1]

theorem recentalive_tag_bounded_proof : recentalive_tag_bounded := by
  intro tr hr lin res _ k kp r kpr i hi
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariantF rules rules_ok tr hr
  obtain ⟨ri,hit,_,z,m,key,eq,ks,ch,origin⟩ := act_inv hinv hi
  have chAt : ActionAt trP.erase i (.user (Action.Ch r)) := ⟨ri,hit,ch⟩
  have diff := helping_keys_disjoint_challenge_proof trP.erase hr lin res key r i i
    ⟨⟨ri,hit,ks⟩,chAt⟩
  obtain ⟨j,tag,born⟩ := origin (res.1 z m i ⟨ri,hit,eq⟩)
  rw [Trace.erase_prefix] at tag
  obtain ⟨before,tag⟩ := actionAt_prefix tag
  obtain ⟨c,challenge,order⟩ := after_challenge hr chAt tag (born diff)
  exact ⟨j,c,⟨⟨challenge,tag⟩,order⟩,before⟩

end LD07_proof_recentalive_tag_bounded.Alive
