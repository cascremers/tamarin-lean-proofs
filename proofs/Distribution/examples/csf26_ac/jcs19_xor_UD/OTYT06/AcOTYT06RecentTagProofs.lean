import Distribution.Shared.RFID.ChallengeOrder
import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.BeyondACXorOTYT06
import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.AcOTYT06Authentication
import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.BeyondACXorOTYT06Proofs

open DY Tamarin
open Tamarin.Notation

namespace OTYT06.AcAuthentication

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
  intro tr hr _ res _ k kp r kpr i hi
  obtain ⟨challenge,j,reply,before,born⟩ := timed_tag_response hr res hi
  obtain ⟨c,issued,order⟩ := after_challenge hr challenge reply born
  exact ⟨j,c,⟨⟨issued,reply⟩,order⟩,before⟩

end OTYT06.AcAuthentication
