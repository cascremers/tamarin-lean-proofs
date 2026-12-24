import Distribution.examples.features.xor.OTYT06.Theory
import Distribution.Shared.RFID.ChallengeOrder
import ProofReuse.OTYT06.Authentication
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin
open Tamarin.Notation

namespace OTYT06.FeatureAuthentication

#tamarin_proof_traces
#tamarin_disjointness
run_cmd AcOTYT06Shared.original "/-- The usage of the reader's keys" "instance factInv"

abbrev Issued (r : Bytes) (tr : ExecTrace) :=
  ∃ j, ActionAt tr j (.user (Action.Challenge r (pub "Reader")))

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Reader k kp => setupAt tr.erase k ∧ rkey kp tr
    | .Tag k x => setupAt tr.erase k ∧ x.Invariant tr
    | .Initiated r1 => (r1.Publishable tr ∧ isFresh r1 = true) ∧ Issued r1 tr.erase
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Reader k kp => exact ⟨setupAt_later (Trace.erase.mono _ _ hle) h.1, rkey_later hle h.2⟩
    | Tag k x => exact ⟨setupAt_later (Trace.erase.mono _ _ hle) h.1, Bytes.Invariant.mono_fast x tr1 tr2 hle h.2⟩
    | Initiated r1 =>
      obtain ⟨⟨hp,hf⟩,j,issued⟩ := h
      exact ⟨⟨Bytes.Publishable.mono_fast _ _ _ hle hp,hf⟩,j,actionAt_later (Trace.erase.mono _ _ hle) issued⟩
    | _ => trivial

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Setup k => acts = [.user (Action.Setup k),.user Action.OnlyOnce]
    | .Alive k who => who = pub "Tag" → setupAt tr.erase k ∧
        ∃ r, Issued r tr.erase ∧ ∃ x m, .user (Action.Eq x m) ∈ acts ∧ (x = m → timedResponse r tr.erase)
    | _ => True

#tamarin_proof_invariant
#tamarin_proof_kit
run_cmd AcOTYT06Shared.original "theorem hh " "theorem tagged_of_check"

theorem Setup_ok : RuleInvF Setup (fun _ _ => (fun _ => Label.secret, padU)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [Setup]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rfl
    all_goals trivial
  · have h0 := lift3 hle (hfr 0 (by decide))
    have hk : rkey (Setup.k fr) tr' := ⟨h0.1, h0.2.1, h0.2.2, (hpos 0 (by decide)).1⟩
    have hsu : setupAt tr'.erase (Setup.k fr) := ⟨_, actionAt_of_loggedAt hlog (by simp [Setup])⟩
    intro c hc
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hsu, hk⟩
    · exact ⟨hsu, hk.1⟩⟩

theorem reader1_ok : RuleInvF reader1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  refine ⟨by simp [eventInv_mkInstance, reader1, ActInv.inv], fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [reader1, List.mem_singleton] at hc
    subst hc
    have h0 := lift3 hle (hfr 0 (by decide))
    exact ⟨⟨pub_label h0.1 h0.2.1, (hpos 0 (by decide)).1⟩,_,actionAt_of_loggedAt hlog (by simp [reader1])⟩
  · intro o ho
    simp only [reader1, List.mem_singleton] at ho
    subst ho
    have h0 := lift3 hle (hfr 0 (by decide))
    exact pub_label h0.1 h0.2.1⟩

run_cmd AcOTYT06Shared.original "theorem tag1_ok" "theorem reader2_ok"
theorem reader2_ok : RuleInvF reader2 (fun _ _ => (fun _ => Label.secret, padU)) := ⟨by
  intro σ hs fr tr hwf htr hfr hpos _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Initiated σ.r1))) (by simp [reader2])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Reader σ.k σ.kp))) (by simp [reader2])
  have h3 := hprems (Prem.linear (LFact.In σ.xoredhash)) (by simp [reader2])
  simp only [Prem.fact, stateInv_user] at h1 h2
  simp only [Prem.fact, stateInv_In] at h3
  obtain ⟨h1,issued⟩ := h1
  have h2 : setupAt tr.erase σ.k ∧ rkey σ.kp tr := h2
  have h0 := hfr 0 (by decide)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reader2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · trivial
    · intro _
      refine ⟨h2.1, σ.r1, issued, σ.xoredhash, h(xor(σ.kp, σ.r1)), by simp [reader2], fun he => ?_⟩
      rw [he] at h3
      exact timed_tagged_of_check h2.2 h1.1 h1.2 h3
    all_goals trivial
  · intro c hc
    simp only [reader2, List.mem_singleton] at hc
    subst hc
    have h0' := lift3 hle h0
    exact ⟨setupAt_later (Trace.erase.mono _ _ hle) h2.1, ⟨h0'.1, h0'.2.1, h0'.2.2, (hpos 0 (by decide)).1⟩⟩
  · intro o ho
    simp only [reader2, List.mem_singleton] at ho
    subst ho
    have h0' := lift3 hle h0
    exact keys_pub (rkey_later hle h2.2) ⟨h0'.1, h0'.2.1, h0'.2.2, (hpos 0 (by decide)).1⟩⟩

private theorem rolesDistinct : pub "Reader" ≠ pub "Tag" := pub_ne (by decide)

theorem tag2_ok : RuleInvF tag2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr hwf _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.In σ.newkey)) (by simp [tag2])
    have h2 := hprems (Prem.linear (LFact.user (Fact.Tag σ.k σ.x))) (by simp [tag2])
    simp only [Prem.fact, stateInv_In] at h1
    simp only [Prem.fact, stateInv_user] at h2
    have h2 : setupAt tr.erase σ.k ∧ σ.x.Invariant tr := h2
    refine ⟨by simp [eventInv_mkInstance, tag2, ActInv.inv, rolesDistinct], fun tr' hle _ _ => ⟨?_, by simp [tag2]⟩⟩
    intro c hc
    simp only [tag2, List.mem_singleton] at hc
    subst hc
    exact ⟨setupAt_later (Trace.erase.mono _ _ hle) h2.1,
      xor_Invariant (Bytes.Invariant.mono_fast _ _ _ hle h2.2) (Bytes.Publishable.mono_fast _ _ _ hle h1).1⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Setup_ok⟩
  · exact ⟨_, reader1_ok⟩
  · exact ⟨_, tag1_ok⟩
  · exact ⟨_, reader2_ok⟩
  · exact ⟨_, tag2_ok⟩

private theorem challengeStep {es : List (Entry Fact Action)} (run : ReachableE rules es)
    {c : Bytes} {i : Nat} (hi : ActionAt (build es) i (.user (Action.Challenge c (pub "Reader")))) :
    ∃ pre σ hs, StepAt rules es pre reader1 σ hs ∧ c = freshAt pre.length := by
  obtain ⟨ri,hr,mem⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨pre,r,σ,hs,st,rfl,rfl,act⟩ := user_action_origin run hr mem
  rcases mem_rules st.mem with rfl | rfl | rfl | rfl | rfl <;>
    simp [Setup,reader1,tag1,reader2,tag2,rolesDistinct] at act
  exact ⟨pre,σ,hs,st,by rw [act]; exact freshVec_get pre.length reader1.nFresh 0 (by decide)⟩

private theorem ordered {tr : ExecTrace} (hr : tr.Reachable transition) {j : Nat} {k r : Bytes}
    (issued : Issued r tr) (reply : ActionAt tr j (.user (Action.Response k (pub "Tag"))))
    (born : ∀ t, r = freshAt t → t < j) : ∃ c, ActionAt tr c (.user (Action.Challenge r (pub "Reader"))) ∧ c < j := by
  obtain ⟨es,rfl,run⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨_,ch⟩ := issued
  obtain ⟨pre,σ,hs,st,hf⟩ := challengeStep run ch
  apply st.challenge_before trace_disjoint rfl (tag := Action.Response k (pub "Tag")) _ _ reply (born pre.length hf)
  · have v := freshVec_get pre.length reader1.nFresh 0 (by decide)
    simp [reader1,hf]
    exact v.symm
  · simp [reader1]

theorem recent {tr : ExecTrace} (h : tr.Reachable transition) (hres : Restrictions tr)
    {k1 : Bytes} {i : Nat} (hi : ActionAt tr i (.user (Action.Alive k1 (pub "Tag")))) :
    ∃ r j c, ActionAt tr c (.user (Action.Challenge r (pub "Reader"))) ∧
      ActionAt tr j (.user (Action.Response k1 (pub "Tag"))) ∧ c < j ∧ j < i := by
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri,hri,_,inf⟩ := act_inv hinv hi
  obtain ⟨⟨j1,hj1⟩,r,⟨ci,challenge⟩,z,m,hmem,hall⟩ := inf rfl
  obtain ⟨j,k',reply,⟨j2,hj2⟩,born⟩ := hall (hres.1 _ _ i ⟨ri,hri,hmem⟩)
  rw [Trace.erase_prefix] at hj1 hj2 reply challenge
  obtain ⟨before,reply⟩ := actionAt_prefix reply
  obtain ⟨r1,hr1,hm1,ha1⟩ := act_inv hinv (actionAt_prefix hj1).2
  obtain ⟨r2,hr2,hm2,ha2⟩ := act_inv hinv (actionAt_prefix hj2).2
  have once1 : ActionAt trP.erase j1 (.user Action.OnlyOnce) := ⟨r1,hr1,by rw [ha1]; simp⟩
  have once2 : ActionAt trP.erase j2 (.user Action.OnlyOnce) := ⟨r2,hr2,by rw [ha2]; simp⟩
  have same := hres.2.1 j1 j2 ⟨once1,once2⟩
  subst j2
  cases eventLoggedAt_unique hr1 hr2
  rw [ha1] at hm2
  simp only [List.mem_cons,List.not_mem_nil,or_false,LAction.user.injEq,Action.Setup.injEq,reduceCtorEq] at hm2
  subst k'
  obtain ⟨c,issued,order⟩ := ordered h ⟨ci,(actionAt_prefix challenge).2⟩ reply born
  exact ⟨r,j,c,issued,reply,order,before⟩

theorem recentalive_tag_proof : recentalive_tag := by
  intro tr h _ res k i accepted
  exact recent h res accepted

end OTYT06.FeatureAuthentication
