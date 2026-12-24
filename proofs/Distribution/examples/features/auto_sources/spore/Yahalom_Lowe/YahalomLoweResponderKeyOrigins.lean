import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.YahalomResponderCommands
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace YahalomLowe.ResponderAgreement

run_cmd YahalomResponderCommands.reuse YahalomResponderInputs.originProof "YahalomResponderKeyOrigins.lean" "#tamarin_proof_traces" "private def ack (_A _B nb : Bytes) : Bytes := ⟪pub \"4\",nb⟫"

private def ack (A B nb : Bytes) : Bytes := ⟪pub "4",A,B,pub "S",nb⟫

run_cmd YahalomResponderCommands.reuse YahalomResponderInputs.originProof "YahalomResponderKeyOrigins.lean" "instance authPreds : AppPreds where" "instance authFacts : FactInv Fact where"

instance authFacts : FactInv Fact where
  inv f tr := match f with
    | .LongtermKey k A => long A k tr ∧ A.Publishable tr
    | .ShorttermKey k _ _ => k.Publishable tr
    | .StateA1 _ B _ => B.Publishable tr
    | .StateS1 A B _ _ k => session A B k tr ∧ A.Publishable tr
    | _ => True
  inv_later := by
    intro f tr tr' le h
    cases f <;> first | exact ⟨lift3 le h.1, Bytes.Publishable.mono_fast _ _ _ le h.2⟩
                      | exact Bytes.Publishable.mono_fast _ _ _ le h | trivial

run_cmd YahalomResponderCommands.reuse YahalomResponderInputs.originProof "YahalomResponderKeyOrigins.lean" "abbrev candidate (A B k nb : Bytes) (tr : ExecTrace) :=" "private theorem ack_nonce {A B x y : Bytes} (eq : ack A B x = ack A B y) : x = y := by"

private theorem ack_nonce {A B x y : Bytes} (eq : ack A B x = ack A B y) : x = y := by
  have hh := tuple_inj sig_known rfl (xs := [pub "4",A,B,pub "S",x]) (ys := [pub "4",A,B,pub "S",y]) rfl eq
  simpa using hh

run_cmd YahalomResponderCommands.reuse YahalomResponderInputs.originProof "YahalomResponderKeyOrigins.lean" "private theorem tag_ne {a b : String} {x y : Bytes} (h : a ≠ b) : ⟪pub a,x⟫ ≠ ⟪pub b,y⟫ :=" "private theorem b1_ok : RuleInv B_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by"

private theorem b1_ok : RuleInv B_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance, B_1, ActInv.inv], ?_⟩
  intro tr' le _ _
  have nonce := lift3 le (fresh 0 (by decide))
  have hp : fr[0].Publishable tr' := ⟨nonce.1, by rw [nonce.2.1]; exact Label.canFlow_refl _ _⟩
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.ykbs σ.yB))) (by simp [B_1])
  have pair : ⟪σ.yA,σ.yna⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [B_1]))
  obtain ⟨ha, hn⟩ := pair_parts pair
  have key := lift3 le hk.1
  refine ⟨by simp [B_1, FactInv.inv], ?_⟩
  intro m hm
  simp only [B_1, List.mem_singleton] at hm
  subst hm
  exact (request (pair_pub ha (pair_pub hn hp)) key.1)⟩

private theorem server_ok : RuleInv S_1 (fun σ _ => (fun _ => owners σ.zA σ.zB, sessionUse σ.zA σ.zB)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance, S_1, ActInv.inv], ?_⟩
  intro tr' le _ _
  have kA := pre (.persistent (.user (Fact.LongtermKey σ.zkas σ.zA))) (by simp [S_1])
  have kB := pre (.persistent (.user (Fact.LongtermKey σ.zkbs σ.zB))) (by simp [S_1])
  have sess : session σ.zA σ.zB fr[0] tr' :=
    lift3 le (fresh 0 (by decide))
  have hin : senc(⟪pub "1",σ.zA,σ.zna,σ.znb⟫,σ.zkbs).Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [S_1]))
  have req := pair_parts (read_request hin)
  have reply := make_reply sess (Bytes.Publishable.mono_fast _ _ _ le kB.2) req.2 (lift3 le kA.1)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [S_1, List.mem_singleton] at hc
    subst hc
    exact ⟨sess, Bytes.Publishable.mono_fast _ _ _ le kA.2⟩
  intro m hm
  simp only [S_1, List.mem_singleton] at hm
  subst hm
  exact reply⟩

private theorem server_ticket_ok : RuleInv S_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have state := pre (.linear (.user (Fact.StateS1 σ.zA σ.zB σ.zna σ.znb σ.zkab))) (by simp [S_2])
  have kB := pre (.persistent (.user (Fact.LongtermKey σ.zkbs σ.zB))) (by simp [S_2])
  refine ⟨by simp [eventInv_mkInstance, S_2, ActInv.inv], ?_⟩
  intro tr' le _ _
  refine ⟨by simp [S_2], ?_⟩
  intro m hm
  simp only [S_2, List.mem_singleton] at hm
  subst hm
  exact make_ticket (lift3 le state.1) (Bytes.Publishable.mono_fast _ _ _ le state.2)
    (lift3 le kB.1)⟩

private theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.xkas σ.xA))) (by simp [A_2])
  have hin : senc(⟪pub "2",σ.xB,σ.xkab,σ.na,σ.xnb⟫,σ.xkas).Publishable tr := pre (.linear (.In _)) (by simp [A_2])
  obtain ⟨key, tail⟩ := read_reply hk.1 hin
  refine ⟨by simp [eventInv_mkInstance, A_2, ActInv.inv], ?_⟩
  intro tr' le _ logged
  have run := actionAt_of_logged logged (a := Action.RunningA σ.xA σ.xB ⟪σ.xkab,σ.na,σ.xnb⟫) (by simp [A_2])
  refine ⟨by simp [A_2], ?_⟩
  intro m hm
  simp only [A_2, List.mem_singleton] at hm
  subst hm
  have nonce := Bytes.Publishable.mono_fast _ tr tr' le (pair_parts tail).2
  have st := pre (.linear (.user (Fact.StateA1 σ.xA σ.xB σ.na))) (by simp [A_2])
  have body := pair_pub (Bytes.Publishable.mono_fast _ _ _ le hk.2)
    (pair_pub (Bytes.Publishable.mono_fast _ _ _ le st) (pair_pub (pub_publishable "S" tr') nonce))
  exact acknowledge (accepted_later le key) (pair_pub (pub_publishable "4" tr') body) run⟩

private theorem b2_ok : RuleInv B_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.ykbs σ.yB))) (by simp [B_2])
  have hin : ⟪senc(⟪pub "3",σ.yA,σ.ykab⟫,σ.ykbs),senc(⟪pub "4",σ.yA,σ.yB,pub "S",σ.nb⟫,σ.ykab)⟫.Publishable tr := pre (.linear (.In _)) (by simp [B_2])
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [B_2], by simp [B_2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_2, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨_,_,_,rfl,read_ack (read_ticket hk.1 (pair_parts hin).1) (pair_parts hin).2⟩
  · trivial⟩

private theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_, init_ok⟩ | exact ⟨_, long_reveal⟩ | exact ⟨_, short_reveal⟩
                  | exact ⟨_, a1_ok⟩ | exact ⟨_, b1_ok⟩ | exact ⟨_, server_ok⟩
                  | exact ⟨_, a2_ok⟩ | exact ⟨_, b2_ok⟩ | exact ⟨_, server_ticket_ok⟩

/- A responder accepting this challenge has received an earlier initiator
response to it, unless a participant was compromised. -/
run_cmd YahalomResponderCommands.reuse YahalomResponderInputs.originProof "YahalomResponderKeyOrigins.lean" "theorem prior_candidate {tr : ExecTrace} (hr : tr.Reachable transition) {A B t : Bytes} {i : Nat}" "end Yahalom.ResponderAgreement"

end YahalomLowe.ResponderAgreement
