import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.YahalomAgreementCommands
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace YahalomLowe.InitiatorAgreement

run_cmd YahalomAgreementCommands.reuse "#tamarin_proof_traces" "instance factInv : FactInv Fact where"

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .LongtermKey k A => longKey A k tr ∧ A.Publishable tr
    | .ShorttermKey k _ _ => k.Publishable tr
    | .StateS1 A _ _ _ k => A.Publishable tr ∧ k.Publishable tr
    | .StateA1 _ B _ => B.Publishable tr
    | _ => True
  inv_later := by
    intro f tr tr' le h
    cases f <;> first | exact ⟨long_later le h.1, Bytes.Publishable.mono_fast _ _ _ le h.2⟩
                      | exact ⟨Bytes.Publishable.mono_fast _ _ _ le h.1, Bytes.Publishable.mono_fast _ _ _ le h.2⟩
                      | exact Bytes.Publishable.mono_fast _ _ _ le h | trivial

run_cmd YahalomAgreementCommands.reuse "instance actInv : ActInv Action where" "private theorem b1_ok : RuleInv B_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by"

private theorem b1_ok : RuleInv B_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance, B_1, ActInv.inv], ?_⟩
  intro tr' le _ log
  have nonce := lift3 le (fresh 0 (by decide))
  have hp : fr[0].Publishable tr' := ⟨nonce.1, by rw [nonce.2.1]; exact Label.canFlow_refl _ _⟩
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.ykbs σ.yB))) (by simp [B_1])
  have pair : ⟪σ.yA,σ.yna⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [B_1]))
  obtain ⟨ha, hn⟩ := pair_parts pair
  have ⟨j, hj⟩ := actionAt_of_logged log (a := Action.RunningB σ.yB σ.yA ⟪σ.yna,fr[0]⟫) (by simp [B_1] <;> rfl)
  have msg := first_send (long_later le hk.1) (pair_pub (pub_publishable "1" _) (pair_pub ha (pair_pub hn hp)))
    (.inl ⟨j, hj⟩)
  refine ⟨by simp [B_1, FactInv.inv], ?_⟩
  intro m hm
  simp only [B_1, List.mem_singleton] at hm
  subst hm
  exact msg⟩

private theorem server_ok : RuleInv S_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance, S_1, ActInv.inv], ?_⟩
  intro tr' le _ _
  have fresh' := lift3 le (fresh 0 (by decide))
  have sess : fr[0].Publishable tr' := ⟨fresh'.1, by rw [fresh'.2.1]; exact Label.canFlow_refl _ _⟩
  have ka := pre (.persistent (.user (Fact.LongtermKey σ.zkas σ.zA))) (by simp [S_1])
  have kb := pre (.persistent (.user (Fact.LongtermKey σ.zkbs σ.zB))) (by simp [S_1])
  have hin : senc(⟪pub "1",σ.zA,σ.zna,σ.znb⟫,σ.zkbs).Publishable tr' :=
    Bytes.Publishable.mono_fast _ tr tr' le (pre (.linear (.In _)) (by simp [S_1]))
  have msg := hin
  have good := first_read (long_later le kb.1) msg
  have nonces := (pair_parts (pair_parts (plaintext msg)).2).2
  have a := Bytes.Publishable.mono_fast _ _ _ le ka.2
  have b := Bytes.Publishable.mono_fast _ _ _ le kb.2
  have response := second_send (long_later le ka.1)
    (pair_pub (pub_publishable "2" _) (pair_pub b (pair_pub sess nonces))) good
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [S_1, List.mem_singleton] at hc
    subst hc
    exact ⟨a, sess⟩
  intro m hm
  simp only [S_1, List.mem_singleton] at hm
  subst hm
  exact response⟩

private theorem server_ticket_ok : RuleInv S_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have state := pre (.linear (.user (Fact.StateS1 σ.zA σ.zB σ.zna σ.znb σ.zkab))) (by simp [S_2])
  have kb := pre (.persistent (.user (Fact.LongtermKey σ.zkbs σ.zB))) (by simp [S_2])
  refine ⟨by simp [eventInv_mkInstance, S_2, ActInv.inv], ?_⟩
  intro tr' le _ _
  refine ⟨by simp [S_2], ?_⟩
  intro m hm
  simp only [S_2, List.mem_singleton] at hm
  subst hm
  exact other (by decide) (by decide) (pair_pub (Bytes.Publishable.mono_fast _ _ _ le state.1)
    (Bytes.Publishable.mono_fast _ _ _ le state.2)) (long_later le kb.1).1⟩

private theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.xkas σ.xA))) (by simp [A_2])
  have hin : senc(⟪pub "2",σ.xB,σ.xkab,σ.na,σ.xnb⟫,σ.xkas).Publishable tr := pre (.linear (.In _)) (by simp [A_2])
  have msg := hin
  have good := second_read hk.1 msg
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> first | exact good | trivial
  intro tr' le _ _
  have mp := Bytes.Publishable.mono_fast _ _ _ le (plaintext msg)
  have ks := pair_parts (pair_parts (pair_parts mp).2).2
  have nonce := (pair_parts ks.2).2
  refine ⟨by simp [A_2], ?_⟩
  intro m hm
  simp only [A_2, List.mem_singleton] at hm
  subst hm
  have st := pre (.linear (.user (Fact.StateA1 σ.xA σ.xB σ.na))) (by simp [A_2])
  have body := pair_pub (Bytes.Publishable.mono_fast _ _ _ le hk.2)
    (pair_pub (Bytes.Publishable.mono_fast _ _ _ le st) (pair_pub (pub_publishable "S" tr') nonce))
  exact other (by decide) (by decide) body ks.1.1⟩


run_cmd YahalomAgreementCommands.reuse "private theorem b2_ok : RuleInv B_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by" "private theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by"

private theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_, init_ok⟩ | exact ⟨_, long_reveal⟩ | exact ⟨_, short_reveal⟩
                  | exact ⟨_, a1_ok⟩ | exact ⟨_, b1_ok⟩ | exact ⟨_, server_ok⟩
                  | exact ⟨_, a2_ok⟩ | exact ⟨_, b2_ok⟩ | exact ⟨_, server_ticket_ok⟩

run_cmd YahalomAgreementCommands.reuse "private theorem authenticated : noninjectiveagreement_A := by" "end Yahalom.InitiatorAgreement"

end YahalomLowe.InitiatorAgreement

namespace YahalomLowe

theorem noninjectiveagreement_A_proof : noninjectiveagreement_A := InitiatorAgreement.authenticated

end YahalomLowe
