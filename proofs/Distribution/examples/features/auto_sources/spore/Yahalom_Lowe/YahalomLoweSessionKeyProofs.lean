import Distribution.examples.features.auto_sources.spore.Shared.YahalomProofCommands
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace YahalomLowe

run_cmd YahalomProofCommands.reuse "#tamarin_proof_traces" "instance factInv : FactInv Fact where"

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .StateA1 _ B _ => B.Publishable tr
    | .LongtermKey k A => keyAt k (owner A) tr ∧ A.Publishable tr
    | .StateS1 A B _ _ k => keyAt k (owners A B) tr ∧ A.Publishable tr
    | .ShorttermKey k A B => keyAt k (owners A B) tr
    | _ => True
  inv_later := by
    intro f tr tr' le h
    cases f <;> first | exact Bytes.Publishable.mono_fast _ _ _ le h | exact key_later le h | exact ⟨key_later le h.1, Bytes.Publishable.mono_fast _ _ _ le h.2⟩ | trivial

run_cmd YahalomProofCommands.reuse "abbrev safeKey (A B k : Bytes) (tr : ProofTrace) :=" "private theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by"

private theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ fresh _ _
  refine ⟨by simp [eventInv_mkInstance, A_1], ?_⟩
  intro tr' le _ _
  have nonce := lift3 le (fresh 0 (by decide))
  have hp : fr[0].Publishable tr' := ⟨nonce.1, by rw [nonce.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [A_1, List.mem_singleton] at hc
    subst hc
    exact isPub_publishable wf.2 _
  intro m hm
  simp only [A_1, List.mem_singleton] at hm
  subst hm
  exact pair_pub (isPub_publishable wf.1 _) hp⟩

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
  have key := key_later le hk.1
  refine ⟨by simp [B_1, FactInv.inv], ?_⟩
  intro m hm
  simp only [B_1, List.mem_singleton] at hm
  subst hm
  exact (send_public (by decide) (by decide) (pair_pub ha (pair_pub hn hp)) key.1)⟩

private theorem server_ok : RuleInv S_1 (fun σ _ => (fun _ => owners σ.zA σ.zB, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance, S_1, ActInv.inv], ?_⟩
  intro tr' le _ _
  have kA := pre (.persistent (.user (Fact.LongtermKey σ.zkas σ.zA))) (by simp [S_1])
  have kB := pre (.persistent (.user (Fact.LongtermKey σ.zkbs σ.zB))) (by simp [S_1])
  have sess : keyAt fr[0] (owners σ.zA σ.zB) tr' :=
    key_later le ⟨(fresh 0 (by decide)).1, (fresh 0 (by decide)).2.1⟩
  have hin : senc(⟪pub "1",σ.zA,σ.zna,σ.znb⟫,σ.zkbs).Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [S_1]))
  have req := pair_parts (read_public hin)
  have reply := make_reply sess (Bytes.Publishable.mono_fast _ _ _ le kB.2) req.2 (key_later le kA.1)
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
  exact make_ticket (key_later le state.1) (Bytes.Publishable.mono_fast _ _ _ le state.2)
    (pub_publishable "" tr') (key_later le kB.1)⟩

private theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.xkas σ.xA))) (by simp [A_2])
  have hin : senc(⟪pub "2",σ.xB,σ.xkab,σ.na,σ.xnb⟫,σ.xkas).Publishable tr := pre (.linear (.In _)) (by simp [A_2])
  obtain ⟨safe, ki, tail⟩ := read_reply hk.1 hin
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> first | exact safe | trivial
  intro tr' le _ _
  refine ⟨by simp [A_2], ?_⟩
  intro m hm
  simp only [A_2, List.mem_singleton] at hm
  subst hm
  have nonce := Bytes.Publishable.mono_fast _ tr tr' le (pair_parts tail).2
  have st := pre (.linear (.user (Fact.StateA1 σ.xA σ.xB σ.na))) (by simp [A_2])
  have body := pair_pub (Bytes.Publishable.mono_fast _ _ _ le hk.2)
    (pair_pub (Bytes.Publishable.mono_fast _ _ _ le st) (pair_pub (pub_publishable "S" tr') nonce))
  exact send_public (by decide) (by decide) body (Bytes.Invariant.mono_fast _ _ _ le ki)⟩

private theorem b2_ok : RuleInv B_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.ykbs σ.yB))) (by simp [B_2])
  have hin : ⟪senc(⟪pub "3",σ.yA,σ.ykab⟫,σ.ykbs),senc(⟪pub "4",σ.yA,σ.yB,pub "S",σ.nb⟫,σ.ykab)⟫.Publishable tr := pre (.linear (.In _)) (by simp [B_2])
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [B_2], by simp [B_2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_2, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · trivial
  · exact read_ticket (nonce := σ.nb) hk.1 (pair_parts hin).1⟩

private theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_, init_ok⟩ | exact ⟨_, long_reveal⟩ | exact ⟨_, short_reveal⟩
                  | exact ⟨_, a1_ok⟩ | exact ⟨_, b1_ok⟩ | exact ⟨_, server_ok⟩
                  | exact ⟨_, a2_ok⟩ | exact ⟨_, b2_ok⟩ | exact ⟨_, server_ticket_ok⟩

run_cmd do
  let [_, tail] := YahalomProofInputs.proof.splitOn "theorem secrecy_proof : secrecy := by" | throwError "expected the confidentiality proof"
  let [body, _] := tail.splitOn "end Yahalom" | throwError "expected the end of the confidentiality proof"
  SharedProofCommands.check "YahalomSessionKeyProofs.lean" ("private theorem confidential : secrecy := by" ++ body)

theorem secrecy_proof : secrecy := confidential

end YahalomLowe
