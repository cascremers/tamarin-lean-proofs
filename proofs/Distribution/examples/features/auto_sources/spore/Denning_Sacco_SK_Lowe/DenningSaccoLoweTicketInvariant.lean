import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.DenningSaccoProofCommands
import Distribution.Shared.SharedProofCommands
import TamarinDyLean.ProofFixture
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.SemanticsIff

#tamarin_proof_fixture
set_option tamarin.corpusLemmas false
run_cmd do
  let [_, tail] := DenningSaccoLoweInputs.lowe.splitOn "\ntheory Denning_Sacco_Lowe_SK"
    | throwError "expected the Denning–Sacco theory"
  let [body, _] := tail.splitOn "#end_spthy" | throwError "expected the end of the source theory"
  SharedProofCommands.check "Denning_Sacco_Lowe_SK.lean" ("theory DenningSaccoLoweTickets" ++ body ++ "#end_spthy")

open DY Tamarin
open Tamarin.Notation

namespace DenningSaccoLoweTickets

run_cmd DenningSaccoProofCommands.reuse "#tamarin_proof_traces" "instance factInv"

abbrev safeKey (A B k : Bytes) (tr : ProofTrace) :=
  keyAt k (owners A B) tr ∨ (owners A B).IsCorrupt tr.erase

private theorem safe_later {A B k : Bytes} {tr tr' : ProofTrace} (le : tr ≤ tr')
    (h : safeKey A B k tr) : safeKey A B k tr' :=
  h.imp (key_later le) ((owners A B).isCorrupt_mono _ _ (Trace.erase.mono _ _ le))

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .LongtermKey k A => keyAt k (owner A) tr
    | .ShorttermKey k A B => keyAt k (owners A B) tr
    | .StateA2 A B k | .StateB A B k _ => safeKey A B k tr ∧ k.Invariant tr
    | _ => True
  inv_later := by
    intro f tr tr' le h
    cases f <;> first | exact key_later le h | exact ⟨safe_later le h.1, Bytes.Invariant.mono_fast _ _ _ le h.2⟩ | trivial

run_cmd DenningSaccoProofCommands.reuse "instance actInv" "private theorem a2_ok"

private theorem send_nonce {tag : String} {m k : Bytes} {tr : ProofTrace} (h1 : tag ≠ "1") (h2 : tag ≠ "2")
    (hp : m.Publishable tr) (hk : k.Invariant tr) : senc(⟪pub tag,m⟫,k).Publishable tr := by
  have hm : ⟪pub tag,m⟫.Publishable tr := tuple_publishable sig_known rfl (by simp) (by
    simpa using And.intro (pub_publishable tag tr) hp)
  rw [esenc]
  exact senc_publishable hm.1 hk (.inl ⟨publishable_canFlow hm _, .inr (.inr
    ⟨_, _, rfl, fun e => h1 (pub_eq_pub.1 e), fun e => h2 (pub_eq_pub.1 e), hm.2⟩)⟩)

private theorem read_nonce {n k : Bytes} {tr : ProofTrace} (hp : senc(⟪pub "3",n⟫,k).Publishable tr) :
    n.Publishable tr := by
  rw [esenc] at hp
  obtain ⟨hi, ⟨_, pred⟩ | ⟨hm, _⟩⟩ := senc_inv hp
  · rcases pred with ⟨_, _, _, _, eq, _⟩ | ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, _, flow⟩
    · exact False.elim ((by decide : "3" ≠ "1") (pub_eq_pub.1 (pair_inj eq).1))
    · exact False.elim ((by decide : "3" ≠ "2") (pub_eq_pub.1 (pair_inj eq).1))
    · exact tuple_args_publishable sig_known rfl ⟨hi, flow⟩ (by simp) n (by simp)
  · exact tuple_args_publishable sig_known rfl hm (by simp) n (by simp)

private theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.xkas σ.A))) (by simp [A_2])
  have hi : senc(⟪pub "1", σ.B, σ.xkab, σ.xt, σ.xmb⟫, σ.xkas).Publishable tr :=
    pre (.linear (.In _)) (by simp [A_2])
  obtain ⟨safe, ticket⟩ := read_reply hk hi
  rw [esenc] at hi
  have ki := tuple_args_Invariant sig_known rfl (senc_inv hi).1 σ.xkab (by simp)
  refine ⟨by simp [eventInv_mkInstance, A_2], ?_⟩
  intro tr' le _ _
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [A_2, List.mem_singleton] at hc
    subst hc
    exact ⟨safe_later le safe, Bytes.Invariant.mono_fast _ _ _ le ki⟩
  intro m hm
  simp only [A_2, List.mem_singleton] at hm
  subst hm
  exact Bytes.Publishable.mono_fast _ _ _ le ticket⟩

private theorem b1_ok : RuleInv B_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.ykbs σ.B))) (by simp [B_1])
  have hi : senc(⟪pub "2", σ.ykab, σ.yA, σ.yt⟫, σ.ykbs).Publishable tr :=
    pre (.linear (.In _)) (by simp [B_1] <;> rfl)
  have safe := read_ticket hk hi
  rw [esenc] at hi
  have ki := tuple_args_Invariant sig_known rfl (senc_inv hi).1 σ.ykab (by simp)
  refine ⟨by simp [eventInv_mkInstance, B_1, ActInv.inv], ?_⟩
  intro tr' le _ _
  have kp := Bytes.Invariant.mono_fast _ _ _ le ki
  have nonce := lift3 le (fresh 0 (by decide))
  have hn : fr[0].Publishable tr' := ⟨nonce.1, by rw [nonce.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [B_1, List.mem_singleton] at hc
    subst hc
    exact ⟨safe_later le safe, kp⟩
  intro m hm
  simp only [B_1, List.mem_singleton] at hm
  subst hm
  exact send_nonce (by decide) (by decide) hn kp⟩

private theorem a3_ok : RuleInv A_3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have state := pre (.linear (.user (Fact.StateA2 σ.A σ.B σ.xkab))) (by simp [A_3])
  have hi : senc(⟪pub "3", σ.xnb⟫, σ.xkab).Publishable tr := pre (.linear (.In _)) (by simp [A_3])
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_3, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> first | exact state.1 | trivial
  intro tr' le _ _
  have hp := Bytes.Publishable.mono_fast _ tr tr' le (read_nonce hi)
  have hh : (app sig "h" [σ.xnb]).Publishable tr' := app_publishable sig_known _ _ (by simpa using hp)
  refine ⟨by simp [A_3], ?_⟩
  intro m hm
  simp only [A_3, List.mem_singleton] at hm
  subst hm
  exact send_nonce (by decide) (by decide) hh (Bytes.Invariant.mono_fast _ _ _ le state.2)⟩

private theorem b2_ok : RuleInv B_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have state := pre (.linear (.user (Fact.StateB σ.B σ.A σ.ykab σ.nb))) (by simp [B_2])
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [B_2], by simp [B_2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_2, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · trivial
  · exact state.1⟩

private theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_, init_ok⟩ | exact ⟨_, long_reveal⟩ | exact ⟨_, short_reveal⟩
                  | exact ⟨_, a1_ok⟩ | exact ⟨_, server_ok⟩ | exact ⟨_, a2_ok⟩ | exact ⟨_, b1_ok⟩
                  | exact ⟨_, a3_ok⟩ | exact ⟨_, b2_ok⟩

run_cmd DenningSaccoProofCommands.reuse "private theorem confidential" "end DenningSaccoTickets"

end DenningSaccoLoweTickets
