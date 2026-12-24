import Distribution.examples.features.auto_sources.spore.Shared.YahalomProofCommands
import Shared.Inputs.YahalomBanInputs
import Distribution.Shared.SharedProofCommands
import TamarinDyLean.ProofFixture
import TamarinDyLean.SemanticsIff
import TamarinDyLean.ProtocolProofs.ProofSetup

#tamarin_proof_fixture
set_option tamarin.corpusLemmas false
run_cmd do
  let [_, tail] := YahalomBanInputs.source.splitOn "\ntheory Yahalom_BAN" | throwError "expected the Yahalom BAN model"
  let [body, _] := tail.splitOn "#end_spthy" | throwError "expected the end of the source theory"
  SharedProofCommands.check "Yahalom_BAN.lean" ("theory YahalomBanTickets" ++ body ++ "#end_spthy")

open DY Tamarin
open Tamarin.Notation

namespace YahalomBanTickets

run_cmd YahalomProofCommands.reuse "#tamarin_proof_traces" "/-- The responder's ticket"

private def ticketField (n nonce : Bytes) : Bytes := ⟪n, nonce⟫

run_cmd YahalomProofCommands.reuse "instance preds : AppPreds where" "private theorem ticket_inj {a b x y : Bytes} (eq : ticketField a x = ticketField b y) : a = b := eq"

private theorem ticket_inj {a b x y : Bytes} (eq : ticketField a x = ticketField b y) : a = b := (pair_inj eq).1
private theorem ticket_inv {n nonce : Bytes} {tr : ProofTrace} (h : (ticketField n nonce).Invariant tr) :
    n.Invariant tr := tuple_args_Invariant sig_known rfl (xs := [n,nonce]) h n (by simp)
private theorem ticket_shape {n nonce : Bytes} {tr : ProofTrace} {L : Label}
    (hn : n.Invariant tr) (flow : (n.label tr).CanFlow L tr.erase) (hp : nonce.Publishable tr) :
    (ticketField n nonce).Invariant tr ∧ ((ticketField n nonce).label tr).CanFlow L tr.erase := by
  exact ⟨tuple_Invariant sig_known rfl (by simp) (by simpa using And.intro hn hp.1),
    tuple_canFlow sig_known rfl (by simp) (by simpa using And.intro flow (publishable_canFlow hp L))⟩

run_cmd YahalomProofCommands.reuse "private theorem init_ok : RuleInv Init (fun σ _ => (fun _ => owner σ.X, Usage.nothing)) := ⟨by" "private theorem b1_ok : RuleInv B_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by"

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
  exact pair_pub (Bytes.Publishable.mono_fast _ _ _ le hk.2) (pair_pub hp (send_public (by decide) (by decide) pair key.1))⟩

private theorem server_ok : RuleInv S_1 (fun σ _ => (fun _ => owners σ.zA σ.zB, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance, S_1, ActInv.inv], ?_⟩
  intro tr' le _ _
  have kA := pre (.persistent (.user (Fact.LongtermKey σ.zkas σ.zA))) (by simp [S_1])
  have kB := pre (.persistent (.user (Fact.LongtermKey σ.zkbs σ.zB))) (by simp [S_1])
  have sess : keyAt fr[0] (owners σ.zA σ.zB) tr' :=
    key_later le ⟨(fresh 0 (by decide)).1, (fresh 0 (by decide)).2.1⟩
  have hin : ⟪σ.zB,σ.znb,senc(⟪pub "1",σ.zA,σ.zna⟫,σ.zkbs)⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [S_1]))
  have req := pair_parts (read_public (pair_parts (pair_parts hin).2).2)
  have reply := make_reply sess (Bytes.Publishable.mono_fast _ _ _ le kB.2) req.2 (key_later le kA.1)
  have ticket := make_ticket sess req.1 (pair_parts (pair_parts hin).2).1 (key_later le kB.1)
  refine ⟨by simp [S_1], ?_⟩
  intro m hm
  simp only [S_1, List.mem_singleton] at hm
  subst hm
  exact pair_pub (pair_parts (pair_parts hin).2).1 (pair_pub reply ticket)⟩

private theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.xkas σ.xA))) (by simp [A_2])
  have hin : ⟪σ.xnb,senc(⟪pub "2",σ.xB,σ.xkab,σ.na⟫,σ.xkas),σ.xcfw⟫.Publishable tr := pre (.linear (.In _)) (by simp [A_2])
  obtain ⟨safe, ki, tail⟩ := read_reply hk.1 (pair_parts (pair_parts hin).2).1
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
  have nonce := Bytes.Publishable.mono_fast _ tr tr' le (pair_parts hin).1
  exact pair_pub (Bytes.Publishable.mono_fast _ _ _ le (pair_parts (pair_parts hin).2).2)
    (send_public (by decide) (by decide) nonce (Bytes.Invariant.mono_fast _ _ _ le ki))⟩

private theorem b2_ok : RuleInv B_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.ykbs σ.yB))) (by simp [B_2])
  have hin : ⟪senc(⟪pub "3",σ.yA,σ.ykab,σ.nb⟫,σ.ykbs),senc(⟪pub "4",σ.nb⟫,σ.ykab)⟫.Publishable tr := pre (.linear (.In _)) (by simp [B_2])
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [B_2], by simp [B_2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_2, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · trivial
  · exact read_ticket (nonce := σ.nb) hk.1 (pair_parts hin).1⟩

run_cmd YahalomProofCommands.reuse "private theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by" "end Yahalom"

#tamarin_semantics_iff

theorem session_key_secrecy : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep secrecy.deep :=
  secrecy.semantics_iff.2 secrecy_proof

end YahalomBanTickets
