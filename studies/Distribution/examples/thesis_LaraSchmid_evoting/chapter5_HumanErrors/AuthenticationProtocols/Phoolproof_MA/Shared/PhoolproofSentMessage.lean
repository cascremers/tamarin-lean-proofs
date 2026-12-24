import Shared.Inputs.PhoolproofMessageInputs
import TamarinDyLean.ProofFixture
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.SemanticsIff

#tamarin_proof_fixture
set_option tamarin.corpusLemmas false
run_cmd do
  let [_, tail] := PhoolproofMessageInputs.theoryText.splitOn "\ntheory Phoolproof_MA"
    | throwError "expected the message-authentication theory"
  let [body, _] := tail.splitOn "#end_spthy" | throwError "expected the end of the theory"
  SharedProofCommands.check "Phoolproof_MA.lean" ("theory PhoolMessage" ++ body ++ "#end_spthy")

open DY Tamarin
open Tamarin.Notation

namespace PhoolMessage

run_cmd PhoolproofMessageInputs.reuse "#tamarin_proof_traces" "instance preds : AppPreds"

private def seen (a : Action) (tr : ExecTrace) := ∃ i, ActionAt tr i (.user a)
private theorem seen_later {a tr tr'} (le : tr ≤ tr') (h : seen a tr) : seen a tr' :=
  let ⟨i,hi⟩ := h; ⟨i,actionAt_later le hi⟩

private abbrev sent (H m : Bytes) := seen (Action.Send H (pub "m") m)
private abbrev owns (H D : Bytes) := seen (Action.Device H D)
private abbrev signedBy (D m : Bytes) (tr : ExecTrace) := ∃ H, owns H D tr ∧ sent H m tr

instance preds : AppPreds where
  encPred _ _ _ := True
  signPred u msg tr := isFresh msg = true ∨
    ∃ D idH c m, u = ltkUsage D ∧ msg = ⟪idH,c,m⟫ ∧ signedBy D m tr.erase
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intros; trivial
  signPred_later := by
    intro _ _ _ u msg tr tr' _ le h
    rcases h with hf | ⟨D,idH,c,m,use,eq,H,own,send⟩
    · exact .inl hf
    · have e := Trace.erase.mono _ _ le
      exact .inr ⟨D,idH,c,m,use,eq,H,seen_later e own,seen_later e send⟩
  hashPred_later := by intros; assumption

run_cmd PhoolproofMessageInputs.reuse "#tamarin_proof_bytes" "/-- The challenge"

private def channel (H names values : Bytes) (tr : ProofTrace) :=
  values.Publishable tr ∧ ∀ S m, names = ⟪pub "S",pub "m"⟫ → values = ⟪S,m⟫ → sent H m tr.erase

private theorem channel_later {H names values tr tr'} (le : tr ≤ tr') (h : channel H names values tr) :
    channel H names values tr' :=
  ⟨Bytes.Publishable.mono_fast _ _ _ le h.1,fun S m eq ev => seen_later (Trace.erase.mono _ _ le) (h.2 S m eq ev)⟩

private abbrev confirmed (H m : Bytes) (tr : ExecTrace) := ∃ D, owns H D tr ∧ signedBy D m tr

private theorem confirmed_later {H m tr tr'} (le : tr ≤ tr') (h : confirmed H m tr) : confirmed H m tr' :=
  let ⟨D,hd,X,xd,hm⟩ := h; ⟨D,seen_later le hd,X,seen_later le xd,seen_later le hm⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .HK _ _ x => x.Publishable tr
    | .Out_S H _ names x => channel H names x tr
    | .Sec H _ names x => channel H names x tr
    | .In_S H _ names x => channel H names x tr
    | .Out_C _ B _ x => x.Invariant tr ∧ confOk B x tr
    | .Conf B _ x => x.Invariant tr ∧ confOk B x tr
    | .In_C _ B _ x => x.Invariant tr ∧ confOk B x tr
    | .Out_A _ _ xn x => xn.Publishable tr ∧ x.Publishable tr
    | .Auth _ xn x => xn.Publishable tr ∧ x.Publishable tr
    | .In_A _ _ xn x => xn.Publishable tr ∧ x.Publishable tr
    | .Password _ _ p => p.Publishable tr
    | .Ltk X k => keyOk X k tr
    | .Pk _ p => p.Publishable tr
    | .AgSt_D0 D _ t => ∀ H S k idH pkS, t = ⟪H,S,k,idH,pkS⟫ → keyOk D k tr ∧ owns H D tr.erase
    | .AgSt_D2 D _ t => ∀ H S k idH pkS m, t = ⟪H,S,k,idH,pkS,m⟫ →
        keyOk D k tr ∧ owns H D tr.erase ∧ sent H m tr.erase ∧ m.Publishable tr
    | .AgSt_S0 S _ t => ∀ H D pkD skS p idH, t = ⟪H,D,pkD,skS,p,idH⟫ → devOk H D pkD tr ∧ keyOk S skS tr
    | .AgSt_S4 _ _ t => ∀ H D pkD skS p idH c, t = ⟪H,D,pkD,skS,p,idH,c⟫ → devOk H D pkD tr
    | .AgSt_S7 _ _ t => ∀ H D pkD skS p idH c m, t = ⟪H,D,pkD,skS,p,idH,c,m⟫ → confirmed H m tr.erase
    | .AgSt_H0 _ _ t | .AgSt_H1 _ _ t => ∀ D P S m p idH, t = ⟪D,P,S,m,p,idH⟫ → m.Publishable tr ∧ p.Publishable tr
  inv_later := by
    intro f tr1 tr2 hle h
    have le := Trace.erase.mono _ _ hle
    cases f with
    | HK _ _ x => exact Bytes.Publishable.mono_fast x tr1 tr2 hle h
    | Out_S _ B _ x => exact channel_later hle h
    | Sec _ B _ x => exact channel_later hle h
    | In_S _ B _ x => exact channel_later hle h
    | Out_C _ B _ x => exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | Conf B _ x => exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | In_C _ B _ x => exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | Out_A _ _ xn x =>
      exact ⟨Bytes.Publishable.mono_fast xn tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | Auth _ xn x =>
      exact ⟨Bytes.Publishable.mono_fast xn tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | In_A _ _ xn x =>
      exact ⟨Bytes.Publishable.mono_fast xn tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | Password _ _ p => exact Bytes.Publishable.mono_fast p tr1 tr2 hle h
    | Ltk X k => exact keyOk_later hle h
    | Pk _ p => exact Bytes.Publishable.mono_fast p tr1 tr2 hle h
    | AgSt_D0 _ _ _ => exact fun H S k id pk eq => let ⟨hk,ho⟩ := h H S k id pk eq; ⟨keyOk_later hle hk,seen_later le ho⟩
    | AgSt_D2 _ _ _ => exact fun H S k id pk m eq => let ⟨hk,ho,hs,hp⟩ := h H S k id pk m eq; ⟨keyOk_later hle hk,seen_later le ho,seen_later le hs,Bytes.Publishable.mono_fast _ _ _ hle hp⟩
    | AgSt_S0 _ _ _ => exact fun H D pk sk p id eq => let ⟨hd,hk⟩ := h H D pk sk p id eq; ⟨devOk_later hle hd,keyOk_later hle hk⟩
    | AgSt_S4 _ _ _ => exact fun H D pk sk p id c eq => devOk_later hle (h H D pk sk p id c eq)
    | AgSt_S7 _ _ _ => exact fun H D pk sk p id c m eq => confirmed_later le (h H D pk sk p id c m eq)
    | AgSt_H0 _ _ _ | AgSt_H1 _ _ _ =>
      exact fun D P S m p id eq => let ⟨hm,hp⟩ := h D P S m p id eq; ⟨Bytes.Publishable.mono_fast _ _ _ hle hm,Bytes.Publishable.mono_fast _ _ _ hle hp⟩

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Commit _ H m => confirmed H m tr.erase
    | _ => True

run_cmd PhoolproofMessageInputs.reuse "#tamarin_proof_invariant" "theorem h_send_s_ok"

private theorem pair_inj {a b c d : Bytes} (eq : ⟪a,b⟫ = ⟪c,d⟫) : a = c ∧ b = d := by
  simpa using tuple_inj sig_known rfl (xs := [a,b]) (ys := [c,d]) rfl eq

private theorem public_ne_pair {x a b : Bytes} (h : isPub x = true) : x ≠ ⟪a,b⟫ := by
  intro eq
  have v := view_none_of_pub bytes_disjoint h
  rw [eq, pair_node sig_known rfl,node_view] at v
  cases v

theorem h_send_s_ok : RuleInvF H_send_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«x.1» σ.«x.2»))) (by simp [H_send_S])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, H_send_S, ActInv.inv], ?_⟩
  intro tr' hle _ log
  refine ⟨?_, by simp [H_send_S]⟩
  intro c hc
  simp only [H_send_S, List.mem_singleton] at hc
  subst hc
  have hp := Bytes.Publishable.mono_fast _ tr tr' hle hk
  refine ⟨hp,?_⟩
  intro S m names vals

  exact (public_ne_pair (by exact wf.2.1) names).elim⟩

theorem h_send_s2_ok : RuleInvF H_send_S2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ _ _ _ hprems
  have hx := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«x.1» σ.«x.2»))) (by simp [H_send_S2])
  have hy := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«y.1» σ.«y.2»))) (by simp [H_send_S2])
  simp only [Prem.fact, stateInv_user] at hx hy
  refine ⟨by simp [eventInv_mkInstance, H_send_S2, ActInv.inv], ?_⟩
  intro tr' hle _ log
  refine ⟨?_, by simp [H_send_S2]⟩
  intro c hc
  simp only [H_send_S2, List.mem_singleton] at hc
  subst hc
  have hp : ⟪σ.«x.2», σ.«y.2»⟫.Publishable tr' := tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hx, Bytes.Publishable.mono_fast _ tr tr' hle hy⟩)
  refine ⟨hp,?_⟩
  intro S m names vals

  obtain ⟨_,ny⟩ := pair_inj names
  obtain ⟨_,vy⟩ := pair_inj vals
  exact ⟨tr.length,actionAt_of_loggedAt log (by simp [H_send_S2,← ny,← vy])⟩⟩

theorem h_send_s3_ok : RuleInvF H_send_S3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ _ _ _ hprems
  have hx := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«x.1» σ.«x.2»))) (by simp [H_send_S3])
  have hy := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«y.1» σ.«y.2»))) (by simp [H_send_S3])
  have hz := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«z.1» σ.«z.2»))) (by simp [H_send_S3])
  simp only [Prem.fact, stateInv_user] at hx hy hz
  refine ⟨by simp [eventInv_mkInstance, H_send_S3, ActInv.inv], ?_⟩
  intro tr' hle _ log
  refine ⟨?_, by simp [H_send_S3]⟩
  intro c hc
  simp only [H_send_S3, List.mem_singleton] at hc
  subst hc
  have hp : ⟪σ.«x.2», σ.«y.2», σ.«z.2»⟫.Publishable tr' := tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hx, Bytes.Publishable.mono_fast _ tr tr' hle hy,
      Bytes.Publishable.mono_fast _ tr tr' hle hz⟩)
  refine ⟨hp,?_⟩
  intro S m names vals

  exact (public_ne_pair (isPub_pub "m") (pair_inj names).2.symm).elim⟩

theorem h_send_s4_ok : RuleInvF H_send_S4 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ _ _ _ hprems
  have hx := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«x.1» σ.«x.2»))) (by simp [H_send_S4])
  have hy := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«y.1» σ.«y.2»))) (by simp [H_send_S4])
  have hz := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«z.1» σ.«z.2»))) (by simp [H_send_S4])
  have hw := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«w.1» σ.«w.2»))) (by simp [H_send_S4])
  simp only [Prem.fact, stateInv_user] at hx hy hz hw
  refine ⟨by simp [eventInv_mkInstance, H_send_S4, ActInv.inv], ?_⟩
  intro tr' hle _ log
  refine ⟨?_, by simp [H_send_S4]⟩
  intro c hc
  simp only [H_send_S4, List.mem_singleton] at hc
  subst hc
  have hp : ⟪σ.«x.2», σ.«y.2», σ.«z.2», σ.«w.2»⟫.Publishable tr' := tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hx, Bytes.Publishable.mono_fast _ tr tr' hle hy,
      Bytes.Publishable.mono_fast _ tr tr' hle hz, Bytes.Publishable.mono_fast _ tr tr' hle hw⟩)
  refine ⟨hp,?_⟩
  intro S m names vals

  exact (public_ne_pair (isPub_pub "m") (pair_inj names).2.symm).elim⟩

theorem h_receive_s_ok : RuleInvF H_receive_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.linear (LFact.user (Fact.In_S σ.A σ.H σ.«x.1» σ.«x.2»))) (by simp [H_receive_S])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, H_receive_S, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hH : humanAct σ.H tr.length tr'.erase := .inl (actionAt_of_loggedAt hlog (by simp [H_receive_S]))
  refine ⟨?_, by simp [H_receive_S]⟩
  intro c hc
  simp only [H_receive_S, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle hk.1⟩

theorem h_receive_s2_ok : RuleInvF H_receive_S2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.linear (LFact.user (Fact.In_S σ.A σ.H ⟪σ.«x.1», σ.«y.1»⟫
    ⟪σ.«x.2», σ.«y.2»⟫))) (by simp [H_receive_S2])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, H_receive_S2, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hH : humanAct σ.H tr.length tr'.erase := .inl (actionAt_of_loggedAt hlog (by simp [H_receive_S2]))
  have hp := tuple_args_publishable sig_known rfl (Bytes.Publishable.mono_fast _ _ _ hle hk.1) (by simp)
  refine ⟨?_, by simp [H_receive_S2]⟩
  intro c hc
  simp only [H_receive_S2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hp _ (by simp)
  · exact hp _ (by simp)⟩

theorem h_receive_s4_ok : RuleInvF H_receive_S4 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.linear (LFact.user (Fact.In_S σ.A σ.H ⟪σ.«x.1», σ.«y.1», σ.«z.1», σ.«v.1»⟫
    ⟪σ.«x.2», σ.«y.2», σ.«z.2», σ.«v.2»⟫))) (by simp [H_receive_S4])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, H_receive_S4, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hH : humanAct σ.H tr.length tr'.erase := .inl (actionAt_of_loggedAt hlog (by simp [H_receive_S4]))
  have hp := tuple_args_publishable sig_known rfl (Bytes.Publishable.mono_fast _ _ _ hle hk.1) (by simp)
  refine ⟨?_, by simp [H_receive_S4]⟩
  intro c hc
  simp only [H_receive_S4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact hp _ (by simp)
  · exact hp _ (by simp)
  · exact hp _ (by simp)
  · exact hp _ (by simp)⟩

run_cmd PhoolproofMessageInputs.reuse "theorem chanout_s_ok" "theorem setup_ok"

theorem setup_ok : RuleInvF Setup (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ fresh _ _ hprems
  obtain ⟨hH, hS, -, -, hD, -, hidH, hP⟩ := hwf
  have hpw := hprems (Prem.persistent (LFact.user (Fact.Password σ.H σ.S σ.pw))) (by simp [Setup])
  have hkS := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.S σ.skS))) (by simp [Setup])
  have hkD := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.D σ.skD))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hpw hkS hkD
  refine ⟨by simp [eventInv_mkInstance, Setup, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hdev : ActionAt tr'.erase tr.length (LAction.user (Action.Device σ.H σ.D)) :=
    actionAt_of_loggedAt hlog (by simp [Setup])
  have hkS' := keyOk_later hle hkS
  have hkD' := keyOk_later hle hkD
  have hpp : (node "pw" [σ.pw]).Publishable tr' :=
    node_publishable (by simpa using Bytes.Publishable.mono_fast _ tr tr' hle hpw)
  have hm := fresh_pub hle fresh 0 (by decide)
  refine ⟨?_, by simp [Setup]⟩
  intro c hc
  simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro H S k idH pkS ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, -, rfl, -⟩ := this
    exact ⟨hkD',_,hdev⟩
  · intro H D pkD skS p idH ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := this
    exact ⟨⟨⟨_, hdev⟩, σ.skD, epk _, hkD'⟩, hkS'⟩
  · exact isPub_publishable hD tr'
  · exact isPub_publishable hP tr'
  · exact isPub_publishable hS tr'
  · exact hm
  · rw [epw]; exact hpp
  · exact isPub_publishable hidH tr'
  · intro D P S m p idH ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, -, rfl, rfl, -⟩ := this
    exact ⟨hm,epw _ ▸ hpp⟩⟩

theorem d1_ok : RuleInvF D_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ pre
  have st := pre (.linear (.user (Fact.AgSt_D0 σ.D (pub "D_0") ⟪σ.H,σ.S,σ.skD,σ.idH,pk(σ.skS)⟫))) (by simp [D_1])
  obtain ⟨key,device⟩ := st _ _ _ _ _ rfl
  have ch := pre (.linear (.user (Fact.In_S σ.H σ.D ⟪pub "S",pub "m"⟫ ⟪σ.S,σ.m⟫))) (by simp [D_1])
  have logged := ch.2 σ.S σ.m rfl rfl
  have parts := tuple_args_publishable sig_known rfl ch.1 (by simp)
  refine ⟨by simp [eventInv_mkInstance,D_1,ActInv.inv],?_⟩
  intro tr' le _ _
  refine ⟨?_,?_⟩
  · intro f hf
    simp only [D_1,List.mem_singleton] at hf
    subst hf
    intro H S k id pkS m eq
    have vars := tuple_inj sig_known rfl (by simp) eq
    simp only [List.cons.injEq,and_true] at vars
    obtain ⟨rfl,_,rfl,_,_,rfl⟩ := vars
    have e := Trace.erase.mono _ _ le
    exact ⟨keyOk_later le key,seen_later e device,seen_later e logged,Bytes.Publishable.mono_fast _ _ _ le (parts _ (by simp))⟩
  · intro o ho
    simp only [D_1,List.mem_singleton] at ho
    subst ho
    exact tuple_pub (by simp) (by simpa using And.intro (pub_publishable "S" tr') (Bytes.Publishable.mono_fast _ _ _ le (parts σ.S (by simp))))⟩

theorem d5_ok : RuleInvF D_5 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ _ _ _ pre
  have h1 := pre (.linear (.user (Fact.AgSt_D2 σ.D (pub "D_2") ⟪σ.H,σ.S,σ.skD,σ.idH,pk(σ.skS),σ.m⟫))) (by simp [D_5])
  obtain ⟨key,device,logged,pm⟩ := h1 _ _ _ _ _ _ rfl
  have hi := pre (.linear (.In ⟪σ.chall,sign(σ.chall,σ.skS)⟫)) (by simp [D_5])
  have hc := tuple_args_publishable sig_known rfl hi (by simp) σ.chall (by simp)
  refine ⟨by simp [eventInv_mkInstance,D_5,ActInv.inv],?_⟩
  intro tr' le _ _
  have hk := keyOk_later le key
  have pc := Bytes.Publishable.mono_fast _ _ _ le hc
  have p := Bytes.Publishable.mono_fast _ _ _ le pm
  have idp : σ.idH.Publishable tr' := isPub_publishable (by exact wf.2.2.2.2.1) _
  have body : ⟪σ.idH,σ.chall,σ.m⟫.Publishable tr' := tuple_pub (by simp) (by simpa using And.intro idp ⟨pc,p⟩)
  have e := Trace.erase.mono _ _ le
  have signature : (node "sign" [⟪σ.idH,σ.chall,σ.m⟫,σ.skD]).Publishable tr' :=
    sign_publishable body.1 hk.1 (.inl (.inr ⟨σ.D,σ.idH,σ.chall,σ.m,secret_usage hk,rfl,σ.H,seen_later e device,seen_later e logged⟩))
  refine ⟨by simp [D_5],?_⟩
  intro out ho
  simp only [D_5,List.mem_singleton] at ho
  subst ho
  rw [esign]
  exact tuple_pub (by simp) (by simpa using And.intro idp ⟨p,signature⟩)⟩

theorem s3_ok : RuleInvF S_3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S0 σ.S (pub "S_0")
    ⟪σ.H, σ.D, pk(σ.skD), σ.skS, pw(σ.pw), σ.idH⟫))) (by simp [S_3])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hdev, hkS⟩ := h1 _ _ _ _ _ _ rfl
  refine ⟨by simp [eventInv_mkInstance, S_3, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hcp := fresh_pub hle hfr 0 (by decide)
  obtain ⟨hcf, hof⟩ := hfresh 0 (by decide)
  have hkS' := keyOk_later hle hkS
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [S_3, List.mem_singleton] at hc
    subst hc
    intro H D pkD skS p idH c ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl⟩ := this
    exact devOk_later hle hdev
  · intro o ho
    simp only [S_3, List.mem_singleton] at ho
    subst ho
    rw [esign]
    have hsig : (node "sign" [fr[0], σ.skS]).Publishable tr' :=
      sign_publishable hcp.1 hkS'.1 (.inl (.inl hcf))
    exact tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hcp, hsig⟩)⟩

theorem s7_ok : RuleInvF S_7 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ pre
  have state := pre (.linear (.user (Fact.AgSt_S4 σ.S (pub "S_4")
    ⟪σ.H,σ.D,pk(σ.skD),σ.skS,pw(σ.pw),σ.idH,σ.chall⟫))) (by simp [S_7])
  obtain ⟨device,sk,pkEq,key⟩ := state _ _ _ _ _ _ _ rfl
  rw [epk] at pkEq
  obtain rfl : σ.skD = sk := by simpa using (node_inj pkEq).2
  have hi := pre (.linear (.In ⟪σ.idH,σ.m,sign(⟪σ.idH,σ.chall,σ.m⟫,σ.skD)⟫)) (by simp [S_7])
  simp only [Prem.fact,stateInv_In,esign] at hi
  have sigP := tuple_args_publishable sig_known rfl hi (by simp) (node "sign" [⟪σ.idH,σ.chall,σ.m⟫,σ.skD]) (by simp)
  have proof : confirmed σ.H σ.m tr.erase := by
    rcases sign_inv sigP with pred | kp
    · rcases pred with fresh | ⟨D,id,c,m,use,eq,sender⟩
      · rw [tuple_cons sig_known rfl] at fresh
        simp [isFresh,bytes_disjoint.rnd_node] at fresh
      · obtain rfl := ltkUsage_inj ((secret_usage key).symm.trans use)
        have vs := tuple_inj sig_known rfl (by simp) eq
        simp only [List.cons.injEq,and_true] at vs
        obtain ⟨_,_,rfl⟩ := vs
        exact ⟨σ.D,device,sender⟩
    · exact (secret_not_pub (key.2.1 ▸ kp.2)).elim
  refine ⟨by simp [eventInv_mkInstance,S_7,ActInv.inv],?_⟩
  intro tr' le _ _
  refine ⟨?_,by simp [S_7]⟩
  intro f hf
  simp only [S_7,List.mem_singleton] at hf
  subst hf
  intro H D pk sk p id c m eq
  have fields := tuple_inj sig_known rfl (by simp) eq
  simp only [List.cons.injEq,and_true] at fields
  obtain ⟨rfl,_,_,_,_,_,_,rfl⟩ := fields
  exact confirmed_later (Trace.erase.mono _ _ le) proof⟩

theorem s9_ok : RuleInvF S_9 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ pre
  have st := pre (.linear (.user (Fact.AgSt_S7 σ.S (pub "S_7")
    ⟪σ.H,σ.D,pk(σ.skD),σ.skS,pw(σ.pw),σ.idH,σ.chall,σ.m⟫))) (by simp [S_9])
  refine ⟨?_,fun _ _ _ _ => ⟨by simp [S_9],by simp [S_9]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [S_9,List.mem_singleton] at ha
  subst ha
  exact st _ _ _ _ _ _ _ _ rfl⟩

theorem h1_ok : RuleInvF H_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ _ _ _ pre
  have st := pre (.linear (.user (Fact.AgSt_H0 σ.H (pub "H_0") ⟪σ.D,σ.P,σ.S,σ.m,pw(σ.pw),σ.idH⟫))) (by simp [H_1])
  obtain ⟨pm,pp⟩ := st _ _ _ _ _ _ rfl
  refine ⟨by simp [eventInv_mkInstance,H_1,ActInv.inv],?_⟩
  intro tr' le _ log
  have p := Bytes.Publishable.mono_fast _ _ _ le pm
  refine ⟨?_,by simp [H_1]⟩
  intro f hf
  simp only [H_1,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · intro D P S m pass id eq
    have fields := tuple_inj sig_known rfl (by simp) eq
    simp only [List.cons.injEq,and_true] at fields
    obtain ⟨_,_,_,rfl,rfl,_⟩ := fields
    exact ⟨p,Bytes.Publishable.mono_fast _ _ _ le pp⟩
  · have ps : σ.S.Publishable tr' := isPub_publishable (by exact wf.2.2.2.1) tr'
    refine ⟨tuple_pub (by simp) (by simpa using And.intro ps p),?_⟩
    intro S m _ eq
    obtain ⟨_,rfl⟩ := pair_inj eq
    exact ⟨_,actionAt_of_loggedAt log (by simp [H_1])⟩⟩

theorem h8_ok : RuleInvF H_8 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_H1 σ.H (pub "H_1")
    ⟪σ.D, σ.P, σ.S, σ.m, pw(σ.pw), σ.idH⟫))) (by simp [H_8])
  simp only [Prem.fact, stateInv_user] at h0
  have hpw := (h0 _ _ _ _ _ _ rfl).2
  obtain ⟨-, -, -, -, -, -, hidH⟩ := hwf
  refine ⟨by simp [eventInv_mkInstance, H_8, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨by simp [H_8], ?_⟩
  intro o ho
  simp only [H_8, List.mem_singleton] at ho
  subst ho
  refine tuple_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨tuple_pub (by simp) ?_, tuple_pub (by simp) ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pub_publishable _ _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hpw, isPub_publishable hidH tr'⟩⟩

run_cmd PhoolproofMessageInputs.reuse "theorem rules_ok" "/-! ## The lemma"

private theorem authenticated : (message_authentication) := by
  intro tr hr _ res S m i hi
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariantF rules rules_ok tr hr
  obtain ⟨ri,logged,mem⟩ := hi
  have hc := Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem
  change confirmed (pub "Human") m (trP.prefix i).erase at hc
  rw [Trace.erase_prefix] at hc
  obtain ⟨D,⟨j,hj⟩,X,⟨k,hk⟩,⟨l,hl⟩⟩ := hc
  obtain rfl : X = pub "Human" := res.2.2.2.1 X (pub "Human") D k j ⟨(actionAt_prefix hk).2,(actionAt_prefix hj).2⟩
  exact ⟨pub "m",l,(actionAt_prefix hl).2,(actionAt_prefix hl).1⟩

#tamarin_semantics_iff

theorem human_message : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep message_authentication.deep :=
  message_authentication.semantics_iff.2 authenticated

end PhoolMessage
