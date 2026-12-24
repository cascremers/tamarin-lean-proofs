import Shared.Inputs.DenningSaccoProofInputs
import Distribution.Shared.SharedProofCommands
import TamarinDyLean.ProofFixture
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.SemanticsIff

#tamarin_proof_fixture
set_option tamarin.corpusLemmas false
run_cmd do
  let [_, tail] := DenningSaccoProofInputs.source.splitOn "\ntheory Denning_Sacco_SK"
    | throwError "expected the Denning–Sacco theory"
  let [body, _] := tail.splitOn "#end_spthy" | throwError "expected the end of the source theory"
  SharedProofCommands.check "Denning_Sacco_SK.lean" ("theory DenningSaccoTickets" ++ body ++ "#end_spthy")

open DY Tamarin
open Tamarin.Notation

namespace DenningSaccoTickets

#tamarin_proof_traces

def owner (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Compromise A))
  isCorrupt_mono _ _ le := fun ⟨i, h⟩ => ⟨i, actionAt_later le h⟩

abbrev owners (A B : Bytes) := (owner A).join (owner B)

/-- A server reply carries a session key for the addressed peer and a ticket
that may be forwarded on the public network. The encrypted ticket itself
binds that key to the initiator. -/
instance preds : AppPreds where
  encPred _ _ _ := False
  encPredK key _ m tr :=
    (∃ peer n t ticket, m = ⟪pub "1", peer, n, t, ticket⟫ ∧
      n.WellFormed tr ∧ n.label tr = (key.label tr).join (owner peer) ∧
      ticket.WellFormed tr ∧ (ticket.label tr).CanFlow Label.pub tr.erase) ∨
    (∃ n peer t, m = ⟪pub "2", n, peer, t⟫ ∧ n.WellFormed tr ∧
      n.label tr = (key.label tr).join (owner peer)) ∨
    (∃ tag tail, m = ⟪tag, tail⟫ ∧ tag ≠ pub "1" ∧ tag ≠ pub "2" ∧
      (m.label tr).CanFlow Label.pub tr.erase)
  signPred _ _ _ := False
  hashPred _ _ := False
  commit _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intros; assumption
  signPred_later := by intros; assumption
  hashPred_later := by intros; assumption
  encPredK_later := .inr (by
    intro _ _ _ k u m tr tr' hk hm le h
    rcases h with ⟨p, n, t, ticket, eq, wf, lab, wt, flow⟩ | ⟨n, p, t, eq, wf, lab⟩ | ⟨tag, tail, eq, h1, h2, flow⟩
    · exact .inl ⟨p, n, t, ticket, eq, Bytes.WellFormed.mono _ _ _ le wf, by
        rw [← Bytes.label.mono n tr tr' le wf, ← Bytes.label.mono k tr tr' le hk]; exact lab,
        Bytes.WellFormed.mono _ _ _ le wt, by
          rw [← Bytes.label.mono ticket tr tr' le wt]
          exact Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ le) flow⟩
    · exact .inr (.inl ⟨n, p, t, eq, Bytes.WellFormed.mono _ _ _ le wf, by
        rw [← Bytes.label.mono n tr tr' le wf, ← Bytes.label.mono k tr tr' le hk]; exact lab⟩)
    · exact .inr (.inr ⟨tag, tail, eq, h1, h2, by
        rw [← Bytes.label.mono m tr tr' le hm]
        exact Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ le) flow⟩))

#tamarin_proof_bytes

abbrev keyAt (key : Bytes) (L : Label) (tr : ProofTrace) :=
  key.Invariant tr ∧ key.label tr = L

private theorem key_later {key : Bytes} {L : Label} {tr tr' : ProofTrace}
    (le : tr ≤ tr') (h : keyAt key L tr) : keyAt key L tr' :=
  ⟨Bytes.Invariant.mono_fast _ _ _ le h.1, by
    rw [← Bytes.label.mono key tr tr' le (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .LongtermKey k A => keyAt k (owner A) tr
    | .ShorttermKey k A B => keyAt k (owners A B) tr
    | _ => True
  inv_later := by intro f tr tr' le h; cases f <;> first | exact key_later le h | trivial

abbrev safeKey (A B k : Bytes) (tr : ProofTrace) :=
  keyAt k (owners A B) tr ∨ (owners A B).IsCorrupt tr.erase

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret A B k => safeKey A B k tr
    | _ => True

#tamarin_proof_invariant

private theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)

private theorem pair_inj {a b c d : Bytes} (eq : ⟪a,b⟫ = ⟪c,d⟫) : a = c ∧ b = d := by
  simpa using tuple_inj sig_known rfl (xs := [a,b]) (ys := [c,d]) rfl eq

private theorem init_ok : RuleInv Init (fun σ _ => (fun _ => owner σ.X, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ _
  refine ⟨by simp [eventInv_mkInstance, Init, ActInv.inv], ?_⟩
  intro tr' le _ _
  refine ⟨?_, by simp [Init]⟩
  intro c hc
  simp only [Init, List.mem_singleton] at hc
  subst hc
  exact key_later le ⟨(fresh 0 (by decide)).1, (fresh 0 (by decide)).2.1⟩⟩

private theorem long_reveal : RuleInv Reveal_Longterm_Key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  refine ⟨by simp [eventInv_mkInstance, Reveal_Longterm_Key, ActInv.inv], ?_⟩
  intro tr' le _ log
  have key := key_later le (pre (.persistent (.user (Fact.LongtermKey σ.sk σ.A))) (by simp [Reveal_Longterm_Key]))
  obtain ⟨i, hi⟩ := actionAt_of_logged log (a := Action.Compromise σ.A) (by simp [Reveal_Longterm_Key])
  refine ⟨by simp [Reveal_Longterm_Key], ?_⟩
  intro o ho
  simp only [Reveal_Longterm_Key, List.mem_singleton] at ho
  subst ho
  exact ⟨key.1, by rw [key.2]; exact fun _ le _ => ⟨i, actionAt_later le hi⟩⟩⟩

private theorem short_reveal : RuleInv Reveal_Shortterm_Key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  refine ⟨by simp [eventInv_mkInstance, Reveal_Shortterm_Key, ActInv.inv], ?_⟩
  intro tr' le _ log
  have key := key_later le (pre (.persistent (.user (Fact.ShorttermKey σ.kab σ.B σ.A))) (by simp [Reveal_Shortterm_Key]))
  obtain ⟨i, hi⟩ := actionAt_of_logged log (a := Action.Compromise σ.B) (by simp [Reveal_Shortterm_Key])
  refine ⟨by simp [Reveal_Shortterm_Key], ?_⟩
  intro o ho
  simp only [Reveal_Shortterm_Key, List.mem_singleton] at ho
  subst ho
  exact ⟨key.1, by rw [key.2]; exact fun _ le _ => .inl ⟨i, actionAt_later le hi⟩⟩⟩

private theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, A_1], ?_⟩
  intro tr' _ _ _
  refine ⟨by simp [A_1, FactInv.inv], ?_⟩
  intro o ho
  simp only [A_1, List.mem_singleton] at ho
  subst ho
  exact tuple_publishable sig_known rfl (by simp) (by
    simpa using And.intro (isPub_publishable wf.1 tr') (isPub_publishable wf.2 tr'))⟩

private theorem make_ticket {A B n t k : Bytes} {tr : ProofTrace}
    (hn : keyAt n (owners A B) tr) (ha : A.Publishable tr) (ht : t.Publishable tr)
    (hk : keyAt k (owner B) tr) : senc(⟪pub "2", n, A, t⟫, k).Publishable tr := by
  have tag := pub_publishable "2" tr
  rw [esenc]
  refine senc_publishable (tuple_Invariant sig_known rfl (by simp) ?_) hk.1 (.inl
    ⟨tuple_canFlow sig_known rfl (by simp) ?_, .inr (.inl ⟨n, A, t, rfl,
      Bytes.wellFormed_of_invariant _ _ hn.1, by rw [hn.2, hk.2, Label.join_comm]⟩)⟩)
  · simpa using And.intro tag.1 ⟨hn.1, ha.1, ht.1⟩
  · have flow : (n.label tr).CanFlow (k.label tr) tr.erase := by
      rw [hn.2, hk.2]; exact Label.join_canFlow_right _ _ _
    simpa using And.intro (publishable_canFlow tag (k.label tr))
      ⟨flow, publishable_canFlow ha (k.label tr), publishable_canFlow ht (k.label tr)⟩

private theorem make_reply {A B n t ticket k : Bytes} {tr : ProofTrace}
    (hn : keyAt n (owners A B) tr) (hb : B.Publishable tr) (ht : t.Publishable tr)
    (hticket : ticket.Publishable tr) (hk : keyAt k (owner A) tr) :
    senc(⟪pub "1", B, n, t, ticket⟫, k).Publishable tr := by
  have tag := pub_publishable "1" tr
  rw [esenc]
  refine senc_publishable (tuple_Invariant sig_known rfl (by simp) ?_) hk.1 (.inl
    ⟨tuple_canFlow sig_known rfl (by simp) ?_, .inl ⟨B, n, t, ticket, rfl,
      Bytes.wellFormed_of_invariant _ _ hn.1, by rw [hn.2, hk.2],
      Bytes.wellFormed_of_invariant _ _ hticket.1, hticket.2⟩⟩)
  · simpa using And.intro tag.1 ⟨hb.1, hn.1, ht.1, hticket.1⟩
  · have flow : (n.label tr).CanFlow (k.label tr) tr.erase := by
      rw [hn.2, hk.2]; exact Label.join_canFlow_left _ _ _
    simpa using And.intro (publishable_canFlow tag (k.label tr)) ⟨publishable_canFlow hb (k.label tr),
      flow, publishable_canFlow ht (k.label tr), publishable_canFlow hticket (k.label tr)⟩

private theorem server_ok : RuleInv S_1 (fun σ i =>
    (fun _ => if i = 0 then owners σ.x σ.y else Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance, S_1], ?_⟩
  intro tr' le _ _
  have xkey := key_later le (pre (.persistent (.user (Fact.LongtermKey σ.kas σ.x))) (by simp [S_1]))
  have ykey := key_later le (pre (.persistent (.user (Fact.LongtermKey σ.kbs σ.y))) (by simp [S_1]))
  have hin : ⟪σ.x,σ.y⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In ⟪σ.x,σ.y⟫)) (by simp [S_1]))
  have hx := tuple_args_publishable sig_known rfl hin (by simp) σ.x (by simp)
  have hy := tuple_args_publishable sig_known rfl hin (by simp) σ.y (by simp)
  have sn : keyAt fr[0] (owners σ.x σ.y) tr' :=
    key_later le ⟨(fresh 0 (by decide)).1, (fresh 0 (by decide)).2.1⟩
  have stamp := lift3 le (fresh 1 (by decide))
  have ht : fr[1].Publishable tr' := ⟨stamp.1, by rw [stamp.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [S_1, List.mem_singleton] at hc
    subst hc
    exact sn
  intro m hm
  simp only [S_1, List.mem_singleton] at hm
  subst hm
  exact make_reply sn hy ht (make_ticket sn hx ht ykey) xkey⟩

private theorem read_reply {A B n t ticket k : Bytes} {tr : ProofTrace} (hk : keyAt k (owner A) tr)
    (hp : senc(⟪pub "1", B, n, t, ticket⟫, k).Publishable tr) :
    safeKey A B n tr ∧ ticket.Publishable tr := by
  rw [esenc] at hp
  obtain ⟨hi, ⟨_, pred⟩ | ⟨hm, kp⟩⟩ := senc_inv hp
  · rcases pred with ⟨peer, v, stamp, ct, eq, _, lab, _, flow⟩ | ⟨_, _, _, eq, _, _⟩ | ⟨tag, _, eq, ne, _, _⟩
    · have h := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.inl ⟨tuple_args_Invariant sig_known rfl hi n (by simp), by rw [lab,hk.2]⟩,
        tuple_args_Invariant sig_known rfl hi ticket (by simp), flow⟩
    · exact False.elim ((by decide : "1" ≠ "2") (pub_eq_pub.1 (pair_inj eq).1))
    · exact False.elim (ne (pair_inj eq).1.symm)
  · exact ⟨.inr (.inl (hk.2 ▸ corrupt_of_canFlow kp.2)),
      tuple_args_publishable sig_known rfl hm (by simp) ticket (by simp)⟩

private theorem read_ticket {A B n t k : Bytes} {tr : ProofTrace} (hk : keyAt k (owner B) tr)
    (hp : senc(⟪pub "2", n, A, t⟫, k).Publishable tr) : safeKey B A n tr := by
  rw [esenc] at hp
  obtain ⟨hi, ⟨_, pred⟩ | ⟨_, kp⟩⟩ := senc_inv hp
  · rcases pred with ⟨_, _, _, _, eq, _⟩ | ⟨v, peer, stamp, eq, _, lab⟩ | ⟨tag, _, eq, _, ne, _⟩
    · exact False.elim ((by decide : "2" ≠ "1") (pub_eq_pub.1 (pair_inj eq).1))
    · have h := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .inl ⟨tuple_args_Invariant sig_known rfl hi n (by simp), by rw [lab, hk.2]⟩
    · exact False.elim (ne (pair_inj eq).1.symm)
  · exact .inr (.inl (hk.2 ▸ corrupt_of_canFlow kp.2))

private theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.xkas σ.A))) (by simp [A_2])
  have hi := pre (.linear (.In senc(⟪pub "1", σ.B, σ.xkab, σ.xt, σ.xmb⟫, σ.xkas))) (by simp [A_2])
  obtain ⟨safe, ticket⟩ := read_reply hk hi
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
  exact Bytes.Publishable.mono_fast _ _ _ le ticket⟩

private theorem b1_ok : RuleInv B_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.ykbs σ.B))) (by simp [B_1])
  have hi := pre (.linear (.In senc(⟪pub "2", σ.ykab, σ.yA, σ.yt⟫, σ.ykbs))) (by simp [B_1] <;> rfl)
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [B_1], by simp [B_1]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_1, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · trivial
  · exact read_ticket hk hi⟩

private theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_, init_ok⟩ | exact ⟨_, long_reveal⟩ | exact ⟨_, short_reveal⟩
                  | exact ⟨_, a1_ok⟩ | exact ⟨_, server_ok⟩ | exact ⟨_, a2_ok⟩ | exact ⟨_, b1_ok⟩

private theorem confidential : secrecy := by
  intro tr hr _ _ A B n i hi
  by_cases hb : ∃ j, ActionAt tr j (LAction.user (Action.Compromise B))
  · exact .inr (.inl hb)
  by_cases ha : ∃ j, ActionAt tr j (LAction.user (Action.Compromise A))
  · exact .inr (.inr ha)
  left
  rintro ⟨j, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr hr
  have honest : ¬ (owners A B).IsCorrupt trP.erase := fun h => h.elim ha hb
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change keyAt n (owners A B) (trP.prefix i) ∨ _ at hev
  rcases hev with hk | hc
  · obtain ⟨rj, hrj, hmemj⟩ := hj
    have pub : n.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmemj
    have known := Bytes.Publishable.mono_fast _ _ _ (Trace.prefix_le trP j) pub
    have key := key_later (Trace.prefix_le trP i) hk
    exact honest (key.2 ▸ corrupt_of_canFlow known.2)
  · exact honest ((owners A B).isCorrupt_mono _ _ (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hc)

#tamarin_semantics_iff

theorem session_key_secrecy : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep secrecy.deep :=
  secrecy.semantics_iff.2 confidential

end DenningSaccoTickets
