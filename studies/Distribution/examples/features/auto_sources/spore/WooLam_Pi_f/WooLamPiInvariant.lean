import Shared.Inputs.WooLamPiInputs
import Distribution.Shared.SharedProofCommands
import TamarinDyLean.ProofFixture
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.SemanticsIff

#tamarin_proof_fixture
set_option tamarin.corpusLemmas false
run_cmd do
  let [_, tail] := WooLamPiInputs.theoryText.splitOn "\ntheory WooLamPi_f"
    | throwError "expected the Woo–Lam theory"
  let [body, _] := tail.splitOn "#end_spthy" | throwError "expected the end of the source theory"
  SharedProofCommands.check "WooLamPi_f.lean" ("theory WooLamChecked" ++ body ++ "#end_spthy")

open DY Tamarin
open Tamarin.Notation

namespace WooLamChecked

#tamarin_proof_traces

def owner (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Reveal A))
  isCorrupt_mono _ _ le := fun ⟨i, h⟩ => ⟨i, actionAt_later le h⟩

abbrev owners (A B : Bytes) := (owner A).join (owner B)

def observed (a : Action) (tr : ExecTrace) := ∃ i, ActionAt tr i (LAction.user a)

private theorem observed_later {a : Action} {tr tr' : ExecTrace} (le : tr ≤ tr') (h : observed a tr) :
    observed a tr' := let ⟨i, hi⟩ := h; ⟨i, actionAt_later le hi⟩

abbrev payload (n : Bytes) := ⟪pub "A",pub "B",n⟫

abbrev agreement (a : Action) (A B : Bytes) (tr : ExecTrace) := observed a tr ∨ (owners A B).IsCorrupt tr

def authenticated (msg : Bytes) (tr : ExecTrace) :=
  (∃ A B n, msg = ⟪pub "1",A,B,n⟫ ∧ observed (Action.Running_A A B (payload n)) tr) ∨
  (∃ A B n ct, msg = ⟪pub "2",A,B,n,ct⟫) ∨
  (∃ A B n, msg = ⟪pub "3",A,B,n⟫ ∧ agreement (Action.Running_A A B (payload n)) A B tr)

private theorem authenticated_later {m : Bytes} {tr tr' : ExecTrace} (le : tr ≤ tr') (h : authenticated m tr) :
    authenticated m tr' := by
  rcases h with ⟨a,b,n,eq,run⟩ | middle | ⟨a,b,n,eq,auth⟩
  · exact .inl ⟨a,b,n,eq,observed_later le run⟩
  · exact .inr (.inl middle)
  · exact .inr (.inr ⟨a,b,n,eq,auth.imp (observed_later le) ((owners a b).isCorrupt_mono _ _ le)⟩)

instance preds : AppPreds where
  encPred _ _ _ := False
  encPredK _ _ m tr := (m.label tr).CanFlow Label.pub tr.erase ∧ authenticated m tr.erase
  signPred _ _ _ := False
  hashPred _ _ := False
  commit _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intros; assumption
  signPred_later := by intros; assumption
  hashPred_later := by intros; assumption
  encPredK_later := .inr (by
    intro _ _ _ _ _ m tr tr' _ hm le h
    have e := Trace.erase.mono _ _ le
    exact ⟨by rw [← Bytes.label.mono m tr tr' le hm]; exact Label.CanFlow.mono _ _ _ _ e h.1,authenticated_later e h.2⟩)

#tamarin_proof_bytes

abbrev keyAt (key : Bytes) (L : Label) (tr : ProofTrace) :=
  key.Invariant tr ∧ key.label tr = L

private theorem key_later {key : Bytes} {L : Label} {tr tr' : ProofTrace}
    (le : tr ≤ tr') (h : keyAt key L tr) : keyAt key L tr' :=
  ⟨Bytes.Invariant.mono_fast _ _ _ le h.1, by
    rw [← Bytes.label.mono key tr tr' le (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk k A => keyAt k (owner A) tr
    | .StateB1 A _ _ nb => A.Publishable tr ∧ nb.Publishable tr
    | _ => True
  inv_later := by
    intro f tr tr' le h
    cases f <;> first | exact key_later le h | exact ⟨Bytes.Publishable.mono_fast _ _ _ le h.1,Bytes.Publishable.mono_fast _ _ _ le h.2⟩ | trivial

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret A B k => keyAt k (owner A) tr ∨ keyAt k (owner B) tr
    | .Commit_B A B t => agreement (Action.Running_A A B t) A B tr.erase
    | _ => True

#tamarin_proof_invariant

private theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)

private theorem pair_inj {a b c d : Bytes} (eq : ⟪a,b⟫ = ⟪c,d⟫) : a = c ∧ b = d := by
  simpa using tuple_inj sig_known rfl (xs := [a,b]) (ys := [c,d]) rfl eq

private theorem tag_ne {a b : String} {x y : Bytes} (h : a ≠ b) : ⟪pub a,x⟫ ≠ ⟪pub b,y⟫ :=
  fun eq => h (pub_eq_pub.1 (pair_inj eq).1)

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
  have key := key_later le (pre (.persistent (.user (Fact.Ltk σ.sk σ.A))) (by simp [Reveal_Longterm_Key]))
  obtain ⟨i, hi⟩ := actionAt_of_logged log (a := Action.Reveal σ.A) (by simp [Reveal_Longterm_Key])
  refine ⟨by simp [Reveal_Longterm_Key], ?_⟩
  intro o ho
  simp only [Reveal_Longterm_Key, List.mem_singleton] at ho
  subst ho
  exact ⟨key.1, by rw [key.2]; exact fun _ le _ => ⟨i, actionAt_later le hi⟩⟩⟩

private theorem pair_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    ⟪a,b⟫.Publishable tr := tuple_publishable sig_known rfl (by simp) (by simpa using And.intro ha hb)

private theorem encrypt {A k m} {tr : ProofTrace} (key : keyAt k (owner A) tr) (p : m.Publishable tr)
    (auth : authenticated m tr.erase) : senc(m,k).Publishable tr := by
  rw [esenc]
  exact senc_publishable p.1 key.1 (.inl ⟨publishable_canFlow p _,p.2,auth⟩)

private theorem decrypt {A k m} {tr : ProofTrace} (key : keyAt k (owner A) tr) (p : senc(m,k).Publishable tr) :
    m.Publishable tr ∧ (authenticated m tr.erase ∨ (owner A).IsCorrupt tr.erase) := by
  rw [esenc] at p
  obtain ⟨hm,⟨_,flow,auth⟩ | ⟨plain,kp⟩⟩ := senc_inv p
  · exact ⟨⟨hm,flow⟩,.inl auth⟩
  · exact ⟨plain,.inr (key.2 ▸ corrupt_of_canFlow kp.2)⟩

private theorem get_origin {A B n k} {tr : ProofTrace} (key : keyAt k (owner A) tr)
    (p : senc(⟪pub "1",A,B,n⟫,k).Publishable tr) : agreement (Action.Running_A A B (payload n)) A B tr.erase := by
  obtain ⟨_,pred | hc⟩ := decrypt key p
  · rcases pred with ⟨a,b,v,eq,run⟩ | ⟨_,_,_,_,eq⟩ | ⟨_,_,_,eq,_⟩
    · have h := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq,and_true,true_and] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact .inl run
    all_goals exact False.elim (tag_ne (by decide) eq)
  · exact .inr (.inl hc)

private theorem get_confirmation {A B n k} {tr : ProofTrace} (key : keyAt k (owner B) tr)
    (p : senc(⟪pub "3",A,B,n⟫,k).Publishable tr) : agreement (Action.Running_A A B (payload n)) A B tr.erase := by
  obtain ⟨_,pred | hc⟩ := decrypt key p
  · rcases pred with ⟨_,_,_,eq,_⟩ | ⟨_,_,_,_,eq⟩ | ⟨a,b,v,eq,auth⟩
    · exact False.elim (tag_ne (by decide) eq)
    · exact False.elim (tag_ne (by decide) eq)
    · have h := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq,and_true,true_and] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact auth
  · exact .inr (.inr hc)

private theorem start : RuleInv A_to_B_1 (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ _ _ _
  refine ⟨by simp [eventInv_mkInstance,A_to_B_1],?_⟩
  intro tr' le _ _
  refine ⟨by simp [A_to_B_1,FactInv.inv],?_⟩
  intro m hm
  simp only [A_to_B_1,List.mem_singleton] at hm
  subst hm
  exact isPub_publishable wf.2.1 _⟩

private theorem challenge : RuleInv B_to_A (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance,B_to_A,ActInv.inv],?_⟩
  intro tr' le _ _
  have f := lift3 le (fresh 0 (by decide))
  have p : fr[0].Publishable tr' := ⟨f.1,by rw [f.2.1]; exact Label.canFlow_refl _ _⟩
  have ha : σ.a.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le (pre (.linear (.In σ.a)) (by simp [B_to_A]))
  refine ⟨?_,?_⟩
  · intro c hc
    simp only [B_to_A,List.mem_singleton] at hc
    subst hc
    exact ⟨ha,p⟩
  intro m hm
  simp only [B_to_A,List.mem_singleton] at hm
  subst hm
  exact p⟩

private theorem response : RuleInv A_to_B_2 (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ _ _ pre
  have key := pre (.persistent (.user (Fact.Ltk σ.kas σ.A))) (by simp [A_to_B_2])
  refine ⟨?_,?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_to_B_2,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · exact .inl key
  intro tr' le _ log
  have p : σ.nb.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le (pre (.linear (.In σ.nb)) (by simp [A_to_B_2]))
  have run := actionAt_of_logged log (a := Action.Running_A σ.A σ.B (payload σ.nb)) (by simp [A_to_B_2,payload] <;> rfl)
  have body := pair_pub (pub_publishable "1" tr') (pair_pub (isPub_publishable wf.2.1 _) (pair_pub (isPub_publishable wf.2.2.1 _) p))
  refine ⟨by simp [A_to_B_2],?_⟩
  intro m hm
  simp only [A_to_B_2,List.mem_singleton] at hm
  subst hm
  exact encrypt (key_later le key) body (.inl ⟨_,_,_,rfl,run⟩)⟩

private theorem forward : RuleInv B_to_S (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ _ _ pre
  have key := pre (.persistent (.user (Fact.Ltk σ.kbs σ.B))) (by simp [B_to_S])
  refine ⟨?_,?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [B_to_S,List.mem_singleton] at ha
    subst ha
    exact .inr key
  intro tr' le _ _
  have st := pre (.linear (.user (Fact.StateB1 σ.a σ.B σ.kbs σ.nb))) (by simp [B_to_S])
  have msg : σ.msg.Publishable tr := pre (.linear (.In σ.msg)) (by simp [B_to_S])
  have body := pair_pub (pub_publishable "2" tr) (pair_pub st.1 (pair_pub (isPub_publishable wf.2.2.1 _) (pair_pub st.2 msg)))
  refine ⟨by simp [B_to_S,FactInv.inv],?_⟩
  intro m hm
  simp only [B_to_S,List.mem_singleton] at hm
  subst hm
  exact Bytes.Publishable.mono_fast _ _ _ le (encrypt key body (.inr (.inl ⟨_,_,_,_,rfl⟩)))⟩

private theorem server : RuleInv S_to_B (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have ka := pre (.persistent (.user (Fact.Ltk σ.kas σ.a))) (by simp [S_to_B])
  have kb := pre (.persistent (.user (Fact.Ltk σ.kbs σ.b))) (by simp [S_to_B])
  have hi : senc(⟪pub "2",σ.a,σ.b,σ.nb,senc(⟪pub "1",σ.a,σ.b,σ.nb⟫,σ.kas)⟫,σ.kbs).Publishable tr :=
    pre (.linear (.In _)) (by simp [S_to_B])
  have plain := (decrypt kb hi).1
  have part := tuple_args_publishable sig_known rfl plain (by simp)
  have run := get_origin (A := σ.a) (B := σ.b) (n := σ.nb) ka (part _ (by simp))
  have body := pair_pub (pub_publishable "3" tr) (pair_pub (part σ.a (by simp)) (pair_pub (part σ.b (by simp)) (part σ.nb (by simp))))
  refine ⟨by simp [eventInv_mkInstance,S_to_B],?_⟩
  intro tr' le _ _
  refine ⟨by simp [S_to_B],?_⟩
  intro m hm
  simp only [S_to_B,List.mem_singleton] at hm
  subst hm
  exact Bytes.Publishable.mono_fast _ _ _ le (encrypt kb body (.inr (.inr ⟨_,_,_,rfl,run⟩)))⟩

private theorem finish : RuleInv B_from_S (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have kb := pre (.persistent (.user (Fact.Ltk σ.kbs σ.B))) (by simp [B_from_S])
  have hi : senc(⟪pub "3",σ.a,σ.B,σ.nb⟫,σ.kbs).Publishable tr := pre (.linear (.In _)) (by simp [B_from_S])
  refine ⟨?_,fun _ _ _ _ => ⟨by simp [B_from_S],by simp [B_from_S]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_from_S,List.mem_singleton] at ha
  subst ha
  exact get_confirmation kb hi⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_,init_ok⟩ | exact ⟨_,long_reveal⟩ | exact ⟨_,start⟩ | exact ⟨_,challenge⟩
                  | exact ⟨_,response⟩ | exact ⟨_,forward⟩ | exact ⟨_,server⟩ | exact ⟨_,finish⟩

theorem prior {trP : ProofTrace} {A B : Bytes} {i : Nat} {a : Action}
    (h : agreement a A B (trP.prefix i).erase) :
    (∃ j, ActionAt trP.erase j (.user a) ∧ j < i) ∨ (∃ j, ActionAt trP.erase j (.user (Action.Reveal A))) ∨
      (∃ j, ActionAt trP.erase j (.user (Action.Reveal B))) := by
  rw [Trace.erase_prefix] at h
  rcases h with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
  · exact .inl ⟨j,(actionAt_prefix hj).2,(actionAt_prefix hj).1⟩
  · exact .inr (.inl ⟨j,(actionAt_prefix hj).2⟩)
  · exact .inr (.inr ⟨j,(actionAt_prefix hj).2⟩)

end WooLamChecked
