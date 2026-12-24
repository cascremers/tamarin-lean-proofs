import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA_NoTellExceptOK.Variants.ruleBased.Theory
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Shared.MPAuthSafety
import TamarinDyLean.ProtocolProofs.GroundBindings

namespace MPAuth_MA_NoTellExceptOK_ruleBased
open Tamarin.Semantics GroundExecution MPAuthSafety TupleTags

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace Safety

abbrev R := deep.protocolAndDeductionRules
abbrev E := deep.sig.equations
abbrev C := MsgE FV PV E
abbrev Q := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev Exe := Execution FV PV E
abbrev Valid (ex : Exe) := ex.Valid deep.sig R
abbrev human := Q (pub "Human")
abbrev ok := Q (pub "ok")
abbrev setup (ex : Exe) (h : C) (t : Rat) :=
  ex.trace.actionOccursAt ⟨"Setup",false,[h]⟩ t
abbrev Device (ex : Exe) (d : C) :=
  ∃ t, ex.trace.actionOccursAt ⟨"Device",false,[human,d]⟩ t

abbrev mark (ex : Exe) (n : FV) := ex.AllocatedWith "AgSt_S9" (Q (.fresh n))
theorem respects (ex : Exe) : (model (mark ex)).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact ite_eq_left rfl

noncomputable abbrev view (ex : Exe) := (model (mark ex)).onClass (respects ex)
abbrev Good (ex : Exe) (x : C) := Safe (view ex x)

abbrev proj (f : GFact FV PV E) := f.args.getD 2 human
noncomputable abbrev Third (f : GFact FV PV E) := field [.right,.right,.left] (proj f)

theorem fromSetup {ex : Exe} (valid : Valid ex)
    {s m : M} {t} (seen : ex.trace.actionOccursAt ⟨"Commit",false,[Q s,human,Q m]⟩ t) :
    ∃ i, setup ex human i := by
  obtain ⟨ep,he,σ,i,f,_,event⟩ := Execution.fired_of_action (T := deep) valid seen
  change ep ∈ [(R[23],R[23].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,τ,j,_,g,eq⟩ := f.origin valid R[23].premises[0] (.head _)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,ρ,k,_,h,eq'⟩ := g.origin valid R[22].premises[0] (.head _)
  change ep ∈ [(R[19],R[19].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have third (ψ : GS) (p : Fact TheoryTerm)
      (test : rawField [.right,.right,.left] (p.args.getD 2 (.pub "Human")) = some (.var ⟨"H",.pub⟩))
      (bound : 2 < p.args.length) : Third (p.inst E ψ) = Q (varP ψ "H") := by
    have e := field_sound (F := FV) (P := PV) (E := E) (by decide +kernel) (by decide +kernel) ψ _ _ _ test
    simp [Third,proj,Fact.inst,List.getD, bound] at e ⊢
    exact e
  have same := congrArg Third eq
  have first := congrArg Third eq'
  rw [third τ R[22].conclusions[0] rfl (by decide +kernel),
    third σ R[23].premises[0] rfl (by decide +kernel)] at same
  rw [third ρ R[19].conclusions[1] rfl (by decide +kernel),
    third τ R[22].premises[0] rfl (by decide +kernel)] at first
  have named : Q (varP σ "H") = human := (List.cons.inj (List.cons.inj (congrArg Fact.args event)).2).1
  refine ⟨time k,?_⟩
  rw [← named, ← same, ← first]
  exact (h.firingAt valid).action R[19].actions[0] (.head _)

abbrev Registered (ex : Exe) (d : C) (h : View) := h = .label "Human".toUTF8 ∧ Device ex d
abbrev Allowed (ex : Exe) (a d l : C) :=
  Registered ex d (view ex a) → l = ok → False

def first : View → View
  | .pair a _ => a
  | _ => .plain

def fifth : View → View
  | .pair _ (.pair _ (.pair _ (.pair _ (.pair a _)))) => a
  | _ => .plain

def state (ex : Exe) (f : GFact FV PV E) : Prop :=
  match f.name, f.args with
  | "In", [x] | "Out", [x] | "K", [x] | "HK", [_,_,x] => Good ex x
  | "Sec", [a,d,l,x] | "Out_S", [a,d,l,x] | "In_S", [a,d,l,x] =>
      Good ex x ∧ Allowed ex a d l
  | "AgSt_D11", [d,_,x] | "AgSt_D16", [d,_,x] => Registered ex d (first (view ex x))
  | "AgSt_S9", [_,_,x] | "AgSt_S14", [_,_,x] => ¬ Safe (fifth (view ex x))
  | "Out_A", _ | "Commit", _ => False
  | _, _ => True

abbrev Unique (ex : Exe) := ∀ a : M, a.Built deep.sig → ∀ b : M, b.Built deep.sig →
    ∀ i j, setup ex (Q a) i ∧ setup ex (Q b) j → i = j

variable {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
  (θ : Valuation FV PV) (ht : θ.RespectsSorts deep.sig)
  (one : Unique ex) {t : Rat} (init : setup ex human t)

include valid one init in
theorem who {i σ} (f : Execution.Fired deep ex i R[19] σ) : Q (varP σ "H") = human := by
  obtain ⟨v,hv⟩ := f.sorted ⟨"H",.pub⟩
  have built : (varP σ "H").Built deep.sig := by unfold varP; rw [hv]; exact .pub _
  have eq := one _ built (pub "Human") (.pub _) (time i) t
    ⟨(f.firingAt valid).action R[19].actions[0] (.head _),init⟩
  have seen := init
  rw [← eq] at seen
  have mem := (f.firingAt valid).actionsAt seen
  change _ ∈ [R[19].actions[0].inst E σ,
    R[19].actions[1].inst E σ,
    R[19].actions[2].inst E σ,
    R[19].actions[3].inst E σ,
    R[19].actions[4].inst E σ,
    R[19].actions[5].inst E σ,
    R[19].actions[6].inst E σ,
    R[19].actions[7].inst E σ,
    R[19].actions[8].inst E σ,
    R[19].actions[9].inst E σ,
    R[19].actions[10].inst E σ] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  · exact (List.cons.inj (congrArg Fact.args eq.symm)).1
  all_goals have bad := congrArg Fact.name eq; change "Setup" = _ at bad
  all_goals first
    | exact absurd bad (by decide +kernel : "Setup" ≠ "Roles")
    | exact absurd bad (by decide +kernel : "Setup" ≠ "Device")
    | exact absurd bad (by decide +kernel : "Setup" ≠ "InitK")
    | exact absurd bad (by decide +kernel : "Setup" ≠ "Rule3")
    | exact absurd bad (by decide +kernel : "Setup" ≠ "Rule4")

include valid adm ht init in
theorem deny {i σ} (f : Execution.Fired deep ex i R[3] σ) :
    Allowed ex (Q (varP σ "H")) (Q (varP σ "A")) (Q (varP σ "x.1")) := by
  rintro ⟨named,dev⟩ label
  obtain ⟨u,hu⟩ := f.sorted ⟨"H",.pub⟩
  unfold varP at named
  rw [hu] at named
  have h : Q (varP σ "H") = human := by
    unfold varP
    rw [hu,show u = "Human".toUTF8 from View.label.inj named]
  have sent : ex.trace.actionOccursAt ⟨"Send",false,[human,ok,Q (varM σ "x.2")]⟩ (time i) := by
    rw [← h, ← label]
    exact (f.firingAt valid).action R[3].actions[0] (.head _)
  obtain ⟨ep,he,ρ,j,g,rfl,event⟩ := Execution.fired_of_action (T := deep) valid init
  change ep ∈ [(R[19],R[19].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have hh : Q (varP ρ "H") = human := (List.cons.inj (congrArg Fact.args event)).1
  have rule : ex.trace.actionOccursAt
      ⟨"Rule4",false,[human,Q (pub "noTellEx"),ok,Q (varP ρ "X")]⟩ (time j) := by
    rw [← hh]
    exact (g.firingAt valid).action R[19].actions[10] (List.getElem_mem ..)
  obtain ⟨w,hw⟩ := g.sorted ⟨"X",.pub⟩
  have built : (varP ρ "X").Built deep.sig := by unfold varP; rw [hw]; exact .pub _
  have toX := adm.2 deep.restrictions[2] (List.getElem_mem ..) θ ht (varP ρ "X") built
    (pub "ok") (.pub _) (varM σ "x.2") (f.sorted ⟨"x.2",.msg⟩) (time i) (time j) ⟨rule,sent⟩
  have mem := (f.firingAt valid).actionsAt (f := ⟨"To",false,[Q (varP ρ "X")]⟩) toX
  change _ ∈ [R[3].actions[0].inst E σ,R[3].actions[1].inst E σ,R[3].actions[2].inst E σ] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq | eq | eq
  · exact absurd (congrArg Fact.name eq) (by decide +kernel : "To" ≠ "Send")
  · exact absurd (congrArg Fact.name eq) (by decide +kernel : "To" ≠ "H")
  · have same : Q (varP ρ "X") = Q (varP σ "A") := (List.cons.inj (congrArg Fact.args eq)).1
    apply adm.2 deep.restrictions[10] (List.getElem_mem ..) θ ht _ built (time j) rule
    rw [← same] at dev
    exact dev

theorem clean : R.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel

include valid adm ht one init in
theorem noCommit {s m : M} {u} (seen : ex.trace.actionOccursAt ⟨"Commit",false,[Q s,human,Q m]⟩ u) :
    False := by
  refine Execution.valid_action_invariant (T := deep) valid (state ex) ?_ seen
  intro i r σ f hr P c hc
  change r ∈ [R[0],
    R[1],
    R[2],
    R[3],
    R[4],
    R[5],
    R[6],
    R[7],
    R[8],
    R[9],
    R[10],
    R[11],
    R[12],
    R[13],
    R[14],
    R[15],
    R[16],
    R[17],
    R[18],
    R[19],
    R[20],
    R[21],
    R[22],
    R[23],
    R[24],
    R[25],
    R[26],
    R[27],
    R[28],
    R[29],
    R[30],
    R[31],
    R[32],
    R[33],
    R[34],
    R[35],
    R[36],
    R[37],
    R[38],
    R[39],
    R[40],
    R[41],
    R[42],
    R[43],
    freshRule] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    repeat' first
      | exact (List.not_mem_nil hc).elim
      | obtain rfl | hc := List.mem_cons.mp hc
      | exact True.intro
  all_goals try exact (List.not_mem_nil hc).elim
  all_goals try obtain rfl := List.mem_singleton.mp hc
  all_goals try exact True.intro
  · obtain ⟨x,hx⟩ := f.sorted ⟨"x",.fresh⟩
    have link := f.allocatedWith_iff valid clean (x := Q (varF σ "x"))
      (by exact (.head _)) "AgSt_S9"
    unfold varF at link
    rw [hx] at link
    change Good ex (Q (varF σ "x"))
    unfold varF
    rw [hx]
    intro h
    obtain ⟨p,hp,name⟩ := link.mp h
    obtain rfl := List.mem_singleton.mp hp
    exact absurd name (by decide +kernel : "HK" ≠ "AgSt_S9")
  · obtain ⟨x,hx⟩ := f.sorted ⟨"x",.fresh⟩
    have link := f.allocatedWith_iff valid clean (x := Q (varF σ "x"))
      (by exact (.head _)) "AgSt_S9"
    unfold varF at link
    rw [hx] at link
    change Good ex (Q (varF σ "x"))
    unfold varF
    rw [hx]
    intro h
    obtain ⟨p,hp,name⟩ := link.mp h
    obtain rfl := List.mem_singleton.mp hp
    exact absurd name (by decide +kernel : "HK" ≠ "AgSt_S9")
  · obtain ⟨v,hv⟩ := f.sorted ⟨"x.1",.pub⟩
    refine ⟨?_, P _ (.head _)⟩
    change Good ex (Q (varP σ "x.1"))
    unfold varP
    rw [hv]
    exact True.intro
  · exact (P _ (.head _)).2
  · exact (P _ (.head _)).2
  · exact ⟨P _ (.head _), deny valid adm θ ht init f⟩
  · exact (P _ (.head _)).1
  · exact (P _ (.head _)).1
  · refine ⟨⟨P _ (.head _), P _ (.tail _ (.head _))⟩,?_⟩
    intro _ eq
    have h := congrArg (view ex) eq
    contradiction
  · refine ⟨⟨P _ (.head _), ⟨P _ (.tail _ (.head _)), P _ (.tail _ (.tail _ (.head _)))⟩⟩,?_⟩
    intro _ eq
    have h := congrArg (view ex) eq
    contradiction
  · refine ⟨⟨P _ (.head _), ⟨P _ (.tail _ (.head _)), ⟨P _ (.tail _ (.tail _ (.head _))), P _ (.tail _ (.tail _ (.tail _ (.head _))))⟩⟩⟩,?_⟩
    intro _ eq
    have h := congrArg (view ex) eq
    contradiction
  · exact (P _ (.head _)).1.1
  · exact (P _ (.head _)).1.2
  · exact (P _ (.head _)).1.1
  · exact (P _ (.head _)).1.2
  · exact (P _ (.head _)).1.1
  · exact (P _ (.head _)).1.2.1
  · exact (P _ (.head _)).1.2.2.1
  · exact (P _ (.head _)).1.2.2.2
  · exact (P _ (.head _)).1.1
  · exact (P _ (.head _)).1.2.1
  · exact (P _ (.head _)).1.2.2.1
  · exact (P _ (.head _)).1.2.2.2
  · have h := P _ (.head _)
    exact h
  · have h := P _ (.head _)
    exact h
  · exact False.elim (P _ (.head _))
  · have named := who valid one init f
    change Registered ex (Q (varP σ "D")) (view ex (Q (varP σ "H")))
    rw [named]
    refine ⟨rfl,time i,?_⟩
    rw [← named]
    exact (f.firingAt valid).action R[19].actions[2] (List.getElem_mem ..)
  · obtain ⟨x,hx⟩ := f.sorted ⟨"rS",.fresh⟩
    have link := f.allocatedWith_iff valid clean (x := Q (varF σ "rS"))
      (by exact (.tail _ (.tail _ (.tail _ (.head _))))) "AgSt_S9"
    unfold varF at link
    rw [hx] at link
    change ¬ Safe (view ex (Q (varF σ "rS")))
    unfold varF
    rw [hx]
    intro safe
    exact safe (link.mpr ⟨_, .tail _ (.head _),rfl⟩)
  · obtain ⟨x,hx⟩ := f.sorted ⟨"D",.pub⟩
    change Good ex (Q (varP σ "D"))
    unfold varP
    rw [hx]
    exact True.intro
  · obtain ⟨x,hx⟩ := f.sorted ⟨"P",.pub⟩
    change Good ex (Q (varP σ "P"))
    unfold varP
    rw [hx]
    exact True.intro
  · obtain ⟨x,hx⟩ := f.sorted ⟨"S",.pub⟩
    change Good ex (Q (varP σ "S"))
    unfold varP
    rw [hx]
    exact True.intro
  · obtain ⟨x,hx⟩ := f.sorted ⟨"idH",.pub⟩
    change Good ex (Q (varP σ "idH"))
    unfold varP
    rw [hx]
    exact True.intro
  · obtain ⟨x,hx⟩ := f.sorted ⟨"idS",.pub⟩
    change Good ex (Q (varP σ "idS"))
    unfold varP
    rw [hx]
    exact True.intro
  · have h := P _ (.head _)
    exact h
  · refine ⟨True.intro,?_⟩
    intro _ eq
    have h := congrArg (view ex) eq
    exact absurd (View.label.inj h) (by decide +kernel : "m".toUTF8 ≠ "ok".toUTF8)
  · exact False.elim ((P _ (.tail _ (.head _))).2 (P _ (.head _)) rfl)
  · have h := P _ (.head _)
    exact h
  · refine Or.inr ⟨?_,True.intro⟩
    intro h
    exact (P _ (.head _)) h.1
  · have h := P _ (.tail _ (.head _))
    rcases h with ⟨key,_⟩ | ⟨_,bad⟩
    · exact (P _ (.head _)) key.1
    · exact bad
  · exact ⟨True.intro,True.intro⟩
  · have seen := (f.firingAt valid).action R[25].actions[0] (.head _)
    obtain ⟨v,hv⟩ := f.sorted ⟨"H",.pub⟩
    have built : (varP σ "H").Built deep.sig := by unfold varP; rw [hv]; exact .pub _
    exact False.elim (adm.2 deep.restrictions[0] (List.getElem_mem ..) θ ht
      ⟨_,built,pub "5",.pub _,time i,seen⟩)
  · have h := P _ (.head _)
    exact h
  · have h := P _ (.head _)
    exact h
  · have h := P _ (.head _)
    exact h
  · obtain ⟨x,hx⟩ := f.sorted ⟨"x",.fresh⟩
    have link := f.allocatedWith_iff valid clean (x := Q (varF σ "x"))
      (by exact (.head _)) "AgSt_S9"
    unfold varF at link
    rw [hx] at link
    change Good ex (Q (varF σ "x"))
    unfold varF
    rw [hx]
    intro h
    obtain ⟨p,hp,name⟩ := link.mp h
    obtain rfl := List.mem_singleton.mp hp
    exact absurd name (by decide +kernel : "K" ≠ "AgSt_S9")
  · obtain ⟨x,hx⟩ := f.sorted ⟨"x",.pub⟩
    change Good ex (Q (varP σ "x"))
    unfold varP
    rw [hx]
    exact True.intro
  · exact ⟨P _ (.head _), P _ (.tail _ (.head _))⟩
  · exact (project (view ex (Q (varM σ "x1"))) (P _ (.head _))).1
  · exact (project (view ex (Q (varM σ "x1"))) (P _ (.head _))).2
  · have h := P _ (.head _)
    exact h
  · have h := P _ (.head _)
    exact h
  · exact Or.inl ⟨P _ (.tail _ (.head _)), P _ (.head _)⟩
  · exact decrypt (view ex (Q (varM σ "x1"))) (view ex (Q (varM σ "x2"))) (P _ (.head _)) (P _ (.tail _ (.head _)))
  · have h := P _ (.head _)
    exact h

end Safety

theorem functional_refutation : ¬ functional := by
  rintro ⟨tr,adm,claim⟩
  let b : GroundBindings deep.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  obtain ⟨one,t,s,_,m,_,seen⟩ := claim θ b.sorted
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨u,init⟩ := Safety.fromSetup valid (s := s) (m := m) (t := t) seen
  exact Safety.noCommit valid adm θ b.sorted one init (s := s) (m := m) (u := t) seen

end MPAuth_MA_NoTellExceptOK_ruleBased
