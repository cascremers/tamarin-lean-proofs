import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.MonitorSignature

namespace CentralizedMonitor.Authorization
open Tamarin.Semantics MonitorLog
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option pp.deepTerms false

abbrev Good (p x : C) := Safe p (view x)
abbrev Accept (p x a : C) := x = p → Valid a
abbrev Both (p x y a : C) := Accept p x a ∧ Accept p y a

def state (p : C) (f : GFact FV PV E) : Prop :=
  match f.name, f.args with
  | "In", [x] | "Out", [x] | "K", [x] => Good p x
  | "State_1121111", [x] => x ≠ p
  | "State_11111111111", [_,a] | "State_111111111121", [_,a] => Valid a
  | "State_11112111111", [_,s,_,_] => Good p s
  | "State_111121111111", [_,_,s,_,_] | "State_1111211111111", [_,_,s,_,_] => Good p s
  | "State_11112111111111", [_,_,s,_,a] => Good p s ∧ Valid a
  | "State_11121111", [s,_,_,_] => Good p s
  | "State_111211111", [_,_,x,a] | "State_1112111111", [_,_,_,x,a]
  | "State_11121111111", [_,_,_,_,x,a] => Accept p x a
  | "State_11121121", [s,_,t,_,_] => Good p s ∧ Good p t
  | "State_111211211", [_,y,t,_,a] => Good p t ∧ Accept p y a
  | "State_1112112111", [_,y,_,x,a] | "State_11121121111", [_,_,y,_,x,a]
  | "State_111211211111", [_,_,y,_,x,_,a]
  | "State_1112112111111", [_,_,y,_,_,x,_,a] => Both p x y a
  | _, _ => True

def logged (p x a : C) : Prop := match view x with
  | .pair u v _ _ => Both p u v a
  | _ => Accept p x a

def logOK (p : C) (f : GFact FV PV E) : Prop :=
  match f.name, f.args with
  | "Log", [x,a,_] => logged p x a
  | _, _ => True

theorem goodValid {a p : C} (h : Valid a) : Good p a := by
  rcases h with rfl | rfl <;> exact True.intro

theorem goodSign {x m : M} {p : C} (h : Good p (Q m)) (ha : authorized (view (Q m))) :
    Good p (Q (.app "sig" [m,.app "sk" [x]])) := ⟨h, fun _ => ha⟩

theorem verifyOK {tr : Trace FV PV E} (adm : deep.IsAdmissibleTrace tr)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    {s m who : M} {p : C} (safe : Good p (Q s))
    (ok : Msg.Built deep.sig (.app "verify_u" [s,m,.app "pk" [.app "sk" [who]]]))
    {i : Rat}
    (seen : tr.actionOccursAt ⟨"Pred_Eq",false,
      [Q (.app "verify_u" [s,m,.app "pk" [.app "sk" [who]]]), Q (.app "true" [])]⟩ i)
    (h : Q who = p) : authorized (view (Q m)) :=
  verify safe (adm.2 deep.restrictions[9] (List.getElem_mem ..) θ sorts i _ ok
    (.app "true" []) (.app _ _ rfl (by simp)) seen) h

abbrev rules := deep.protocolAndDeductionRules

theorem log_invariant {tr : Trace FV PV E} (adm : deep.IsAdmissibleTrace tr)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (p : C)
    (honest : ¬ ∃ t, tr.actionOccursAt ⟨"Corrupted",false,[p]⟩ t)
    {i : Rat} {f} (event : tr.actionOccursAt f i) : logOK p f := by
  refine Theory.action_invariant adm.1 (state p) (logOK p) ?_ event
  rintro _ ⟨r, hr, σ, typed, rfl⟩ acts pre
  have P (q) (h : q ∈ r.premises) : state p (q.inst E σ) := pre (q.inst E σ) (List.mem_map_of_mem h)
  have A (q) (h : q ∈ r.actions) := acts (q.inst E σ) (List.mem_map_of_mem h)
  have B (q : TheoryTerm) (h : q.declared deep.sig = true) :=
    deep.built_term (by intro h; contradiction) typed q h
  clear acts pre
  have results : (∀ c ∈ r.conclusions, state p (c.inst E σ)) ∧
      (∀ a ∈ r.actions, logOK p (a.inst E σ)) := by
    change r ∈ [rules[0],
      rules[1],
      rules[2],
      rules[3],
      rules[4],
      rules[5],
      rules[6],
      rules[7],
      rules[8],
      rules[9],
      rules[10],
      rules[11],
      rules[12],
      rules[13],
      rules[14],
      rules[15],
      rules[16],
      rules[17],
      rules[18],
      rules[19],
      rules[20],
      rules[21],
      rules[22],
      rules[23],
      rules[24],
      rules[25],
      rules[26],
      rules[27],
      rules[28],
      rules[29],
      rules[30],
      rules[31],
      rules[32],
      rules[33],
      rules[34],
      rules[35],
      rules[36],
      rules[37],
      rules[38],
      rules[39],
      rules[40],
      rules[41],
      rules[42],
      rules[43],
      rules[44],
      rules[45],
      rules[46],
      rules[47],
      rules[48],
      rules[49],
      rules[50],
      rules[51],
      rules[52],
      rules[53],
      rules[54],
      rules[55],
      rules[56],
      rules[57],
      rules[58],
      rules[59],
      rules[60],
      rules[61],
      rules[62],
      rules[63],
      rules[64],
      rules[65],
      rules[66],
      rules[67],
      rules[68],
      rules[69],
      rules[70],
      rules[71],
      rules[72],
      rules[73],
      rules[74],
      rules[75],
      rules[76],
      rules[77],
      rules[78],
      rules[79],
      rules[80],
      rules[81],
      rules[82],
      rules[83],
      rules[84],
      rules[85],
      rules[86],
      rules[87],
      rules[88],
      rules[89],
      rules[90],
      rules[91],
      rules[92],
      rules[93],
      freshRule] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      constructor <;> intro c hc <;>
        repeat first
          | exact (List.not_mem_nil hc).elim
          | obtain rfl | hc := List.mem_cons.mp hc
          | exact True.intro
    all_goals try exact (List.not_mem_nil hc).elim
    all_goals try obtain rfl := List.mem_singleton.mp hc
    all_goals try exact True.intro
    · obtain ⟨t, seen⟩ := A rules[12].actions[0] (.head _)
      have h := adm.2 deep.restrictions[1] (List.getElem_mem ..) θ sorts
        (σ ⟨"a.1",.msg⟩) (typed ⟨"a.1",.msg⟩) t seen
      exact .inr (Msg.cls_eq_iff.mpr h)
    · have valid : Valid (Q (σ ⟨"a.1",.msg⟩)) := P _ (.head _)
      have clean : Good p (Q (.app "pair" [.pub "Do".toUTF8, (σ ⟨"a.1",.msg⟩)])) := ⟨True.intro,goodValid valid⟩
      exact ⟨clean, goodSign (x := (σ ⟨"x.1",.pub⟩)) (m := (.app "pair" [.pub "Do".toUTF8, (σ ⟨"a.1",.msg⟩)])) clean (by
        change Valid (model.eval (σ ⟨"a.1",.msg⟩)).1
        rw [payload]
        exact valid)⟩
    · obtain ⟨t, seen⟩ := A rules[16].actions[0] (.head _)
      have h := adm.2 deep.restrictions[3] (List.getElem_mem ..) θ sorts
        (σ ⟨"a.1",.msg⟩) (typed ⟨"a.1",.msg⟩) t seen
      exact .inl (Msg.cls_eq_iff.mpr h)
    · have valid : Valid (Q (σ ⟨"a.1",.msg⟩)) := P _ (.head _)
      have clean : Good p (Q (.app "pair" [.pub "Permit".toUTF8, (σ ⟨"a.1",.msg⟩)])) := ⟨True.intro,goodValid valid⟩
      exact ⟨clean, goodSign (x := (σ ⟨"x.1",.pub⟩)) (m := (.app "pair" [.pub "Permit".toUTF8, (σ ⟨"a.1",.msg⟩)])) clean (by
        change Valid (model.eval (σ ⟨"a.1",.msg⟩)).1
        rw [payload]
        exact valid)⟩
    · exact (P _ (.tail _ (.head _))).2
    · exact P rules[27].premises[0] (.head _)
    · exact P rules[29].premises[0] (.head _)
    · obtain ⟨t, seen⟩ := A rules[31].actions[0] (.head _)
      have h := adm.2 deep.restrictions[5] (List.getElem_mem ..) θ sorts
        (σ ⟨"a.2",.msg⟩) (typed ⟨"a.2",.msg⟩) t seen
      exact ⟨P _ (.head _), .inl (Msg.cls_eq_iff.mpr h)⟩
    · have valid : Valid (Q (σ ⟨"a.2",.msg⟩)) := (P _ (.head _)).2
      have clean : Good p (Q (.app "pair" [(.app "pair" [.pub "Permit".toUTF8, (σ ⟨"a.2",.msg⟩)]), (σ ⟨"sig_m_2.1",.msg⟩)])) := ⟨⟨True.intro,goodValid valid⟩, (P _ (.head _)).1⟩
      exact ⟨clean, goodSign (x := (σ ⟨"y.1",.pub⟩)) (m := (.app "pair" [(.app "pair" [.pub "Permit".toUTF8, (σ ⟨"a.2",.msg⟩)]), (σ ⟨"sig_m_2.1",.msg⟩)])) clean (by
        change Valid (model.eval (σ ⟨"a.2",.msg⟩)).1
        rw [payload]
        exact valid)⟩
    · exact (P _ (.tail _ (.head _))).2
    · obtain ⟨t, seen⟩ := A rules[41].actions[0] (.head _)
      intro same
      have auth := verifyOK adm θ sorts (s := (σ ⟨"sig_m_1.1",.msg⟩)) (m := (.app "pair" [.pub "Do".toUTF8, (σ ⟨"a.3",.msg⟩)])) (who := (σ ⟨"x.3",.pub⟩))
        (P _ (.head _)) (B rules[41].actions[0].args[0] (by decide +kernel)) (i := t) seen same
      change Valid (model.eval (σ ⟨"a.3",.msg⟩)).1 at auth
      rw [payload] at auth
      exact auth
    · exact P rules[43].premises[0] (.head _)
    · exact P rules[45].premises[0] (.head _)
    · obtain ⟨u,hu⟩ := typed ⟨"x.3",.pub⟩
      change (match view (Q (σ ⟨"x.3",.pub⟩)) with
        | .pair u v _ _ => Both p u v (Q (σ ⟨"a.3",.msg⟩))
        | _ => Accept p (Q (σ ⟨"x.3",.pub⟩)) (Q (σ ⟨"a.3",.msg⟩)))
      have h : Accept p (Q (σ ⟨"x.3",.pub⟩)) (Q (σ ⟨"a.3",.msg⟩)) := P _ (.head _)
      rw [hu] at h ⊢
      exact h
    · exact ⟨(P _ (.tail _ (.head _))).2, (P _ (.tail _ (.head _))).1.2⟩
    · obtain ⟨t, seen⟩ := A rules[52].actions[0] (.head _)
      refine ⟨(P _ (.head _)).2, ?_⟩
      intro same
      have auth := verifyOK adm θ sorts (s := (σ ⟨"sig_m_3.1",.msg⟩)) (m := (.app "pair" [(.app "pair" [.pub "Permit".toUTF8, (σ ⟨"a.4",.msg⟩)]), (σ ⟨"sig_m_2.2",.msg⟩)])) (who := (σ ⟨"y.2",.pub⟩))
        (P _ (.head _)).1 (B rules[52].actions[0].args[0] (by decide +kernel)) (i := t) seen same
      change Valid (model.eval (σ ⟨"a.4",.msg⟩)).1 at auth
      rw [payload] at auth
      exact auth
    · obtain ⟨t, seen⟩ := A rules[54].actions[0] (.head _)
      refine ⟨?_, (P _ (.head _)).2⟩
      intro same
      have auth := verifyOK adm θ sorts (s := (σ ⟨"sig_m_2.2",.msg⟩)) (m := (.app "pair" [.pub "Permit".toUTF8, (σ ⟨"a.4",.msg⟩)])) (who := (σ ⟨"x.3",.pub⟩))
        (P _ (.head _)).1 (B rules[54].actions[0].args[0] (by decide +kernel)) (i := t) seen same
      change Valid (model.eval (σ ⟨"a.4",.msg⟩)).1 at auth
      rw [payload] at auth
      exact auth
    · exact P rules[56].premises[0] (.head _)
    · exact P rules[58].premises[0] (.head _)
    · exact P rules[60].premises[0] (.head _)
    · have h := P _ (.head _)
      unfold logOK
      change (match view (Q (.app "pair" [(σ ⟨"x.3",.pub⟩),(σ ⟨"y.2",.pub⟩)])) with
        | .pair u v _ _ => Both p u v (Q (σ ⟨"a.4",.msg⟩))
        | _ => Accept p (Q (.app "pair" [(σ ⟨"x.3",.pub⟩),(σ ⟨"y.2",.pub⟩)])) (Q (σ ⟨"a.4",.msg⟩)))
      rw [pairView]
      exact h
    · intro eq
      apply honest
      rw [← eq]
      exact A rules[75].actions[0] (.head _)
    · change (model.eval (σ ⟨"x.4",.pub⟩)).1 ≠ p
      rw [payload]
      exact P _ (.head _)
    · exact P rules[80].premises[0] (.head _)
    · exact P rules[81].premises[0] (.head _)
    · obtain ⟨x,hx⟩ := typed ⟨"x",.fresh⟩
      change Good p (Q (σ ⟨"x",.fresh⟩))
      rw [hx]
      exact True.intro
    · obtain ⟨x,hx⟩ := typed ⟨"x",.pub⟩
      change Good p (Q (σ ⟨"x",.pub⟩))
      rw [hx]
      exact True.intro
    · exact ⟨P _ (.head _), P _ (.tail _ (.head _))⟩
    · exact (project (p := p) (a := (σ ⟨"x1",.msg⟩)) (P _ (.head _))).1
    · exact (project (p := p) (a := (σ ⟨"x1",.msg⟩)) (P _ (.head _))).2.1
    · exact (project (p := p) (a := (σ ⟨"x1",.msg⟩)) (P _ (.head _))).2.2
    · exact signed (a := (σ ⟨"x1",.msg⟩)) (k := (σ ⟨"x2",.msg⟩)) (p := p) (P _ (.head _)) (P _ (.tail _ (.head _)))
  exact ⟨fun _ h => by obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h; exact results.1 c hc,
         fun _ h => by obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h; exact results.2 a ha⟩

end CentralizedMonitor.Authorization
