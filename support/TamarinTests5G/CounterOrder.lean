import TamarinDyLean.ProtocolProofs.CounterOrder
import TamarinDyLean.Replay.Kernel

/-!
The four CCS'18 models and their printed copies use the same four UE counter rules.
Apply the ordered linear-state argument of the ProSe proofs to each concrete theory.
The filtered list is checked by reduction, so an extra writer or observer would fail
the proof. The printed formulas associate conjunctions to the left.
-/

open Tamarin.Semantics CounterOrder

macro "aka_counter_order " th:ident op:str : tactic => `(tactic| (
  let T := $th
  let E := T.sig.equations
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
  let names : Names := ⟨"Sqn_UE", "Sqn_UE_Change", "Sqn_UE_Nochange"⟩
  have shape {tr : Trace FV PV E} {r : Rule} (hr : r ∈ T.protocolAndDeductionRules ++ [freshRule]) {σ t} (fire : FiringAt T tr t r σ) :
      Step (T := T) names (r.inst E σ) $op := by
    by_cases used : relevant names r
    · have mem := List.mem_filter.mpr ⟨hr,used⟩
      change r ∈ [($th).rules[6],($th).rules[11],($th).rules[16],($th).rules[17]] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with h | h | h | h <;> subst r
      · refine .mint (cls (σ ⟨"supi",.fresh⟩)) _ rfl ?_ (by intro b; cases b <;> rfl)
        apply Multiset.toSet_ofList.mpr
        exact List.mem_filter.mpr ⟨List.mem_map_of_mem (List.getElem_mem (l := ($th).rules[6].premises) (n := 0) (by decide)),rfl⟩
      · let x := σ ⟨"Sqn",.msg⟩
        let d := σ ⟨"m",.msg⟩
        have growth : Strict T (cls x) (cls (.app $op [x,d])) $op :=
          ⟨d,fire.sorted ⟨"m",.msg⟩,Msg.cls_binary _ _ _⟩
        refine .move (cls (σ ⟨"supi",.fresh⟩)) (cls x) _ rfl rfl (Or.inr growth) ?_ (fun _ => growth)
        intro b kv mem
        cases b
        · exact False.elim (List.not_mem_nil mem)
        · exact List.mem_singleton.mp mem
      · let x := σ ⟨"SqnUE",.msg⟩
        let d := σ ⟨"dif",.msg⟩
        have growth : Strict T (cls x) (cls (.app $op [x,d])) $op :=
          ⟨d,fire.sorted ⟨"dif",.msg⟩,Msg.cls_binary _ _ _⟩
        refine .move (cls (σ ⟨"supi",.fresh⟩)) (cls x) _ rfl rfl (Or.inr growth) ?_ (fun _ => growth)
        intro b kv mem
        cases b
        · exact False.elim (List.not_mem_nil mem)
        · exact List.mem_singleton.mp mem
      · refine .move (cls (σ ⟨"supi",.fresh⟩)) (cls (σ ⟨"SqnUE",.msg⟩)) _ rfl rfl (Or.inl rfl) ?_ (fun h => False.elim (h rfl))
        intro b kv mem
        cases b
        · exact List.mem_singleton.mp mem
        · exact False.elim (List.not_mem_nil mem)
    · exact idleWith (op := $op) names r σ used

  have toFormula {x y : Msg FV PV} (growth : Strict T (cls x) (cls y) $op) :
      ∃ d : Msg FV PV, d.Built T.sig ∧ EqE E y (.app $op [x,d]) := by
    obtain ⟨d,hd,eq⟩ := growth
    exact ⟨d,hd,Msg.cls_eq_iff.mp (eq.trans (Msg.cls_binary $op x d).symm)⟩

  intro tr adm θ _
  first
  | refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  | refine ⟨?_, ?_, ?_, ?_⟩
  · intro supi _ hn _ x _ y _ i j pair
    first
    | obtain ⟨second, firstEvt, lt⟩ := pair
    | obtain ⟨⟨second, firstEvt⟩, lt⟩ := pair
    have result := orderedWith (op := $op) (T := $th) (F := FV) (P := PV) names adm.1
      (by decide +kernel) (by decide) (by decide +kernel) (fun _ hr _ _ fire => shape hr fire)
      (early := true) (late := true) (key := cls supi) (a := cls x) (b := cls y)
      (f := ⟨_, false, [cls supi, cls hn, cls x]⟩) (h := ⟨_, false, [cls supi, cls hn, cls y]⟩)
      rfl rfl firstEvt second lt
    exact toFormula result
  · intro supi _ hn _ x _ y _ i j pair
    first
    | obtain ⟨second, firstEvt, lt⟩ := pair
    | obtain ⟨⟨second, firstEvt⟩, lt⟩ := pair
    have result := orderedWith (op := $op) (T := $th) (F := FV) (P := PV) names adm.1
      (by decide +kernel) (by decide) (by decide +kernel) (fun _ hr _ _ fire => shape hr fire)
      (early := false) (late := true) (key := cls supi) (a := cls x) (b := cls y)
      (f := ⟨_, false, [cls supi, cls hn, cls x]⟩) (h := ⟨_, false, [cls supi, cls hn, cls y]⟩)
      rfl rfl firstEvt second lt
    exact toFormula result
  · intro supi _ hn _ x _ y _ i j pair
    first
    | obtain ⟨second, firstEvt, lt⟩ := pair
    | obtain ⟨⟨second, firstEvt⟩, lt⟩ := pair
    have result := orderedWith (op := $op) (T := $th) (F := FV) (P := PV) names adm.1
      (by decide +kernel) (by decide) (by decide +kernel) (fun _ hr _ _ fire => shape hr fire)
      (early := true) (late := false) (key := cls supi) (a := cls x) (b := cls y)
      (f := ⟨_, false, [cls supi, cls hn, cls x]⟩) (h := ⟨_, false, [cls supi, cls hn, cls y]⟩)
      rfl rfl firstEvt second lt
    exact result.elim (fun h => Or.inl (Msg.cls_eq_iff.mp h)) (fun h => Or.inr (toFormula h))
  · intro supi _ hn _ x _ y _ i j pair
    first
    | obtain ⟨second, firstEvt, lt⟩ := pair
    | obtain ⟨⟨second, firstEvt⟩, lt⟩ := pair
    have result := orderedWith (op := $op) (T := $th) (F := FV) (P := PV) names adm.1
      (by decide +kernel) (by decide) (by decide +kernel) (fun _ hr _ _ fire => shape hr fire)
      (early := false) (late := false) (key := cls supi) (a := cls x) (b := cls y)
      (f := ⟨_, false, [cls supi, cls hn, cls x]⟩) (h := ⟨_, false, [cls supi, cls hn, cls y]⟩)
      rfl rfl firstEvt second lt
    exact result.elim (fun h => Or.inl (Msg.cls_eq_iff.mp h)) (fun h => Or.inr (toFormula h))
  ))

macro "aka_counter_order " th:ident : tactic => `(tactic| aka_counter_order $th "union")
