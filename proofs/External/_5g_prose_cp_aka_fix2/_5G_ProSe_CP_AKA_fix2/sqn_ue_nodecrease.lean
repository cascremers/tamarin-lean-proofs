import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Theory
import TamarinDyLean.ProtocolProofs.CounterOrder
import TamarinDyLean.Replay.Kernel

namespace CP_5G_Prose_authentication_protocol.sqn_ue_nodecrease
open Tamarin.Semantics CounterOrder
private abbrev T := CP_5G_Prose_authentication_protocol.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private abbrev names : Names := ⟨"Sqn_UE","Sqn_UE_Change","Sqn_UE_Nochange"⟩
private abbrev rules := T.protocolAndDeductionRules ++ [freshRule]

private theorem shape {tr : Trace FV PV E} {r : Rule} (hr : r ∈ rules) {σ t} (fire : FiringAt T tr t r σ) :
    Step (T := T) names (r.inst E σ) := by
  by_cases used : relevant names r
  · have mem := List.mem_filter.mpr ⟨hr,used⟩
    change r ∈ [R[7],R[17],R[24],R[25]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · refine .mint (cls (σ ⟨"supi",.fresh⟩)) _ rfl ?_ (by intro b; cases b <;> rfl)
      apply Multiset.toSet_ofList.mpr
      exact List.mem_filter.mpr ⟨List.mem_map_of_mem (List.getElem_mem (l := R[7].premises) (n := 0) (by decide)),rfl⟩
    · let x := σ ⟨"Sqn",.msg⟩
      let d := σ ⟨"m",.msg⟩
      have growth : Strict T (cls x) (cls (.app "union" [x,d])) :=
        ⟨d,fire.sorted ⟨"m",.msg⟩,Msg.cls_binary _ _ _⟩
      refine .move (cls (σ ⟨"supi",.fresh⟩)) (cls x) _ rfl rfl (Or.inr growth) ?_ (fun _ => growth)
      intro b kv mem
      cases b
      · exact False.elim (List.not_mem_nil mem)
      · exact List.mem_singleton.mp mem
    · let x := σ ⟨"SqnUE",.msg⟩
      let d := σ ⟨"dif",.msg⟩
      have growth : Strict T (cls x) (cls (.app "union" [x,d])) :=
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
  · exact idle_of_irrelevant names r σ used

private theorem toFormula {x y : Msg FV PV} (growth : Strict T (cls x) (cls y)) :
    ∃ d : Msg FV PV, d.Built T.sig ∧ EqE E y (.app "union" [x,d]) := by
  obtain ⟨d,hd,eq⟩ := growth
  exact ⟨d,hd,Msg.cls_eq_iff.mp (eq.trans (Msg.cls_binary "union" x d).symm)⟩

theorem proof : CP_5G_Prose_authentication_protocol.sqn_ue_nodecrease := by
  intro tr adm θ _
  refine ⟨?_,?_,?_,?_⟩
  · intro supi _ hn _ x _ y _ i j ⟨second,first,lt⟩
    have result := ordered (T := T) (F := FV) (P := PV) names adm.1 (by decide +kernel)
      (by decide) (by decide +kernel) (fun _ hr _ _ fire => shape hr fire) (early := true) (late := true) (key := cls supi) (a := cls x) (b := cls y)
      (f := ⟨_,false,[cls supi,cls hn,cls x]⟩) (h := ⟨_,false,[cls supi,cls hn,cls y]⟩) rfl rfl first second lt
    exact toFormula result
  · intro supi _ hn _ x _ y _ i j ⟨second,first,lt⟩
    have result := ordered (T := T) (F := FV) (P := PV) names adm.1 (by decide +kernel)
      (by decide) (by decide +kernel) (fun _ hr _ _ fire => shape hr fire) (early := false) (late := true) (key := cls supi) (a := cls x) (b := cls y)
      (f := ⟨_,false,[cls supi,cls hn,cls x]⟩) (h := ⟨_,false,[cls supi,cls hn,cls y]⟩) rfl rfl first second lt
    exact toFormula result
  · intro supi _ hn _ x _ y _ i j ⟨second,first,lt⟩
    have result := ordered (T := T) (F := FV) (P := PV) names adm.1 (by decide +kernel)
      (by decide) (by decide +kernel) (fun _ hr _ _ fire => shape hr fire) (early := true) (late := false) (key := cls supi) (a := cls x) (b := cls y)
      (f := ⟨_,false,[cls supi,cls hn,cls x]⟩) (h := ⟨_,false,[cls supi,cls hn,cls y]⟩) rfl rfl first second lt
    exact result.elim (fun h => Or.inl (Msg.cls_eq_iff.mp h)) (fun h => Or.inr (toFormula h))
  · intro supi _ hn _ x _ y _ i j ⟨second,first,lt⟩
    have result := ordered (T := T) (F := FV) (P := PV) names adm.1 (by decide +kernel)
      (by decide) (by decide +kernel) (fun _ hr _ _ fire => shape hr fire) (early := false) (late := false) (key := cls supi) (a := cls x) (b := cls y)
      (f := ⟨_,false,[cls supi,cls hn,cls x]⟩) (h := ⟨_,false,[cls supi,cls hn,cls y]⟩) rfl rfl first second lt
    exact result.elim (fun h => Or.inl (Msg.cls_eq_iff.mp h)) (fun h => Or.inr (toFormula h))

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.sqn_ue_nodecrease
