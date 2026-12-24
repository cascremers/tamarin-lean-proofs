import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnKeyShapes

namespace «5G_xn_handover».KeySecurity
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev patternK : Pattern := "KDF"
theorem modelLaws (guard : Guard E) : (model patternK guard).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | funext p; exact (Bool.or_assoc ..).symm | funext p; exact Bool.or_comm ..

abbrev wanted {ex : Exe} (e : Epoch ex) := [cls (e.subst seed),cls (e.subst supi)]
noncomputable abbrev guardFor {ex : Exe} (e : Epoch ex) := exactArgs (wanted e)
abbrev kCong {a b c d : M} (h : cls a = cls c) (k : cls b = cls d) : cls (kd a b) = cls (kd c d) :=
  Msg.cls_eq_iff.mpr ((EqE.cong "KDF" [] [b] (Msg.cls_eq_iff.mp h)).trans
    (EqE.cong "KDF" [c] [] (Msg.cls_eq_iff.mp k)))

theorem fieldsK {a b c d : M} (eq : cls (kd a b) = cls (kd c d)) : cls a = cls c ∧ cls b = cls d := by
  have xs := application_fields patternK [a,b] [c,d] (modelLaws _) eq
  exact ⟨(List.cons.inj xs).1,(List.cons.inj (List.cons.inj xs).2).1⟩

theorem markedPairFields (left right : M) {x a b : M}
    (eq : cls x = cls (kd a b)) (hit : ((model patternK (exactArgs [cls left,cls right])).eval x).2 ≠ clear) :
    cls a = cls left ∧ cls b = cls right := by
  classical
  have image := congrArg Prod.snd ((model patternK (exactArgs [cls left,cls right])).sound (modelLaws _) (Msg.cls_eq_iff.mp eq))
  rw [image,observedApplication patternK (exactArgs [cls left,cls right]) [a,b] rfl] at hit
  have same : [cls a,cls b] = [cls left,cls right] := by
    apply Classical.byContradiction
    intro absent
    apply hit
    funext p
    exact decide_eq_false absent
  exact ⟨(List.cons.inj same).1,(List.cons.inj (List.cons.inj same).2).1⟩

private theorem markedFields {ex : Exe} (e : Epoch ex) {x a b : M}
    (eq : cls x = cls (kd a b)) (hit : ((model patternK (guardFor e)).eval x).2 ≠ clear) :
    cls a = cls (e.subst seed) ∧ cls b = cls (e.subst supi) :=
  markedPairFields (e.subst seed) (e.subst supi) eq hit

private abbrev sessionSources := [(R[7],R[7].conclusions[1]),(R[7],R[7].conclusions[2]),
  (R[20],R[20].conclusions[1]),(R[21],R[21].conclusions[1]),
  (R[34],R[34].conclusions[1]),(R[34],R[34].conclusions[2])]

/-- Every stored AMF key was derived from its subscriber identity. An explicit
AMF reveal records the subscriber from the same credential. -/
theorem revealAmfClear {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    (quiet : ¬ Rev ex (cls (e.subst supi)) "K_AMF" e.kamf) {i σ} (step : Execution.Fired T ex i R[12] σ) :
    ((model patternK (guardFor e)).eval (msg σ "K_AMF")).2 = clear := by
  classical
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,mem,τ,j,_,_,eq⟩ := step.origin valid R[12].premises[0] (List.getElem_mem ..)
  change ep ∈ sessionSources at mem
  have found {a b : M} (owner : cls b = cls (σ supi)) (value : cls (msg σ "K_AMF") = cls (kd a b)) : False := by
    have parts := markedFields e value hit
    have same := value.trans (kCong parts.1 parts.2)
    have tagEq : cls (tag "K_AMF" (msg σ "K_AMF")) = cls (tag "K_AMF" e.kamf) := pairClassCong rfl same
    have seen := (step.firingAt valid).action R[12].actions[0] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Rev" [cls (σ supi),cls (tag "K_AMF" (msg σ "K_AMF"))]) _ at seen
    rw [← owner,parts.2,tagEq] at seen
    exact quiet ⟨_,seen⟩
  simp only [sessionSources,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq)
  all_goals first
    | exact (by decide : "K_gNB".toUTF8 ≠ "K_AMF".toUTF8) (tagParts (s := "K_gNB") (t := "K_AMF") field).1
    | exact found (a := τ seed) (b := τ supi) (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq))
        (tagParts (s := "K_AMF") (t := "K_AMF") field).2.symm

/-- Revealing a radio key cannot expose this AMF constructor. Each stored
radio key starts with another derived key, while K_SEAF is fresh. -/
theorem revealRadioClear {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    {i σ} (step : Execution.Fired T ex i R[13] σ) : ((model patternK (guardFor e)).eval (msg σ "K_gNB")).2 = clear := by
  classical
  apply Classical.byContradiction
  intro hit
  obtain ⟨n,value⟩ := e.fired.sorted seed
  obtain ⟨ep,mem,τ,j,_,made,eq⟩ := step.origin valid R[13].premises[0] (List.getElem_mem ..)
  change ep ∈ sessionSources at mem
  simp only [sessionSources,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq)
  all_goals first
    | exact (by decide : "K_AMF".toUTF8 ≠ "K_gNB".toUTF8) (tagParts (s := "K_AMF") (t := "K_gNB") field).1
    | skip
  all_goals
    have eq := (tagParts (s := "K_gNB") (t := "K_gNB") field).2.symm
    first
      | exact kdNotFresh _ _ n ((markedFields e eq hit).1.trans (congrArg cls value))
      | exact storedDerived valid made R[20].premises[0] (List.getElem_mem ..) (msg τ "K_gNB")
          (List.mem_singleton_self _) n ((markedFields e eq hit).1.trans (congrArg cls value))

end «5G_xn_handover».KeySecurity
