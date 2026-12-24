import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsAgreement

namespace Bluetooth.Contents
open Tamarin.Semantics Bluetooth.DH.Numeric
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {s : Reading} {ex : Ex}

abbrev rules (s : Reading) := s.theory.protocolAndDeductionRules ++ [freshRule]

/-- Passing a linear state along a choice of paths preserves its single use.
Only a rule consuming a state from the initial stage may start such a path. -/
theorem singleRoute (valid : Valid s ex) (initial final : String) (route : List String)
    (start : Single s.theory ex initial)
    (bound : (rules s).all (fun r =>
      let linear := r.premises.filter (fun f => !f.persistent)
      decide (linear.countP (·.name == final) + r.conclusions.countP (fun f => route.contains f.name)
        ≤ linear.countP (·.name == initial) + linear.countP (fun f => route.contains f.name))) = true) :
    Single s.theory ex final := by
  let mark := fun f : Row => route.contains f.name
  let pick := fun name => LinearStages.selected (E := E) (F := FV) (P := PV) name (fun _ => True)
  have pickCount (l : List (Fact TheoryTerm)) (σ : GS) (name : String) :
      ((l.map (Fact.inst E σ)).filter (fun f => !f.persistent)).countP (pick name) =
        (l.filter (fun f => !f.persistent)).countP (·.name == name) := by
    induction l with
    | nil => rfl
    | cons h t ih =>
      by_cases same : h.name = name <;> cases b : h.persistent <;>
        simp_all [pick,LinearStages.selected,Fact.inst]
  have markCount (l : List (Fact TheoryTerm)) (σ : GS) :
      ((l.map (Fact.inst E σ)).filter (fun f => !f.persistent)).countP mark =
        (l.filter (fun f => !f.persistent)).countP (fun f => route.contains f.name) := by
    induction l with
    | nil => rfl
    | cons h t ih =>
      cases b : h.persistent <;> simp_all [mark,Fact.inst,List.countP_cons]
  have total := LinearBudget.sum_balance ex.seq
    (fun step => (step.1.premises.filter (fun f => !f.persistent)).countP (pick final))
    (fun step => step.1.conclusions.countP mark)
    (fun step => (step.1.premises.filter (fun f => !f.persistent)).countP (pick initial))
    (fun step => (step.1.premises.filter (fun f => !f.persistent)).countP mark) (by
      intro step hs
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
      obtain ⟨r,hr,σ,_,eq⟩ := followsSteps_instance valid.2.1 hi
      rw [eq]
      simp only [Rule.inst,pickCount,markCount,List.countP_map]
      exact of_decide_eq_true (List.all_eq_true.mp bound r hr))
  have spent := ex.marked_consumption valid mark
  unfold pick at total
  unfold Single LinearStages.Single at start ⊢
  exact Nat.le_trans (Nat.le_of_add_le_add_right (Nat.le_trans total (Nat.add_le_add_left spent _))) start

structure Stages (s : Reading) (ex : Ex) : Prop where
  init : Single s.theory ex "InitDoECDH"
  resp : Single s.theory ex "RespDoECDH"
  initCheck : Single s.theory ex "InitEndedStep2"
  respCheck : Single s.theory ex "RespEndedStep2"

theorem stages (θ : Valuation FV PV) (sorts : θ.RespectsSorts reference.sig)
    (valid : Valid s ex) (admitted : s.theory.Admits ex.trace) : Stages s ex := by
  have ci : reference.restrictions[0] ∈ s.theory.restrictions := by
    cases s <;> exact .head _
  have cr : reference.restrictions[1] ∈ s.theory.restrictions := by
    cases s <;> exact .tail _ (.head _)
  let setup := fun side => match s with
    | .nc => side ++ "DoECDH"
    | _ => side ++ "ChooseOOBMode"
  have i0 := singleSetup (T := s.theory) valid (setup "Init") "InitOnlyOncePairing"
    (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)
    (fun i j a b => admitted _ ci θ sorts i j ⟨a,b⟩)
  have r0 := singleSetup (T := s.theory) valid (setup "Resp") "RespOnlyOncePairing"
    (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)
    (fun i j a b => admitted _ cr θ sorts i j ⟨a,b⟩)
  have init : Single s.theory ex "InitDoECDH" := by
    cases s
    · exact i0
    all_goals exact singleNext valid "InitChooseOOBMode" _ i0 (by decide +kernel)
  have resp : Single s.theory ex "RespDoECDH" := by
    cases s
    · exact r0
    all_goals exact singleNext valid "RespChooseOOBMode" _ r0 (by decide +kernel)
  exact ⟨init,resp,
    singleRoute valid "InitDoECDH" "InitEndedStep2"
      ["InitBeginECDH","InitComputeECDH","InitEndECDH","InitReadySecOOB",
       "InitDoneSecOOBinout_out","InitDoneSecOOBexchange","InitSecOOBSendRandom",
       "InitSecNCSendRandom","InitNCWaitConfirm","InitEndedStep2"] init
      (by cases s <;> decide +kernel),
    singleRoute valid "RespDoECDH" "RespEndedStep2"
      ["RespComputeECDH","RespEndECDH","RespReadySecOOB",
       "RespDoneSecOOBinout_out","RespDoneSecOOBexchange",
       "RespSecNCSendConfirm","RespNCWaitConfirm","RespEndedStep2"] resp
      (by cases s <;> decide +kernel)⟩

theorem onceI (one : Stages s ex) {i j σ τ}
    (a : Fire s ex i (rf 27) σ) (b : Fire s ex j (rf 27) τ) : i = j :=
  LinearStages.unique one.initCheck a b (p := (rf 27).premises[0]) (q := (rf 27).premises[0])
    (.head _) (.head _) rfl rfl rfl rfl trivial trivial

theorem onceR (one : Stages s ex) {i j σ τ}
    (a : Fire s ex i (rf 29) σ) (b : Fire s ex j (rf 29) τ) : i = j :=
  LinearStages.unique one.respCheck a b (p := (rf 29).premises[0]) (q := (rf 29).premises[0])
    (.head _) (.head _) rfl rfl rfl rfl trivial trivial

end
end Bluetooth.Contents
