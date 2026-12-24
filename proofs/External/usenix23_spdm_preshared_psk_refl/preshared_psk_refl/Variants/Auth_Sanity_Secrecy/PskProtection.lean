import External.usenix23_spdm_preshared_psk_refl.preshared_psk_refl.Variants.Auth_Sanity_Secrecy.Trace
import TamarinDyLean.ProtocolProofs.ProjectionFlow

namespace spdm_psk_refl.PskProtection
open Tamarin.Semantics GroundExecution Exposure

abbrev T := spdm_psk_refl.deep
abbrev E := T.sig.equations
abbrev R := T.rules
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev Exe := Execution FV PV E

/-- Track PSK allocations through the first HMAC argument, but do not
expose the key argument of encryption or the inputs to HKDF. -/
private def ops (f : FunctionSymbolName) : Op :=
  if f.text == "hmac" then .first else operation f

noncomputable abbrev alg (ex : Exe) :=
  ProjectionFlow.algebra ops (ProjectionFlow.allocated ex "OneSharePSK")

private theorem respects (ex : Exe) : (alg ex).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | funext p; exact (Bool.or_assoc ..).symm
    | funext p; exact Bool.or_comm ..

private def cols : Columns :=
  [("In",[0]),("Out",[0]),("K",[0]),("AppDataKey",[6]),("Device",[1,2,3]),
   ("KeyExchangeInit",[6]),("KeyExchangeResp",[6]),("StateInit",[3,5]),("StateResp",[3,5])]
private theorem clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true :=
  by decide +kernel
private theorem checked : (T.protocolAndDeductionRules ++ [freshRule]).all
    (ProjectionFlow.check ops cols (independent "OneSharePSK")) = true := by decide +kernel

noncomputable abbrev marked (ex : Exe) (k : MsgE FV PV E) := (alg ex).onClass (respects ex) k []

theorem network {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {k t}
    (seen : ex.trace.actionOccursAt ⟨"K",false,[k]⟩ t) : marked ex k = false := by
  have inv := Execution.valid_action_invariant valid (ProjectionFlow.Safe (respects ex) cols) (by
    intro i r θ fire hr pre p hp
    exact ProjectionFlow.preserves (T := T) (respects ex) cols fire.sorted _ (List.all_eq_true.mp checked r hr)
      (ProjectionFlow.independent_clear valid fire clean ops "OneSharePSK") pre p hp) seen
  exact congrFun (inv k (List.mem_singleton_self _)) []

private theorem share {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {j τ}
    (give : Execution.Fired T ex j R[2] τ) : marked ex (cls (τ ⟨"key",.fresh⟩)) = true := by
  classical
  obtain ⟨n,val⟩ := give.sorted ⟨"key",.fresh⟩
  have prem : ⟨"Fr",false,[cls (τ ⟨"key",.fresh⟩)]⟩ ∈ (R[2].inst E τ).premises :=
    List.getElem_mem (l := (R[2].inst E τ).premises) (n := 2) (by change 2 < 3; decide)
  have used := (give.allocated_iff valid clean prem "OneSharePSK").mpr ⟨R[2].actions[0],List.getElem_mem ..,rfl⟩
  rw [val] at used ⊢
  exact decide_eq_true used

theorem protectedKey {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "PSK") {k} (key : (p.inst E σ).args[2]? = some k) : marked ex k = true := by
  obtain ⟨ep,he,τ,j,_,give,eq⟩ := fire.origin valid p mem
  rw [name] at he
  have same := (congrArg (fun f => f.args[2]?) eq).trans key
  change ep ∈ [(R[2],R[2].conclusions[0]),(R[2],R[2].conclusions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals
    change some (cls (τ ⟨"key",.fresh⟩)) = some k at same
    rw [← Option.some.inj same]
    exact share valid give

end spdm_psk_refl.PskProtection

