import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.IoptionsTranscriptType
import TamarinDyLean.ProtocolProofs.TupleTags
import TamarinDyLean.ProtocolProofs.FreeMessages
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.ProjectionFlow

namespace composition_spdm_fix.PskProtection
open Tamarin.Semantics GroundExecution Exposure

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev T := composition_spdm_fix.deep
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
  have allowed : ∀ a ∈ E, a ∈ equations := by decide +kernel
  have mem := allowed e he
  simp only [equations,List.mem_append,Signature.pairing,Signature.symmetricEncryption,
    Signature.asymmetricEncryption,Signature.signing,Signature.revealingSigning,acEqs,
    dhRewriteRules,dhIdentities,dhCompletionRules,xorRewriteRules,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
    | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
    | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
    | funext p
      change (_ || (_ || _)) = ((_ || _) || _)
      exact (Bool.or_assoc ..).symm
    | funext p
      change (_ || _) = (_ || _)
      exact Bool.or_comm ..
    | funext p
      change xor _ (xor _ _) = xor (xor _ _) _
      exact (Bool.xor_assoc ..).symm
    | funext p
      change xor _ _ = xor _ _
      exact Bool.xor_comm ..
    | funext p
      change xor _ false = _
      exact Bool.xor_false ..
    | funext p
      change xor _ _ = false
      exact Bool.xor_self ..

private def cols : Columns :=
  [("In",[0]),("Out",[0]),("K",[0]),("AppDataKey",[6]),("Device",[1,2,3]),("Cert",[2]),("Measurement",[1]),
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
  change ep ∈ [(R[2],R[2].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  all_goals
    change some (cls (τ ⟨"key",.fresh⟩)) = some k at same
    rw [← Option.some.inj same]
    exact share valid give


open TupleTags

theorem fits (tag : Tag) (f : Fact TheoryTerm) (σ : GSubst FV PV)
    (held : tag.holds (f.inst E σ).args) : tag.fits f = true := by
  refine tag.fits_of_holds (by decide +kernel) (by decide +kernel) ?_ f σ held
  intro a b eq
  exact String.toByteArray_inj.mp (Term.pub.inj
    (TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl eq))

theorem checkFlag {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr)
    {t r σ} (fire : FiringAt T tr t r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.actions)
    (shape : p = ⟨"Eq",false,[.var ⟨"use_psk",.msg⟩,.pub "TRUE"]⟩) :
    cls (σ ⟨"use_psk",.msg⟩) = cls (.pub "TRUE".toUTF8) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have eq := adm.2 equality.deep (List.getElem_mem (l := T.restrictions) (n := 9) (by decide)) θ b.sorted
  have seen := fire.action p mem
  rw [shape] at seen
  exact Msg.cls_eq_iff.mpr (eq _ (fire.sorted ⟨"use_psk",.msg⟩) _ (.pub _) t seen)

end composition_spdm_fix.PskProtection
