import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.PskProtection
import TamarinDyLean.ProtocolProofs.ConstructorFields
import TamarinDyLean.ProtocolProofs.TaggedMessage
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.PublicKeyFields

namespace composition_spdm_fix.PskFinish
open Tamarin.Semantics GroundExecution PskProtection ConstructorOccurrence Exposure
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def cols : Exposure.Columns :=
  [("In",[0]),("Out",[0]),("K",[0]),("AppDataKey",[6]),("Device",[1,2,3]),("Cert",[2]),("Measurement",[1]),
   ("KeyExchangeInit",[6]),("KeyExchangeResp",[6]),("StateInit",[3,5]),("StateResp",[3,5])]

def protection (f : FunctionSymbolName) : Exposure.Op :=
  if f.text == "hmac" then .first else if f.text == "hkdf" then .second else Exposure.operation f

def cipher : Pattern :=
  { name := "senc", retained := some (.arg 0),
    views := fun f => if f.text == "sdec" then some (.projectArg true 0) else none }
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
abbrev sites := obligations cipher cols rules

theorem sound (sym : Pattern) (h : sym = cipher ∨ sym = ("hkdf" : Pattern) ∨ sym = ("hmac" : Pattern))
    (guard : Guard E) : (model sym guard).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  ·
    have allowed : ∀ a ∈ E, a ∈ equations := by decide +kernel
    have mem := allowed e he
    simp only [equations,List.mem_append,Signature.pairing,Signature.symmetricEncryption,
      Signature.asymmetricEncryption,Signature.signing,Signature.revealingSigning,acEqs,
      dhRewriteRules,dhIdentities,dhCompletionRules,xorRewriteRules,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
    rcases h with rfl | rfl | rfl <;> rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
abbrev pair (x y : Message) : Message := .app "pair" [x,y]
abbrev lit (s : String) : Message := .pub s.toUTF8
abbrev v (σ : GSubst FV PV) (s : String) := σ ⟨s,.msg⟩
abbrev fresh (σ : GSubst FV PV) (s : String) := σ ⟨s,.fresh⟩
abbrev mac (a b : Message) : Message := .app "hmac" [a,b]
abbrev kdf (a b : Message) (s : String) : Message := .app "hkdf" [lit "pre_psk",a,b,lit s]

theorem parts {a b c d : Message} (h : cls (pair a b) = cls (pair c d)) :
    cls a = cls c ∧ cls b = cls d := pairClassParts (by decide +kernel) (by decide +kernel) h

theorem macParts {a b c d : Message} (h : cls (mac a b) = cls (mac c d)) :
    cls a = cls c ∧ cls b = cls d := by
  have eq := application_fields "hmac" [a,b] [c,d] (sound _ (by simp) _) h
  exact ⟨(List.cons.inj eq).1,(List.cons.inj (List.cons.inj eq).2).1⟩

theorem kdfParts {a b c d : Message} {s : String} (h : cls (kdf a b s) = cls (kdf c d s)) :
    cls a = cls c ∧ cls b = cls d := by
  have eq := (List.cons.inj (application_fields "hkdf" [lit "pre_psk",a,b,lit s]
    [lit "pre_psk",c,d,lit s] (sound _ (by simp) _) h)).2
  exact ⟨(List.cons.inj eq).1,(List.cons.inj (List.cons.inj eq).2).1⟩
open Exposure
noncomputable abbrev algKey (ex : Exe) :=
  ProjectionFlow.algebra protection (ProjectionFlow.allocated ex "OneSharePSK")
private theorem ok (ex : Exe) : (algKey ex).Respects E := by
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
noncomputable abbrev protectedValue (ex : Exe) (k : MsgE FV PV E) := (algKey ex).onClass (ok ex) k []
theorem clearField {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (made : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    {k : MsgE FV PV E} (field : k ∈ Exposure.select cols (p.inst E σ)) : protectedValue ex k = false := by
  have check : rules.all (ProjectionFlow.check protection cols (independent "OneSharePSK")) = true := by decide +kernel
  have inv := made.premise_invariant valid (ProjectionFlow.Safe (ok ex) cols) (by
    intro k r θ fire hr pre p hp
    exact ProjectionFlow.preserves (T := T) (ok ex) cols fire.sorted _ (List.all_eq_true.mp check r hr)
      (ProjectionFlow.independent_clear valid fire (by decide +kernel) protection "OneSharePSK") pre p hp)
    p hp
  exact congrFun (inv k field) []

theorem publicKnowledge {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {k t}
    (seen : ex.trace.actionOccursAt ⟨"K",false,[k]⟩ t) : protectedValue ex k = false := by
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(rules[72],rules[72].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have same : cls (v σ "x") = k := Option.some.inj (congrArg (fun f => f.args[0]?) eq)
  rw [← same]
  exact clearField valid fire rules[72].premises[0] (List.getElem_mem ..) (List.mem_singleton_self _)


def args : TheoryTerm → List TheoryTerm
  | .app _ xs => xs
  | _ => []
abbrev send (r : Nat) : TheoryTerm := ((R[r]?.bind fun rule => rule.conclusions[1]?).bind fun f => f.args[0]?).getD (.pub "")
abbrev vals (t : TheoryTerm) (σ : GSubst FV PV) := (args t).map fun x => cls (x.inst σ)
abbrev Made (ex : Exe) (bound r : Nat) (wanted : List (MsgE FV PV E)) :=
  ∃ τ j, j < bound ∧ Execution.Fired T ex j ((R[r]?).getD R[0]) τ ∧ vals (send r) τ = wanted

private theorem other {s : String} (notFinish : s ≠ "PSK_Finish") (notResp : s ≠ "PSK_Finish_Rsp")
    {tag : String} (allowed : tag = "PSK_Finish" ∨ tag = "PSK_Finish_Rsp") {a b : Message}
    (bad : cls (pair (lit s) a) = cls (pair (lit tag) b)) : False := by
  have same := (parts bad).1
  have eq : s = tag := by
    apply Classical.byContradiction
    intro ne
    exact ne (String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl same)))
  rcases allowed with rfl | rfl
  · exact notFinish eq
  · exact notResp eq

private def atomModel : EquationModel FV PV Bits :=
  ⟨fun _ _ => true,fun _ _ => true,fun f xs => (operation f).run xs⟩
private theorem atomOK : atomModel.Respects E := by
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
private theorem notAtom {m a b : Message} (atom : atomModel.eval m [] = true)
    (bad : cls m = cls (pair a b)) : False :=
  Bool.noConfusion (atom.symm.trans (congrFun (congrArg (atomModel.onClass atomOK) bad) []))

theorem received {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (prem : p ∈ r.premises) (t : TheoryTerm)
    (sel : t ∈ Exposure.select cols p) (site : .application (args t) ∈ (ConstructorOccurrence.encode cipher t).fields)
    {tag : String} (allowed : tag = "PSK_Finish" ∨ tag = "PSK_Finish_Rsp") {data : Message} {key}
    (form : vals t σ = [cls (pair (lit tag) data),key]) (secret : protectedValue ex key = true) :
    tag = "PSK_Finish" ∧ Made ex i 51 (vals t σ) := by
  classical
  let guard := exactArgs (vals t σ)
  have good := sound cipher (Or.inl rfl) guard
  have dirty := dirtyAt good cols sel site (σ := σ) (decide_eq_true rfl)
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := earlier cipher guard good cols valid fire p prem dirty
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4],sites[5],sites[6],sites[7],sites[8],sites[9]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (other (s := "PSK_Exchange_Resp") (by decide) (by decide) allowed (List.cons.inj ((arguments_of_hit hit).trans form)).1).elim
  · exact (other (s := "PSK_Exchange_Resp") (by decide) (by decide) allowed (List.cons.inj ((arguments_of_hit hit).trans form)).1).elim
  · have equal := (parts (List.cons.inj ((arguments_of_hit hit).trans form)).1).1
    change cls (lit "PSK_Finish") = cls (lit tag) at equal
    have same : "PSK_Finish" = tag := String.toByteArray_inj.mp (Term.pub.inj
      (TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl equal))
    exact ⟨same.symm, τ,j,lt,made,arguments_of_hit hit⟩
  · exact (other (s := "Finish_Resp") (by decide) (by decide) allowed (List.cons.inj ((arguments_of_hit hit).trans form)).1).elim
  · exact (other (s := "Key_Update") (by decide) (by decide) allowed (List.cons.inj ((arguments_of_hit hit).trans form)).1).elim
  · exact (other (s := "Key_Update") (by decide) (by decide) allowed (List.cons.inj ((arguments_of_hit hit).trans form)).1).elim
  · exact (other (s := "Encap_Key_Update") (by decide) (by decide) allowed (List.cons.inj ((arguments_of_hit hit).trans form)).1).elim
  · exact (notAtom (m := lit "END_SESSION") rfl (List.cons.inj ((arguments_of_hit hit).trans form)).1).elim
  · exact (notAtom (m := lit "END_SESSION_ACK") rfl (List.cons.inj ((arguments_of_hit hit).trans form)).1).elim
  · have eq := List.cons.inj ((arguments_of_hit hit).trans form)
    have keyEq : cls (v τ "x2") = key := (List.cons.inj eq.2).1
    have visible := clearField valid made rules[89].premises[1] (List.getElem_mem ..) (k := cls (v τ "x2")) (List.mem_singleton_self _)
    rw [keyEq] at visible
    exact Bool.noConfusion (secret.symm.trans visible)

end composition_spdm_fix.PskFinish
