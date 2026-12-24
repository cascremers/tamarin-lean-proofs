import External._5g_eap_tls.pk_ausf_source.PrekeySecrecy
import TamarinDyLean.ProtocolProofs.ConstructorFields

namespace «5G_EAP_TLS».FinishedMessages
open Tamarin.Semantics ConstructorOccurrence Exposure «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
/-- Session-secret slots are private. Tracking the other fields suffices to
follow Finished messages forwarded across the public and protected channels. -/
def columns : Columns := (rules.flatMap (fun r => r.premises ++ r.conclusions)).map fun p =>
  (p.name,(List.range p.args.length).filter fun n =>
    !(["St_3_UE","St_4_UE","St_5_UE"].contains p.name && n == 14 ||
      ["St_4_AUSF","St_5_AUSF"].contains p.name && n == 13))

theorem sound (sym : String) (used : sym ∈ ["PRF","hash","KDF"]) (guard : Guard E) :
    (model sym guard).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · have basis : ∀ a ∈ E, a ∈ SealedMessages.equations := by decide +kernel
    have mem := basis e he
    simp only [SealedMessages.equations,Signature.pairing,Signature.asymmetricEncryption,Signature.signing,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> rcases mem with rfl | rfl | rfl | rfl <;> rfl

abbrev operands (t : TheoryTerm) := match t with | .app _ xs => xs | _ => []
abbrev fields (t : TheoryTerm) (σ : GSubst FV PV) := (operands t).map fun x => cls (x.inst σ)
abbrev incoming := R[26].premises[1].args[0]
abbrev outgoing := R[24].actions[5].args[0]
private abbrev sites := obligations "PRF" columns rules

/-- A handset accepting server Finished with a protected session key received a
PRF computed by the AUSF. The client Finished label excludes both handset sites. -/
theorem serverFinished {ex : Exe} (C : Prekey.Context ex) (adm : T.IsAdmissibleTrace ex.trace) {i σ}
    (recv : Execution.Fired T ex i R[26] σ) (hidden : C.HiddenUntil i)
    (secret : C.term (v σ "Ksession") = .secret) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[24] τ ∧ fields outgoing τ = fields incoming σ := by
  classical
  let want := fields incoming σ
  let guard := exactArgs want
  have ok := sound "PRF" (by decide) guard
  have dirty := dirtyAt ok columns (p := R[26].premises[1]) (t := incoming) (σ := σ) (by decide +kernel)
    (args := operands incoming) (by decide +kernel) (decide_eq_true rfl)
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := earlier "PRF" guard ok columns C.valid recv R[26].premises[1] (List.getElem_mem ..) dirty
  change ep ∈ [sites[0],sites[1],sites[2],sites[3]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · have eq : cls (lit "client_finished") = cls (lit "server_finished") := Option.some.inj (col (arguments_of_hit hit) 1)
    exact (by have := litInj _ _ eq; contradiction)
  · exact ⟨j,τ,lt,made,arguments_of_hit hit⟩
  · have eq : cls (lit "client_finished") = cls (lit "server_finished") := Option.some.inj (col (arguments_of_hit hit) 1)
    exact (by have := litInj _ _ eq; contradiction)
  · have key : cls (v τ "x1") = cls (v σ "Ksession") := Option.some.inj (col (arguments_of_hit hit) 0)
    have clear := Prekey.premisePublic C adm hidden made (Nat.le_of_lt lt) rules[44].premises[0] (List.getElem_mem ..) rfl
      (x := v σ "Ksession") (congrArg (fun x : Channel.Q => [x]) key)
    rw [secret] at clear
    exact clear.elim

end «5G_EAP_TLS».FinishedMessages
