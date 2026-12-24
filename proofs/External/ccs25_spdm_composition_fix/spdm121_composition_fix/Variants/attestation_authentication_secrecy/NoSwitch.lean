import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.IoptionsTranscriptType
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Options
import TamarinDyLean.ProtocolProofs.LinearStages
import TamarinDyLean.ProtocolProofs.TupleTags
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.FreeMessages

namespace composition_spdm_fix.NoSwitch
open Tamarin.Semantics GroundExecution TupleTags Options
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

private theorem fits (tag : Tag) (f : Fact TheoryTerm) (σ : GSubst FV PV)
    (held : tag.holds (f.inst E σ).args) : tag.fits f = true := by
  refine tag.fits_of_holds (by decide +kernel) (by decide +kernel) ?_ f σ held
  intro a b eq
  exact String.toByteArray_inj.mp (Term.pub.inj
    (TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl eq))

def start : Tag := ⟨14,[],"START_KE"⟩
def afterKE : Tag := ⟨14,[],"AFTER_KE"⟩
def psk : Tag := ⟨15,[],"TRUE"⟩

/-- Only spawning a responder session produces a START_KE state. Its use is
linear, and its session id is drawn from a fresh allocation. -/
theorem single {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (sid : MsgE FV PV E) :
    LinearStages.Single ex "KeyExchangeResp" (fun xs => xs[0]? = some sid ∧ start.holds xs) := by
  apply LinearStages.transfer valid (LinearStages.fresh valid (by decide +kernel) sid)
  intro ep he i σ _ fields
  have candidate : ep ∈ (T.producers "KeyExchangeResp").filter (fun p => start.fits p.2) :=
    List.mem_filter.mpr ⟨he,fits start _ σ fields.2⟩
  change ep ∈ [(R[30],R[30].conclusions[1])] at candidate
  obtain rfl := List.mem_singleton.mp candidate
  refine ⟨by decide +kernel,R[30].premises[1],List.getElem_mem ..,rfl,rfl,?_⟩
  exact congrArg (fun s => [s]) (Option.some.inj fields.1)

private theorem checkedMode {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr)
    {t σ} (fire : FiringAt T tr t R[52] σ) :
    cls (σ ⟨"use_psk",.msg⟩) = cls (.pub "TRUE".toUTF8) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have eq := adm.2 equality.deep (List.getElem_mem (l := T.restrictions) (n := 9) (by decide)) θ b.sorted
  exact Msg.cls_eq_iff.mpr (eq _ (fire.sorted ⟨"use_psk",.msg⟩) _ (.pub _) t
    (fire.action R[52].actions[13] (List.getElem_mem ..)))

/-- The extra mode check forces an accepting PSK finish back to a PSK response.
It would have to consume the same linear state as the certificate response. -/
theorem incompatible {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr)
    {sid tid oid peer secret : MsgE FV PV E} {t u : Rat}
    (cert : tr.actionOccursAt (row "RespKeyExchangeCert" [sid,tid,oid,peer,secret]) t)
    (finish : tr.actionOccursAt (row "RespAcceptPSKFinish" [sid,tid,oid,peer,secret]) u) : False := by
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,left,_,a⟩ := Execution.fired_of_action valid cert
  change ep ∈ [(R[32],R[32].actions[7])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,τ,j,right,_,b⟩ := Execution.fired_of_action valid finish
  change ep ∈ [(R[52],R[52].actions[14])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,υ,k,_,prior,eq⟩ := right.origin valid R[52].premises[0] (List.getElem_mem ..)
  have mode := checkedMode adm (right.firingAt valid)
  have phase : afterKE.holds (ep.2.inst E υ).args := by rw [eq]; rfl
  have flag : psk.holds (ep.2.inst E υ).args := by rw [eq]; exact congrArg some mode
  have candidate : ep ∈ (T.producers "KeyExchangeResp").filter
      (fun p => afterKE.fits p.2 && psk.fits p.2) :=
    List.mem_filter.mpr ⟨he,Bool.and_eq_true_iff.mpr ⟨fits afterKE _ υ phase,fits psk _ υ flag⟩⟩
  change ep ∈ [(R[49],R[49].conclusions[0])] at candidate
  obtain rfl := List.mem_singleton.mp candidate
  let field := fun f : GFact FV PV E => f.args[0]?
  obtain rfl : i = k := LinearStages.unique (single valid sid) left prior
    (p := R[32].premises[0]) (q := R[49].premises[0]) (List.getElem_mem ..) (List.getElem_mem ..)
    rfl rfl rfl rfl ⟨congrArg field a,rfl⟩ ⟨(congrArg field eq).trans (congrArg field b),rfl⟩
  have collision := congrArg (fun g : GroundRuleInstance FV PV E => g.actions.length)
    (left.same.symm.trans prior.same)
  exact (by decide : (9 : Nat) ≠ 6) collision

theorem Attack_Session_Mode_Switch.refutation : ¬ composition_spdm_fix.Attack_Session_Mode_Switch := by
  rintro ⟨tr,adm,claim⟩
  let b : GroundBindings T.sig := {}
  obtain ⟨sid,_,tid,_,oid,_,peer,_,secret,_,t,u,cert,finish,_⟩ :=
    claim ⟨b.subst,fun _ => 0⟩ b.sorted
  exact incompatible adm cert finish

theorem Attack_Responder_Requester_Mode_Switch.refutation :
    ¬ composition_spdm_fix.Attack_Responder_Requester_Mode_Switch := by
  rintro ⟨tr,adm,claim⟩
  let b : GroundBindings T.sig := {}
  obtain ⟨sidI,_,sid,_,tidI,_,tid,_,oid,_,peer,_,secret,_,i,i1,i2,i3,t,u,_,_,cert,_,_,finish,_⟩ :=
    claim ⟨b.subst,fun _ => 0⟩ b.sorted
  exact incompatible adm cert finish

#tamarin_check_axioms Attack_Session_Mode_Switch.refutation
#tamarin_check_axioms Attack_Responder_Requester_Mode_Switch.refutation
end composition_spdm_fix.NoSwitch
