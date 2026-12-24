import External.rhine.rhine_model.UpdateAttestation
import External.rhine.rhine_model.PublicationEpoch
import External.rhine.rhine_model.RegisteredKeys
import TamarinDyLean.ProtocolProofs.VerifiedSignature
import TamarinDyLean.ProtocolProofs.PublicKeyFields

namespace RHINE_Protocol_NSDI23_Revision.UpdateConfirmation
open Tamarin.Semantics GroundExecution SignatureChecks
open SignatureOccurrence (Site byPublicKey)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

private def confirmation : Message → Bool
  | .app _ [.pub label,_] => label == "LogCfmUpdate".toUTF8 || label == "LogAttestUpdate".toUTF8
  | _ => false

private noncomputable def target (key : Q) : SignatureOccurrence.Marker E := by
  classical
  exact fun m k => confirmation (model.onClass respects m) && decide (k = key)

private theorem selected {m k : TheoryTerm} {key : Q} {σ : GSubst FV PV}
    (hit : SignatureOccurrence.value (byPublicKey (target key)) σ (.signature m k) ≠ Exposure.clear) :
    confirmation (model.eval (m.inst σ)) = true ∧ cls (.app "pk" [k.inst σ]) = key := by
  classical
  have yes : target key (cls (m.inst σ)) (MsgE.applySym "pk" [cls (k.inst σ)]) = true := by
    cases h : target key (cls (m.inst σ)) (MsgE.applySym "pk" [cls (k.inst σ)]) with
    | true => rfl
    | false => exact (hit (by funext p; exact h)).elim
  rw [← show cls (.app "pk" [k.inst σ]) = MsgE.applySym "pk" [cls (k.inst σ)] from Msg.cls_app ..] at yes
  change confirmation (model.onClass respects (cls (m.inst σ))) = true ∧ _
  exact (by simpa only [target,Bool.and_eq_true,decide_eq_true_eq] using yes)

private abbrev sites := SignatureOccurrence.obligations RegisteredKeys.rules

private theorem noSite {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr)
    {ep tag agent u t σ} (clean : ∀ s, s < t → ¬ tr.actionOccursAt (row "Compromised" [agent]) s)
    (made : tr.actionOccursAt (row "KeyGen" [agent,cls (.fresh tag)]) u)
    (member : ep ∈ sites) (fire : FiringAt T tr t ep.1 σ)
    (hit : SignatureOccurrence.value (byPublicKey (target (cls (.app "pk" [.fresh tag])))) σ ep.2 ≠ Exposure.clear) : False := by
  change ep ∈ [sites[0], sites[1], sites[2], sites[3], sites[4], sites[5], sites[6], sites[7], sites[8], sites[9], sites[10], sites[11], sites[12], sites[13], sites[14], sites[15], sites[16], sites[17], sites[18], sites[19], sites[20], sites[21], sites[22], sites[23], sites[24], sites[25], sites[26], sites[27], sites[28]] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Bool.noConfusion (show false = true from (selected hit).1)
    | exact noUpdateConfirmation adm fire
    | exact noUpdateAttestation adm fire
    | exact RegisteredKeys.noPublicSigningKeyBefore made fire clean
        (SignatureOccurrence.publicKey_injective (by decide +kernel) (selected hit).2)
    | have tagOk := (selected hit).1
      obtain ⟨a,epoch⟩ := publicationEpoch fire
      change confirmation (.app "pair" [model.eval (σ ⟨"epoch",.msg⟩),_]) = true at tagOk
      rw [epoch] at tagOk
      contradiction

private def children : TheoryTerm → List TheoryTerm | .app _ xs => xs | _ => []

/-- Acceptance requires earlier compromise of each designated logger. The first
logger confirms the update and the second attests its delegation summary. -/
theorem loggerCompromised {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr)
    {t σ} (fire : FiringAt T tr t R[32] σ) (second : Bool) :
    ∃ s, tr.actionOccursAt (row "Compromised" [cls (σ ⟨if second then "L2" else "L1",.pub⟩)]) s ∧ s < t := by
  apply Classical.byContradiction
  intro clean
  let logger : Var := ⟨if second then "L2" else "L1",.pub⟩
  let pk : Var := ⟨if second then "pkL2" else "pkL1",.msg⟩
  let sig : Var := ⟨if second then "att2" else "lcfm_sig",.msg⟩
  let reg := if second then R[32].premises[4] else R[32].premises[3]
  let test := if second then R[32].actions[2] else R[32].actions[3]
  let data := if second then (children R[32].actions[2].args[0])[1] else (children R[32].actions[3].args[0])[1]
  obtain ⟨tag,u,key,made⟩ := RegisteredKeys.registered fire reg (by cases second <;> decide +kernel)
    (by cases second <;> rfl) (show (reg.inst E σ).args = [cls (σ logger),cls (σ pk)] by cases second <;> rfl)
  let guard := target (cls (.app "pk" [.fresh tag]))
  let mark := byPublicKey guard
  have eq := checkedClass adm fire test (by cases second <;> decide +kernel)
    (.app "verify" [.var sig,data,.var pk]) (.app "true" [])
    (by cases second <;> decide +kernel) (by decide +kernel) (by cases second <;> rfl)
  have hit := SignatureOccurrence.marked_of_verified guard (by decide +kernel)
    (σ sig) (data.inst σ) (σ pk) eq (by
      classical
      have tagOk : confirmation (model.eval (data.inst σ)) = true := by cases second <;> rfl
      change confirmation (model.eval (data.inst σ)) && decide (cls (σ pk) = cls (.app "pk" [.fresh tag])) = true
      simp [tagOk,key])
  have ok := SignatureOccurrence.respects mark (by decide +kernel)
  obtain ⟨ep,hm,τ,v,before,prior,source⟩ := SignatureOccurrence.earlier mark ok fire R[32].premises[1]
    (List.getElem_mem ..) (by
      intro safe
      have cl := SignatureOccurrence.visible_clear ok σ (p := R[32].premises[1])
        (t := R[32].premises[1].args[0]) (s := .variable sig)
        (List.getElem_mem ..) (by cases second <;> decide +kernel) safe
      exact Bool.noConfusion ((congrFun cl []).symm.trans hit))
  exact noSite adm (fun s lt event => clean ⟨s,event,Std.lt_trans lt before⟩) made hm prior source

theorem noAcceptance {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr) (clean : RegisteredKeys.Uncompromised tr)
    {t σ} (fire : FiringAt T tr t R[32] σ) : False := by
  obtain ⟨s,compromised,_⟩ := loggerCompromised adm fire false
  obtain ⟨a,publicName⟩ := fire.sorted ⟨"L1",.pub⟩
  change σ ⟨"L1",.pub⟩ = .pub a at publicName
  change tr.actionOccursAt (row "Compromised" [cls (σ ⟨"L1",.pub⟩)]) s at compromised
  rw [publicName] at compromised
  exact clean _ (.pub a) s compromised

end RHINE_Protocol_NSDI23_Revision.UpdateConfirmation
