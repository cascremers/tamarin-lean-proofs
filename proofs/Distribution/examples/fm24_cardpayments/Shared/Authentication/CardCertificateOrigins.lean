import Distribution.examples.fm24_cardpayments.Shared.Authentication.CardLocalCredentials
import TamarinDyLean.ProtocolProofs.VerifiedSignature
import TamarinDyLean.ProtocolProofs.SignatureExecution

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev pk (x : M) : M := .app "pk" [x]

private theorem unaryOK (f : String) (kind : f = "pk" ∨ f = "h") (g : ConstructorOccurrence.Guard E) : (ConstructorOccurrence.model f g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [ConstructorOccurrence.payload,ConstructorOccurrence.payload]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14],E[15]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rcases kind with rfl | rfl
    all_goals first
      | rfl
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

theorem pkInjective {x y : M} (h : cls (pk x) = cls (pk y)) : cls x = cls y :=
  (List.cons.inj (ConstructorOccurrence.application_fields "pk" [x] [y] (unaryOK _ (Or.inl rfl) _) h)).1

theorem hashInjective {x y : M} (h : cls (.app "h" [x]) = cls (.app "h" [y])) : cls x = cls y :=
  (List.cons.inj (ConstructorOccurrence.application_fields "h" [x] [y] (unaryOK _ (Or.inr rfl) _) h)).1

private def certificateFields (t : TheoryTerm) :=
  ((SignatureOccurrence.encode t).fields.filterMap fun
    | .signature m k => some (m,k)
    | _ => none).getD 0 (.pub "",.pub "")

abbrev caCert := certificateFields R[4].conclusions[1].args[1]
abbrev issuerCert := certificateFields R[5].conclusions[1].args[1]
abbrev cardCert := certificateFields R[13].conclusions[2].args[1]
private abbrev signApp := certificateFields R[47].conclusions[0].args[0]

private theorem signedMatch {message key : M} {σ : GS} {m k : TheoryTerm}
    (hit : SignatureOccurrence.value (SignatureOccurrence.byPublicKey (SignatureOccurrence.exactPair (cls message) (cls (pk key))))
      σ (.signature m k) ≠ Exposure.clear) : cls (m.inst σ) = cls message ∧ cls (k.inst σ) = cls key := by
  classical
  by_cases same : cls (m.inst σ) = cls message ∧ MsgE.applySym "pk" [cls (k.inst σ)] = cls (pk key)
  · exact ⟨same.1,pkInjective ((Msg.cls_app ..).trans same.2)⟩
  · exact (hit (by funext p; simpa only [SignatureOccurrence.value,SignatureOccurrence.byPublicKey,
      SignatureOccurrence.exactPair,Exposure.clear,decide_eq_false_iff_not] using same)).elim

/-- Certificate verification attributes the signed contents to a concrete
issuance rule whenever the verification key belongs to an uncompromised party. -/
theorem certifiedOrigin {ex i r σ principal} (valid : Valid ex) (fire : Fire ex i r σ) (key message : M)
    (owner : Credential ex principal (cls key)) (quiet : ¬ Seen ex "Compromise" [principal])
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (t : TheoryTerm) (arg : t ∈ p.args) (v : Var)
    (visible : .variable v ∈ (SignatureOccurrence.encode t).fields)
    (checked : cls (.app "verify" [σ v,message,pk key]) = cls (.app "true" [])) :
    ∃ ep ∈ ([(R[4],caCert),(R[5],issuerCert),(R[13],cardCert)] : List (Rule × TheoryTerm × TheoryTerm)),
      ∃ j τ, Fire ex j ep.1 τ ∧ cls (ep.2.1.inst τ) = cls message ∧ cls (ep.2.2.inst τ) = cls key := by
  classical
  let g := SignatureOccurrence.exactPair (cls message) (cls (pk key))
  let mark := SignatureOccurrence.byPublicKey g
  let ok := SignatureOccurrence.respects mark (E := E) (by decide +kernel)
  have matched := SignatureOccurrence.marked_of_verified g (E := E) (by decide +kernel) _ _ _ checked (by simp [g,SignatureOccurrence.exactPair])
  have dirty : ¬ SignatureOccurrence.Clean mark ok (p.inst E σ) := by
    intro clean
    have field := congrFun (SignatureOccurrence.visible_clear ok σ arg visible clean) []
    exact Bool.noConfusion (matched.symm.trans field)
  obtain ⟨ep,found,τ,j,_,made,hit⟩ := SignatureOccurrence.earlierIn mark ok valid fire p mem dirty
  change ep ∈ [(R[4],.signature caCert.1 caCert.2),(R[5],.signature issuerCert.1 issuerCert.2),
    (R[13],.signature cardCert.1 cardCert.2),(R[47],.signature signApp.1 signApp.2)] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl | rfl
  · exact ⟨_,.head _,j,τ,made,signedMatch hit⟩
  · exact ⟨_,.tail _ (.head _),j,τ,made,signedMatch hit⟩
  · exact ⟨_,.tail _ (.tail _ (.head _)),j,τ,made,signedMatch hit⟩
  · exact (owner.hidden valid quiet made R[47].premises[1] (List.getElem_mem ..) rfl (congrArg some (signedMatch hit).2)).elim

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
