import External.rhine.rhine_model.SetupMessages
import External.rhine.rhine_model.SetupSignatures

namespace RHINE_Protocol_NSDI23_Revision.SetupApproval
open Tamarin.Semantics GroundExecution SignatureChecks SetupMessages SetupSignatures
open ParentRegistration (pub fr pk)
open SignatureOccurrence (verifiedOrigin exactPublicKeyFields)

abbrev Clean (tr : Trace FV PV E) (agent : Q) (t : Rat) :=
  ∀ s, s < t → ¬ tr.actionOccursAt (row "Compromised" [agent]) s

/-- An uncompromised parent signed the delegation request checked by the logger. -/
theorem parentApproved {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr) {t σ}
    (logger : FiringAt T tr t R[17] σ) (clean : Clean tr (cls (pub σ "P")) t) :
    ∃ u, tr.actionOccursAt ((parameters σ).approved (cls (pub σ "P"))) u ∧ u < t := by
  obtain ⟨w,ρ,registered,who,key⟩ := ParentRegistration.lookup logger R[17].premises[4] (List.getElem_mem ..) rfl
    (show (R[17].premises[4].inst E σ).args = [cls (pub σ "P"),cls (msg σ "zpkP")] from rfl)
  have checked := checkedClass adm logger R[17].actions[9] (List.getElem_mem ..)
    R[17].actions[9].args[0] R[17].actions[9].args[1] (by decide +kernel) (by decide +kernel) rfl
  obtain ⟨ep,member,τ,u,lt,source,hit⟩ := verifiedOrigin logger (by decide +kernel)
    R[17].premises[0] (List.getElem_mem ..) R[17].premises[0].args[0] (List.getElem_mem ..)
    ⟨"apv",.msg⟩ (by decide +kernel) (approval σ) (msg σ "zpkP") checked
  rcases classify .approval member source (by rfl) hit with actual | rfl
  · obtain rfl := List.mem_singleton.mp actual
    have data : cls (approval τ) = cls (approval σ) := (exactPublicKeyFields hit).1
    obtain ⟨params,parent⟩ := approvedFields data
    refine ⟨u,?_,lt⟩
    rw [← params,← parent]
    exact source.action R[11].actions[7] (List.getElem_mem ..)
  · have eq : cls (pk (τ ⟨"x2",.msg⟩)) = cls (msg σ "zpkP") := (exactPublicKeyFields hit).2
    exact (ParentRegistration.signingKeyBefore adm registered source
      (fun s before event => clean s (Std.lt_trans before lt) (who ▸ event))
      (SignatureOccurrence.publicKey_injective (by decide +kernel) (eq.trans key.symm))).elim

/-- Either clean logger suffices to establish an earlier attestation for the
exact epoch, zone, child key, CA, and pair of loggers accepted by the child. -/
theorem logged {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr) {t σ}
    (child : FiringAt T tr t R[21] σ) (second : Bool)
    (clean : Clean tr (cls (pub σ (if second then "L2" else "L1"))) t) :
    ∃ u τ, u < t ∧ FiringAt T tr u R[17] τ ∧ parameters τ = parameters σ := by
  let name := if second then "L2" else "L1"
  let key := if second then "pkL2" else "pkL1"
  let sig : Var := ⟨if second then "att2" else "att1",.msg⟩
  let reg := if second then R[21].premises[4] else R[21].premises[3]
  let test := if second then R[21].actions[2] else R[21].actions[1]
  obtain ⟨tag,w,registered,made⟩ := RegisteredKeys.registered child reg (by cases second <;> decide +kernel)
    (by cases second <;> rfl) (show (reg.inst E σ).args = [cls (pub σ name),cls (msg σ key)] by cases second <;> rfl)
  have checked := checkedClass adm child test (by cases second <;> decide +kernel)
    (if second then R[21].actions[2].args[0] else R[21].actions[1].args[0])
    (.app "true" []) (by cases second <;> decide +kernel) (by decide +kernel) (by cases second <;> rfl)
  have verify : cls (.app "verify" [σ sig,attestation σ (pub σ name),msg σ key]) = cls (.app "true" []) := by
    cases second <;> exact checked
  obtain ⟨ep,member,τ,u,lt,source,hit⟩ := verifiedOrigin child (by decide +kernel) R[21].premises[1]
    (List.getElem_mem ..) R[21].premises[1].args[0] (List.getElem_mem ..) sig
    (by cases second <;> decide +kernel) (attestation σ (pub σ name)) (msg σ key) verify
  rcases classify .attestation member source (by rfl) hit with actual | rfl
  · change ep ∈ [sites[8],sites[9]] at actual
    simp only [List.mem_cons,List.not_mem_nil,or_false] at actual
    rcases actual with rfl | rfl
    · exact ⟨u,τ,lt,source,attestedFields (a := pub τ "L1") (b := pub σ name) (exactPublicKeyFields hit).1⟩
    · exact ⟨u,τ,lt,source,attestedFields (a := pub τ "L2") (b := pub σ name) (exactPublicKeyFields hit).1⟩
  · have eq : cls (pk (τ ⟨"x2",.msg⟩)) = cls (msg σ key) := (exactPublicKeyFields hit).2
    exact (RegisteredKeys.noPublicSigningKeyBefore made source
      (fun s before => clean s (Std.lt_trans before lt))
      (SignatureOccurrence.publicKey_injective (by decide +kernel) (eq.trans registered))).elim

end RHINE_Protocol_NSDI23_Revision.SetupApproval
