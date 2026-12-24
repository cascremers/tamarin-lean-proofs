import External.ssi_reference.ss_theory.helper_signature_check_implies_item_verification
import External.ssi_reference.ss_theory.helper_item_verification_implies_presentation
import External.ssi_reference.ss_theory.helper_presentation_implies_stored_credential
import External.ssi_reference.ss_theory.helper_stored_credential_implies_signed_origin

namespace Reference_SSI
open Tamarin.Semantics GroundExecution

theorem CS38_2_issuer_signature_verification_is_cryptographically_valid.proof : CS38_2_issuer_signature_verification_is_cryptographically_valid := by
  intro tr adm θ hθ v hv pid hp secured hs i hi ctype hc pkI hk verified event
  obtain ⟨started, checked, t1⟩ := helper_signature_check_implies_item_verification.proof
    tr adm θ hθ v hv pid hp secured hs i hi ctype hc pkI hk verified event
  obtain ⟨h, hh, req, hr, attrs, ha, added, included, t2⟩ := helper_item_verification_implies_presentation.proof
    tr adm θ hθ v hv pid hp secured hs i hi ctype hc started checked
  obtain ⟨iid, hiid, wallet, hw, stored, saved, t3⟩ := helper_presentation_implies_stored_credential.proof
    tr adm θ hθ pid hp h hh v hv req hr secured hs attrs ha added included
  obtain ⟨issuer, hIssuer, signingKey, hKey, origin, signed, t4⟩ := helper_stored_credential_implies_signed_origin.proof
    tr adm θ hθ iid hiid wallet hw h hh secured hs stored saved
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) Reference_SSI.deep.sig.equations
  obtain ⟨epσ, memberσ, σ, fireσ, eqσ⟩ := Theory.emitter_of_occurs adm.1 event
  change epσ ∈ [(Reference_SSI.deep.rules[37], Reference_SSI.deep.rules[37].actions[1])] at memberσ
  obtain rfl := List.mem_singleton.mp memberσ
  have argsσ := congrArg Fact.args eqσ
  change [cls (σ ⟨"v", .msg⟩), cls (σ ⟨"pid", .msg⟩), cls (.app "scred" [(.app "cred" [(σ ⟨"i", .msg⟩), (σ ⟨"h", .msg⟩), (σ ⟨"ctype", .msg⟩), (σ ⟨"pdata", .msg⟩), (σ ⟨"meta", .msg⟩)]), (σ ⟨"sig", .msg⟩)]), cls (σ ⟨"i", .msg⟩), cls (σ ⟨"ctype", .msg⟩), cls (σ ⟨"pkI", .msg⟩)] = [cls v, cls pid, cls secured, cls i, cls ctype, cls pkI] at argsσ
  simp only [List.cons.injEq, and_true] at argsσ
  obtain ⟨epτ, memberτ, τ, fireτ, eqτ⟩ := Theory.emitter_of_occurs adm.1 signed
  change epτ ∈ [(Reference_SSI.deep.rules[13], Reference_SSI.deep.rules[13].actions[3])] at memberτ
  obtain rfl := List.mem_singleton.mp memberτ
  have argsτ := congrArg Fact.args eqτ
  change [cls (.app "scred" [(.app "cred" [(τ ⟨"i", .msg⟩), (τ ⟨"h", .msg⟩), (τ ⟨"ctype", .msg⟩), (τ ⟨"pdata", .msg⟩), (τ ⟨"meta", .fresh⟩)]), (.app "sign" [(.app "cred" [(τ ⟨"i", .msg⟩), (τ ⟨"h", .msg⟩), (τ ⟨"ctype", .msg⟩), (τ ⟨"pdata", .msg⟩), (τ ⟨"meta", .fresh⟩)]), (τ ⟨"skI", .msg⟩)])]), cls (τ ⟨"i", .msg⟩), cls (τ ⟨"skI", .msg⟩)] = [cls secured, cls issuer, cls signingKey] at argsτ
  simp only [List.cons.injEq, and_true] at argsτ
  obtain ⟨_, _, receivedCred, checkedIssuer, _, checkedKey⟩ := argsσ
  obtain ⟨issuedCred, actualIssuer, actualKey⟩ := argsτ
  let decode := signingAlgebra.onClass PrivateTags.respects
  have credential := congrArg decode (issuedCred.trans receivedCred.symm)
  change ((.app "scred" [(.app "cred" [(signingAlgebra.eval (τ ⟨"i", .msg⟩)), (signingAlgebra.eval (τ ⟨"h", .msg⟩)), (signingAlgebra.eval (τ ⟨"ctype", .msg⟩)), (signingAlgebra.eval (τ ⟨"pdata", .msg⟩)), (signingAlgebra.eval (τ ⟨"meta", .fresh⟩))]), (.app "sign" [(.app "cred" [(signingAlgebra.eval (τ ⟨"i", .msg⟩)), (signingAlgebra.eval (τ ⟨"h", .msg⟩)), (signingAlgebra.eval (τ ⟨"ctype", .msg⟩)), (signingAlgebra.eval (τ ⟨"pdata", .msg⟩)), (signingAlgebra.eval (τ ⟨"meta", .fresh⟩))]), (signingAlgebra.eval (τ ⟨"skI", .msg⟩))])]) : Message) = (.app "scred" [(.app "cred" [(signingAlgebra.eval (σ ⟨"i", .msg⟩)), (signingAlgebra.eval (σ ⟨"h", .msg⟩)), (signingAlgebra.eval (σ ⟨"ctype", .msg⟩)), (signingAlgebra.eval (σ ⟨"pdata", .msg⟩)), (signingAlgebra.eval (σ ⟨"meta", .msg⟩))]), (signingAlgebra.eval (σ ⟨"sig", .msg⟩))]) at credential
  have parts := (Term.app.inj credential).2
  simp only [List.cons.injEq, and_true] at parts
  have payloads := (Term.app.inj parts.1).2
  simp only [List.cons.injEq, and_true] at payloads
  have equalIssuer := PrivateTags.class_eq payloads.1
  have sameIssuer : cls issuer = cls i := actualIssuer.symm.trans (equalIssuer.trans checkedIssuer)
  have check := fireσ.together Reference_SSI.deep.rules[37].actions[0] (.head _)
  have equality := adm.2 Equality.deep (List.getElem_mem (l := Reference_SSI.deep.restrictions) (n := 0) (by decide)) θ hθ
  have good := equality (.app "verify" [(σ ⟨"sig", .msg⟩), (.app "cred" [(σ ⟨"i", .msg⟩), (σ ⟨"h", .msg⟩), (σ ⟨"ctype", .msg⟩), (σ ⟨"pdata", .msg⟩), (σ ⟨"meta", .msg⟩)]), (σ ⟨"pkI", .msg⟩)]) (Reference_SSI.deep.built_term (by intro h; contradiction) fireσ.sorted (.app "verify" [(.var ⟨"sig", .msg⟩), (.app "cred" [(.var ⟨"i", .msg⟩), (.var ⟨"h", .msg⟩), (.var ⟨"ctype", .msg⟩), (.var ⟨"pdata", .msg⟩), (.var ⟨"meta", .msg⟩)]), (.var ⟨"pkI", .msg⟩)]) (by decide))
    (.app "true" []) (Reference_SSI.deep.built_term (by intro h; contradiction) fireσ.sorted (.app "true" []) (by decide)) verified check
  have normalized := congrArg decode (Msg.cls_eq_iff.mpr good)
  change signingApp "verify" [(signingAlgebra.eval (σ ⟨"sig", .msg⟩)), (.app "cred" [(signingAlgebra.eval (σ ⟨"i", .msg⟩)), (signingAlgebra.eval (σ ⟨"h", .msg⟩)), (signingAlgebra.eval (σ ⟨"ctype", .msg⟩)), (signingAlgebra.eval (σ ⟨"pdata", .msg⟩)), (signingAlgebra.eval (σ ⟨"meta", .msg⟩))]), signingAlgebra.eval (σ ⟨"pkI", .msg⟩)] = .app "true" [] at normalized
  obtain ⟨k, sigShape, pkShape⟩ := signingApp_verified _ _ _ normalized
  have signature := (Term.app.inj (parts.2.trans sigShape)).2
  simp only [List.cons.injEq, and_true] at signature
  rw [← signature.2] at pkShape
  have keyEq : cls (σ ⟨"pkI", .msg⟩) = cls (.app "pk" [τ ⟨"skI", .msg⟩]) := PrivateTags.class_eq pkShape
  refine ⟨signingKey, hKey, origin, ?_, Std.lt_trans t4 (Std.lt_trans t3 (Std.lt_trans t2 t1)), ?_⟩
  · change tr.actionOccursAt ⟨"SignedCredentialOrigin", false, [cls secured, cls i, cls signingKey]⟩ origin
    change tr.actionOccursAt ⟨"SignedCredentialOrigin", false, [cls secured, cls issuer, cls signingKey]⟩ origin at signed
    rwa [← sameIssuer]
  · apply Msg.cls_eq_iff.mp
    change cls pkI = cls (.app "pk" [signingKey])
    rw [← checkedKey, keyEq]
    simp only [cls, Msg.cls_app, List.map_cons, List.map_nil] at actualKey ⊢
    rw [actualKey]

#tamarin_check_axioms CS38_2_issuer_signature_verification_is_cryptographically_valid.proof
end Reference_SSI
