import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyChallengePreservation
import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyCredentialPreservation

namespace TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
open Tamarin.Semantics Unforgeable
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev issuerV (σ : GS) : M := .app "H_n_2" [X σ "n_J_1",X σ "p_tpm_1"]
abbrev issuerHeader (σ : GS) := pair (.app "PkX" [F σ "x",lit "P2"])
  (pair (.app "PkY" [F σ "y",lit "P2"]) (pair (.app "curlyK" [X σ "K_1"]) (ek (X σ "TPM_EK_Seed"))))
abbrev joinCheck (j v q : M) : M := .app "calcE" [.app "minus" [point j,mul v q]]
abbrev joinDigest (n q e str : M) : M := .app "H_n_2" [n,.app "H_k_1" [.app "H_k_4" [lit "P1",q,e,str]]]

theorem issuerCheck (H : Run) {i σ} (fire : Fire H.ex i R[24] σ) :
    X σ "f_1" = X σ "f" ∧ ∃ e, X σ "v_1" = joinDigest (nonce (X σ "n_J")) (point (X σ "f")) e (issuerHeader σ) := by
  let body := joinCheck (response (X σ "r_cv") (X σ "v_1") (X σ "f_1")) (issuerV σ) (point (X σ "f"))
  have h := equation H fire R[24].actions[1].args[0] R[24].actions[1].args[1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change issuerV σ = joinDigest (nonce (X σ "n_J")) (point (X σ "f")) (rewriteRoot E[4] body) (issuerHeader σ) at h
  unfold rewriteRoot at h
  split at h
  · rename_i matched
    let θ := matched.choose
    let inside := fun m : M => lhs (lhs (lhs m))
    let outer := fun m : M => rhs (lhs m)
    have f1 : X σ "f_1" = θ 5 := congrArg (fun m => scalarF (inside m)) matched.choose_spec
    have target : X σ "f" = θ 5 := congrArg (fun m => lhs (rhs (outer m))) matched.choose_spec
    have eq : X σ "v_1" = lhs (outer (E[4].lhs.inst θ)) := congrArg (fun m => scalarH (inside m)) matched.choose_spec
    have value : issuerV σ = lhs (outer (E[4].lhs.inst θ)) := congrArg (fun m => lhs (outer m)) matched.choose_spec
    exact ⟨f1.trans target.symm,_,(eq.trans value.symm).trans h⟩
  · have bigger := congrArg sizeOf h
    simp only [body,joinCheck,joinDigest,mul,point,Term.app.sizeOf_spec,List.cons.sizeOf_spec] at bigger
    omega

theorem peerOfIssuer (ctx : Context) {i σ} (fire : Fire ctx.ex i R[24] σ) (target : X σ "f" = secret ctx)
    (registered : Device ctx.ex (tpm ctx) (pke ctx)) : ek (X σ "TPM_EK_Seed") = pke ctx := by
  obtain ⟨key,e,signed⟩ := issuerCheck (runOf ctx) fire
  have data := fire.premise_invariant ctx.valid (HasChallenge ctx)
    (fun f mem => challengePreserves ctx mem f) R[24].premises[0] (.head _)
  have guarded : ChallengeSafe ctx (response (X σ "r_cv") (X σ "v_1") (X σ "f_1")) := data.2.2.2.1
  have dev := guarded (key.trans target) _ _ _ _ _ signed
  exact oneEndorsement (H := runOf ctx) dev registered

abbrev Excused (ex : Exe) (i : Rat) := ∃ event : M, Built event ∧ ∃ owner : M, Built owner ∧ ∃ j,
  Act ex "KeyReveal" [event,owner] j ∧ Act ex "Honest" [owner] i

abbrev Agreement (H : Run) (i : Nat) (σ : GS) :=
  ∃ j τ, j < i ∧ Fire H.ex j R[24] τ ∧ ek (X τ "TPM_EK_Seed") = ek (F σ "TPM_EK_Seed") ∧
    credential (issuedA τ) (issuedB τ) (issuedC τ) (issuedD τ) = item σ

theorem joinAgreement (H : Run) {i σ} (fire : Fire H.ex i R[27] σ) :
    Agreement H i σ ∨ Excused H.ex (tick i) := by
  classical
  by_cases exception : Excused H.ex (tick i)
  · exact .inr exception
  left
  let J := { H with deadline := i }
  have hidden : ∀ t, ¬ Act J.ex "KeyReveal" [lit "Issuer_KeyReveal",lit "Issuer"] t := by
    intro t reveal
    exact exception ⟨_,.pub _,_,.pub _,t,reveal,(fire.firingAt H.valid).action R[27].actions[11] (List.getElem_mem ..)⟩
  obtain ⟨j,τ,prior,issued,key,cred⟩ := originalCredentials ⟨J,hidden⟩ fire (Nat.le_refl i)
  obtain ⟨device,a,π,made,ps,pk,scalar⟩ := platformPremises H fire R[27].premises[2] (List.getElem_mem ..)
  have built : (ek (F π "TPM_EK_Seed")).Built deep.sig := by
    obtain ⟨v,h⟩ := made.sorted ⟨"TPM_EK_Seed",.fresh⟩
    unfold F Fr; rw [h]; exact ok1 _ rfl (ok1 _ rfl (.fresh _))
  have secure : ∀ t, ¬ Act H.ex "KeyReveal" [lit "TPM_DAAReveal_pke",ek (F π "TPM_EK_Seed")] t := by
    intro t reveal
    have honest := (fire.firingAt H.valid).action R[27].actions[10] (List.getElem_mem ..)
    change H.ex.trace.actionOccursAt ⟨"Honest",false,[Q (ek (Fr σ "TPM_EK_Seed"))]⟩ (tick i) at honest
    apply exception
    refine ⟨_,.pub _,_,built,t,reveal,?_⟩
    change H.ex.trace.actionOccursAt ⟨"Honest",false,[Q (ek (F π "TPM_EK_Seed"))]⟩ (tick i)
    rw [show ek (F π "TPM_EK_Seed") = ek (F σ "TPM_EK_Seed") from pk]
    exact (classNorm (ek (Fr σ "TPM_EK_Seed"))) ▸ honest
  let ctx : Context := ⟨H.ex,H.valid,H.adm,H.θ,H.sorted,a,π,made,secure⟩
  have reg : Device ctx.ex (tpm ctx) (pke ctx) := by
    change Device H.ex (P π "PS") (ek (F π "TPM_EK_Seed"))
    rw [show P π "PS" = P σ "PS" from ps,show ek (F π "TPM_EK_Seed") = ek (F σ "TPM_EK_Seed") from pk]
    exact device
  have ekEq := peerOfIssuer ctx issued (key.trans scalar.symm) reg
  exact ⟨j,τ,prior,issued,ekEq.trans pk,cred⟩

end
end TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
