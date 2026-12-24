import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyCredentialAllocation

namespace TPM_DAA_JoinCertify_with_fix_noBSN.CredentialPrivacy
open Tamarin.Semantics Unforgeable JoinSecurity
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

/-- Only the first activation command can contribute a wrapping key to the public
join response. The second activation returns its key to a different host state. -/
def channel (s : Secrets) (m : M) : Prop :=
  if endTag m == "TPM2_ActivateCredentials".toUTF8 then Safe s (lhs (rhs (rhs (rhs (rhs m)))))
  else if endTag m == "ret_TPM2_ActivateCredentials".toUTF8 then Safe s (lhs m)
  else if endTag m == "returnDAAKey".toUTF8 then Safe s (lhs (rhs m))
  else True

def invariant (s : Secrets) (name : String) (xs : List M) :=
  let v := pos xs
  match name with
  | "In" | "Out" | "K" => Safe s (v 0)
  | "Sec" | "In_S" | "Out_S" => channel s (v 2)
  | "Ltk" => v 0 = lit "Issuer"
  | "Host_CurlyK1" => Safe s (v 3)
  | "TPM_AES_Key" => Safe s (v 1)
  | "TPM_DAA_SK" => Safe s (v 2)
  | "TPM_Generic_DAA_SK" => Safe s (lhs (rhs (v 1)))
  | "Host_Org_Creds" => Safe s (credential (v 3) (v 4) (v 5) (v 6)) ∨ v 2 = ek (.fresh s.endorsement)
  | "Host_Rnd_Creds" => Safe s (pair (v 3) (credential (v 4) (v 5) (v 6) (v 7)))
  | "Host_State_08" | "Host_State_09" => Safe s (credential (v 4) (v 5) (v 6) (v 7))
  | "Host_State_10" => Safe s (credential (v 8) (v 9) (v 10) (v 11))
  | _ => True

abbrev Good (s : Secrets) (p : GFact FV PV E) := invariant s p.name (p.args.map view)
abbrev Step (H : Session) (r : Rule) := ∀ {i σ}, Fire H.ex i r σ →
  (∀ p ∈ r.premises, Good H.s (p.inst E σ)) → ∀ q ∈ r.conclusions ++ r.actions, Good H.s (q.inst E σ)

/-- The three envelopes in the issuance rule use the selected endorsement key,
activation seed and wrapping key, respectively. All other issuances use new atoms. -/
theorem issuance (H : Session) {i σ} (f : Fire H.ex i R[24] σ) :
    Good H.s (R[24].conclusions[0].inst E σ) := by
  by_cases time : i = H.issuedAt
  · obtain ⟨_,es,ekey,ep,_⟩ := sameIssue H f time
    exact ⟨trivial,trivial,Or.inl (Or.inr ⟨_,_,congrArg (fun x => derived x _ _) (es.trans H.sAtom)⟩),
      Or.inl (congrArg ek (ep.trans H.seed)),Or.inl (Or.inl (congrArg curly (ekey.trans H.kAtom))),trivial⟩
  · have device := distinctRules (H := H.toRun) f H.registered (by decide +kernel)
    have r := allocatedApart (H := H) f (x := "r") (by decide +kernel) time device
    have seed := allocatedApart (H := H) f (x := "s_2") (by decide +kernel) time device
    have key := allocatedApart (H := H) f (x := "K_2") (by decide +kernel) time device
    exact ⟨trivial,trivial,Or.inr key.2.2.1,Or.inr (freshSafe (H := H) f "s_2" seed),
      Or.inr ⟨fun _ => r.1,fun h => by contradiction,trivial,fun h => by contradiction,trivial,trivial⟩,trivial⟩

end
end TPM_DAA_JoinCertify_with_fix_noBSN.CredentialPrivacy
