import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyCredentialPrivacy

namespace TPM_DAA_JoinCertify_with_fix_noBSN.CredentialPrivacy
open Tamarin.Semantics Unforgeable JoinSecurity
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev slot (s : String) : Fact TheoryTerm := ⟨"Fr",false,[.var ⟨s,.fresh⟩]⟩

theorem allocationTime {H : Run} {i j r r' σ τ x y} (f : Fire H.ex i r σ) (g : Fire H.ex j r' τ)
    (hx : slot x ∈ r.premises) (hy : slot y ∈ r'.premises) (eq : F σ x = F τ y) : i = j :=
  f.sameAllocationTime g H.valid clean ((classNorm _).symm.trans ((congrArg Q eq).trans (classNorm _)))
    (List.mem_map_of_mem (f := Fact.inst E σ) hx) (List.mem_map_of_mem (f := Fact.inst E τ) hy)

theorem allocatedApart {H : Session} {i r σ x} (f : Fire H.ex i r σ) (hx : slot x ∈ r.premises)
    (issuer : i ≠ H.issuedAt) (device : i ≠ H.deviceAt) : Separate H.s (F σ x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro eq; exact issuer (allocationTime (H := H.toRun) f H.issued hx (by decide +kernel) (eq.trans H.rAtom.symm))
  · intro eq; exact issuer (allocationTime (H := H.toRun) f H.issued hx (by decide +kernel) (eq.trans H.sAtom.symm))
  · intro eq; exact issuer (allocationTime (H := H.toRun) f H.issued hx (by decide +kernel) (eq.trans H.kAtom.symm))
  · intro eq; exact device (allocationTime (H := H.toRun) f H.registered hx (by decide +kernel) (eq.trans H.ekAtom.symm))

theorem distinctRules {H : Run} {i j r r' σ τ} (f : Fire H.ex i r σ) (g : Fire H.ex j r' τ)
    (tag : r.actions.map Fact.name ≠ r'.actions.map Fact.name) : i ≠ j := by
  rintro rfl
  have eq := congrArg (fun gr : GroundRuleInstance FV PV E => gr.actions.map Fact.name) (f.same.symm.trans g.same)
  exact tag (by simpa only [Rule.inst,List.map_map,Function.comp_def,Fact.inst] using eq)

theorem freshApart {H : Session} {i r σ} (f : Fire H.ex i r σ) (x : String)
    (hx : slot x ∈ r.premises)
    (iss : r.actions.map Fact.name ≠ R[24].actions.map Fact.name)
    (dev : r.actions.map Fact.name ≠ R[4].actions.map Fact.name) : Separate H.s (F σ x) :=
  allocatedApart f hx (distinctRules (H := H.toRun) f H.issued iss) (distinctRules (H := H.toRun) f H.registered dev)

theorem freshSafe {H : Session} {i r σ} (f : Fire H.ex i r σ) (x : String) (sep : Separate H.s (F σ x)) :
    Safe H.s (F σ x) := by
  obtain ⟨n,h⟩ := allocation f x
  rw [h] at sep ⊢
  exact sep

abbrev argOf (p a : Nat) (gr : GroundRuleInstance FV PV E) :=
  view ((gr.premises[p]?.map Fact.args).getD [] |>.getD a (Q (lit "missing")))

theorem sameIssue (H : Session) {i σ} (f : Fire H.ex i R[24] σ) (time : i = H.issuedAt) :
    F σ "r" = F H.issuer "r" ∧ F σ "s_2" = F H.issuer "s_2" ∧ F σ "K_2" = F H.issuer "K_2" ∧
    X σ "TPM_EK_Seed" = X H.issuer "TPM_EK_Seed" ∧
    credential (issuedA σ) (issuedB σ) (issuedC σ) (issuedD σ) =
    credential (issuedA H.issuer) (issuedB H.issuer) (issuedC H.issuer) (issuedD H.issuer) := by
  subst i
  have both := f.same.symm.trans H.issued.same
  have r : F σ "r" = F H.issuer "r" := congrArg (argOf 4 0) both
  have x : F σ "x" = F H.issuer "x" := congrArg (argOf 3 1) both
  have y : F σ "y" = F H.issuer "y" := congrArg (argOf 3 2) both
  have key : X σ "f" = X H.issuer "f" := congrArg (fun gr => lhs (rhs (argOf 1 3 gr))) both
  refine ⟨r,congrArg (argOf 6 0) both,congrArg (argOf 7 0) both,congrArg (fun gr => lhs (lhs (argOf 1 2 gr))) both,?_⟩
  simp only [issuedA,issuedB,issuedC,issuedD,r,x,y,key]


theorem publicCredentials {H : Session} {i σ} (f : Fire H.ex i R[27] σ) :
    Safe H.s (item σ) ∨ ek (F σ "TPM_EK_Seed") = ek (.fresh H.s.endorsement) := by
  obtain ⟨j,τ,_,origin,_,cred⟩ := originalCredentials ⟨{ H.toRun with deadline := i },H.hiddenIssuer⟩ f (Nat.le_refl i)
  by_cases same : j = H.issuedAt
  · have eq := (sameIssue H origin same).2.2.2.2
    have ij := sameJoin (H := H.toRun) f H.joined (cred.symm.trans (eq.trans H.credentialEq)) H.hiddenIssuer
    subst i
    have pk : ek (F σ "TPM_EK_Seed") = ek (F H.client "TPM_EK_Seed") :=
      congrArg (argOf 2 2) (f.same.symm.trans H.joined.same)
    exact .inr (pk.trans (H.peer.symm.trans (congrArg ek H.seed)))
  · left
    rw [← cred]
    have apart := allocatedApart (H := H) origin (x := "r") (by decide +kernel) same
      (distinctRules (H := H.toRun) origin H.registered (by decide +kernel))
    exact ⟨fun _ => apart.1,fun h => by contradiction,trivial,fun h => by contradiction⟩

end
end TPM_DAA_JoinCertify_with_fix_noBSN.CredentialPrivacy
