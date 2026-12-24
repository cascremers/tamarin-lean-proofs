import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyCredentialChecks

namespace TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
open Tamarin.Semantics Unforgeable
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

structure ProtectedRun extends Run where
  hidden : ∀ t, ¬ Act ex "KeyReveal" [lit "Issuer_KeyReveal",lit "Issuer"] t

abbrev Issuer (H : Run) (y : M) := ∃ i σ, Fire H.ex i R[2] σ ∧ F σ "y" = y
abbrev Atomic (x : M) := ∃ n, x = Term.fresh n
abbrev Combined (H : Run) (x : M) := ∃ y r, x = mul y r ∧ Issuer H y ∧ Atomic r
abbrev issuedA (σ : GS) := point (F σ "r")
abbrev issuedB (σ : GS) := mul (F σ "y") (issuedA σ)
abbrev issuedC (σ : GS) := plus (mul (F σ "x") (issuedA σ))
  (mul (mul (mul (F σ "r") (F σ "x")) (F σ "y")) (point (X σ "f")))
abbrev issuedD (σ : GS) := mul (mul (F σ "r") (F σ "y")) (point (X σ "f"))
abbrev issuedHash (σ : GS) := joinHash (point (X σ "f")) (.app "RB" [F σ "l",lit "P1"])
  (.app "RD" [F σ "l",point (X σ "f")]) (issuedA σ) (issuedB σ) (issuedC σ) (issuedD σ)
abbrev Certified (H : Run) (h : M) := ∃ i σ, i < H.deadline ∧ Fire H.ex i R[24] σ ∧ issuedHash σ = h

theorem allocation {ex i r σ} (step : Fire ex i r σ) (s : String) : Atomic (F σ s) := by
  obtain ⟨n,h⟩ := step.sorted ⟨s,.fresh⟩
  unfold F Fr; rw [h]; exact ⟨n,rfl⟩

theorem scalarAtomic {H y} (h : Issuer H y) : Atomic y := by
  obtain ⟨_,_,fire,rfl⟩ := h
  exact allocation fire "y"

theorem appNotIssuer (H : Run) (f : FunctionSymbolName) (xs : List M) : ¬ Issuer H (.app f xs) := by
  intro h; obtain ⟨_,eq⟩ := scalarAtomic h; contradiction

theorem atomicNotCombined {H : Run} {x : M} (a : Atomic x) : ¬ Combined H x := by
  obtain ⟨_,rfl⟩ := a
  rintro ⟨_,_,eq,_⟩
  contradiction

def SafeField (H : Run) : M → Prop
  | .fresh n => ¬ Issuer H (.fresh n)
  | .app "pair" [x,y] => SafeField H x ∧ SafeField H y
  | .app "aenc" [x,_] | .app "senc" [x,_] => SafeField H x
  | .app "multp" [x,z] => (Atomic z → ¬ Issuer H x) ∧
      (∀ r p, z = mul r p → Issuer H x → Atomic r) ∧ ¬ Combined H x
  | .app "plus" [_,z] => ∀ y r h, z = mul (mul y r) h → Issuer H y → Atomic r → Certified H h
  | _ => True

theorem safeNonIssuer {H x} (ok : SafeField H x) : ¬ Issuer H x := by
  intro key; obtain ⟨_,rfl⟩ := scalarAtomic key; exact ok key

theorem safeNonCombined {H x} (ok : SafeField H x) : ¬ Combined H x := by
  rintro ⟨y,r,rfl,key,a⟩
  exact ok.1 a key

theorem safeProduct {H x} (ok : SafeField H x) (y : M) : SafeField H (mul x y) :=
  ⟨fun _ => safeNonIssuer ok,fun _ _ _ key => (safeNonIssuer ok key).elim,safeNonCombined ok⟩

theorem safeSum {H z} (l : M) (ok : SafeField H z) : SafeField H (plus l z) := by
  rintro y r h rfl key a
  exact (ok.2.2 ⟨y,r,rfl,key,a⟩).elim

theorem freshField {H : Run} {i σ r} (fire : Fire H.ex i r σ) (s : String)
    (fr : ⟨"Fr",false,[Q (Fr σ s)]⟩ ∈ (r.inst E σ).premises)
    (different : (r.actions[0]?.map Fact.name) ≠ some "Issuer_Init") : SafeField H (F σ s) := by
  obtain ⟨n,hs⟩ := allocation fire s
  rw [hs]
  rintro ⟨j,τ,g,e⟩
  have same : Q (Fr σ s) = Q (Fr τ "y") := (classNorm _).symm.trans ((congrArg Q (hs.trans e.symm)).trans (classNorm _))
  have ij := H.ex.fresh_consumers_unique H.valid (fun rr hr p hp => bne_iff_ne.mp
    (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) (Q (Fr σ s)) fire.within g.within
    (fire.same ▸ fr) (by rw [same,g.same]; exact .tail _ (.head _))
  subst i
  have names := congrArg (fun z : GroundRuleInstance FV PV E => z.actions[0]?.map Fact.name) (fire.same.symm.trans g.same)
  apply different
  change ((r.actions.map (Fact.inst E σ))[0]?.map Fact.name) = some "Issuer_Init" at names
  simpa only [List.getElem?_map,Option.map_map,Function.comp_def,Fact.inst] using names

theorem certifiedFields {H : Run} {i σ} (f : Fire H.ex i R[24] σ) (early : i < H.deadline) :
    SafeField H (issuedA σ) ∧ SafeField H (issuedB σ) ∧ SafeField H (issuedC σ) ∧ SafeField H (issuedD σ) ∧
    SafeField H (signature (F σ "l") (F σ "y") (F σ "r") (issuedHash σ)) := by
  have r := freshField (H := H) f "r" (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide +kernel)
  refine ⟨safeProduct r _,⟨?_,?_,atomicNotCombined (allocation f "y")⟩,?_,safeProduct (safeProduct r _) _,?_⟩
  · rintro ⟨_,eq⟩; contradiction
  · intro a b eq _
    have same : F σ "r" = a := congrArg (atArg 0) eq
    exact same ▸ allocation f "r"
  · intro y t h eq key _
    have notAtom := appNotIssuer H "multp" [F σ "r",F σ "x"]
    have e : mul (F σ "r") (F σ "x") = y := congrArg (fun m => atArg 0 (atArg 0 m)) eq
    rw [← e] at key
    exact (notAtom key).elim
  · intro y t h eq _ _
    exact ⟨i,σ,early,f,congrArg (atArg 1) eq⟩

end
end TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
