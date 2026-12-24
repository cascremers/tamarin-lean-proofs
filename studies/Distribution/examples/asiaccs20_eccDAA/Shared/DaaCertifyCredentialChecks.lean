import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyNoBsnVerification
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
open Tamarin.Semantics Unforgeable
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

structure Run where
  deadline : Nat
  ex : Exe
  valid : Valid ex
  adm : deep.IsAdmissibleTrace ex.trace
  θ : Valuation FV PV
  sorted : θ.RespectsSorts deep.sig

theorem equation (H : Run) {i σ r} (fire : Fire H.ex i r σ) (a b : TheoryTerm)
    (ha : a.declared deep.sig = true) (hb : b.declared deep.sig = true)
    (mem : ⟨"Eq",false,[a,b]⟩ ∈ r.actions) : norm (a.inst σ) = norm (b.inst σ) := by
  have act := (fire.firingAt H.valid).action _ mem
  exact model.sound respects (H.adm.2 deep.restrictions[0] (List.getElem_mem ..) H.θ H.sorted (tick i)
    _ (deep.built_term (by intro h; contradiction) fire.sorted a ha)
    _ (deep.built_term (by intro h; contradiction) fire.sorted b hb) act)

abbrev point (f : M) := mul f (lit "P1")
abbrev credential (a b c d : M) := pair a (pair b (pair c d))
abbrev joinHash (q rb rd a b c d : M) : M := .app "H_n_8" [lit "P1",q,rb,rd,a,b,c,d]
abbrev signature (l y r u : M) := plus l (mul (mul y r) u)
abbrev rbInput (j u b : M) : M := .app "calcRB" [.app "minus" [point j,mul u b]]
abbrev rb (j u b : M) := rewriteRoot E[5] (rbInput j u b)
abbrev rd (j q u d : M) := rewriteRoot E[6] (.app "calcRD" [.app "minus" [mul j q,mul u d]])
abbrev item (σ : GS) := credential (X σ "A") (X σ "B") (X σ "C") (X σ "D")

theorem readSignature (H : Run) {i σ} (fire : Fire H.ex i R[27] σ) :
    ∃ l r, X σ "B" = mul (X σ "y") (point r) ∧ X σ "j" = signature l (X σ "y") r (X σ "u") ∧
      atArg 1 (X σ "u") = point (F σ "f") ∧
      credential (atArg 4 (X σ "u")) (atArg 5 (X σ "u")) (atArg 6 (X σ "u")) (atArg 7 (X σ "u")) = item σ := by
  have accepted := equation H fire R[27].actions[2].args[0] R[27].actions[2].args[1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change rewriteRoot E[9] (.app "verifyCre1" [X σ "A",.app "PkY" [X σ "y",lit "P2"],X σ "B",lit "P2"]) = .app "accept" [] at accepted
  unfold rewriteRoot at accepted
  split at accepted
  · rename_i cred
    let ψ := cred.choose
    have issuer : X σ "y" = ψ 2 := congrArg (fun m => atArg 0 (atArg 1 m)) cred.choose_spec
    have group : X σ "B" = mul (ψ 2) (mul (ψ 0) (ψ 1)) := congrArg (atArg 2) cred.choose_spec
    have check := equation H fire R[27].actions[1].args[0] R[27].actions[1].args[1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    change X σ "u" = joinHash (point (F σ "f")) (rb (X σ "j") (X σ "u") (X σ "B"))
      (rd (X σ "j") (point (F σ "f")) (X σ "u") (X σ "D")) (X σ "A") (X σ "B") (X σ "C") (X σ "D") at check
    have q := congrArg (atArg 1) check
    have fields := congrArg (fun x => credential (atArg 4 x) (atArg 5 x) (atArg 6 x) (atArg 7 x)) check
    unfold rb rewriteRoot at check
    split at check
    · rename_i matched
      let θ := matched.choose
      let hashAt := fun m : M => atArg 0 (atArg 1 (atArg 0 m))
      have u : X σ "u" = hashAt (E[5].lhs.inst θ) := congrArg hashAt matched.choose_spec
      have j : X σ "j" = signature (θ 0) (θ 1) (θ 2) (hashAt (E[5].lhs.inst θ)) :=
        congrArg (fun m => atArg 0 (atArg 0 (atArg 0 m))) matched.choose_spec
      have b : X σ "B" = mul (θ 1) (mul (θ 2) (θ 3)) := congrArg (fun m => atArg 1 (atArg 1 (atArg 0 m))) matched.choose_spec
      have g : lit "P1" = θ 3 := congrArg (fun m => atArg 1 (atArg 0 (atArg 0 m))) matched.choose_spec
      have y : X σ "y" = θ 1 := issuer.trans (congrArg (atArg 0) (group.symm.trans b))
      exact ⟨θ 0,θ 2,by rw [b,y,← g],by rw [j,y,u],q,fields⟩
    · have large := congrArg sizeOf check
      simp only [joinHash,rbInput,point,mul,Term.app.sizeOf_spec,List.cons.sizeOf_spec] at large
      omega
  · exact absurd (Term.app.inj accepted).1 (by decide +kernel)

end
end TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
