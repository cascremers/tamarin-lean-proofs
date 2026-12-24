import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyNoBsnInvariant

namespace TPM_DAA_JoinCertify_with_fix_noBSN.Unforgeable
open Tamarin.Semantics
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev verification (s b h d : M) : M := .app "calcE_S_cert" [s,b,h,d]
noncomputable abbrev check (s b h d : M) := rewriteRoot E[8] (verification s b h d)

-- A failed reduction would place the challenge strictly inside itself.
-- A successful reduction matches the hash embedded in the scalar.
theorem binds {r h f a b c d n msg challenge : M}
    (eq : hash n (commit a b c d (check (response r h f) b challenge d)) msg = challenge) :
    h = challenge := by
  unfold check rewriteRoot at eq
  split at eq
  · rename_i matched
    have item := matched.choose_spec
    let field := fun x => atArg 0 (atArg 1 (atArg 0 x))
    have hg : h = field (E[8].lhs.inst matched.choose) := congrArg field item
    have target : challenge = atArg 2 (E[8].lhs.inst matched.choose) := congrArg (atArg 2) item
    exact hg.trans target.symm
  · have bigger := congrArg sizeOf eq
    simp only [hash,commit,verification,Term.app.sizeOf_spec,List.cons.sizeOf_spec] at bigger
    omega

theorem verified {ctx : Context} {r h f a b c d n msg challenge : M}
    (eq : hash n (commit a b c d (check (response r h f) b challenge d)) msg = challenge)
    (auth : Safe ctx (response r h f)) (key : f = secret ctx) :
    Sent ctx (packet a b c d msg challenge (response r h f) n) := by
  have same := binds eq
  subst f challenge
  exact auth rfl _ _ _ _ _ _ _ eq.symm

variable {ctx : Context} {i : Nat} {σ : GS} {x y : M}

theorem checked (ctx : Context) (hx : Built x) (hy : Built y)
    (seen : ctx.ex.trace.actionOccursAt ⟨"Eq",false,[Q x,Q y]⟩ (tick i)) :
    norm x = norm y :=
  model.sound respects (ctx.adm.2 deep.restrictions[0] (List.getElem_mem ..) ctx.θ ctx.ht
    (tick i) x hx y hy seen)

theorem input (f : Fire ctx.ex i R[38] σ) (s : String) : Built (V σ s) :=
  f.sorted ⟨s,.msg⟩

theorem ok1 (f : FunctionSymbolName) (h : deep.sig.hasSym f 1 = true) {x0 : M}
    (b0 : Built x0) :
    Built (.app f [x0]) := by
  refine .app _ _ h ?_
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl <;> assumption

theorem ok2 (f : FunctionSymbolName) (h : deep.sig.hasSym f 2 = true) {x0 x1 : M}
    (b0 : Built x0) (b1 : Built x1) :
    Built (.app f [x0,x1]) := by
  refine .app _ _ h ?_
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl <;> assumption

theorem ok4 (f : FunctionSymbolName) (h : deep.sig.hasSym f 4 = true) {x0 x1 x2 x3 : M}
    (b0 : Built x0) (b1 : Built x1) (b2 : Built x2) (b3 : Built x3) :
    Built (.app f [x0,x1,x2,x3]) := by
  refine .app _ _ h ?_
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

theorem ok6 (f : FunctionSymbolName) (h : deep.sig.hasSym f 6 = true) {x0 x1 x2 x3 x4 x5 : M}
    (b0 : Built x0) (b1 : Built x1) (b2 : Built x2) (b3 : Built x3) (b4 : Built x4) (b5 : Built x5) :
    Built (.app f [x0,x1,x2,x3,x4,x5]) := by
  refine .app _ _ h ?_
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem acceptedHash (ctx : Context) (f : Fire ctx.ex i R[38] σ) :
    (hash (nonce (X σ "rnd_n_C")) (commit (mul (X σ "sl") (X σ "A")) (mul (X σ "sl") (X σ "B")) (mul (X σ "sl") (X σ "C")) (mul (X σ "sl") (X σ "D")) (check (response (X σ "r_cv1") (X σ "h2") (X σ "f")) (mul (X σ "sl") (X σ "B")) (X σ "h2_host") (mul (X σ "sl") (X σ "D")))) (Term.app "certData" [(lit "certificationData"),(Term.app "QName" [(lit "SHA256"),(Term.app "H_SHA256" [(Term.app "QPub" [(lit "Generic_DAA_public_data"),(Term.app "multp" [(X σ "g"),(X σ "genP")])])])])])) = (X σ "h2_host") := by
  have input := input (ctx := ctx) (i := i) (σ := σ)
  exact checked (i := i) ctx
    (ok2 "H_n_2" rfl (ok1 "Nonce" rfl (input f "rnd_n_C")) (ok2 "H_k_2" rfl (ok6 "H_k_6" rfl (show Built (lit "CredentialData") from .pub _) (ok2 "multp" rfl (input f "sl") (input f "A")) (ok2 "multp" rfl (input f "sl") (input f "B")) (ok2 "multp" rfl (input f "sl") (input f "C")) (ok2 "multp" rfl (input f "sl") (input f "D")) (ok4 "calcE_S_cert" rfl (ok2 "plus" rfl (input f "r_cv1") (ok2 "multp" rfl (input f "h2") (input f "f"))) (ok2 "multp" rfl (input f "sl") (input f "B")) (input f "h2_host") (ok2 "multp" rfl (input f "sl") (input f "D")))) (ok1 "H_6" rfl (ok2 "certData" rfl (show Built (lit "certificationData") from .pub _) (ok2 "QName" rfl (show Built (lit "SHA256") from .pub _) (ok1 "H_SHA256" rfl (ok2 "QPub" rfl (show Built (lit "Generic_DAA_public_data") from .pub _) (ok2 "multp" rfl (input f "g") (input f "genP")))))))))
    (input f "h2_host")
    ((f.firingAt ctx.valid).action _ (.tail _ (.tail _ (.head _))))

end TPM_DAA_JoinCertify_with_fix_noBSN.Unforgeable
