import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.DaaQuoteNoBsnInvariant

namespace TPM_DAA_JoinQuote_with_fix_noBSN.Unforgeable
open Tamarin.Semantics
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev verification (s b h d : M) : M := .app "calcE_S_quot" [s,b,h,d]
noncomputable abbrev check (s b h d : M) := rewriteRoot E[7] (verification s b h d)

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
    have hg : h = field (E[7].lhs.inst matched.choose) := congrArg field item
    have target : challenge = atArg 2 (E[7].lhs.inst matched.choose) := congrArg (atArg 2) item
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

theorem matchesId (ctx : Context) (f : Fire ctx.ex i R[38] σ) :
    (Term.app "Pcr_Set" [(X σ "pcr_set")]) = (X σ "pcrset") := by
  have input := input (ctx := ctx) (i := i) (σ := σ)
  exact checked (i := i) ctx
    (ok1 "Pcr_Set" rfl (input f "pcr_set"))
    (input f "pcrset")
    ((f.firingAt ctx.valid).action _ (.head _))

theorem acceptedHash (ctx : Context) (f : Fire ctx.ex i R[38] σ) :
    (hash (nonce (X σ "rnd_n_Q")) (commit (mul (X σ "sl") (X σ "A")) (mul (X σ "sl") (X σ "B")) (mul (X σ "sl") (X σ "C")) (mul (X σ "sl") (X σ "D")) (check (response (X σ "r_cv1") (X σ "h2") (X σ "f")) (mul (X σ "sl") (X σ "B")) (Term.app "H_n_2" [(Term.app "Nonce" [(X σ "rnd_n_Q")]),(X σ "h1")]) (mul (X σ "sl") (X σ "D")))) (Term.app "quotePCR" [(X σ "pcrset"),(X σ "pcrset_values")])) = (Term.app "H_n_2" [(Term.app "Nonce" [(X σ "rnd_n_Q")]),(X σ "h1")]) := by
  have input := input (ctx := ctx) (i := i) (σ := σ)
  exact checked (i := i) ctx
    (ok2 "H_n_2" rfl (ok1 "Nonce" rfl (input f "rnd_n_Q")) (ok2 "H_k_2" rfl (ok6 "H_k_6" rfl (show Built (lit "pcr_data") from .pub _) (ok2 "multp" rfl (input f "sl") (input f "A")) (ok2 "multp" rfl (input f "sl") (input f "B")) (ok2 "multp" rfl (input f "sl") (input f "C")) (ok2 "multp" rfl (input f "sl") (input f "D")) (ok4 "calcE_S_quot" rfl (ok2 "plus" rfl (input f "r_cv1") (ok2 "multp" rfl (input f "h2") (input f "f"))) (ok2 "multp" rfl (input f "sl") (input f "B")) (ok2 "H_n_2" rfl (ok1 "Nonce" rfl (input f "rnd_n_Q")) (input f "h1")) (ok2 "multp" rfl (input f "sl") (input f "D")))) (ok1 "H_6" rfl (ok2 "quotePCR" rfl (input f "pcrset") (input f "pcrset_values")))))
    (ok2 "H_n_2" rfl (ok1 "Nonce" rfl (input f "rnd_n_Q")) (input f "h1"))
    ((f.firingAt ctx.valid).action _ (.tail _ (.tail _ (.tail _ (.head _)))))

end TPM_DAA_JoinQuote_with_fix_noBSN.Unforgeable
