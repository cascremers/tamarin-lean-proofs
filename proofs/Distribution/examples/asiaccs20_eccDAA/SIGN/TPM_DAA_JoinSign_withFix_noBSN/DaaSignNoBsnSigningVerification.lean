import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_noBSN.DaaSignNoBsnSigningExport

namespace TPM_DAA_JoinSign_withFix_NoBSN.Unforgeable
open Tamarin.Semantics JoinBase JoinSecurity
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev verification (s b h d : M) : M := .app "calcE_S" [.app "minus" [mul s b,mul h d]]
abbrev check (s b h d : M) := rewriteRoot E[8] (verification s b h d)

theorem binds {r h f a b c d n m challenge : M}
    (eq : hash n (digest m a b c d (check (response r h f) b challenge d)) = challenge) :
    h = challenge ∧ check (response r h f) b challenge d = point r b := by
  unfold check rewriteRoot at *
  split at eq
  · rename_i matched
    have item := matched.choose_spec
    let field := fun x => scalarH (lhs (lhs (lhs x)))
    have hg : h = field (E[8].lhs.inst matched.choose) := congrArg field item
    have target : challenge = lhs (rhs (lhs (E[8].lhs.inst matched.choose))) :=
      congrArg (fun x => lhs (rhs (lhs x))) item
    refine ⟨hg.trans target.symm,?_⟩
    rw [dif_pos matched]
    exact (congrArg (fun x => point (lhs (lhs (lhs (lhs x)))) (rhs (lhs (lhs x)))) item).symm
  · have bigger := congrArg sizeOf eq
    simp only [hash,digest,verification,mul,Term.app.sizeOf_spec,List.cons.sizeOf_spec] at bigger
    omega

theorem verified {ctx : Context} {r h f a b c d n m challenge : M}
    (eq : hash n (digest m a b c d (check (response r h f) b challenge d)) = challenge)
    (auth : Auth ctx r h f) (key : f = secret ctx) (available : SafeHash ctx challenge) :
    Sent ctx (packet m a b c d challenge (response r h f) n) := by
  obtain ⟨rfl,matched⟩ := binds eq
  rw [matched] at eq
  obtain ⟨i,σ,step,orig,key',er,eh⟩ := auth.1 key _ _ _ _ _ _ _ eq.symm
  subst r h
  have en : n = salt σ := congrArg lhs eq
  have ec : X σ "c_tpm" = digest m a b c d (point (rand σ) b) := congrArg rhs eq.symm
  rw [en,key,key'.symm]
  apply Classical.byContradiction
  intro absent
  exact available ⟨i,σ,step,orig,key',m,a,b,c,d,ec,absent⟩ rfl

variable {ctx : Context} {i : Nat} {σ : GS}
theorem input (f : Fire ctx.ex i R[38] σ) (s : String) : Built (V σ s) :=
  f.sorted ⟨s,.msg⟩


theorem ok6 (f : FunctionSymbolName) (h : deep.sig.hasSym f 6 = true) {x0 x1 x2 x3 x4 x5 : M}
    (b0 : Built x0) (b1 : Built x1) (b2 : Built x2) (b3 : Built x3) (b4 : Built x4) (b5 : Built x5) :
    Built (.app f [x0,x1,x2,x3,x4,x5]) := by
  refine .app _ _ h ?_
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption


abbrev part (σ : GS) (s : String) := mul (X σ "sl") (X σ s)
abbrev message (σ : GS) : M := .app "Message" [X σ "m_in"]
abbrev nM (σ : GS) := nonce (X σ "rnd_n_M")
abbrev challenge (σ : GS) := hash (X σ "n_M") (X σ "c_tpm")
abbrev signature (σ : GS) := response (X σ "r_cv1") (X σ "h2") (X σ "f")

theorem acceptedHash (ctx : Context) (f : Fire ctx.ex i R[38] σ) :
    hash (nM σ) (digest (message σ) (part σ "A") (part σ "B") (part σ "C") (part σ "D")
      (check (signature σ) (part σ "B") (challenge σ) (part σ "D"))) = challenge σ := by
  have arg := input (ctx := ctx) f
  have value := fun s => ok2 "multp" rfl (arg "sl") (arg s)
  have scalar := ok2 "plus" rfl (arg "r_cv1") (ok2 "multp" rfl (arg "h2") (arg "f"))
  have salt := ok1 "Nonce" rfl (arg "rnd_n_M")
  have code := ok2 "H_n_2" rfl (arg "n_M") (arg "c_tpm")
  have point := ok1 "calcE_S" rfl (ok2 "minus" rfl (ok2 "multp" rfl scalar (value "B"))
    (ok2 "multp" rfl code (value "D")))
  exact checked (i := i) ctx
    (ok2 "H_n_2" rfl salt (ok1 "H_k_1" rfl (ok6 "H_k_6" rfl (ok1 "Message" rfl (arg "m_in"))
      (value "A") (value "B") (value "C") (value "D") point)))
    code ((f.firingAt ctx.valid).action _ (.tail _ (.tail _ (.head _))))

end
end TPM_DAA_JoinSign_withFix_NoBSN.Unforgeable
