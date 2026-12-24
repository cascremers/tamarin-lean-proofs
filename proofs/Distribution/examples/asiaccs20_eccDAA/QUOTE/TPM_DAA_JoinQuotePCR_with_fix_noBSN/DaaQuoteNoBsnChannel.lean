import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.DaaQuoteNoBsnIdentity

namespace TPM_DAA_JoinQuote_with_fix_noBSN.Unforgeable
open Tamarin.Semantics
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev mul (x y : M) : M := .app "multp" [x,y]
abbrev plus (x y : M) : M := .app "plus" [x,y]
abbrev nonce (x : M) : M := .app "Nonce" [x]
abbrev bottom : M := .app "BSN" [lit "bottom"]
abbrev response (r h f : M) := plus r (mul h f)
abbrev commit (a b c d e : M) : M := .app "H_k_6" [lit "pcr_data",a,b,c,d,e]
abbrev hash (n c payload : M) : M := .app "H_n_2" [n,.app "H_k_2" [c,.app "H_6" [payload]]]
abbrev tag (x : M) : M := .app "Pcr_Set" [x]

noncomputable abbrev digest (σ : GS) :=
  view ((R[35].conclusions[1].inst E σ).args.getD 3 (Q (lit "missing")))

def Request (ctx : Context) (p h k t c : M) := ∃ i σ, Fire ctx.ex i R[35] σ ∧
  p = P σ "PS" ∧ h = P σ "AS" ∧ k = ek (F σ "TPM_EK_Seed") ∧
  t = tag (X σ "pcr_set") ∧ c = digest σ

variable {ctx : Context} {i j : Nat} {σ τ : GS} {x y z p h k t c : M}

-- The identifier belongs to a single linear request, even with arbitrarily
-- many other commitments and channel messages in the same execution.
theorem oneRequest (f : Fire ctx.ex i R[35] σ) (g : Fire ctx.ex j R[35] τ)
    (same : tag (X σ "pcr_set") = tag (X τ "pcr_set")) : i = j := by
  let select := fun xs : List C =>
    atArg 0 (atArg 0 (view (xs.getD 2 (Q (lit "none"))))) = X σ "pcr_set"
  have once : LinearStages.Single (T := deep) ctx.ex "TPM_Created_PCRSet" select := by
    refine LinearStages.transfer (T := deep) ctx.valid
      (LinearStages.fresh (T := deep) ctx.valid clean (Q (X σ "pcr_set"))) ?_
    intro ep he l ρ _ eq
    change ep ∈ [(R[34],R[34].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨by decide +kernel,R[34].premises[0],List.getElem_mem ..,rfl,rfl,?_⟩
    change F ρ "pcr_set" = X σ "pcr_set" at eq
    exact congrArg (fun q => [q]) ((classNorm _).symm.trans (congrArg Q eq))
  have eq := (List.cons.inj (Term.app.inj same).2).1
  exact LinearStages.unique (T := deep) once f g
    (p := R[35].premises[0]) (q := R[35].premises[0]) (.head _) (.head _)
    rfl rfl rfl rfl rfl eq.symm

theorem agree {k' c' : M} (a : Request ctx p h k t c) (b : Request ctx p h k' t c') :
    k = k' ∧ c = c' := by
  obtain ⟨i,σ,f,_,_,rfl,rfl,rfl⟩ := a
  obtain ⟨j,τ,g,_,_,rfl,eq,rfl⟩ := b
  have ij := oneRequest (ctx := ctx) f g eq
  subst j
  let field := fun n (s : GroundRuleInstance FV PV E) =>
    view ((s.conclusions[1]?.map Fact.args).getD [] |>.getD n (Q (lit "missing")))
  have same := f.same.symm.trans g.same
  exact ⟨congrArg (field 2) same,congrArg (field 3) same⟩

abbrev Issued (ctx : Context) (p k f : M) :=
  f = secret ctx → p = tpm ctx ∧ k = pke ctx ∧ Linked ctx p (host ctx)

theorem issuing (f : Fire ctx.ex i R[11] σ) (link : Linked ctx (P σ "AS") (P σ "PS")) :
    Issued ctx (P σ "PS") (ek (F σ "TPM_EK_Seed")) (F σ "f") := by
  intro eq
  have same := sameNonce (ctx := ctx) f "f" (.tail _ (.tail _ (.head _))) eq
  let field := fun n (s : GroundRuleInstance FV PV E) =>
    view ((s.actions[1]?.map Fact.args).getD [] |>.getD n (Q (lit "missing")))
  have hostEq : P σ "AS" = host ctx := congrArg (field 1) same
  rw [hostEq] at link
  exact ⟨congrArg (field 0) same,congrArg (field 2) same,link.symm⟩

def Reply (ctx : Context) (p h t payload s n : M) := ∀ r challenge,
  s = response r challenge (secret ctx) →
  ∃ k c, Request ctx p h k t c ∧ p = tpm ctx ∧ h = host ctx ∧ k = pke ctx ∧
    challenge = hash n c payload

theorem produced {f r n payload : M} (got : Request ctx p h k t c)
    (link : Linked ctx h p) (issued : Issued ctx p k f) :
    Reply ctx p h t payload (response r (hash n c payload) f) n := by
  intro _ challenge eq
  have args := (List.cons.inj (List.cons.inj (Term.app.inj eq).2).2).1
  have both := List.cons.inj (Term.app.inj args).2
  obtain ⟨ps,pk,origin⟩ := issued (List.cons.inj both.2).1
  exact ⟨k,c,got,ps,partner (Or.symm link) origin,pk,both.1.symm⟩

def tailAt : Nat → M → M
  | 0, m => m
  | i+1, m => atArg 1 (tailAt i m)
abbrev item (i : Nat) (m : M) := atArg 0 (tailAt i m)

abbrev Channel (ctx : Context) (a b m : M) :=
  (tailAt 4 m = lit "TPM2_Quote" →
    Request ctx b a (item 0 m) (item 3 m) (item 1 m)) ∧
  (tailAt 3 m = lit "ret_TPM2_Quote" →
    Reply ctx a b (atArg 0 (item 0 m)) (item 0 m) (item 1 m) (item 2 m))

end TPM_DAA_JoinQuote_with_fix_noBSN.Unforgeable
