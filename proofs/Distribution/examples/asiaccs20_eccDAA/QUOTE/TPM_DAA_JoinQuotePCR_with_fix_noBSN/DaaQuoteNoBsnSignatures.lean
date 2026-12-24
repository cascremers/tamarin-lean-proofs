import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.DaaQuoteNoBsnChannel

namespace TPM_DAA_JoinQuote_with_fix_noBSN.Unforgeable
open Tamarin.Semantics
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev identifier (payload : M) := atArg 0 payload

abbrev packet (a b c d payload h s n : M) :=
  pair (identifier payload) (pair (bottom) (pair (a) (pair (b) (pair (c) (pair (d) (pair (payload) (pair (h) (pair (s) (pair (n) (lit "pcr_data"))))))))))

abbrev Sent (ctx : Context) (m : M) :=
  ∃ t, Act ctx.ex "Host_Sends_Quote" [tpm ctx,host ctx,pke ctx,m] t

-- A response scalar is only meaningful with the nonce and message it
-- authenticates. A join transcript uses a different hash domain.
def Authentic (ctx : Context) (r challenge : M) := ∀ n a b c d e payload,
  challenge = hash n (commit a b c d e) payload →
  Sent ctx (packet a b c d payload challenge (response r challenge (secret ctx)) n)

variable {ctx : Context} {p h k t payload n r challenge f digestValue a b c d e : M}

theorem authentic (reply : Reply ctx p h t payload (response r challenge f) n)
    (req : Request ctx p h k t digestValue) (digestMatch : digestValue = commit a b c d e)
    (sent : ∃ u, Act ctx.ex "Host_Sends_Quote" [p,h,k,packet a b c d payload
      (hash n digestValue payload) (response r challenge f) n] u)
    (target : f = secret ctx) : Authentic ctx r challenge := by
  subst f
  obtain ⟨k',c',req',hp,hh,hk,eq⟩ := reply r challenge rfl
  obtain ⟨rfl,rfl⟩ := agree req req'
  subst p h k digestValue challenge
  intro m x y z w u msg hashed
  have hn := (List.cons.inj (Term.app.inj hashed).2).1
  have h1 := (List.cons.inj (List.cons.inj (Term.app.inj hashed).2).2).1
  have codes := List.cons.inj (Term.app.inj h1).2
  have items := (Term.app.inj codes.1).2
  have pay := (List.cons.inj (Term.app.inj (List.cons.inj codes.2).1).2).1
  simp only [List.cons.injEq] at items
  obtain ⟨_,rfl,rfl,rfl,rfl,rfl,_⟩ := items
  subst m msg
  exact sent

theorem join {x y : M} (ctx : Context) (r : M) :
    Authentic ctx r (.app "H_n_2" [x,.app "H_k_1" [y]]) := by
  intro n a b c d e payload eq
  have h := (List.cons.inj (List.cons.inj (Term.app.inj eq).2).2).1
  exact absurd (Term.app.inj h).1 (by decide +kernel)

def Safe (ctx : Context) : M → Prop
  | .fresh x => Term.fresh x ≠ secret ctx
  | .app "pair" [x,y] => Safe ctx x ∧ Safe ctx y
  | .app "aenc" [x,_] | .app "senc" [x,_] => Safe ctx x
  | .app "multp" [_,x] => x ≠ secret ctx
  | .app "plus" [r,.app "multp" [h,f]] => f = secret ctx → Authentic ctx r h
  | _ => True

theorem notSecret {x : M} (h : Safe ctx x) : x ≠ secret ctx := by
  intro eq
  obtain ⟨n,hf⟩ := known ctx
  rw [eq,hf] at h
  exact h hf.symm

theorem other (ctx : Context) (f : FunctionSymbolName) (xs : List M) :
    Term.app f xs ≠ secret ctx := by
  obtain ⟨n,h⟩ := known ctx
  rw [h]
  intro eq
  contradiction

theorem constant (ctx : Context) (s : String) : lit s ≠ secret ctx := by
  obtain ⟨n,h⟩ := known ctx
  rw [h]
  intro eq
  contradiction

theorem safeMul {y : M} (x : M) (h : Safe ctx y) : Safe ctx (mul x y) :=
  notSecret h

theorem safePlus {y : M} (x : M) (h : Safe ctx y) : Safe ctx (plus x y) := by
  by_cases shape : ∃ a b, y = mul a b
  · obtain ⟨a,b,rfl⟩ := shape
    exact fun eq => (h eq).elim
  · unfold plus
    rw [Safe]
    all_goals try exact True.intro
    all_goals try (intros; exact absurd (Term.app.inj (by assumption)).1 (by decide +kernel))
    · intros; contradiction
    · intro r a b eq
      exact shape ⟨a,b,(List.cons.inj (List.cons.inj (Term.app.inj eq).2).2).1⟩

theorem freshSafe {i σ rule} (fire : Fire ctx.ex i rule σ) (s : String)
    (fr : ⟨"Fr",false,[Q (Fr σ s)]⟩ ∈ (rule.inst E σ).premises)
    (different : (rule.actions[1]?.map Fact.name) ≠ some "DeriveDAAKey") :
    Safe ctx (F σ s) := by
  obtain ⟨n,hn⟩ := atom (ctx := ctx) fire s
  rw [hn]
  intro eq
  have same := sameNonce (ctx := ctx) fire s fr (hn.trans eq)
  have both := congrArg (fun r : GroundRuleInstance FV PV E => r.actions[1]?.map Fact.name) same
  apply different
  change ((rule.actions.map (Fact.inst E σ))[1]?.map Fact.name) = some "DeriveDAAKey" at both
  simpa only [List.getElem?_map,Option.map_map,Function.comp_def,Fact.inst] using both

theorem splitFirst {x : M} (h : Safe ctx x) : Safe ctx (reduce "fst" [x]) := by
  change Safe ctx (rewriteRoot E[0] (.app "fst" [x]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = pair (yes.choose 0) (yes.choose 1) := (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h.1
  · exact True.intro

theorem splitLast {x : M} (h : Safe ctx x) : Safe ctx (reduce "snd" [x]) := by
  change Safe ctx (rewriteRoot E[1] (.app "snd" [x]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = pair (yes.choose 0) (yes.choose 1) := (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h.2
  · exact True.intro

theorem asymmetric {x : M} (h : Safe ctx x) (y : M) : Safe ctx (reduce "adec" [x,y]) := by
  change Safe ctx (rewriteRoot E[2] (.app "adec" [x,y]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = Term.app "aenc" [yes.choose 0,.app "pk" [yes.choose 1]] :=
      (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h
  · exact True.intro

theorem symmetric {x : M} (h : Safe ctx x) (y : M) : Safe ctx (reduce "sdec" [x,y]) := by
  change Safe ctx (rewriteRoot E[3] (.app "sdec" [x,y]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = Term.app "senc" [yes.choose 0,yes.choose 1] :=
      (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h
  · exact True.intro

end TPM_DAA_JoinQuote_with_fix_noBSN.Unforgeable
