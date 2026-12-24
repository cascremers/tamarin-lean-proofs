import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnSigningOrigins

namespace TPM_DAA_JoinSign_withFix_BSN.Unforgeable
open Tamarin.Semantics JoinBase JoinSecurity
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev basePoint (bs : M) : M :=
  .app "PointG1" [.app "H_p" [.app "F1" [bs]],.app "F2" [bs]]

abbrev packet (m a b c d bs jTag h s n : M) :=
  pair bs (pair a (pair b (pair c (pair d (pair (basePoint bs) (pair jTag (pair h (pair s (pair n
    (pair m (lit "TPM_Signature_Of_m")))))))))))

abbrev Sent (ctx : Context) (m : M) :=
  ∃ t, Act ctx.ex "Host_Sends_Sigma" [tpm ctx,host ctx,pke ctx,m] t

abbrev key (σ : GS) := ek (F σ "TPM_EK_Seed")
abbrev stateDigest (xs : List M) :=
  digest (pos xs 3) (pos xs 5) (pos xs 6) (pos xs 7) (pos xs 8) (pos xs 9) (pos xs 10) (pos xs 11) (pos xs 12)
abbrev requestDigest (σ : GS) :=
  stateDigest ((R[35].conclusions[2].inst E σ).args.map view)

def Request (ctx : Context) (k c : M) := ∃ i σ, Fire ctx.ex i R[35] σ ∧
  k = key σ ∧ c = requestDigest σ

variable {ctx : Context} {i j : Nat} {σ τ : GS} {x y z w bs jTag proofL a b c d m r n h f p u k s : M}

theorem agree (left : Request ctx k (digest m a b c d (basePoint bs) jTag proofL (point r w)))
    (right : Request ctx k h) (e : lhs (atArg 8 (lhs h)) = r) :
    h = digest m a b c d (basePoint bs) jTag proofL (point r w) := by
  obtain ⟨i,σ,l,_,eq⟩ := left
  obtain ⟨j,τ,t,_,rfl⟩ := right
  let field := fun x => lhs (atArg 8 (lhs x))
  have eq' : r = lhs (X σ "E") := congrArg field eq
  have ij := oneRequest (ctx := ctx) l t (eq'.symm.trans e.symm)
  subst j
  let get := fun g : GroundRuleInstance FV PV E =>
    stateDigest (((g.conclusions[2]?.map Fact.args).getD []).map view)
  exact (congrArg get (t.same.symm.trans l.same)).trans eq.symm

def FromCommit (ctx : Context) (r : M) :=
  ∃ i σ, Fire ctx.ex i R[34] σ ∧ r = rand σ

def Reply (ctx : Context) (p u n s : M) :=
  ∃ i σ, Fire ctx.ex i R[38] σ ∧ n = salt σ ∧ s = scalar σ ∧
    FromCommit ctx (rand σ) ∧ (F σ "f" = secret ctx →
      p = tpm ctx ∧ u = host ctx ∧ Device ctx.ex p (pke ctx))

structure Target (ctx : Context) where
  i : Nat
  σ : GS
  step : Fire ctx.ex i R[38] σ
  fromCommit : FromCommit ctx (rand σ)
  protectedKey : F σ "f" = secret ctx
  m : M
  a : M
  b : M
  c : M
  d : M
  bs : M
  jTag : M
  proofL : M
  code : X σ "c_tpm" = digest m a b c d (basePoint bs) jTag proofL (point (rand σ) b)
  absent : ¬ Sent ctx (packet m a b c d bs jTag (nonceHash σ) (scalar σ) (salt σ))

abbrev SafeHash (ctx : Context) (h : M) := ∀ t : Target ctx, h ≠ nonceHash t.σ
abbrev Free (ctx : Context) (r : M) := ∀ t : Target ctx, r ≠ rand t.σ

theorem exportedHash (reply : Reply ctx p u n s)
    (dev : Device ctx.ex p k)
    (stored : Request ctx k h)
    (prepared : Request ctx k (digest m a b c d (basePoint bs) jTag proofL (point r w)))
    (linked : lhs s = r)
    (sent : ∃ v, Act ctx.ex "Host_Sends_Sigma" [p,u,k,packet m a b c d bs jTag (hash n h) s n] v) :
    SafeHash ctx (hash n h) := by
  intro t eq
  obtain ⟨i,σ,fire,rfl,rfl,_,auth⟩ := reply
  have ns : salt σ = salt t.σ := congrArg lhs eq
  have hh : h = X t.σ "c_tpm" := congrArg rhs eq
  have ij := sameSalt (ctx := ctx) fire t.step ns
  subst i
  have pairEq := fire.same.symm.trans t.step.same
  let field := fun g : GroundRuleInstance FV PV E =>
    responseHash (view (((g.conclusions[0]?.map Fact.args).getD []).getD 2 (Q (lit "missing"))))
  have ss : scalar σ = scalar t.σ := congrArg field pairEq
  have ff : F σ "f" = secret ctx := (congrArg scalarF ss).trans t.protectedKey
  obtain ⟨hp,hu,dk⟩ := auth ff
  have hk := oneEndorsement (H := runOf ctx) dev dk
  have er : rand t.σ = r := (congrArg lhs ss).symm.trans linked
  have code := hh.trans t.code
  have both := agree prepared stored (by rw [code]; exact er)
  have fields := (Term.app.inj (show Term.app "H_k_9" [m,a,b,c,d,basePoint bs,jTag,proofL,point r w] =
    Term.app "H_k_9" [t.m,t.a,t.b,t.c,t.d,basePoint t.bs,t.jTag,t.proofL,point (rand t.σ) t.b] from
    congrArg lhs (both.symm.trans code))).2
  simp only [List.cons.injEq] at fields
  obtain ⟨rfl,rfl,rfl,rfl,rfl,points,rfl,_⟩ := fields
  have sameBase : bs = t.bs := congrArg (fun x => lhs (lhs (lhs x))) points
  subst bs
  apply t.absent
  rw [hp,hu,hk,eq,ss,ns] at sent
  exact sent

end
end TPM_DAA_JoinSign_withFix_BSN.Unforgeable
