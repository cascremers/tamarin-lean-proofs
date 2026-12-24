import Distribution.Shared.POIDC.PrivateLogin.Signatures

namespace POIDC.Login
open Tamarin.Semantics
set_option maxHeartbeats 6000000

abbrev bodyOf (s : M) : M := .app "e1" [s]
abbrev keyOfSig (s : M) : M := .app "pk" [.app "e3" [s]]
abbrev verifiedEvent (s payload pk : M) : GFact FV PV E := ⟨"Verified",false,
  [Q s,Q (bodyOf s),Q (keyOfSig s),Q payload,Q pk,Q (.app "true" [])]⟩

/-- Apply the model's NoForgery restriction to the GoodKey logged at initialization.
The signed body and signing key are equal in the quotient to the claimed body and key. -/
theorem verified {ctx : Context} {s payload pk : M} {d : V} {t : Rat}
    (bs : s.Built deep.sig) (bm : payload.Built deep.sig) (bp : pk.Built deep.sig)
    (key : KeyOf ctx d (Q pk)) (ev : ctx.ex.trace.actionOccursAt (verifiedEvent s payload pk) t)
    {a b} (shape : v payload = .pair a b) :
    ∃ r k, v s = .signed (v payload) r k ∧ KeyOrigin ctx d k := by
  obtain ⟨j,τ,g,rfl,pkEq⟩ := key
  have good := (g.firingAt ctx.valid).action R[15].actions[1] (.tail _ (.head _))
  change ctx.ex.trace.actionOccursAt ⟨"GoodKey",false,[Q (.app "pk" [fresh τ "ltk"])]⟩ (tick j) at good
  rw [← pkEq] at good
  have bodyBuilt : (bodyOf s).Built deep.sig := .app _ _ rfl (by simpa using bs)
  have e3Built : Msg.Built deep.sig (.app "e3" [s]) := .app _ _ rfl (by simpa using bs)
  have keyBuilt : (keyOfSig s).Built deep.sig := .app _ _ rfl (by simpa using e3Built)
  have pairEq := ctx.adm.2 deep.restrictions[8] (List.getElem_mem ..) ctx.θ ctx.ht
    pk bp payload bm (keyOfSig s) keyBuilt (bodyOf s) bodyBuilt s bs (tick j) t ⟨good,ev⟩
  have bEq : observe "e1" [v s] = v payload := model.sound respects pairEq.1
  have kEq : V.publicKey (observe "e3" [v s]) = .publicKey (F τ "ltk") :=
    (model.sound respects pairEq.2).trans (congrArg view pkEq)
  cases hs : v s <;> rw [hs] at bEq kEq
  all_goals first
    | (rename_i m r k; change m = v payload at bEq; change V.publicKey k = _ at kEq; exact ⟨r,k,by rw [bEq],j,τ,g,rfl,V.publicKey.inj kEq⟩)
    | (rw [shape] at bEq; contradiction)

end POIDC.Login
