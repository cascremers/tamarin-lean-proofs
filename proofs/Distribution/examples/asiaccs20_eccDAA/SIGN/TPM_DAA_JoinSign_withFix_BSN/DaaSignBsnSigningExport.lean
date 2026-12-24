import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnSigningPreservation

namespace TPM_DAA_JoinSign_withFix_BSN.Unforgeable
open Tamarin.Semantics JoinBase JoinSecurity
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

variable {ctx : Context} {i : Nat} {σ : GS} {x y : M}

theorem checked (ctx : Context) (hx : Built x) (hy : Built y)
    (seen : ctx.ex.trace.actionOccursAt ⟨"Eq",false,[Q x,Q y]⟩ (tick i)) :
    norm x = norm y :=
  model.sound respects (ctx.adm.2 deep.restrictions[0] (List.getElem_mem ..) ctx.θ ctx.ht
    (tick i) x hx y hy seen)


theorem exported (ctx : Context) {r : Rule}
    (hr : r ∈ [R[37], R[38], R[39], R[40], R[41], R[42]]) : Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · have a := pre _ (.tail _ (.head _))
    have eq : Term.app "H_k_1" [X σ "c"] = X σ "c_tpm" :=
      checked (i := i) ctx
        (ok1 "H_k_1" rfl (f.sorted ⟨"c",.msg⟩)) (f.sorted ⟨"c_tpm",.msg⟩)
        ((f.firingAt ctx.valid).action _ (.tail _ (.head _)))
    change Request ctx _ (X σ "c_tpm")
    rw [← eq]
    exact a
  · have a := pre _ (.head _)
    have b := pre _ (.tail _ (.head _))
    have c := pre _ (.tail _ (.tail _ (.head _)))
    refine ⟨i,σ,f,rfl,rfl,c,?_⟩
    intro eq
    obtain ⟨ps,pk,linked⟩ := b eq
    have d := (platformPremises (runOf ctx) f _ (.tail _ (.head _))).1
    change Device ctx.ex (P σ "PS") (key σ) at d
    change key σ = pke ctx at pk
    rw [pk] at d
    exact ⟨ps,partner (Or.symm a.2) linked,d⟩
  · have a := pre _ (.head _)
    have b := pre _ (.tail _ (.head _))
    have c := pre _ (.tail _ (.tail _ (.head _)))
    have seen := event (ctx := ctx) (i := i) "Host_Sends_Sigma" (R[39].actions[1].inst E σ).args
      ((f.firingAt ctx.valid).action _ (.tail _ (.head _)))
    let m : M := .app "Message" [X σ "m"]
    let n := salt σ
    let s := response (X σ "r_cv1") (X σ "h2") (X σ "f")
    let parts := fun x => mul (X σ "sl") (X σ x)
    let bs : M := .app "BSN" [X σ "basename"]
    let tag := mul (X σ "f") (basePoint bs)
    let l : M := .app "L_J" [X σ "r_cv1",basePoint bs]
    have sent : Act ctx.ex "Host_Sends_Sigma" [P σ "PS",P σ "AS",key σ,
      packet m (parts "A") (parts "B") (parts "C") (parts "D") bs tag (hash n (X σ "c_tpm")) s n] (tick i) := seen
    have reply : Reply ctx (P σ "PS") (P σ "AS") n s := a.1
    have ok := exportedHash (ctx := ctx) (m := m) (a := parts "A") (b := parts "B")
      (c := parts "C") (d := parts "D") (r := X σ "r_cv1") (k := key σ)
      (bs := bs) (jTag := tag) (proofL := l) (w := X σ "S") (h := X σ "c_tpm") reply c.1 b c.2.2.1 rfl ⟨tick i,sent⟩
    have creds := c.2.2.2
    exact ⟨trivial,creds.1,creds.2.1,creds.2.2.1,creds.2.2.2,trivial,
      ⟨replyHead (r := X σ "r_cv1") (h := X σ "h2") (f := X σ "f") reply,other ctx "PointG1" _⟩,ok,
      fromReply (r := X σ "r_cv1") (h := X σ "h2") (f := X σ "f") reply,trivial,trivial,trivial⟩

end
end TPM_DAA_JoinSign_withFix_BSN.Unforgeable
