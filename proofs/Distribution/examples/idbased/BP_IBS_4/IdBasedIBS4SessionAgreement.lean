import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4Sessions

namespace BP_IBS_4.Signature
open Tamarin.Semantics
noncomputable section

/-- Pairing symmetry identifies the two session keys once both signature
checks refer to the same ephemeral shares and the same authority. -/
theorem keysMatch {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {i j σ τ}
    (init : Fire ex i R[8] σ) (resp : Fire ex j R[7] τ)
    (reply : cls (share (F τ "b")) = cls (V σ "resp_share"))
    (offer : cls (V τ "ini_share") = cls (V σ "ini_share")) : cls (kR τ) = cls (kI σ) := by
  have initiator := Execution.Fired.premise_invariant (T := deep) valid (session ex) sessionStep init R[8].premises[0] (.head _)
  have responder := Execution.Fired.premise_invariant (T := deep) valid (session ex) sessionStep resp R[7].premises[0] (.head _)
  change Auth ex (cls (V σ "Auth_pk")) ∧ cls (V σ "ini_share") = pmQ (cls (F σ "a")) base at initiator
  change Auth ex (cls (V τ "Auth_pk")) at responder
  obtain ⟨master,ha,hb⟩ := sameAuth valid adm θ sorts initiator.1 responder
  unfold kR kI
  rw [keyClass,keyClass,ha,hb,offer,initiator.2,← reply,← binaryClass]
  exact keyExchange _ _ _

theorem agreedI {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {a b t : M} {u : Rat}
    (commit : Act ex "Commit" a b (body "Initiator" "Responder" t) u)
    (nu : NoUser ex (cls b)) (nm : NoMaster ex) :
    ∃ j, Act ex "Running" b a (body "Responder" "Initiator" t) j := by
  obtain ⟨i,σ,j,τ,init,resp,hb,ha,hk,reply,offer⟩ := matchI valid adm θ sorts commit nu nm
  have eq := (keysMatch valid adm θ sorts init resp reply offer).trans hk
  have same (x y : M) (h : cls x = cls y) : cls (body "Responder" "Initiator" x) = cls (body "Responder" "Initiator" y) := by
    unfold body pair
    simp only [← binaryClass,h]
  have seen := (resp.firingAt valid).action R[7].actions[6] (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
  change Act ex "Running" (V τ "Resp") (V τ "Ini") (body "Responder" "Initiator" (kR τ)) (timeOf j) at seen
  unfold Act at seen ⊢
  rw [hb,ha,same _ _ eq] at seen
  exact ⟨_,seen⟩

end
end BP_IBS_4.Signature
