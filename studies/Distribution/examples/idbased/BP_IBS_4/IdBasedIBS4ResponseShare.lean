import Distribution.examples.idbased.Shared.IdBasedIBS4Invariant

namespace BP_IBS_4.Signature
open Tamarin.Semantics Exposure
set_option maxHeartbeats 6000000
noncomputable section

/-- At each pair projection observe the parity of the selected exponent.
Point multiplication adds the scalar, so an honest public share identifies
its fresh exponent. -/
def shareModel (tag : Nat) : EquationModel FV PV Bits where
  fresh x := flag (x == tag)
  pub _ := clear
  app f xs := (if f.text == "pmult" then Op.xor else operation f).run xs

theorem shareRespects (tag : Nat) : (shareModel tag).Respects E := by
  intro e mem σ
  repeat' first
    | exact (List.not_mem_nil mem).elim
    | obtain rfl | mem := List.mem_cons.mp mem
  all_goals first | rfl | funext p
  all_goals first
    | rfl
    | apply Bool.xor_comm
    | apply Eq.symm; apply Bool.xor_assoc
    | apply Bool.xor_assoc
    | apply Bool.false_xor
    | apply Bool.xor_self
    | apply Bool.xor_false
    | apply bitCancelRight
    | apply bitCancelLeft
    | apply bitCancelMiddle

theorem shareFresh {a b : Nat} (same : cls (share (.fresh a)) = cls (share (.fresh b))) : a = b := by
  have observed := congrFun (congrArg ((shareModel a).onClass (shareRespects a)) same) []
  change ((a == a) ^^ false) = ((b == a) ^^ false) at observed
  exact (beq_iff_eq.mp (by simpa only [Bool.xor_false,beq_self_eq_true] using observed.symm)).symm

theorem sameResponse {ex : Exe} (valid : Valid ex) {i j σ τ}
    (f : Fire ex i R[7] σ) (g : Fire ex j R[7] τ)
    (same : cls (share (F σ "b")) = cls (share (F τ "b"))) : i = j := by
  obtain ⟨x,hx⟩ := f.sorted ⟨"b",.fresh⟩
  obtain ⟨y,hy⟩ := g.sorted ⟨"b",.fresh⟩
  change F σ "b" = .fresh x at hx
  change F τ "b" = .fresh y at hy
  rw [hx,hy] at same
  obtain rfl := shareFresh same
  exact ex.fresh_consumers_unique valid
    (fun r hr p hp => bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (show R.all (fun r => r.conclusions.all (·.name != "Fr")) = true by decide +kernel) r hr) p hp))
    (cls (.fresh x)) f.within g.within (by rw [f.same,← hx]; exact List.Mem.tail _ (.head _))
    (by rw [g.same,← hy]; exact List.Mem.tail _ (.head _))

end
end BP_IBS_4.Signature
