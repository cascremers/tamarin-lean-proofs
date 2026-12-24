import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a3b3.ReplayModel
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmReceiptOrigins

namespace GJMLocks.Response
open Tamarin.Semantics IndexedBudget
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev receiptBody (p : GFact FV PV E) := col 1 p
abbrev Account (H : Run) (i : Nat) (p : GFact FV PV E) :=
  let msg := receiptBody p
  Accounted H i (left msg) (left (right msg)) (right (right msg))

theorem userReceipt {H : Run} {i r σ} (f : Fire H.ex i r σ) (v : String) (sid m : M)
    (used : Pick H .user i (Q sid)) : Accounted H i (value σ v .pub) sid m := by
  obtain ⟨p,hp⟩ := sortedPub (H := H) f v
  rw [hp]
  exact .inr ⟨_,used,rfl⟩

private theorem counted57 {H : Run} {i σ} (f : Fire H.ex i R[57] σ) : Account H i (R[57].actions[1].inst E σ) := by
  obtain ⟨j,τ,locked,scope,key⟩ := lockFor57 (H := H) f
  apply Or.inr
  refine ⟨Q (raw σ "prog_11111211" .fresh),pick (d := .abort) f R[57].conclusions[0] (List.getElem_mem ..) rfl,?_⟩
  change ∃ j, ∃ hj : j < H.ex.seq.length, Locked H j (contract σ) ∧ Q (raw σ "prog_11111211" .fresh) = grant .abort (H.ex.seq[j]'hj).1
  refine ⟨j,locked.within,scope ▸ locked58 (H := H) locked,?_⟩
  rw [locked.same]
  exact (classNorm _).symm.trans ((congrArg Q key.symm).trans (classNorm _))

private theorem counted61 {H : Run} {i σ} (f : Fire H.ex i R[61] σ) : Account H i (R[61].actions[1].inst E σ) := by
  obtain ⟨j,τ,locked,scope,key⟩ := lockFor61 (H := H) f
  apply Or.inr
  refine ⟨Q (raw σ "lock6" .fresh),pick (d := .resolveB) f R[61].conclusions[0] (List.getElem_mem ..) rfl,?_⟩
  change ∃ j, ∃ hj : j < H.ex.seq.length, Locked H j (contract σ) ∧ Q (raw σ "lock6" .fresh) = grant .resolveB (H.ex.seq[j]'hj).1
  refine ⟨j,locked.within,scope ▸ locked58 (H := H) locked,?_⟩
  rw [locked.same]
  exact (classNorm _).symm.trans ((congrArg Q key.symm).trans (classNorm _))

private theorem counted64 {H : Run} {i σ} (f : Fire H.ex i R[64] σ) : Account H i (R[64].actions[1].inst E σ) := by
  obtain ⟨j,τ,locked,scope,key⟩ := lockFor64 (H := H) f
  apply Or.inr
  refine ⟨Q (raw σ "prog_111112211" .fresh),pick (d := .resolveA) f R[64].conclusions[0] (List.getElem_mem ..) rfl,?_⟩
  change ∃ j, ∃ hj : j < H.ex.seq.length, Locked H j (contract σ) ∧ Q (raw σ "prog_111112211" .fresh) = grant .resolveA (H.ex.seq[j]'hj).1
  refine ⟨j,locked.within,scope ▸ locked65 (H := H) locked,?_⟩
  rw [locked.same]
  exact (classNorm _).symm.trans ((congrArg Q key.symm).trans (classNorm _))

private theorem counted67 {H : Run} {i σ} (f : Fire H.ex i R[67] σ) : Account H i (R[67].actions[1].inst E σ) := by
  obtain ⟨j,τ,locked,scope,key⟩ := lockFor67 (H := H) f
  apply Or.inr
  refine ⟨Q (raw σ "lock6" .fresh),pick (d := .resolveB) f R[67].conclusions[0] (List.getElem_mem ..) rfl,?_⟩
  change ∃ j, ∃ hj : j < H.ex.seq.length, Locked H j (contract σ) ∧ Q (raw σ "lock6" .fresh) = grant .resolveB (H.ex.seq[j]'hj).1
  refine ⟨j,locked.within,scope ▸ locked65 (H := H) locked,?_⟩
  rw [locked.same]
  exact (classNorm _).symm.trans ((congrArg Q key.symm).trans (classNorm _))

private theorem counted71 {H : Run} {i σ} (f : Fire H.ex i R[71] σ) : Account H i (R[71].actions[1].inst E σ) := by
  obtain ⟨j,τ,locked,scope,key⟩ := lockFor71 (H := H) f
  apply Or.inr
  refine ⟨Q (raw σ "prog_111112221" .fresh),pick (d := .resolveB) f R[71].conclusions[0] (List.getElem_mem ..) rfl,?_⟩
  change ∃ j, ∃ hj : j < H.ex.seq.length, Locked H j (contract σ) ∧ Q (raw σ "prog_111112221" .fresh) = grant .resolveB (H.ex.seq[j]'hj).1
  refine ⟨j,locked.within,scope ▸ locked72 (H := H) locked,?_⟩
  rw [locked.same]
  exact (classNorm _).symm.trans ((congrArg Q key.symm).trans (classNorm _))

private theorem counted75 {H : Run} {i σ} (f : Fire H.ex i R[75] σ) : Account H i (R[75].actions[1].inst E σ) := by
  obtain ⟨j,τ,locked,scope,key⟩ := lockFor75 (H := H) f
  apply Or.inr
  refine ⟨Q (raw σ "lock7" .fresh),pick (d := .abort) f R[75].conclusions[0] (List.getElem_mem ..) rfl,?_⟩
  change ∃ j, ∃ hj : j < H.ex.seq.length, Locked H j (contract σ) ∧ Q (raw σ "lock7" .fresh) = grant .abort (H.ex.seq[j]'hj).1
  refine ⟨j,locked.within,scope ▸ locked72 (H := H) locked,?_⟩
  rw [locked.same]
  exact (classNorm _).symm.trans ((congrArg Q key.symm).trans (classNorm _))

private theorem counted78 {H : Run} {i σ} (f : Fire H.ex i R[78] σ) : Account H i (R[78].actions[1].inst E σ) := by
  obtain ⟨j,τ,locked,scope,key⟩ := lockFor78 (H := H) f
  apply Or.inr
  refine ⟨Q (raw σ "lock7" .fresh),pick (d := .resolveA) f R[78].conclusions[0] (List.getElem_mem ..) rfl,?_⟩
  change ∃ j, ∃ hj : j < H.ex.seq.length, Locked H j (contract σ) ∧ Q (raw σ "lock7" .fresh) = grant .resolveA (H.ex.seq[j]'hj).1
  refine ⟨j,locked.within,scope ▸ locked72 (H := H) locked,?_⟩
  rw [locked.same]
  exact (classNorm _).symm.trans ((congrArg Q key.symm).trans (classNorm _))

theorem account {H : Run} {a t} (event : H.ex.trace.actionOccursAt a t) (name : a.name = "Receive") :
    ∃ i, t = tick i ∧ Account H i a := by
  obtain ⟨ep,found,σ,i,f,rfl,rfl⟩ := Execution.fired_of_action (T := deep) H.valid event
  rw [name] at found
  change ep ∈ [(R[22],R[22].actions[1]), (R[28],R[28].actions[1]), (R[32],R[32].actions[1]), (R[48],R[48].actions[1]), (R[52],R[52].actions[1]), (R[57],R[57].actions[1]), (R[61],R[61].actions[1]), (R[64],R[64].actions[1]), (R[67],R[67].actions[1]), (R[71],R[71].actions[1]), (R[75],R[75].actions[1]), (R[78],R[78].actions[1]), (R[95],R[95].actions[0])] at found
  refine ⟨i,rfl,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply userReceipt f "A" (value σ "sida") _
    apply pick (H := H) f R[22].conclusions[0] (List.getElem_mem ..)
    exact congrArg some (classNorm _).symm
  · apply userReceipt f "A" (value σ "sida") _
    apply pick (H := H) f R[28].conclusions[0] (List.getElem_mem ..)
    exact congrArg some (classNorm _).symm
  · apply userReceipt f "A" (value σ "sida") _
    apply pick (H := H) f R[32].conclusions[0] (List.getElem_mem ..)
    exact congrArg some (classNorm _).symm
  · apply userReceipt f "B" (value σ "sidb") _
    apply pick (H := H) f R[48].conclusions[0] (List.getElem_mem ..)
    exact congrArg some (classNorm _).symm
  · apply userReceipt f "B" (value σ "sidb") _
    apply pick (H := H) f R[52].conclusions[0] (List.getElem_mem ..)
    exact congrArg some (classNorm _).symm
  · exact counted57 f
  · exact counted61 f
  · exact counted64 f
  · exact counted67 f
  · exact counted71 f
  · exact counted75 f
  · exact counted78 f
  · exact .inl (corruptHistory f)
end
end GJMLocks.Response

namespace GJMLocks
open Tamarin.Semantics Response
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- Two receipts of the same packet coincide unless their recipient was corrupted. -/
theorem cleanup_proof : cleanup := by
  intro tr adm θ ht x1 _ x2 _ x _ sid _ m _ t u pairEvents
  obtain ⟨ex,ok,rfl⟩ := adm.1
  let H : Run := ⟨ex,ok,adm,θ,ht⟩
  obtain ⟨i,rfl,first⟩ := account (H := H) pairEvents.1 rfl
  obtain ⟨j,rfl,second⟩ := account (H := H) pairEvents.2 rfl
  change Accounted H i (norm x) (norm sid) (norm m) at first
  change Accounted H j (norm x) (norm sid) (norm m) at second
  have corrupted (e : ∃ t, Act ex "Corrupt" [norm x] t) : ∃ t, Act ex "Corrupt" [x] t := by
    obtain ⟨t,a⟩ := e
    simpa only [Act,List.map_cons,List.map_nil,classNorm] using (Exists.intro t a : ∃ t, Act ex "Corrupt" [norm x] t)
  rcases first with c|⟨a,useA,linkA⟩
  · exact .inr (corrupted c)
  rcases second with c|⟨b,useB,linkB⟩
  · exact .inr (corrupted c)
  obtain rfl := sameLink linkA linkB
  exact .inl (congrArg tick (sameReceipt useA useB))

end GJMLocks
