import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4SessionAgreement
import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4CommitUniqueness
import TamarinDyLean.ProtocolProofs.TracePrefix

namespace BP_IBS_4.Signature
open Tamarin.Semantics
noncomputable section

theorem onPrefix {tr : Trace FV PV E} {f t} (n : Nat) :
    Trace.actionOccursAt (tr.take n) f t ↔ tr.actionOccursAt f t ∧ t ≤ (n : Rat) := by
  constructor
  · rintro ⟨k,rfl,⟨positive,bound⟩,event⟩
    rw [List.length_take] at bound
    have inside : k-1 < n := by omega
    exact ⟨⟨k,rfl,⟨positive,by omega⟩,by simpa [Trace.at,List.getElem?_take,inside] using event⟩,
      by exact_mod_cast (show k ≤ n by omega)⟩
  · rintro ⟨⟨k,rfl,⟨positive,bound⟩,event⟩,le⟩
    have hn : k ≤ n := by exact_mod_cast le
    have inside : k-1 < n := by omega
    exact ⟨k,rfl,⟨positive,by rw [List.length_take]; omega⟩,by simpa [Trace.at,List.getElem?_take,inside] using event⟩

theorem commitIAt {ex : Exe} (valid : Valid ex) {a b key : M} {t : Rat}
    (commit : Act ex "Commit" a b (body "Initiator" "Responder" key) t) :
    ∃ i σ, Fire ex i R[8] σ ∧ t = timeOf i ∧ cls (kI σ) = cls key := by
  obtain ⟨ep,found,σ,i,f,time,seen⟩ := Execution.fired_of_action (T := deep) valid commit
  change ep ∈ [(R[8],R[8].actions[7]),(R[9],R[9].actions[3])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl
  · have eq := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) seen)
    exact ⟨i,σ,f,time,(fields (fields eq).2).2⟩
  · have eq := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) seen)
    exact (rolesDistinct (fields eq).1.symm).elim

theorem runRAt {ex : Exe} (valid : Valid ex) {a b key : M} {t : Rat}
    (run : Act ex "Running" a b (body "Responder" "Initiator" key) t) :
    ∃ i σ, Fire ex i R[7] σ ∧ t = timeOf i := by
  obtain ⟨ep,found,σ,i,f,time,seen⟩ := Execution.fired_of_action (T := deep) valid run
  change ep ∈ [(R[7],R[7].actions[6]),(R[8],R[8].actions[6])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl
  · exact ⟨i,σ,f,time⟩
  · have eq := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) seen)
    exact (rolesDistinct (fields eq).1).elim

theorem earlierI {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {a b key : M} {t : Rat}
    (commit : Act ex "Commit" a b (body "Initiator" "Responder" key) t)
    (nu : NoUser ex (cls b)) (nm : NoMaster ex) :
    ∃ j, Act ex "Running" b a (body "Responder" "Initiator" key) j ∧ j < t := by
  obtain ⟨i,σ,f,rfl,_⟩ := commitIAt valid commit
  have cut := Theory.admissible_take adm (by decide +kernel) (i+1)
  obtain ⟨small,ok,eq⟩ := cut.1
  have smallCommit : Act small "Commit" a b (body "Initiator" "Responder" key) (timeOf i) := by
    unfold Act; rw [eq]; exact (onPrefix _).mpr ⟨commit,Rat.le_refl⟩
  have lift {fact q} (h : small.trace.actionOccursAt fact q) := (onPrefix _).mp (eq ▸ h)
  obtain ⟨j,hj⟩ := agreedI ok (eq.symm ▸ cut) θ sorts smallCommit
    (fun q h => nu q (lift h).1) (fun q h => nm q (lift h).1)
  obtain ⟨full,le⟩ := lift hj
  refine ⟨j,full,Rat.lt_of_le_of_ne le ?_⟩
  rintro rfl
  obtain ⟨k,τ,g,e⟩ := runRAt valid full
  have same : i = k := by unfold timeOf at e; exact Nat.add_right_cancel (show i + 1 = k + 1 by exact_mod_cast e)
  subst k
  have sizes := congrArg (fun gr : GroundRuleInstance FV PV E => gr.actions.length) (f.same.symm.trans g.same)
  exact (by decide : (8 : Nat) ≠ 7) sizes

end
end BP_IBS_4.Signature
