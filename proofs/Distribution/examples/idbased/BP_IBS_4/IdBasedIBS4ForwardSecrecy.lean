import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4SecretSessions
import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4EventOrder

namespace BP_IBS_4.Signature.Secrecy
open Tamarin.Semantics
noncomputable section

theorem fireInFull {ex : Exe} {n i r σ} (f : Fire (ex.take n) i r σ) : Fire ex i r σ := by
  have inside := f.within
  change i < (ex.seq.take n).length at inside
  rw [List.length_take] at inside
  exact ⟨f.sorted,by omega,by simpa only [Execution.take,List.getElem_take] using f.same⟩

theorem fullKey {ex : Exe} {n k} (h : HonestKey (ex.take n) k) : HonestKey ex k := by
  obtain ⟨i,σ,j,τ,init,resp,reply,offer,key⟩ := h
  exact ⟨i,σ,j,τ,fireInFull init,fireInFull resp,reply,offer,key⟩

abbrev message (x y k : M) := pair x (pair y k)
abbrev rev (ex : Exe) (k id : C) (t : Rat) := ex.trace.actionOccursAt ⟨"Reveal",false,[k,id]⟩ t

theorem disjoint {ex : Exe} (valid : Valid ex) {a b k : M} {t : Rat} (commit : Act ex "Commit" a b k t)
    {kind id : C} (reveal : rev ex kind id t) : False := by
  obtain ⟨ep,found,σ,i,f,rfl,_⟩ := Execution.fired_of_action (T := deep) valid commit
  obtain ⟨rp,where_,τ,j,g,eq,_⟩ := Execution.fired_of_action (T := deep) valid reveal
  change ep ∈ [(R[8],R[8].actions[7]),(R[9],R[9].actions[3])] at found
  change rp ∈ [(R[0],R[0].actions[0]),(R[1],R[1].actions[0]),(R[2],R[2].actions[0])] at where_
  have ij : i = j := Nat.add_right_cancel (show i + 1 = j + 1 by exact_mod_cast eq)
  subst j
  have size := congrArg (fun gr : GroundRuleInstance FV PV E => gr.actions.length) (f.same.symm.trans g.same)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found where_
  rcases found with rfl | rfl <;> rcases where_ with rfl | rfl | rfl
  all_goals first | exact (by decide : (8 : Nat) ≠ 1) size | exact (by decide : (5 : Nat) ≠ 1) size

theorem committedKey {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {a b x y k : M} {t}
    (commit : Act ex "Commit" a b (message x y k) t)
    (na : NoUser ex (cls a)) (nb : NoUser ex (cls b)) (nm : NoMaster ex) : HonestKey ex (cls k) := by
  obtain ⟨ep,found,σ,i,f,_,seen⟩ := Execution.fired_of_action (T := deep) valid commit
  change ep ∈ [(R[8],R[8].actions[7]),(R[9],R[9].actions[3])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl
  · have key : cls (kI σ) = cls k := (fields (fields (Option.some.inj (congrArg (fun q : GFact FV PV E => q.args[2]?) seen))).2).2
    have id : cls (V σ "Resp") = cls b := Option.some.inj (congrArg (fun q : GFact FV PV E => q.args[1]?) seen)
    exact key ▸ honestI valid adm θ sorts f (id.symm ▸ nb) nm
  · have key : cls (V σ "key") = cls k := (fields (fields (Option.some.inj (congrArg (fun q : GFact FV PV E => q.args[2]?) seen))).2).2
    have ia : cls (V σ "Ini") = cls b := Option.some.inj (congrArg (fun q : GFact FV PV E => q.args[1]?) seen)
    have ib : cls (V σ "Resp") = cls a := Option.some.inj (congrArg (fun q : GFact FV PV E => q.args[0]?) seen)
    refine key ▸ honestR valid adm θ sorts f (ia.symm ▸ nb) nm ?_
    intro l υ _ payload
    have matchId : cls (V υ "Resp") = cls a := (fields (fields payload).2).2.trans ib
    exact matchId.symm ▸ na

abbrev Before (ex : Exe) (id : C) (t : Rat) := ∀ u, rev ex (cls (lit "ID_SIGN")) id u → ¬u < t

theorem forward {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {a b x y k : M} {t}
    (commit : Act ex "Commit" a b (message x y k) t)
    (na : Before ex (cls a) t) (nb : Before ex (cls b) t) (none : NoAuthority ex) :
    ¬∃ j, ex.trace.actionOccursAt ⟨"K",false,[cls k]⟩ j := by
  have observed := commit
  obtain ⟨n,tEq,_⟩ := observed
  have full : Act ex "Commit" a b (message x y k) n := tEq ▸ commit
  let small := ex.take n
  have lift {f q} (h : small.trace.actionOccursAt f q) := (onPrefix n).mp (ex.trace_take n ▸ h)
  have cut : Act small "Commit" a b (message x y k) n := by
    unfold Act; rw [ex.trace_take]; exact (onPrefix n).mpr ⟨full,Rat.le_refl⟩
  have hidden {id} (past : Before ex id t) : NoUser small id := by
    intro q h
    obtain ⟨orig,le⟩ := lift h
    apply past q orig
    rw [tEq]
    exact Rat.lt_of_le_of_ne le (fun eq => disjoint valid full (eq ▸ orig))
  have ok := ex.valid_take valid n
  have prefixAdm := Theory.admissible_take adm (by decide +kernel) n
  have nm : NoMaster small := fun q h => none (lit "SIGN") (.pub _) q (lift h).1
  have result := fullKey (committedKey ok ((ex.trace_take n).symm ▸ prefixAdm) θ sorts cut (hidden na) (hidden nb) nm)
  exact fun ⟨j,h⟩ => privateKey valid none (negativeIndex valid none result) j h

end
end BP_IBS_4.Signature.Secrecy
