import Distribution.examples.sapic.export.States.scytl_voting_system.ReplayModel
import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlUnlock

namespace Scytl_Voting_System
open Tamarin.Semantics Safety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

-- Two entries for one client cannot be separated by a lock acquisition.
-- The first unlock is after the insert, yet the next lookup must precede it.
private theorem noEarlier {ex : Exe} (valid : Valid ex)
    (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV)
    (ht : θ.RespectsSorts deep.sig) {id b c : M} (hi : id.Built deep.sig)
    (hb : b.Built deep.sig) (x : Entry ex (Q id) (Q b)) (y : Entry ex (Q id) (Q c))
    (lt : x.start < y.start) : False := by
  have empty : ex.trace.actionOccursAt ⟨"IsNotSet",false,[Q id]⟩ (time y.lookup) := by
    have h : ex.trace.actionOccursAt ⟨"IsNotSet",false,[cid y.m]⟩ (time y.lookup) :=
      (y.empty.firingAt valid).action R[63].actions[0] (.head _)
    rw [y.client] at h
    exact h
  have inserted : ex.trace.actionOccursAt ⟨"Insert",false,[Q id,Q b]⟩ (time x.update) := by
    have h : ex.trace.actionOccursAt ⟨"Insert",false,[cid x.z,Q (ballot x.z)]⟩ (time x.update) :=
      (x.stored.firingAt valid).action R[66].actions[0] (.head _)
    rw [x.index, x.value] at h
    exact h
  have before := adm.2 deep.restrictions[1] (List.getElem_mem ..) θ ht
    id hi (time y.lookup) empty (time x.update) b hb inserted
  have same := sameTable valid adm θ ht x.opened y.opened
  have a : ex.trace.actionOccursAt
      ⟨"Lock_0",false,[Q (.pub "0".toUTF8),lock x.a,table x.a]⟩ (time x.start) :=
    (x.opened.firingAt valid).action R[61].actions[0] (.head _)
  have d : ex.trace.actionOccursAt
      ⟨"Lock",false,[Q (.pub "0".toUTF8),lock y.a,table x.a]⟩ (time y.start) := by
    rw [same]
    exact (y.opened.firingAt valid).action R[61].actions[1] (.tail _ (.head _))
  have serial := adm.2 deep.restrictions[5] (List.getElem_mem ..) θ ht
    (.pub "0".toUTF8) (.pub _) (.pub "0".toUTF8) (.pub _)
    (val x.a "lock") (x.opened.sorted ⟨"lock",.msg⟩)
    (val x.a "locktb.1") (x.opened.sorted ⟨"locktb.1",.msg⟩)
    (val y.a "lock") (y.opened.sorted ⟨"lock",.msg⟩)
    (time x.start) (time y.start) ⟨a,d⟩
  have earlier : time x.start < time y.start := by
    unfold time
    exact_mod_cast Nat.add_lt_add_right lt 1
  have later : time y.start < time y.lookup := by
    unfold time
    exact_mod_cast Nat.add_lt_add_right y.before 1
  rcases serial with (⟨_,u,⟨⟨⟨⟨release,_⟩,limit⟩,_⟩,_⟩,_⟩ | rev) | eq
  · have h := unlock valid x release
    exact Std.lt_irrefl (Std.lt_trans h (Std.lt_trans limit (Std.lt_trans later before)))
  · exact Std.lt_irrefl (Std.lt_trans earlier rev)
  · change time x.start = time y.start at eq
    rw [eq] at earlier
    exact Std.lt_irrefl earlier

theorem single_vote_proof : single_vote := by
  intro tr adm θ ht id hi b hb c hc i j ⟨left,right⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨x⟩ := entry valid (id := Q id) (b := Q b) (t := i) left
  obtain ⟨y⟩ := entry valid (id := Q id) (b := Q c) (t := j) right
  have a := noEarlier valid adm θ ht hi hb x y
  have d := noEarlier valid adm θ ht hi hc y x
  exact Msg.cls_eq_iff.mp (equal valid x y (Nat.le_antisymm (Nat.le_of_not_gt d) (Nat.le_of_not_gt a)))

end Scytl_Voting_System
