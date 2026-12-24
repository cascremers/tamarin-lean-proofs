import External.imessage_pq3.model.KemUse
import External.imessage_pq3.model.RootKnowledge
import External.imessage_pq3.model.RootGrowth

namespace iMessagePQ3.KemHistory
open Tamarin.Semantics GroundExecution CausalPredecessor SessionIndex SignatureViews KemUse RootPhases
open SessionEvents (T R Q row)
open RatchetKeys (Material)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private def fields : List TermProjection := [⟨"Session",false,[.arg 3,.arg 6,.arg 11,.arg 12,.arg 13]⟩]
def frame (k : Phase) (σ : GSubst FV PV) := [cls (pub σ "Me"),cls (pub σ "Them"),cls (k.secret σ 2),cls (k.secret σ 3),cls (k.step.root.inst σ)]

def Prior (ex : Exe) (i : Nat) (me them ss pk root : Q) := ∃ k : Phase, ∃ j τ, j < i ∧
  Execution.Fired T ex j k.step.rule τ ∧ frame k τ = [me,them,ss,pk,root]

private theorem prior {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (issue : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) {me them ss pk root}
    (held : StateProvenance.key (KeyExpr.classAlgebra FV PV E) fields (p.inst E σ) = some [me,them,ss,pk,root]) :
    Prior ex i me them ss pk root := by
  obtain ⟨ep,he,τ,j,lt,src,data⟩ := StateProvenance.originIn fields
    [(R[12],R[12].conclusions[1]),(R[14],R[14].conclusions[0]),(R[18],R[18].conclusions[1]),(R[19],R[19].conclusions[1]),(R[20],R[20].conclusions[0]),(R[21],R[21].conclusions[0])]
    (by decide +kernel) valid issue p mem held
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.firstSend,j,τ,lt,src,Option.some.inj data⟩
  · exact ⟨.firstRecv,j,τ,lt,src,Option.some.inj data⟩
  · exact ⟨.newSend,j,τ,lt,src,Option.some.inj data⟩
  · exact ⟨.keepSend,j,τ,lt,src,Option.some.inj data⟩
  · exact ⟨.keepRecv,j,τ,lt,src,Option.some.inj data⟩
  · exact ⟨.newRecv,j,τ,lt,src,Option.some.inj data⟩

theorem alternatives {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : Phase) {i σ} (issue : Execution.Fired T ex i k.step.rule σ)
    (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i) :
    (Nonempty (Source ex (cls (pub σ "Me")) (cls (pub σ "Them")) (cls (k.material valid issue).kem.term) (cls (k.secret σ 3))) ∧
      cls (k.material valid issue).kem.term = cls (k.secret σ 2)) ∨
    (cls (k.material valid issue).kem.term = cls (lit "0") ∧
      Prior ex i (cls (pub σ "Me")) (cls (pub σ "Them")) (cls (k.secret σ 2)) (cls (k.secret σ 3)) (cls (k.material valid issue).previous.term)) := by
  cases k with
  | firstSend => exact Or.inl ⟨sent adm valid .start issue quiet,rfl⟩
  | firstRecv => exact Or.inl ⟨received adm valid .start issue quiet,rfl⟩
  | newSend => exact Or.inl ⟨sent adm valid .ratchet issue quiet,rfl⟩
  | newRecv => exact Or.inl ⟨received adm valid .ratchet issue quiet,rfl⟩
  | keepSend => exact Or.inr ⟨rfl,prior valid issue R[19].premises[3] (List.getElem_mem ..) rfl⟩
  | keepRecv => exact Or.inr ⟨rfl,prior valid issue R[20].premises[1] (List.getElem_mem ..) rfl⟩

end iMessagePQ3.KemHistory
