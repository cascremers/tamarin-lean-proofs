import External.emverify_visa_dda.Visa_DDA_Low_Fix.CardRecords

namespace Visa_DDA_Low_Fix.TerminalFlow
open Tamarin.Semantics GroundExecution CorpusLarge.Visa SigningRegistration SignedRecords Certificates CardRecords
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

abbrev leftQ (x : m.Q) := MsgE.applySym "fst" [x]
abbrev rightQ (x : m.Q) := MsgE.applySym "snd" [x]
theorem leftQ_pair (a b : m.Q) : leftQ (qpair a b) = a := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  rw [← liftPair x y]
  exact TupleTags.left_pair (by decide +kernel) x y
theorem rightQ_pair (a b : m.Q) : rightQ (qpair a b) = b := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  rw [← liftPair x y]
  exact TupleTags.right_pair (by decide +kernel) x y

abbrev rawTx (p a c d t x j : Message) := pair p (pair a (pair c (pair d (pair t (pair x j)))))
theorem liftTx (p a c d t x j : Message) : cls (rawTx p a c d t x j) = transaction (cls p) (cls a) (cls c) (cls d) (cls t) (cls x) (cls j) := by
  unfold rawTx
  rw [liftPair p _, liftPair a _, liftPair c _, liftPair d _, liftPair t _, liftPair x j]
abbrev isDDA (t : m.Q) := leftQ (leftQ (rightQ t)) = cls (lit "DDA")
abbrev Confirmed (ex : m.Exe) (i : Nat) (ca bank t : m.Q) :=
  isDDA t → Clean m ex ca → Clean m ex bank → Clean m ex (leftQ t) → Evidence ex i (leftQ t) bank t

theorem advance {ex i j ca bank t} (h : Confirmed ex i ca bank t) (before : i < j) : Confirmed ex j ca bank t :=
  fun mode a b c => (h mode a b c).earlier before

abbrev atCol (f : GFact FV PV E) (i : Nat) := (f.args[i]?).getD (cls (lit ""))
private def state (ex : m.Exe) (i : Nat) (f : GFact FV PV E) (offset : Nat) := Confirmed ex i (atCol f 4) (atCol f 5)
  (transaction (atCol f 1) (atCol f 3) (atCol f (11+offset)) (atCol f 2) (atCol f (10+offset)) (atCol f (8+offset)) (atCol f (7+offset)))

variable {ex : m.Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include adm valid in
private theorem cvm {i r σ} (use : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (label : p.name = "Terminal_Ready_For_CVM_Visa") : state ex i (p.inst E σ) 1 := by
  obtain ⟨ep,he,τ,j,lt,made,same⟩ := use.origin valid p mem
  rw [label] at he
  change ep ∈ [(R[47],R[47].conclusions[0]),(R[48],R[48].conclusions[0])] at he
  rw [← same]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · intro mode
    have tag : leftQ (leftQ (rightQ (transaction _ (cls (pair (lit "EMV") (v τ "furtherData"))) _ _ _ _ _))) = cls (lit "DDA") := mode
    rw [rightQ_pair,leftQ_pair,liftPair,leftQ_pair] at tag
    exact (distinctFreeMessages (lit "EMV") (lit "DDA") rfl rfl (by decide) tag).elim
  · intro _ ca bank pan
    change Clean m ex (leftQ (transaction _ _ _ _ _ _ _)) at pan
    rw [leftQ_pair] at pan
    have proof := (cardRecord adm valid made ca bank pan).earlier lt
    change Evidence ex i (leftQ (transaction _ _ _ _ _ _ _)) _ _
    rw [leftQ_pair]
    exact proof

include adm valid in
theorem terminalSend {i σ} (send : Execution.Fired T ex i R[52] σ) :
    Confirmed ex i (cls (pub σ "CA")) (cls (pub σ "Bank")) (cls (R[52].conclusions[0].args[5].inst σ)) := by
  obtain ⟨ep,he,τ,j,lt,stage,same⟩ := send.origin valid R[52].premises[0] (List.getElem_mem ..)
  have receipt : state ex i (R[52].premises[0].inst E σ) 0 := by
    rw [← same]
    change ep ∈ [(R[49],R[49].conclusions[0]),(R[50],R[50].conclusions[0]),(R[51],R[51].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact advance (cvm adm valid stage R[49].premises[0] (List.getElem_mem ..) rfl) lt
    · exact advance (cvm adm valid stage R[50].premises[0] (List.getElem_mem ..) rfl) lt
    · exact advance (cvm adm valid stage R[51].premises[0] (List.getElem_mem ..) rfl) lt
  change Confirmed ex i _ _ (cls (rawTx _ _ _ _ _ _ _))
  rw [liftTx]
  exact receipt

end
end Visa_DDA_Low_Fix.TerminalFlow
