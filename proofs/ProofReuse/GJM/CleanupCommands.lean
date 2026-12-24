import Distribution.Shared.SharedProofCommands

namespace GjmCleanupCommands
open Lean Elab Command

private def session := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/Shared/GjmSessionData.lean"
private def budgets := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/Shared/GjmReceiptBudgets.lean"
private def origins := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/Shared/GjmReceiptOrigins.lean"
private def finalProof := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/GJMLocks_a3b3/GjmA3b3CleanupProofs.lean"

def algebra := SharedProofCommands.check "GJM message equations" session

/-- The simulated-signature paths introduce additional linear session states.
The trusted party uses the same three locks and the same receipt classes. -/
def budgeting : CommandElabM Unit := do
  let mut src := budgets
  src := src.replace "| .user => [(\"State_11111111\",6),\n      (\"State_111111111\",6),\n      (\"State_1111111111\",6),\n      (\"State_111111111111\",7),\n      (\"State_1111111111111\",7),\n      (\"State_11111111111111\",7),\n      (\"State_1111111111111121\",7),\n      (\"State_111111111121\",6),\n      (\"State_1111112111\",8),\n      (\"State_11111121111\",8),\n      (\"State_111111211111\",8),\n      (\"State_11111121111121\",8)]" "| .user => [(\"State_11111111\",6),\n      (\"State_111111111\",6),\n      (\"State_1111111111\",6),\n      (\"State_111111111111\",6),\n      (\"State_1111111111111\",6),\n      (\"State_111111111111121\",6),\n      (\"State_1111111111211\",6),\n      (\"State_11111111112111\",6),\n      (\"State_1111111111211121\",6),\n      (\"State_1111111111221\",6),\n      (\"State_1111112111\",7),\n      (\"State_11111121111\",7),\n      (\"State_111111211111\",7),\n      (\"State_11111121111121\",7),\n      (\"State_1111112211\",7),\n      (\"State_11111122111\",7),\n      (\"State_111111221111\",7),\n      (\"State_11111122111121\",7)]"
  src := src.replace "| .user => [(\"State_11111111111111211\",8),\n      (\"State_11111111112111\",7),\n      (\"State_11111111112121\",7),\n      (\"State_1111112111112111\",9),\n      (\"State_1111112111112121\",9)]" "| .user => [(\"State_1111111111111211\",7),\n      (\"State_11111111112111211\",7),\n      (\"State_111111111122111\",7),\n      (\"State_111111111122121\",7),\n      (\"State_1111112111112111\",8),\n      (\"State_1111112111112121\",8),\n      (\"State_1111112211112111\",8),\n      (\"State_1111112211112121\",8)]"
  SharedProofCommands.check "GJM receipt budgets" src

/-- The fake-PCS export adds 23 responder rules before the trusted party.
Update rule indices from the end so that an already mapped index is stable. -/
private def shifted (text : String) : String := Id.run do
  let mut s := text
  for i in (List.range' 57 40).reverse do
    s := s.replace s!"R[{i}]" s!"R[{i+23}]"
  return s

def history : CommandElabM Unit := do
  let mut src := shifted origins
  src := src.replace "deep.restrictions[4]" "@RESTRICTION2@"
  src := src.replace "deep.restrictions[10]" "@RESTRICTION9@"
  src := src.replace "deep.restrictions[12]" "@RESTRICTION13@"
  src := src.replace "@RESTRICTION2@" "deep.restrictions[2]"
  src := src.replace "@RESTRICTION9@" "deep.restrictions[9]"
  src := src.replace "@RESTRICTION13@" "deep.restrictions[13]"
  SharedProofCommands.check "GJM lock histories" src

def conclude : CommandElabM Unit := do
  let [start,end_] := finalProof.splitOn "\ntheorem account {" | throwError "expected receipt classification"
  let [_,tail] := end_.splitOn "\nend\nend GJMLocks.Response" | throwError "expected the cleanup statement"
  let head := shifted start
  let cases := "theorem account {H : Run} {a t} (event : H.ex.trace.actionOccursAt a t) (name : a.name = \"Receive\") :\n    ∃ i, t = tick i ∧ Account H i a := by\n  obtain ⟨ep,found,σ,i,f,rfl,rfl⟩ := Execution.fired_of_action (T := deep) H.valid event\n  rw [name] at found\n  change ep ∈ [(R[20],R[20].actions[1]), (R[31],R[31].actions[1]), (R[36],R[36].actions[1]), (R[40],R[40].actions[1]), (R[54],R[54].actions[1]), (R[58],R[58].actions[1]), (R[72],R[72].actions[1]), (R[76],R[76].actions[1]), (R[80],R[80].actions[1]), (R[84],R[84].actions[1]), (R[87],R[87].actions[1]), (R[90],R[90].actions[1]), (R[94],R[94].actions[1]), (R[98],R[98].actions[1]), (R[101],R[101].actions[1]), (R[118],R[118].actions[0])] at found\n  refine ⟨i,rfl,?_⟩\n  simp only [List.mem_cons,List.not_mem_nil,or_false] at found\n  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl\n  · apply userReceipt f \"A\" (value σ \"sida\") _\n    apply pick (H := H) f R[20].conclusions[0] (List.getElem_mem ..)\n    exact congrArg some (classNorm _).symm\n  · apply userReceipt f \"A\" (value σ \"sida\") _\n    apply pick (H := H) f R[31].conclusions[0] (List.getElem_mem ..)\n    exact congrArg some (classNorm _).symm\n  · apply userReceipt f \"A\" (value σ \"sida\") _\n    apply pick (H := H) f R[36].conclusions[0] (List.getElem_mem ..)\n    exact congrArg some (classNorm _).symm\n  · apply userReceipt f \"A\" (value σ \"sida\") _\n    apply pick (H := H) f R[40].conclusions[0] (List.getElem_mem ..)\n    exact congrArg some (classNorm _).symm\n  · apply userReceipt f \"B\" (value σ \"sidb\") _\n    apply pick (H := H) f R[54].conclusions[0] (List.getElem_mem ..)\n    exact congrArg some (classNorm _).symm\n  · apply userReceipt f \"B\" (value σ \"sidb\") _\n    apply pick (H := H) f R[58].conclusions[0] (List.getElem_mem ..)\n    exact congrArg some (classNorm _).symm\n  · apply userReceipt f \"B\" (value σ \"sidb\") _\n    apply pick (H := H) f R[72].conclusions[0] (List.getElem_mem ..)\n    exact congrArg some (classNorm _).symm\n  · apply userReceipt f \"B\" (value σ \"sidb\") _\n    apply pick (H := H) f R[76].conclusions[0] (List.getElem_mem ..)\n    exact congrArg some (classNorm _).symm\n  · exact counted57 f\n  · exact counted61 f\n  · exact counted64 f\n  · exact counted67 f\n  · exact counted71 f\n  · exact counted75 f\n  · exact counted78 f\n  · exact .inl (corruptHistory f)\n"
  SharedProofCommands.check "GJM receipt classification" (head ++ "\n" ++ cases ++ "\nend\nend GJMLocks.Response" ++ tail.replace "theorem cleanup_proof " "theorem cleanupChecked ")

end GjmCleanupCommands
