import Distribution.Shared.SharedProofCommands

namespace GjmResponderTemplates
open Lean Elab Command

/-- B's delivery argument uses the same receiving rules in the four
fake-PCS exports. Each copy elaborates the proof against its own rules, actions and trace type. -/
def delivery : CommandElabM Unit := do
  let src := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/GJMLocks_fakepcs_timelinessB/GjmResponderTimelinessProofs.lean"
  let [_, rest] := src.splitOn "\n#tamarin_origin_kit " | throwError "expected responder origins"
  let [body, _] := rest.splitOn "\n/-- Each responder" | throwError "expected responder theorem"
  -- The progress restriction for the already-resolved TTP precedes the abort rule here.
  let body := body.replace "-, whenResolved, whenAborted" "whenResolved, -, whenAborted"
  SharedProofCommands.check "GJM response delivery" ("#tamarin_origin_kit " ++ body)

/-- These three exports omit the auxiliary Bstarted event of the timelinessB export.
Their progress proof follows the shorter sequence of linear state facts. -/
def shorterProgress (fairnessB : Bool := false) : CommandElabM Unit := do
  let src := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/Shared/GjmA2b2ResponderProgress.lean"
  let [_, rest] := src.splitOn "\nattribute [local simp] " | throwError "expected GJM rules"
  let [body, _] := rest.splitOn "\nend GJMLocks" | throwError "expected end of GJM proof"
  let original := "out_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__111111111121112"
  let alternate := "out_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_fakepcspk_B_sk_A_pk_TTP_TTP__A_B_TEXT_TTP_TTP_2__111111111121112"
  let body := if fairnessB then body.replace original alternate else body
  let [rules, proofs] := body.splitOn "\nvariable {es" | throwError "expected progress declarations"
  SharedProofCommands.check "GJM responder progress"
    ("attribute [local simp] " ++ rules ++ "\nsection\nvariable {es" ++ proofs ++ "\nend")

end GjmResponderTemplates
