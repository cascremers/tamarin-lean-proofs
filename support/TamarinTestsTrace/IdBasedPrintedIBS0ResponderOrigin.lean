import TamarinTestsTrace.IdBasedPrintedIBS0Origin

run_cmd IdBasedProofCommands.check "IdBasedIBS1ResponderOrigin.lean" (IBSProofInputs.ibs1ResponderOrigin.replace "BP_IBS_1.Signature" "BP_IBS_0__BPIBS_0_ORACLE_auth_4005.Signature")
