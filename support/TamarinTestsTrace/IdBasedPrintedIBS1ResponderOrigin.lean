import TamarinTestsTrace.IdBasedPrintedIBS1Origin

run_cmd IdBasedProofCommands.check "IdBasedIBS1ResponderOrigin.lean" (IBSProofInputs.ibs1ResponderOrigin.replace "BP_IBS_1.Signature" "BP_IBS_1__BPIBS_1_ORACLE_auth_4004.Signature")
