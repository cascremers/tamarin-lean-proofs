import Lean

/-!
The Tamarin exports repeat rule sets under the same Lean namespace, so importing
two models would collide. Re-elaborate just the steps, reachability and linearity
of a replay in the target model. Each client checks correspondence, restrictions
and its own formula there. No source model theorem is assumed.
-/

namespace AkaReplay
open Lean Elab Command

private def BHonestKeyConf : String := include_str "../../Distribution/examples/ccs18_5G/_5G_AKA_bindingChannel/proofs/_5G_aka_attack_weakagreement_seaf_ue_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev/Replay/executability_keyConf_honest.lean"
private def BSeafUeNoChan : String := include_str "../../Distribution/examples/ccs18_5G/_5G_AKA_bindingChannel/proofs/_5G_aka_attack_weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev/Replay/weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.lean"
private def NHonestKeyConf : String := include_str "../../Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/_5G_aka_attack_weakagreement_ue_seaf_noRev/Replay/executability_keyConf_honest.lean"
private def NUeKseaf : String := include_str "../../Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/_5G_aka_attack_secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev/Replay/secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.lean"
private def NHssUe : String := include_str "../../Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/_5G_aka_attack_weakagreement_hss_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev/Replay/weakagreement_hss_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.lean"
private def NSeafUeNoChan : String := include_str "../../Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/_5G_aka_attack_weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev/Replay/weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.lean"

private def NSeafHssKeyConf : String := include_str "../../Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/_5G_aka_attack_weakagreement_ue_seaf_noRev/Replay/weakagreement_seaf_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.lean"

private def BFixHonestKeyConf : String := include_str "../../Distribution/examples/ccs18_5G/_5G_AKA_bindingChannel/_5G_AKA_fix/Replay/executability_keyConf_honest.lean"
private def NFixHonestKeyConf : String := include_str "../../Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/_5G_AKA_fix/Replay/executability_keyConf_honest.lean"
private def ADesync : String := include_str "../../Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/_5G_AKA/AKADesyncProofs.lean"
private def ABDesync : String := include_str "../../Distribution/examples/ccs18_5G/_5G_AKA_bindingChannel/_5G_AKA/AKABindDesyncProofs.lean"
private def AFDesync : String := include_str "../../Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/_5G_AKA_fix/AKAFixDesyncProofs.lean"
private def ABFDesync : String := include_str "../../Distribution/examples/ccs18_5G/_5G_AKA_bindingChannel/_5G_AKA_fix/AKABindFixDesyncProofs.lean"

private def replayCertificate (trace : TSyntax `ident) (translate : String → String) :
    CommandElabM Unit := do
  let src ← match trace.getId.toString with
    | "BHonestKeyConf" => pure BHonestKeyConf
    | "BSeafUeNoChan" => pure BSeafUeNoChan
    | "NHonestKeyConf" => pure NHonestKeyConf
    | "NUeKseaf" => pure NUeKseaf
    | "NHssUe" => pure NHssUe
    | "NSeafUeNoChan" => pure NSeafUeNoChan
    | "NSeafHssKeyConf" => pure NSeafHssKeyConf
    | "BFixHonestKeyConf" => pure BFixHonestKeyConf
    | "NFixHonestKeyConf" => pure NFixHonestKeyConf
    | "ADesync" => pure ADesync
    | "ABDesync" => pure ABDesync
    | "AFDesync" => pure AFDesync
    | "ABFDesync" => pure ABFDesync
    | _ => throwErrorAt trace "unknown AKA certificate"
  let steps := (src.splitOn "\n").dropWhile (fun l => !l.startsWith "def s0 ")
  for line in steps.takeWhile (fun l => !l.startsWith "#eval" && !l.startsWith "/--") do
    if line.isEmpty then continue
    unless line.startsWith "def " || line.startsWith "theorem " do
      throwErrorAt trace "unexpected line in the replay certificate"
    match Parser.runParserCategory (← getEnv) `command (translate line) "<aka-trace>" with
    | .error e => throwErrorAt trace "could not parse replay step: {e}"
    | .ok stx => elabCommand stx

/-- Replay the named certificate in the current theory's Replay namespace. -/
elab "#aka_trace " trace:ident : command => replayCertificate trace id

/-- Rename only the quoted operator symbols of the CSF 2026 exports.
The target transition definitions and semantics check the resulting terms. -/
elab "#aka_ac_trace " trace:ident op:ident : command => do
  match op.getId.toString with
  | "add" => replayCertificate trace fun s => s.replace "\"union\"" "\"add\""
  | "xorr" => replayCertificate trace fun s =>
    (s.replace "\"xor\"" "\"xorr\"").replace "\"zero\"" "\"zeroo\""
  | _ => throwErrorAt op "expected add or xorr"

end AkaReplay
