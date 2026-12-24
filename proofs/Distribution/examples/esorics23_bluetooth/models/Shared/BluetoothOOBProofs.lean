import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothChannelProofs

/-!
Project the comparison input of the confirmation function. For both
signatures this is the third field of the data given to the authenticator.
The short data tuple in the first confirmation has one fewer pair node.
-/

namespace Bluetooth.Channel
open Tamarin.Semantics Tamarin.Semantics.Exposure
open Bluetooth.Functionality

def view (f : FunctionSymbolName) : ArgumentView :=
  match f.text with
  | "aes_cmac" | "hmac_sha256" => .project false (.project true (.project true (.arg 1)))
  | "f3" | "f6" => .arg 3
  | "f2" => .arg 3
  | "f1" | "f4" | "g2" => .project false (.arg 3)
  | "split1" | "recover" | "extract_e" | "get_nonce" => .arg 0
  | "c1" => .arg 1
  | "e" => .arg 2
  | _ => .primitive (operation f)

def oob (ble init both : Bool) (dead : List String) : Flow.Certificate :=
  let n := if ble then 9 else 7
  let side := if init then "Init" else "Resp"
  let other := if init then "Resp" else "Init"
  let first := side ++ "DoneSecOOBinout_out"
  let done := side ++ "DoneSecOOBexchange"
  { source := if both then first else done
    marked := [(done,[n]),(side ++ "EndedStep2",[n+2])] ++
      (if both then [(first,[n])] else []) ++
      (if init then [("InitSecOOBSendRandom",[n]),("InitSendDHKeyCheck",[n+2])] else [])
    unmarked := [("K",[0]),("In",[0]),("Out",[0]),
      ("InitEndedStep2",[n+3]),("RespEndedStep2",[n+3]),
      ("InitSecOOBSendRandom",[n+1]),
      ("InitDoneSecOOBexchange",[n+1]),("RespDoneSecOOBexchange",[n+1]),
      ("RespSecJWSendConfirm",[n]),("InitSentConfirm",[7]),("RespSentConfirm",[7]),
      (other ++ "OOBchannel",[0])]
    dead := dead
    blocked := [if init then "InitDoneDHKeyCheck" else "RespDHKeyCheck"] }

theorem impossible (T : Theory) (c : Flow.Certificate)
    (equations : ∀ atoms, (ProjectionFlow.algebra view atoms).Respects T.sig.equations)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (absent : closed T c.dead = true)
    (preserve : (T.protocolAndDeductionRules ++ [freshRule]).all (Flow.preservesBoth view c) = true)
    (conflict : (T.protocolAndDeductionRules ++ [freshRule]).all (Flow.clash view c) = true)
    {ex : Execution FV PV T.sig.equations} (v : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ)
    (member : r ∈ T.protocolAndDeductionRules ++ [freshRule]) (name : r.name ∈ c.blocked) :
    False :=
  Flow.blocked (c := c) v clean (equations _) absent preserve conflict fire member name

theorem incompatibleOOB (T : Theory) (L : Lemma) (c : Flow.Certificate) (missing : List String)
    (no : ∀ {ex : Execution FV PV T.sig.equations}, ex.Valid T.sig T.protocolAndDeductionRules →
      ∀ {i r σ}, Execution.Fired T ex i r σ →
      r ∈ T.protocolAndDeductionRules ++ [freshRule] → r.name ∈ c.blocked → False)
    (q : L.traceQuantifier = .existsTrace)
    (h : closedExcept T missing c.blocked = true)
    (need : needsMissing missing L.formula = true) : ¬ Holds FV PV T L := by
  apply Tamarin.Cert.noTrace_of_negation q
  rintro tr ⟨⟨ex,v,rfl⟩,_⟩ θ _ sat
  exact Bool.noConfusion (need.symm.trans (possibleExcept h v (no v) sat))

/-- The non-definitional laws in either signature are Boolean group laws. -/
macro "bluetooth_channel_equations" : tactic => `(tactic| (
  intro atoms e mem θ
  cases mem
  all_goals repeat' first
    | rfl
    | (funext p; change xor _ (xor _ _) = xor (xor _ _) _; exact (Bool.xor_assoc ..).symm)
    | (funext p; change xor _ _ = xor _ _; exact Bool.xor_comm ..)
    | (funext p; change xor _ false = _; exact Bool.xor_false ..)
    | (funext p; change xor _ _ = false; exact Bool.xor_self ..)
    | (rename_i next; cases next)))

end Bluetooth.Channel
