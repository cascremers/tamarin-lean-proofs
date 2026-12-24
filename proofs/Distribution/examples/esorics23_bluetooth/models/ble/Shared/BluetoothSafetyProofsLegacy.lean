import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBLegOOB.Theory
import TamarinDyLean.ProtocolProofs.ProjectionSecrecy

/-! Legacy pairing with a fresh out-of-band temporary key.

Interpret messages as bit-valued observations on paths of pair projections.
Mark the fresh values sent over the out-of-band channel. The observation
passes this mark from the temporary key through s1 and reduce_key. It sees
the nonce in c1 and the plaintext in senc. The same observation respects
the BLE equations and keeps all public columns clear throughout execution.
-/

namespace Bluetooth.Legacy
open Tamarin.Semantics Exposure ProjectionFlow

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def ops (f : FunctionSymbolName) : Op :=
  match f.text with
  | "reduce_key" | "s1" | "split1" | "recover" | "extract_e" => .first
  | "e" => .third
  | "c1" => .second
  | "get_nonce" => .first
  | _ => operation f

def channel := "LegOOBChannel"

def protectedPaths : Paths :=
  [(channel,[(0,[])]),
   ("InitDoLegPairing",[(6,[])]),
   ("InitSentConfirm",[(6,[])]), ("InitSentRandom",[(6,[])]),
   ("InitDonePairing",[(6,[])]), ("InitExpectKeysize",[(6,[])]),
   ("InitiatorFinishedLegPairing",[(9,[])])]

def responderPaths : Paths := protectedPaths ++
  [("RespDoLegPairing",[(6,[])]), ("RespSentConfirm",[(6,[])]),
   ("RespSentRandom",[(6,[])]), ("RespExpectKeysize",[(6,[])]),
   ("ResponderFinishedLegPairing",[(9,[])])]

def publicColumns : Columns :=
  [("In",[0]),("Out",[0]),("K",[0]),("LowEntropy",[0]),("LowEntropyf4",[3]),
   ("InitSentConfirm",[7]),("RespSentConfirm",[7]),
   ("RespSecNCSendConfirm",[9]),("RespSecJWSendConfirm",[9]),
   ("RespSecPESendConfirm1",[9,10]),("RespSecPESendConfirm2",[10]),
   ("RespSecPEEndPart1",[9]),("RespUserProceed",[0])]

/-- Reference equations for all BLE configurations checked below. -/
private abbrev T := BluetoothLowEnergyPairing_LegOOBLegOOB.deep

private theorem respects (atoms : FV → Bits) : (algebra ops atoms).Respects T.sig.equations := by
  intro e he σ
  change e ∈ [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try rfl
  all_goals first
    | funext p; change xor _ (xor _ _) = xor (xor _ _) _; exact (Bool.xor_assoc ..).symm
    | funext p; change xor _ _ = xor _ _; exact Bool.xor_comm ..
    | funext p; change xor _ false = _; exact Bool.xor_false ..
    | funext p; change xor _ _ = false; exact Bool.xor_self ..

def checks (U : Theory) (paths : Paths) : Bool :=
  let rules := U.protocolAndDeductionRules ++ [freshRule]
  U.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) &&
  rules.all (·.freshArgument channel 0) &&
  rules.all (check ops publicColumns (independent channel)) &&
  rules.all (checkMarks ops paths channel)

/-- A finished key with a marked projection cannot occur in a knowledge action. -/
theorem noKnowledge {U : Theory} (eq : U.sig.equations = T.sig.equations)
    (paths : Paths) (h : checks U paths = true)
    {tr : Trace FV PV U.sig.equations}
    (valid : IsTrace U.sig U.protocolAndDeductionRules tr)
    {f g t u} (finish : tr.actionOccursAt f t) (known : tr.actionOccursAt g u)
    {x : MsgE FV PV U.sig.equations} (marked : (x,[]) ∈ fields paths f)
    (seen : x ∈ select publicColumns g) : False := by
  simp only [checks, Bool.and_eq_true] at h
  obtain ⟨⟨⟨clean,fresh⟩,negative⟩,positive⟩ := h
  have ok : (algebra ops (namedAtoms tr channel)).Respects U.sig.equations :=
    Eq.mp (congrArg (algebra ops (namedAtoms tr channel)).Respects eq.symm) (respects _)
  exact ProjectionFlow.disjoint (T := U) valid ops channel ok publicColumns (independent channel)
    paths negative positive (fun fire _ => clearIndependent fire clean ops channel fresh)
    finish known marked seen

end Bluetooth.Legacy
