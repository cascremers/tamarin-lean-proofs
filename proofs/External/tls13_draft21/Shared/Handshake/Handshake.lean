import External.tls13_draft21.Shared.Authentication.Signature
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.ProtocolProofs.FreshDetermines

namespace TLS13Draft21
open Tamarin.Semantics CausalPredecessor
abbrev M := Msg FV PV
abbrev Q := MsgE FV PV sig.equations
abbrev pair (a b : M) : M := .app "pair" [a,b]
abbrev derive (hs : M) : M := .app "Extract" [.pub "0".toUTF8, hs]
abbrev row (s : String) (xs : List Q) : GFact FV PV sig.equations := ⟨s,false,xs⟩

/-- State columns 19 and 20 carry the handshake and master secrets.
The initial key derivation records the first as RHS and computes the second. -/
def keyStages (last : String) (both : Bool) : List TermProjection :=
  ["F_State_C2b", "F_State_C2c", "F_State_C2d", "F_State_C3",
   "F_State_S2b", "F_State_S2c", "F_State_S2d", "F_State_S3",
   last ++ "_State_C4", last ++ "_State_S4"].map fun name =>
    ⟨name, false, [.arg 0, if both then .app "pair" [.arg 19,.arg 20] else .arg 19]⟩

def sourceHS (both : Bool) : TermProjection :=
  ⟨"RHS", false, [.arg 0, if both then
    .app "pair" [.arg 3, .app "Extract" [.pub "0", .arg 3]] else .arg 3]⟩

def targetHS (both : Bool) : TermProjection :=
  ⟨if both then "RHSMS" else "CHS", false, [.arg 0, .arg 3]⟩

theorem deriveCong {a b : M} (h : cls a = cls b) : cls (derive a) = cls (derive b) :=
  Msg.cls_eq_iff.mpr (EqE.cong "Extract" [.pub "0".toUTF8] [] (Msg.cls_eq_iff.mp h))

end TLS13Draft21
