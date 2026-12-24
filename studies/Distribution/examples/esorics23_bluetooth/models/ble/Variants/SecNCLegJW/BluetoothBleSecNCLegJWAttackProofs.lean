import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCLegJW.Theory
import TamarinDyLean.Replay.Semantics

/-! Attack trace for SecNCLegJW: adversary impersonates initiator against LegJW responder. -/

#tamarin_dylean BluetoothLowEnergyPairing_SecNCLegJW.deep as BluetoothLowEnergyPairing_SecNCLegJW.AttackReplay
namespace BluetoothLowEnergyPairing_SecNCLegJW.AttackReplay
open DY Tamarin
set_option maxRecDepth 8192
def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "NoInputNoOutput"), (⟨"id", .pub⟩, .pub "alice")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "NoInputNoOutput"), (⟨"id", .pub⟩, .pub "bob")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "bob", .app "pair" [.pub "NoInputNoOutput", .pub "strong"]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [1, 7])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "alice", .app "pair" [.pub "NoInputNoOutput", .pub "strong"]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [4, 11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [9])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i8 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [13])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [18])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "c1" [.pub "zero", .pub "ni", .pub "NoInputNoOutput", .pub "NoInputNoOutput", .pub "alice", .pub "bob", .pub "strong", .pub "strong"] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 23), (⟨"Ci", .msg⟩, .app "c1" [.pub "zero", .pub "ni", .pub "NoInputNoOutput", .pub "NoInputNoOutput", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .pub "zero"), (⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i11 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [20, 22])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.pub "ni" : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 23), (⟨"Cr", .msg⟩, .app "c1" [.pub "zero", .fresh 23, .pub "NoInputNoOutput", .pub "NoInputNoOutput", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .pub "zero"), (⟨"ni", .msg⟩, .pub "ni"), (⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i13 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [25, 28])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 23), (⟨"nr", .fresh⟩, .fresh 23), (⟨"Ci", .msg⟩, .app "c1" [.pub "zero", .pub "ni", .pub "NoInputNoOutput", .pub "NoInputNoOutput", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"Cr", .msg⟩, .app "c1" [.pub "zero", .fresh 23, .pub "NoInputNoOutput", .pub "NoInputNoOutput", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .pub "zero"), (⟨"ni", .msg⟩, .pub "ni"), (⟨"nr", .msg⟩, .pub "ni"), (⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i14 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [30])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := []
def i15 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [33])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 23), (⟨"nr", .fresh⟩, .fresh 23), (⟨"Ci", .msg⟩, .app "c1" [.pub "zero", .pub "ni", .pub "NoInputNoOutput", .pub "NoInputNoOutput", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"Cr", .msg⟩, .app "c1" [.pub "zero", .fresh 23, .pub "NoInputNoOutput", .pub "NoInputNoOutput", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .pub "zero"), (⟨"chosenKeysize", .msg⟩, .pub "strong"), (⟨"ni", .msg⟩, .pub "ni"), (⟨"nr", .msg⟩, .pub "ni"), (⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i16 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [34, 36])⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "reduce_key" [.app "s1" [.pub "zero", .pub "ni", .fresh 23], .pub "strong"] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCLegJW.CreateDevice.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCLegJW.CreateDevice.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 5) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCLegJW.InitPreparePairing.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 2) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCLegJW.RespPreparePairing.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCLegJW.InitPrepareSecNC.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCLegJW.RespPrepareLegJW.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCLegJW.RespStartLegJW.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "c1" [.pub "zero", .pub "ni", .pub "NoInputNoOutput", .pub "NoInputNoOutput", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCLegJW.RespPairingConfirm.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.pub "ni") _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCLegJW.RespPairingRandom.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCLegJW.RespLegChooseKeysize.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCLegJW.RespSelectKeysizeSS.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCLegJW.RespDeriveSTK.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "reduce_key" [.app "s1" [.pub "zero", .pub "ni", .sent 31], .pub "strong"]) _ (by native_decide))
#tamarin_model_correspondence
namespace At17
theorem reachable : s17.Reachable transition := r17
theorem linear : Linear TamarinDyLean.DFact s17 := linear_of_nodup s17 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s17 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim1
theorem refutation : ¬ BluetoothLowEnergyPairing_SecNCLegJW.secNC_legJW_auth_resp := fun h => TamarinDyLean.ev_false (actionAt_iff s17) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecNCLegJW.secNC_legJW_auth_resp.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s17 reachable linear restrictions_hold)
end Claim1
namespace Claim2
theorem refutation : ¬ BluetoothLowEnergyPairing_SecNCLegJW.secNC_legJW_weaksecret_resp := fun h => TamarinDyLean.ev_false (actionAt_iff s17) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecNCLegJW.secNC_legJW_weaksecret_resp.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s17 reachable linear restrictions_hold)
end Claim2
end At17
end BluetoothLowEnergyPairing_SecNCLegJW.AttackReplay

namespace BluetoothLowEnergyPairing_SecNCLegJW

theorem secNC_legJW_auth_resp_refutation : ¬ secNC_legJW_auth_resp := AttackReplay.At17.Claim1.refutation

theorem secNC_legJW_weaksecret_resp_refutation : ¬ secNC_legJW_weaksecret_resp := AttackReplay.At17.Claim2.refutation

end BluetoothLowEnergyPairing_SecNCLegJW
