import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWLegOOB.Theory
import TamarinDyLean.Replay.Semantics

/-! Attack trace refuting secJW_legOOB_auth_init, secJW_legOOB_weaksecret_init for SecJWLegOOB. -/

#tamarin_dylean BluetoothLowEnergyPairing_SecJWLegOOB.deep as BluetoothLowEnergyPairing_SecJWLegOOB.AttackReplay
namespace BluetoothLowEnergyPairing_SecJWLegOOB.AttackReplay
open DY Tamarin
set_option maxRecDepth 8192
def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "NoInputNoOutput"), (⟨"id", .pub⟩, .pub "alice")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "NoInputNoOutput"), (⟨"id", .pub⟩, .pub "bob")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "alice", .app "pair" [.pub "NoInputNoOutput", .pub "strong"]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [1, 7])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "bob", .app "pair" [.pub "NoInputNoOutput", .pub "strong"]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [4, 11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i8 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [9])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 19), (⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i9 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [18])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 19), (⟨"pkI", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]]), (⟨"pkR", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]]), (⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i11 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [21, 24])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 19), (⟨"n", .msg⟩, .pub "g"), (⟨"pkIx", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkIy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkRy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"r", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i13 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [26, 28])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "aes_cmac" [.pub "nr_fake", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]], .pub "0"]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 33), (⟨"Cr", .msg⟩, .app "aes_cmac" [.pub "nr_fake", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]], .pub "0"]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i15 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [30, 32])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.pub "nr_fake" : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 33), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"nr", .msg⟩, .pub "nr_fake"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i17 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [35, 38])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 33), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"nr", .msg⟩, .pub "nr_fake"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"ri", .msg⟩, .pub "0"), (⟨"rr", .msg⟩, .pub "0"), (⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i18 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [41])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "aes_cmac" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]], .app "pair" [.pub "nr_fake", .app "pair" [.fresh 33, .app "pair" [.pub "0", .app "pair" [.pub "NoInputNoOutput", .app "pair" [.pub "alice", .pub "alice"]]]]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 33), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"ei", .msg⟩, .app "aes_cmac" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]], .app "pair" [.fresh 33, .app "pair" [.pub "nr_fake", .app "pair" [.pub "0", .app "pair" [.pub "NoInputNoOutput", .app "pair" [.pub "alice", .pub "alice"]]]]]]), (⟨"nr", .msg⟩, .pub "nr_fake"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"ri", .msg⟩, .pub "0"), (⟨"rr", .msg⟩, .pub "0"), (⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i20 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [43, 46])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 33), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"nr", .msg⟩, .pub "nr_fake"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i21 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [48])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := []
def i22 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [50])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 33), (⟨"chosenKeysize", .msg⟩, .pub "strong"), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"nr", .msg⟩, .pub "nr_fake"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"capI", .pub⟩, .pub "NoInputNoOutput"), (⟨"capR", .pub⟩, .pub "NoInputNoOutput"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i23 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [51, 53])⟩
def s23 : ExecTrace := runStep transition s22 i23
def i24 : transition.Input := ⟨.isend, (.app "reduce_key" [.app "f5_ltk" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]], .fresh 33, .pub "nr_fake", .pub "btle", .pub "alice", .pub "alice"], .pub "strong"] : GTerm).eval sig⟩
def s24 : ExecTrace := runStep transition s23 i24
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.CreateDevice.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.CreateDevice.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 2) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.InitPreparePairing.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 5) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.RespPreparePairing.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.RespPrepareLegOOB.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.InitPrepareSecJW.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.InitSendPublicKey.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.InitRecvPublicKey.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "DH_neutral" []) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.InitDeriveNormalDHKey.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "f4" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "fst" [.sent 22], .pub "nr_fake", .pub "0"]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.InitSecJWSendRandom.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.pub "nr_fake") _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.InitSecJWRecvRandom.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.InitDHKeyCheck.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "f6" [.app "fst" [.sent 22], .pub "nr_fake", .sent 36, .pub "0", .pub "NoInputNoOutput", .pub "alice", .pub "alice"]) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.InitDoneDHKeyCheck.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.InitSecChooseKeysize.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.InitSelectKeysizeSS.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWLegOOB.InitSecSendmsg.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (Deriv.sound sig s23 (.app "reduce_key" [.app "f5_ltk" [.app "fst" [.sent 22], .sent 36, .pub "nr_fake", .pub "btle", .pub "alice", .pub "alice"], .pub "strong"]) _ (by native_decide))
#tamarin_model_correspondence
namespace At24
theorem reachable : s24.Reachable transition := r24
theorem linear : Linear TamarinDyLean.DFact s24 := linear_of_nodup s24 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s24 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim1
theorem refutation : ¬ BluetoothLowEnergyPairing_SecJWLegOOB.secJW_legOOB_auth_init := fun h => TamarinDyLean.ev_false (actionAt_iff s24) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecJWLegOOB.secJW_legOOB_auth_init.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s24 reachable linear restrictions_hold)
end Claim1
namespace Claim2
theorem refutation : ¬ BluetoothLowEnergyPairing_SecJWLegOOB.secJW_legOOB_weaksecret_init := fun h => TamarinDyLean.ev_false (actionAt_iff s24) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecJWLegOOB.secJW_legOOB_weaksecret_init.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s24 reachable linear restrictions_hold)
end Claim2
end At24
end BluetoothLowEnergyPairing_SecJWLegOOB.AttackReplay

namespace BluetoothLowEnergyPairing_SecJWLegOOB

theorem secJW_legOOB_auth_init_refutation : ¬ secJW_legOOB_auth_init := AttackReplay.At24.Claim1.refutation

theorem secJW_legOOB_weaksecret_init_refutation : ¬ secJW_legOOB_weaksecret_init := AttackReplay.At24.Claim2.refutation

end BluetoothLowEnergyPairing_SecJWLegOOB
