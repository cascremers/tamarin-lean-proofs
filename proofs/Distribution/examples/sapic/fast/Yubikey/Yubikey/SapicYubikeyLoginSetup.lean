import Distribution.examples.sapic.fast.Yubikey.Yubikey.SapicYubikeyLogin
import TamarinDyLean.Replay.Semantics

#tamarin_dylean Yubikey.deep as Yubikey.Replay

namespace Yubikey.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base

/-- Init in the honest login. -/
def bs1 : TamarinDyLean.Replay.Bindings :=
  []
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1
  (TamarinDyLean.Replay.wf sig Init.deep bs1 (by decide +kernel) (by native_decide))

/-- p_0_ in the honest login. -/
def bs2 : TamarinDyLean.Replay.Bindings :=
  []
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2
  (TamarinDyLean.Replay.wf sig p_0_.deep bs2 (by decide +kernel) (by native_decide))

/-- p_1_ in the honest login. -/
def bs3 : TamarinDyLean.Replay.Bindings :=
  []
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3
  (TamarinDyLean.Replay.wf sig p_1_.deep bs3 (by decide +kernel) (by native_decide))

/-- newSLpid_0_1 in the honest login. -/
def bs4 : TamarinDyLean.Replay.Bindings :=
  [(⟨"SL_pid.1", .msg⟩, .fresh 6)]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [5])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4
  (TamarinDyLean.Replay.wf sig newSLpid_0_1.deep bs4 (by decide +kernel) (by native_decide))

/-- newStateChannelchannel_0_11 in the honest login. -/
def bs5 : TamarinDyLean.Replay.Bindings :=
  [(⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel", .msg⟩, .fresh 9)]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [8])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5
  (TamarinDyLean.Replay.wf sig newStateChannelchannel_0_11.deep bs5 (by decide +kernel) (by native_decide))

/-- newYLpid_0_111 in the honest login. -/
def bs6 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"YL_pid.1", .msg⟩, .fresh 12)]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6
  (TamarinDyLean.Replay.wf sig newYLpid_0_111.deep bs6 (by decide +kernel) (by native_decide))

/-- newStateChannelchannel_0_1111 in the honest login. -/
def bs7 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"StateChannel.1", .msg⟩, .fresh 15)]
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [14])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7
  (TamarinDyLean.Replay.wf sig newStateChannelchannel_0_1111.deep bs7 (by decide +kernel) (by native_decide))

/-- newLpid_0_11111 in the honest login. -/
def bs8 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"L_pid.1", .msg⟩, .fresh 18)]
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [17])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8
  (TamarinDyLean.Replay.wf sig newLpid_0_11111.deep bs8 (by decide +kernel) (by native_decide))

/-- outLpid_0_111111 in the honest login. -/
def bs9 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12)]
def i9 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [20])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9
  (TamarinDyLean.Replay.wf sig outLpid_0_111111.deep bs9 (by decide +kernel) (by native_decide))

/-- p_0_1111111 in the honest login. -/
def bs10 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12)]
def i10 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [22])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10
  (TamarinDyLean.Replay.wf sig p_0_1111111.deep bs10 (by decide +kernel) (by native_decide))

/-- p_1_1111111 in the honest login. -/
def bs11 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12)]
def i11 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [25])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11
  (TamarinDyLean.Replay.wf sig p_1_1111111.deep bs11 (by decide +kernel) (by native_decide))

/-- p_0_11111111 in the honest login. -/
def bs12 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12)]
def i12 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [27])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12
  (TamarinDyLean.Replay.wf sig p_0_11111111.deep bs12 (by decide +kernel) (by native_decide))

/-- newk_0_111111112 in the honest login. -/
def bs13 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31)]
def i13 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [30])⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13
  (TamarinDyLean.Replay.wf sig newk_0_111111112.deep bs13 (by decide +kernel) (by native_decide))

/-- eventSeck_0_1111111121 in the honest login. -/
def bs14 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31)]
def i14 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [33])⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14
  (TamarinDyLean.Replay.wf sig eventSeck_0_1111111121.deep bs14 (by decide +kernel) (by native_decide))

/-- newsecretid_0_11111111211 in the honest login. -/
def bs15 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i15 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [35])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15
  (TamarinDyLean.Replay.wf sig newsecretid_0_11111111211.deep bs15 (by decide +kernel) (by native_decide))

/-- insertSLpidsecretidkzero_0_111111112111 in the honest login. -/
def bs16 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i16 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [38])⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16
  (TamarinDyLean.Replay.wf sig insertSLpidsecretidkzero_0_111111112111.deep bs16 (by decide +kernel) (by native_decide))

/-- insertYLpidonezero_0_1111111121111 in the honest login. -/
def bs17 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i17 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [40])⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17
  (TamarinDyLean.Replay.wf sig insertYLpidonezero_0_1111111121111.deep bs17 (by decide +kernel) (by native_decide))

/-- eventYubiInitLpidsecretidk_0_11111111211111 in the honest login. -/
def bs18 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i18 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [42])⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition := reachable_step r17 i18
  (TamarinDyLean.Replay.wf sig eventYubiInitLpidsecretidk_0_11111111211111.deep bs18 (by decide +kernel) (by native_decide))

/-- p_0_111111112111111 in the honest login. -/
def bs19 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i19 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [44])⟩
def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition := reachable_step r18 i19
  (TamarinDyLean.Replay.wf sig p_0_111111112111111.deep bs19 (by decide +kernel) (by native_decide))

/-- p_1_111111112111111 in the honest login. -/
def bs20 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i20 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [46])⟩
def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition := reachable_step r19 i20
  (TamarinDyLean.Replay.wf sig p_1_111111112111111.deep bs20 (by decide +kernel) (by native_decide))

/-- YubikeyLpidYLpidSLpidsecretidk_0_1111111121111111 in the honest login. -/
def bs21 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i21 : transition.Input := ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [48])⟩
def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition := reachable_step r20 i21
  (TamarinDyLean.Replay.wf sig YubikeyLpidYLpidSLpidsecretidk_0_1111111121111111.deep bs21 (by decide +kernel) (by native_decide))

/-- p_0_11111111211111111 in the honest login. -/
def bs22 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i22 : transition.Input := ⟨.rule ⟨39, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [50])⟩
def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition := reachable_step r21 i22
  (TamarinDyLean.Replay.wf sig p_0_11111111211111111.deep bs22 (by decide +kernel) (by native_decide))

/-- p_1_11111111211111111 in the honest login. -/
def bs23 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i23 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [52])⟩
def s23 : ExecTrace := runStep transition s22 i23
theorem r23 : s23.Reachable transition := reachable_step r22 i23
  (TamarinDyLean.Replay.wf sig p_1_11111111211111111.deep bs23 (by decide +kernel) (by native_decide))

/-- p_0_111111112111111111 in the honest login. -/
def bs24 : TamarinDyLean.Replay.Bindings :=
  [(⟨"StateChannel", .msg⟩, .fresh 9),
   (⟨"L_pid.1", .msg⟩, .fresh 18),
   (⟨"SL_pid.1", .msg⟩, .fresh 6),
   (⟨"StateChannel.1", .msg⟩, .fresh 15),
   (⟨"YL_pid.1", .msg⟩, .fresh 12),
   (⟨"k.2", .msg⟩, .fresh 31),
   (⟨"secretid.2", .msg⟩, .fresh 36)]
def i24 : transition.Input := ⟨.rule ⟨41, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [54])⟩
def s24 : ExecTrace := runStep transition s23 i24
theorem r24 : s24.Reachable transition := reachable_step r23 i24
  (TamarinDyLean.Replay.wf sig p_0_111111112111111111.deep bs24 (by decide +kernel) (by native_decide))


#tamarin_model_correspondence

/-- Each successful counter comparison in this trace uses the given positive increment. -/
def counterIncreases (increment : GTerm) : LAction TamarinDyLean.DFact → Bool
  | .user ⟨"Restr_ifSmallerotctc_0_111111111111111_1", _, [later, earlier]⟩ =>
    decide (later = Tamarin.app sig "union" [increment.eval sig, earlier])
  | _ => true

theorem login_restrictions (tr : ExecTrace) (increment : GTerm)
    (sorted : increment.wellSorted sig = true)
    (comparisons : (actionsOf (A := TamarinDyLean.DFact) tr).all
      (fun p => counterIncreases increment p.2) = true)
    (others : (theoryData.restrictions.take 1 ++ theoryData.restrictions.drop 2).all
      (fun f => TamarinDyLean.Replay.eval sig tr f == some true) = true) :
    theoryData.restrictionsHold tr := by
  intro f hf
  by_cases same : f = Restr_ifSmallerotctc_0_111111111111111_1.deep
  · subst f
    unfold Tamarin.Semantics.Theory.formula Restr_ifSmallerotctc_0_111111111111111_1.deep
    rw [TamarinDyLean.dsl_all_msg]
    intro x _ i
    rw [TamarinDyLean.dsl_all_msg]
    intro y _ h
    change ActionAt tr i (.user (⟨"Restr_ifSmallerotctc_0_111111111111111_1", false, [x, y]⟩ : TamarinDyLean.DFact)) at h
    rw [actionAt_iff] at h
    have comparison : decide (x = Tamarin.app sig "union" [increment.eval sig, y]) = true := List.all_eq_true.mp comparisons _ h
    rw [TamarinDyLean.dsl_ex_msg]
    exact ⟨_, ⟨rfl, fun _ => GTerm.isNormal_eval sig increment sorted⟩,
      (of_decide_eq_true comparison : x = Tamarin.app sig "union" [increment.eval sig, y])⟩
  · have member : f ∈ theoryData.restrictions.take 1 ++ theoryData.restrictions.drop 2 := by
      change f ∈ slightly_weaker_invariant.deep :: Restr_ifSmallerotctc_0_111111111111111_1.deep :: theoryData.restrictions.drop 2 at hf
      change f ∈ slightly_weaker_invariant.deep :: theoryData.restrictions.drop 2
      simpa only [List.mem_cons, same, false_or] using hf
    exact TamarinDyLean.ev_true (actionAt_iff tr) (eq_of_beq (List.all_eq_true.mp others f member))

end Yubikey.Replay
