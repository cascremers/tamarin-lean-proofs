import Distribution.examples.regression.trace.soundness_dh_products_outside_exponents.Theory
import TamarinDyLean.Replay.Semantics

/- All plans send two public DH units. Product and NestedProduct log their product,
StoreProduct feeds UseUnit, and SeedUnit supplies the two matches in premises.
Power witnesses the last formula since the neutral exponent preserves 'g'. -/

#tamarin_dylean SoundnessDHProductsOutsideExponents.deep as SoundnessDHProductsOutsideExponents.Replay
namespace SoundnessDHProductsOutsideExponents.Replay
open DY Tamarin
set_option maxRecDepth 8192
def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "one" [] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "one" [] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "one" []), (⟨"y", .msg⟩, .app "one" [])]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [1, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "one" []), (⟨"y", .msg⟩, .app "one" [])]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [1, 3])⟩
def s4 : ExecTrace := runStep transition s2 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "one" []), (⟨"y", .msg⟩, .app "one" [])]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [1, 3])⟩
def s5 : ExecTrace := runStep transition s2 i5
def bs6 : TamarinDyLean.Replay.Bindings := []
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [5])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := []
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s0 i7
def i8 : transition.Input := ⟨.isend, (.app "one" [] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "one" [] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "one" []), (⟨"y", .msg⟩, .app "one" [])]
def i10 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [1, 4, 6])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "one" []), (⟨"y", .msg⟩, .app "one" [])]
def i11 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [2, 4, 6])⟩
def s11 : ExecTrace := runStep transition s9 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "one" []), (⟨"y", .msg⟩, .app "one" [])]
def i12 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [1, 3])⟩
def s12 : ExecTrace := runStep transition s2 i12
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "one" []) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "one" []) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SoundnessDHProductsOutsideExponents.Product.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r2 i4 (TamarinDyLean.Replay.wf sig SoundnessDHProductsOutsideExponents.NestedProduct.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r2 i5 (TamarinDyLean.Replay.wf sig SoundnessDHProductsOutsideExponents.StoreProduct.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig SoundnessDHProductsOutsideExponents.UseUnit.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r0 i7 (TamarinDyLean.Replay.wf sig SoundnessDHProductsOutsideExponents.SeedUnit.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "one" []) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "one" []) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig SoundnessDHProductsOutsideExponents.ProductPremise.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r9 i11 (TamarinDyLean.Replay.wf sig SoundnessDHProductsOutsideExponents.NestedProductPremise.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r2 i12 (TamarinDyLean.Replay.wf sig SoundnessDHProductsOutsideExponents.Power.deep bs12 (by native_decide) (by native_decide))
#tamarin_model_correspondence
namespace At3
theorem reachable : s3.Reachable transition := r3
theorem linear : Linear TamarinDyLean.DFact s3 := linear_of_nodup s3 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s3 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim1
theorem product_unit_never_refutation : ¬ product_unit_never := fun h => TamarinDyLean.ev_false (actionAt_iff s3) (by native_decide) (((semantics_iff SoundnessDHProductsOutsideExponents.product_unit_never.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s3 reachable linear restrictions_hold)
end Claim1
end At3
namespace At4
theorem reachable : s4.Reachable transition := r4
theorem linear : Linear TamarinDyLean.DFact s4 := linear_of_nodup s4 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s4 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim2
theorem nested_unit_never_refutation : ¬ nested_unit_never := fun h => TamarinDyLean.ev_false (actionAt_iff s4) (by native_decide) (((semantics_iff SoundnessDHProductsOutsideExponents.nested_unit_never.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s4 reachable linear restrictions_hold)
end Claim2
end At4
namespace At6
theorem reachable : s6.Reachable transition := r6
theorem linear : Linear TamarinDyLean.DFact s6 := linear_of_nodup s6 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s6 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim3
theorem stored_unit_never_refutation : ¬ stored_unit_never := fun h => TamarinDyLean.ev_false (actionAt_iff s6) (by native_decide) (((semantics_iff SoundnessDHProductsOutsideExponents.stored_unit_never.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s6 reachable linear restrictions_hold)
end Claim3
end At6
namespace At10
theorem reachable : s10.Reachable transition := r10
theorem linear : Linear TamarinDyLean.DFact s10 := linear_of_nodup s10 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s10 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim4
theorem matched_unit_never_refutation : ¬ matched_unit_never := fun h => TamarinDyLean.ev_false (actionAt_iff s10) (by native_decide) (((semantics_iff SoundnessDHProductsOutsideExponents.matched_unit_never.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s10 reachable linear restrictions_hold)
end Claim4
end At10
namespace At11
theorem reachable : s11.Reachable transition := r11
theorem linear : Linear TamarinDyLean.DFact s11 := linear_of_nodup s11 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s11 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim5
theorem matched_nested_unit_never_refutation : ¬ matched_nested_unit_never := fun h => TamarinDyLean.ev_false (actionAt_iff s11) (by native_decide) (((semantics_iff SoundnessDHProductsOutsideExponents.matched_nested_unit_never.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s11 reachable linear restrictions_hold)
end Claim5
end At11
namespace At12
theorem reachable : s12.Reachable transition := r12
theorem linear : Linear TamarinDyLean.DFact s12 := linear_of_nodup s12 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s12 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim6
theorem power_neutral_exists_proof : power_neutral_exists := (semantics_iff SoundnessDHProductsOutsideExponents.power_neutral_exists.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s12, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s12) (by native_decide)⟩
end Claim6
end At12
end SoundnessDHProductsOutsideExponents.Replay
