import External.one_for_all.output_cases_generated.PairBag

namespace testcases.Aggregate
open Tamarin.Semantics GroundExecution

/-- Class-level union for rearranging the concrete records to which a
verification restriction applies. -/
noncomputable abbrev unionQ (x y : Q) : Q := MsgE.applySym "union" [x,y]

theorem unionClass (x y : M) : cls (union x y) = unionQ (cls x) (cls y) :=
  Msg.cls_app "union" [x,y]

instance : Std.Associative unionQ where
  assoc := by
    intro x y z
    induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
        induction z using Quotient.inductionOn with | _ z =>
          change unionQ (unionQ (cls x) (cls y)) (cls z) = unionQ (cls x) (unionQ (cls y) (cls z))
          simp only [← unionClass]
          apply Msg.cls_eq_iff.mpr
          exact (EqE.inst (E := E) (e := (acEqs "union")[0]'(by decide)) (by decide +kernel)
            (fun i => if i = 0 then x else if i = 1 then y else z)).symm

instance : Std.Commutative unionQ where
  comm := by
    intro x y
    induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
        change unionQ (cls x) (cls y) = unionQ (cls y) (cls x)
        simp only [← unionClass]
        apply Msg.cls_eq_iff.mpr
        exact EqE.inst (E := E) (e := (acEqs "union")[1]'(by decide)) (by decide +kernel)
          (fun i => if i = 0 then x else y)

theorem signParts {a b c d : M} (h : cls (sign a b) = cls (sign c d)) :
    cls a = cls c ∧ cls b = cls d := by
  simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using nodeParts (by decide) h

/-- Preserve the time of the verification while changing representatives of
its aggregate and payload. -/
theorem verifyAs {tr : Trace FV PV E} {t : Rat} {a b a' b' : M}
    (event : observed tr "VerifyAgg" [cls a,cls b,cls truth] t)
    (left : cls a = cls a') (right : cls b = cls b') :
    observed tr "VerifyAgg" [cls a',cls b',cls truth] t := by rwa [← left, ← right]

end testcases.Aggregate
