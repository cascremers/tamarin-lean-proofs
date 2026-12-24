import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsEvidence
import TamarinDyLean.Equations.NormaliseDH

/-! The public points use a common coordinate system. Equality of DH results
and of one public point determines the other point by exponent cancellation. -/
namespace Bluetooth.Contents.OOB
open Tamarin.Semantics
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev raise (x y : M) : M := .app "exp" [x,y]
abbrev base : M := literal "g"
abbrev point (r x : M) : M := .app "e" [literal "C",r,x]
abbrev fixed (x : M) : M := point (.app "DH_neutral" []) x
abbrev share (x : M) : M := fixed (raise base x)
abbrev extract (x : M) : M := .app "extract_e" [x]

theorem getCoordinate (r x : M) : cls (extract (point r x)) = cls x := by
  let e : Equation := ⟨.app "extract_e" [.app "e" [.var 0,.var 1,.var 2]],.var 2⟩
  have he : e ∈ E := by decide +kernel
  exact Msg.cls_eq_iff.mpr (.inst he (fun i => match i with | 0 => literal "C" | 1 => r | _ => x))

theorem sameCoordinate {r s x y : M} (h : cls (point r x) = cls (point s y)) : cls x = cls y :=
  (getCoordinate r x).symm.trans ((Msg.cls_eq_iff.mpr
    (.cong "extract_e" [] [] (Msg.cls_eq_iff.mp h))).trans (getCoordinate s y))

theorem samePoint {x y : M} (h : cls x = cls y) : cls (fixed x) = cls (fixed y) :=
  Msg.cls_eq_iff.mpr (.cong "e" [literal "C",.app "DH_neutral" []] [] (Msg.cls_eq_iff.mp h))

theorem sameExponent {x y : M} (z : M) (h : cls x = cls y) :
    cls (raise z x) = cls (raise z y) :=
  Msg.cls_eq_iff.mpr (.cong "exp" [z] [] (Msg.cls_eq_iff.mp h))

theorem sameBase {x y : M} (z : M) (h : cls x = cls y) :
    cls (raise x z) = cls (raise y z) :=
  Msg.cls_eq_iff.mpr (.cong "exp" [] [z] (Msg.cls_eq_iff.mp h))

theorem dhMem : ∀ r ∈ Tamarin.dhEquations, r ∈ E := by
  have h : Tamarin.dhEquations.all E.contains = true := by decide +kernel
  exact fun r hr => List.contains_iff_mem.mp (List.all_eq_true.mp h r hr)

theorem swap (x y : M) : cls (raise (raise base x) y) = cls (raise (raise base y) x) := by
  apply Msg.cls_eq_iff.mpr
  apply (TamarinDyLean.eqE_iff _).2
  exact (Tamarin.EqE.dh_exp dhMem base x y).trans
    ((Tamarin.EqE.exp2 (.refl _) (Tamarin.EqE.dh_comm dhMem x y)).trans
      (Tamarin.EqE.dh_exp dhMem base y x).symm)

theorem cancelBase {x y z : M} (h : cls (raise x z) = cls (raise y z)) : cls x = cls y := by
  let inv : M := .app "inv" [z]
  have recover (a : M) : cls (raise (raise a z) inv) = cls a := by
    apply Msg.cls_eq_iff.mpr
    apply (TamarinDyLean.eqE_iff _).2
    exact (Tamarin.EqE.dh_exp dhMem a z inv).trans
      ((Tamarin.EqE.exp2 (.refl _) (Tamarin.EqE.dh_inv dhMem z)).trans (Tamarin.EqE.dh_exp_one dhMem a))
  exact (recover x).symm.trans ((sameBase inv h).trans (recover y))

def Computed (own peer key : Q) :=
  ∃ x n r : M, own = cls (share x) ∧ peer = cls (fixed n) ∧ key = cls (point r (raise n x))

theorem otherShare {a b c d k : Q} (first : Computed a b k) (second : Computed c d k)
    (matchOne : b = c) : a = d := by
  obtain ⟨x,n,r,ha,hb,hk⟩ := first
  obtain ⟨y,m,s,hc,hd,hk'⟩ := second
  have peer := sameCoordinate (hb.symm.trans (matchOne.trans hc))
  have dh := sameCoordinate (hk.symm.trans hk')
  have same := (swap x y).trans ((sameBase x peer).symm.trans dh)
  exact ha.trans ((samePoint (cancelBase same)).trans hd.symm)

end
end Bluetooth.Contents.OOB
