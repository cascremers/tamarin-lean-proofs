import Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.Theory
import Distribution.examples.idbased.Shared.IdBasedIBS4Exponent
import TamarinDyLean.ProtocolProofs.ExposureAlgebra
import TamarinDyLean.ProtocolProofs.ExecutionInvariant

/-! The two role-specific interpretations use the same equations. Assign the
public generator degree 16 and the selected identity's point degree 10.
A unit master scalar makes the public key's degree 17. Pairing these two
points reaches 27, and the selected ephemeral scalar takes it to 28.
The public degrees below are closed under pairing and exclude 28. -/

namespace PreciseIBE
open Tamarin.Semantics
open BP_IBS_4.Signature.Exponent (View Coordinate zero shift product inverse pairing)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

abbrev theory := BP_PRECISE_IBE_toyExample.deep
abbrev E := theory.sig.equations
abbrev C := MsgE FV PV E
abbrev M := Msg FV PV
abbrev Q := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev lit (x : String) : M := .pub x.toUTF8
abbrev tuple (a b : M) : M := .app "pair" [a,b]
abbrev pm (a b : M) : M := .app "pmult" [a,b]
abbrev em (a b : M) : M := .app "em" [a,b]
abbrev power (a b : M) : M := .app "exp" [a,b]
abbrev h1 (x : M) : M := .app "h1" [x]
abbrev h2 (x : M) : M := .app "h2" [x]
abbrev mask (x y : M) : M := .app "xor" [x,y]
abbrev share (x : M) := pm x (lit "P")

private def encode : Int → Nat | .ofNat n => 2*n | .negSucc n => 2*n+1
private def decode (n : Nat) : Int := if n%2=0 then .ofNat (n/2) else .negSucc (n/2)
private theorem encodeDecode (n : Nat) : encode (decode n) = n := by unfold decode; split <;> simp only [encode] <;> omega
private theorem decodeEncode (x : Int) : decode (encode x) = x := by cases x <;> simp [encode,decode,Nat.mul_comm 2] <;> omega

private def ixor (a b : Int) := decode (encode a ^^^ encode b)
private def addXor (a b : View) : View := fun p => ⟨ixor (a p).scalar (b p).scalar, fun n => (a p).point n ^^ (b p).point n⟩
private theorem xorAssoc (a b c : View) : addXor a (addXor b c) = addXor (addXor a b) c := by
  funext p
  apply Coordinate.ext
  · simp only [addXor,ixor,encodeDecode,Nat.xor_assoc]
  · funext n; exact (Bool.xor_assoc ..).symm
private theorem xorComm (a b : View) : addXor a b = addXor b a := by
  funext p; apply Coordinate.ext
  · exact congrArg decode (Nat.xor_comm ..)
  · funext n; exact Bool.xor_comm ..
private theorem xorSelf (a : View) : addXor a a = zero := by
  funext p; apply Coordinate.ext
  · change decode (_ ^^^ _) = 0; rw [Nat.xor_self]; rfl
  · funext n; exact Bool.xor_self ..
private theorem xorZero (a : View) : addXor a zero = a := by
  funext p; apply Coordinate.ext
  · change decode (encode _ ^^^ 0) = _; rw [Nat.xor_zero,decodeEncode]
  · funext n; exact Bool.xor_false ..

def base (d : Int) : View := fun _ => ⟨0,fun j => decide (j=d)⟩
def pubBase (s : PV) : View := if s = "Alice".toUTF8 then base 60 else base 16
def branch (a b : View) : View
  | [] => zero []
  | false::p => a p
  | true::p => b p

def keyOperation (target : C) (f : FunctionSymbolName) (xs : List (C × View)) : View := by
  classical
  exact match f.text,xs with
    | "h1",[a] => if a.1 = target then base 10 else zero
    | "xor",[a,b] => addXor a.2 b.2
    | "mult",[a,b] => product a.2 b.2
    | "inv",[a] => inverse a.2
    | "pmult",[a,b] | "exp",[b,a] => shift (a.2 []).scalar b.2
    | "em",[a,b] => pairing a.2 b.2
    | "pair",[a,b] => branch a.2 b.2
    | "fst",[a] => fun p => a.2 (false::p)
    | "snd",[a] => fun p => a.2 (true::p)
    | _,_ => zero

def keyModel (target : C) (select : FV → Bool) : EquationModel FV PV (C × View) :=
  ⟨fun n => (Q (.fresh n),fun _ => ⟨if select n then 1 else 0,fun _ => false⟩),
   fun x => (Q (.pub x),pubBase x),fun f xs => (MsgE.applySym f (xs.map Prod.fst),keyOperation target f xs)⟩

theorem original {target select} (x : M) : ((keyModel target select).eval x).1 = Q x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change _ = Msg.cls E (.app f xs)
    rw [Msg.cls_app]
    change MsgE.applySym f (((keyModel target select).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

open BP_IBS_4.Signature.Exponent in
theorem keySound (target : C) (select : FV → Bool) : (keyModel target select).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [original,original]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
    all_goals first | rfl | exact xorAssoc .. | exact xorComm .. | exact xorZero .. | exact xorSelf .. |
      apply productAssoc | apply productComm | apply productZero | apply productInverse |
      apply shiftZero | apply shiftShift | apply pairingComm | apply pairingShift |
      change shift _ (shift _ _) = shift (_+_) _; rw [shiftShift,Int.add_comm]

abbrev observed (target : C) (select : FV → Bool) (x : C) := ((keyModel target select).onClass (keySound target select) x).2
abbrev weight (target : C) (select : FV → Bool) (x : M) := ((observed target select (Q x)) []).scalar
abbrev marked (target : C) (select : FV → Bool) (x : C) := ((observed target select x) []).point 28

def Allowed (n : Int) : Prop := n = 10 ∨ n = 16 ∨ n = 17 ∨ n = 20 ∨ n = 26 ∨ n = 27 ∨ 30 ≤ n
def Public (v : View) := ∀ p, (v p).scalar = 0 ∧ ∀ n : Int, ¬ Allowed n → (v p).point n = false

theorem zeroPublic : Public zero := fun _ => ⟨rfl,fun _ _ => rfl⟩
theorem basePublic {d} (ok : Allowed d) : Public (base d) :=
  fun _ => ⟨rfl,fun _ hn => decide_eq_false (fun eq => hn (eq ▸ ok))⟩
theorem pubPublic (s : PV) : Public (pubBase s) := by
  unfold pubBase; split <;> apply basePublic <;> unfold Allowed <;> omega
theorem branchPublic {a b} (ha : Public a) (hb : Public b) : Public (branch a b) := by
  rintro (_|⟨s,p⟩)
  · exact zeroPublic []
  · cases s <;> first | exact ha p | exact hb p

theorem keyPublic (target : C) (f : FunctionSymbolName) (xs : List (C × View)) (ok : ∀ x ∈ xs, Public x.2) :
    Public (keyOperation target f xs) := by
  classical
  unfold keyOperation
  split
  · split <;> first | exact basePublic (Or.inl rfl) | exact zeroPublic
  · rename_i a b _
    intro path
    obtain ⟨sa,pa⟩ := ok a (by simp) path
    obtain ⟨sb,pb⟩ := ok b (by simp) path
    exact ⟨by change ixor _ _ = 0; rw [sa,sb]; rfl,fun n h => by simp [addXor,pa n h,pb n h]⟩
  · rename_i a b _
    intro path
    obtain ⟨sa,pa⟩ := ok a (by simp) path
    obtain ⟨sb,pb⟩ := ok b (by simp) path
    exact ⟨by simp [product,sa,sb],fun n h => by simp [product,pa n h,pb n h]⟩
  · rename_i a _
    exact fun p => ⟨by simp [inverse,(ok a (by simp) p).1],(ok a (by simp) p).2⟩
  · rename_i a b _
    rw [(ok a (by simp) []).1,BP_IBS_4.Signature.Exponent.shiftZero]; exact ok b (by simp)
  · rename_i b a _
    rw [(ok a (by simp) []).1,BP_IBS_4.Signature.Exponent.shiftZero]; exact ok b (by simp)
  · rename_i a b _
    intro path
    refine ⟨rfl,fun n hole => decide_eq_false ?_⟩
    rintro ⟨i,j,hi,hj,sum⟩
    have allowed {v : View} (hv : Public v) {k} (yes : (v path).point k = true) : Allowed k := by
      apply Classical.byContradiction; intro absent
      rw [(hv path).2 k absent] at yes; contradiction
    have first := allowed (ok a (by simp)) hi
    have second := allowed (ok b (by simp)) hj
    unfold Allowed at *
    omega
  · exact branchPublic (ok _ (by simp)) (ok _ (by simp))
  · exact fun path => ok _ (by simp) (false::path)
  · exact fun path => ok _ (by simp) (true::path)
  · exact zeroPublic

theorem publicUnmarked {target select x} (ok : Public (observed target select x)) : marked target select x = false :=
  (ok []).2 28 (by unfold Allowed; omega)

theorem namesDistinct : Q (lit "Alice") ≠ Q (lit "Bob") := by
  intro eq
  have bad : true = false := congrArg (fun q : C => (observed q (fun _ => false) q []).point 60) eq
  contradiction

end
end PreciseIBE
