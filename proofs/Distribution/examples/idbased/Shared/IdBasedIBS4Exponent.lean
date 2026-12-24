import Distribution.examples.idbased.Shared.IdBasedIBS4Signature

namespace BP_IBS_4.Signature.Exponent
open Tamarin.Semantics
noncomputable section

/-- At each pair projection, keep a scalar weight and the exponents supported
by a point. The scalar counts occurrences of one distinguished fresh value. -/
@[ext] structure Coordinate where
  scalar : Int
  point : Int → Bool

abbrev View := List Bool → Coordinate
def zero : View := fun _ => ⟨0,fun _ => false⟩
def product (a b : View) : View := fun p => ⟨(a p).scalar + (b p).scalar, fun n => (a p).point n ^^ (b p).point n⟩
def inverse (a : View) : View := fun p => ⟨-(a p).scalar,(a p).point⟩
def shift (a : Int) (v : View) : View := fun p => ⟨(v p).scalar,fun n => (v p).point (n-a)⟩
def pairing (v w : View) : View := by
  classical
  exact fun p => ⟨0,fun n => decide (∃ i j : Int, (v p).point i = true ∧ (w p).point j = true ∧ i+j=n)⟩

private theorem coord {a b : Coordinate} (s : a.scalar = b.scalar) (p : ∀ i, a.point i = b.point i) : a = b := by
  exact Coordinate.ext s (funext p)

theorem productAssoc (a b c : View) : product a (product b c) = product (product a b) c := by
  funext p; apply coord (Int.add_assoc ..).symm; intro n; exact (Bool.xor_assoc ..).symm
theorem productComm (a b : View) : product a b = product b a := by
  funext p; apply coord (Int.add_comm ..); intro n; exact Bool.xor_comm ..
theorem productZero (a : View) : product a zero = a := by
  funext p; apply coord (Int.add_zero _); intro n; exact Bool.xor_false _
theorem productInverse (a : View) : product a (inverse a) = zero := by
  funext p; apply coord (Int.add_right_neg _); intro n; exact Bool.xor_self _
theorem shiftZero (v : View) : shift 0 v = v := by
  funext p; refine coord ?_ ?_ <;> first | rfl | skip; intro n; simp [shift]
theorem shiftShift (a b : Int) (v : View) : shift a (shift b v) = shift (b+a) v := by
  funext p; refine coord ?_ ?_ <;> first | rfl | skip; intro n; change (v p).point (n-a-b) = (v p).point (n-(b+a)); congr 1 <;> omega
theorem pairingComm (v w : View) : pairing v w = pairing w v := by
  classical
  funext p; refine coord ?_ ?_ <;> first | rfl | skip; intro n; unfold pairing
  apply decide_eq_decide.mpr
  constructor <;> rintro ⟨i,j,h,g,e⟩ <;> exact ⟨j,i,g,h,by omega⟩
theorem pairingShift (a : Int) (v w : View) : pairing (shift a v) w = shift a (pairing v w) := by
  classical
  funext p; refine coord ?_ ?_ <;> first | rfl | skip; intro n
  unfold pairing shift
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨i,j,h,g,e⟩; exact ⟨i-a,j,h,g,by omega⟩
  · rintro ⟨i,j,h,g,e⟩; exact ⟨i+a,j,by simpa using h,g,by omega⟩

def interpretation (scalar : Nat → Int) (baseIndex : Int) : EquationModel FV PV View where
  fresh n := fun _ => ⟨scalar n,fun _ => false⟩
  pub _ := fun _ => ⟨0,fun n => n == baseIndex⟩
  app f xs := match f.text,xs with
    | "mult",[a,b] => product a b
    | "inv",[a] => inverse a
    | "pmult",[a,p] | "exp",[p,a] => shift (a []).scalar p
    | "em",[p,q] => pairing p q
    | "KDF",[m] => m
    | "pair",[a,b] => fun | [] => zero [] | false :: p => a p | true :: p => b p
    | "fst",[a] => fun p => a (false :: p)
    | "snd",[a] => fun p => a (true :: p)
    | _,_ => zero

set_option maxHeartbeats 6000000
theorem respectsInterpretation (scalar : Nat → Int) (baseIndex : Int) : (interpretation scalar baseIndex).Respects E := by
  intro e mem σ
  repeat' first
    | exact (List.not_mem_nil mem).elim
    | obtain rfl | mem := List.mem_cons.mp mem
  all_goals first
    | rfl
    | apply productAssoc
    | apply productComm
    | apply productZero
    | apply productInverse
    | apply shiftZero
    | apply shiftShift
    | apply pairingComm
    | apply pairingShift
    | change shift _ (shift _ _) = shift (_+_) _
      rw [shiftShift,Int.add_comm]

abbrev alg (tag : Nat) := interpretation (fun n => if n = tag then 1 else 0) 0
theorem algRespects (tag : Nat) : (alg tag).Respects E := respectsInterpretation _ _

def view (tag : Nat) : C → View := (alg tag).onClass (algRespects tag)

end
end BP_IBS_4.Signature.Exponent
