import Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.Theory
import Distribution.examples.idbased.proofs.badIBSmodelingAttackSecrecy_BPIBS_4_simplified.Theory
import Distribution.examples.idbased.Shared.IdBasedIBS4Exponent
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace SimplifiedIBS
open Tamarin.Semantics
open BP_IBS_4.Signature.Exponent (View Coordinate zero product inverse shift pairing)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

abbrev T (printed : Bool) := if printed then BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002.deep else BP_IBS_BPIBS_4.deep
abbrev E (p : Bool) := (T p).sig.equations
abbrev C (p : Bool) := MsgE FV PV (E p)
abbrev M := Msg FV PV
abbrev cls (p : Bool) := Msg.cls (FreshValue := FV) (PublicConstant := PV) (E p)
abbrev GS := GSubst FV PV
abbrev F (σ : GS) (s : String) := σ ⟨s,.fresh⟩
abbrev V (σ : GS) (s : String) := σ ⟨s,.msg⟩
abbrev P (σ : GS) (s : String) := σ ⟨s,.pub⟩
abbrev lit (s : String) : M := .pub s.toUTF8
abbrev pm (k x : M) : M := .app "pmult" [k,x]
abbrev em (x y : M) : M := .app "em" [x,y]
abbrev tuple (x y : M) : M := .app "pair" [x,y]
abbrev mapping (x : M) : M := .app "map" [x]
abbrev hashTerm (x : M) : M := .app "h" [x]

def point (base : Int) : View := fun _ => ⟨0,fun j => decide (j = base)⟩
def publicPoint (s : PV) := point (if s = "AUTH".toUTF8 then 7 else 8)
def branch (a b : View) : View
  | [] => zero []
  | false::p => a p
  | true::p => b p

/-- Assign the target identity's point degree five, public bases degree eight
and the signing master exponent weight one. Bilinear pairing adds degrees. -/
def interpret {p} (who : C p) (f : FunctionSymbolName) (xs : List (C p × View)) : View := by
  classical
  exact match f.text,xs with
    | "map",[x] => if x.1 = who then point 5 else zero
    | "mult",[a,b] => product a.2 b.2
    | "inv",[a] => inverse a.2
    | "pmult",[a,x] | "exp",[x,a] => shift (a.2 []).scalar x.2
    | "em",[a,b] => pairing a.2 b.2
    | "pair",[a,b] => branch a.2 b.2
    | "fst",[a] => fun p => a.2 (false::p)
    | "snd",[a] => fun p => a.2 (true::p)
    | _,_ => zero

def model {p} (who : C p) (master : FV → Bool) : EquationModel FV PV (C p × View) :=
  ⟨fun n => (cls p (.fresh n),fun _ => ⟨if master n then 1 else 0,fun _ => false⟩),
   fun x => (cls p (.pub x),publicPoint x),
   fun f xs => (MsgE.applySym f (xs.map Prod.fst),interpret who f xs)⟩

theorem original {p who master} (x : M) : ((model (p := p) who master).eval x).1 = cls p x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change _ = Msg.cls (E p) (.app f xs)
    rw [Msg.cls_app]
    change MsgE.applySym f (((model who master).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

open BP_IBS_4.Signature.Exponent in
theorem sound {p} (who : C p) (master : FV → Bool) : (model who master).Respects (E p) := by
  intro e he σ
  apply Prod.ext
  · rw [original,original]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · cases p <;> repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
    all_goals first | rfl | apply productAssoc | apply productComm | apply productZero | apply productInverse |
      apply shiftZero | apply shiftShift | apply pairingComm | apply pairingShift |
      change shift _ (shift _ _) = shift (_+_) _; rw [shiftShift,Int.add_comm]

abbrev observed {p} (who : C p) (master : FV → Bool) (x : C p) :=
  ((model who master).onClass (sound who master) x).2

def Safe (v : View) := ∀ path, (v path).scalar = 0 ∧ ∀ n : Int, n < 5 ∨ n = 6 → (v path).point n = false

theorem zeroSafe : Safe zero := fun _ => ⟨rfl,fun _ _ => rfl⟩
theorem pointSafe {d : Int} (large : 5 ≤ d) (different : d ≠ 6) : Safe (point d) := by
  intro path; exact ⟨rfl,fun n h => decide_eq_false (by omega)⟩
theorem pairSafe {a b : View} (ha : Safe a) (hb : Safe b) : Safe (branch a b) := by
  rintro (_|⟨side,p⟩)
  · exact zeroSafe []
  · cases side <;> first | exact ha p | exact hb p

theorem interpretationSafe {p who} (f : FunctionSymbolName) (xs : List (C p × View))
    (ok : ∀ x ∈ xs, Safe x.2) : Safe (interpret who f xs) := by
  classical
  unfold interpret
  split
  · split <;> first | exact pointSafe (by decide) (by decide) | exact zeroSafe
  · rename_i a b _
    intro path
    obtain ⟨sa,pa⟩ := ok a (by simp) path
    obtain ⟨sb,pb⟩ := ok b (by simp) path
    exact ⟨by simp [product,sa,sb],fun n hn => by simp [product,pa n hn,pb n hn]⟩
  · rename_i a _
    intro path
    exact ⟨by simp [inverse,(ok a (by simp) path).1],(ok a (by simp) path).2⟩
  · rename_i a x _
    rw [(ok a (by simp) []).1,BP_IBS_4.Signature.Exponent.shiftZero]
    exact ok x (by simp)
  · rename_i x a _
    rw [(ok a (by simp) []).1,BP_IBS_4.Signature.Exponent.shiftZero]
    exact ok x (by simp)
  · rename_i a b _
    intro path
    refine ⟨rfl,fun n hole => decide_eq_false ?_⟩
    rintro ⟨i,j,hi,hj,e⟩
    by_cases small : i < 5
    · rw [(ok a (by simp) path).2 i (.inl small)] at hi; contradiction
    · rw [(ok b (by simp) path).2 j (.inl (by omega))] at hj; contradiction
  · exact pairSafe (ok _ (by simp)) (ok _ (by simp))
  · exact fun path => ok _ (by simp) (false::path)
  · exact fun path => ok _ (by simp) (true::path)
  · exact zeroSafe

theorem appSafe {p} (who : C p) (master : FV → Bool) (f : FunctionSymbolName) (args : List M)
    (ok : ∀ x ∈ args, Safe (observed who master (cls p x))) :
    Safe (observed who master (cls p (.app f args))) := by
  change Safe (interpret who f ((model who master).evalList args))
  rw [EquationModel.evalList_eq_map]
  apply interpretationSafe
  rintro _ mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact ok x hx

abbrev degree {p} (who : C p) (master : FV → Bool) (x : M) := ((observed who master (cls p x)) []).scalar

theorem generatorSafe {p who master} (x : M) (d : String) (nonnegative : 0 ≤ degree (p := p) who master x) :
    Safe (observed who master (cls p (pm x (lit d)))) := by
  intro path
  refine ⟨rfl,fun n hole => ?_⟩
  change decide (n - degree who master x = (if d.toUTF8 = "AUTH".toUTF8 then 7 else 8)) = false
  exact decide_eq_false (by split <;> omega)

theorem publicSafe (x : PV) : Safe (publicPoint x) := by
  unfold publicPoint
  split <;> exact pointSafe (by decide) (by decide)

theorem labelsDistinct (p : Bool) : cls p (lit "AUTH") ≠ cls p (lit "SIGN") := by
  intro eq
  have wrong : true = false := congrArg (fun q : C p =>
    ((observed (cls p (lit "")) (fun _ => false) q) []).point 7) eq
  contradiction

theorem unmappedSafe {p who master} {id : M} (other : cls p id ≠ who) (sk : M) :
    Safe (observed who master (cls p (pm sk (mapping id)))) := by
  classical
  change Safe (shift _ (if ((model who master).eval id).1 = who then point 5 else zero))
  rw [original,if_neg other]
  exact fun _ => ⟨rfl,fun _ _ => rfl⟩

theorem hashWeight {p} (who : C p) (master : FV → Bool) (x : M) : degree who master (hashTerm x) = 0 := rfl

theorem scaledHashSafe {p who master} (msg key : M) (ok : Safe (observed who master (cls p key))) :
    Safe (observed who master (cls p (pm (hashTerm msg) key))) := by
  change Safe (shift 0 _)
  rw [BP_IBS_4.Signature.Exponent.shiftZero]
  exact ok

theorem pairParts {p who master} (a b : M) (ok : Safe (observed who master (cls p (tuple a b)))) :
    Safe (observed who master (cls p a)) ∧ Safe (observed who master (cls p b)) :=
  ⟨fun path => ok (false::path),fun path => ok (true::path)⟩

theorem verificationImpossible {p} (who : C p) (master : FV → Bool) (key id msg sig : M)
    (clean : Safe (observed who master (cls p sig))) (target : cls p id = who)
    (seed : ((observed who master (cls p key)) []).point 9 = true) :
    cls p (em (lit "Psign") sig) ≠ cls p (em key (pm (hashTerm msg) (mapping id))) := by
  classical
  intro equal
  let sigView := observed who master (cls p sig)
  let keyView := observed who master (cls p key)
  have read := congrArg (fun q : C p => ((observed who master q) []).point 14) equal
  change (pairing (point 8) sigView []).point 14 =
    (pairing keyView (shift 0 (if ((model who master).eval id).1 = who then point 5 else zero)) []).point 14 at read
  rw [original,if_pos target,BP_IBS_4.Signature.Exponent.shiftZero] at read
  have left : (pairing (point 8) sigView []).point 14 = false := by
    apply decide_eq_false
    rintro ⟨i,j,hi,hj,sum⟩
    have eight : i = 8 := of_decide_eq_true hi
    have six : j = 6 := by omega
    exact Bool.noConfusion (((clean []).2 j (.inr six)).symm.trans hj)
  have right : (pairing keyView (point 5) []).point 14 = true :=
    decide_eq_true ⟨9,5,seed,rfl,rfl⟩
  exact Bool.noConfusion (left.symm.trans (read.trans right))

end
end SimplifiedIBS
