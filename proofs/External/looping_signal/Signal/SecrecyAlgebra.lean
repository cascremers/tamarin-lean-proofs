import External.looping_signal.Signal.Theory
import TamarinDyLean.ProtocolProofs.DHObservation
import TamarinDyLean.ProtocolProofs.SealedProjection

namespace SignalSecrecy
open Tamarin.Semantics DHObservation SealedExposure
set_option maxHeartbeats 3000000

abbrev E := Signal.deep.sig.equations
abbrev C := MsgE FV PV E
abbrev Ground := Msg FV PV
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev Observation := View × Stream
abbrev pairTerm (a b : Ground) : Ground := .app "pair" [a,b]
abbrev powerTerm (a b : Ground) : Ground := .app "exp" [a,b]
abbrev literal (s : String) : Ground := .pub s.toUTF8
abbrev share (x : Ground) := powerTerm (literal "g") x
abbrev kdf (x : Ground) : Ground := .app "kdf" [x]

/-- A KDF retains a mark in the DH triple, the root-key input or the chain-key input. -/
def derive (x : View) : View := fun _ =>
  (0, fun _ => (x []).2 0 || (x [false]).2 0 || (x [true]).2 0 || (x [true,false]).2 0)

def keyOp (f : FunctionSymbolName) (xs : List View) :=
  match f.text,xs with
  | "kdf",[a] => derive a
  | "senc",[a,_] | "sdec",[a,_] => a
  | _,_ => operation f xs

def payloadOp (f : FunctionSymbolName) (xs : List Observation) : Stream :=
  match f.text,xs with
  | "senc",[m,k] => if DHObservation.marked k.1 then close m.2 else m.2
  | "sdec",[c,k] => if DHObservation.marked k.1 then unlock c.2 else c.2
  | "pair",[a,b] => fork a.2 b.2
  | "fst",[a] => project false a.2
  | "snd",[a] => project true a.2
  | "exp",[a,_] | "inv",[a] => a.2
  | "mult",[a,b] => fun p => Bool.xor (a.2 p) (b.2 p)
  | _,_ => blank

structure Tags where
  key : FV → Bool
  message : FV → Bool

def algebra (tags : Tags) : EquationModel FV PV Observation :=
  ⟨fun n => (atom (tags.key n),fun _ => tags.message n), fun _ => (publicName,blank),
    fun f xs => (keyOp f (xs.map Prod.fst),payloadOp f xs)⟩

theorem sound (tags : Tags) : (algebra tags).Respects E := by
  have undo (b : Bool) (x : Stream) :
      (if b then unlock (if b then close x else x) else (if b then close x else x)) = x := by cases b <;> rfl
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply Prod.ext
  all_goals first | rfl | exact undo _ _ | exact mulAssoc .. | exact mulComm .. | exact powerPower .. |
    exact powerZero .. | exact mulZero .. | exact mulInv .. | funext p; exact (Bool.xor_assoc ..).symm |
    funext p; exact Bool.xor_comm .. | funext p; exact Bool.xor_false .. | funext p; exact Bool.xor_self ..

abbrev view (tags : Tags) := (algebra tags).onClass (sound tags)
abbrev Secret (v : Observation) := DHObservation.marked v.1 = true
abbrev Safe (v : Observation) := Public v.1 ∧ visible v.2 = Exposure.clear
abbrev Scalar (v : Observation) := (v.1 []).1 = 1
abbrev PublicShare (v : Observation) := ∀ w : View, (w []).1 = 1 → DHObservation.marked (power v.1 w) = true

theorem shareMarked {tags : Tags} (x : Ground) (sel : Scalar (view tags (cls x))) :
    PublicShare (view tags (cls (share x))) := by
  intro w hw
  change decide (0 + (w []).1 + ((view tags (cls x)).1 []).1 = (2 : Fin 3)) = true
  rw [hw,sel]; decide

theorem deriveFirst {tags : Tags} (x y : Ground) (hx : Secret (view tags (cls x))) :
    Secret (view tags (cls (kdf (pairTerm x y)))) := by
  change (_ || DHObservation.marked (view tags (cls x)).1 || _ || _) = true
  simp only [hx,Bool.or_true,Bool.true_or]

theorem deriveSecond {tags : Tags} (x y : Ground) (hy : Secret (view tags (cls y))) :
    Secret (view tags (cls (kdf (pairTerm x y)))) := by
  change (_ || DHObservation.marked (view tags (cls y)).1 || _) = true
  simp only [hy,Bool.or_true,Bool.true_or]

theorem deriveMiddle {tags : Tags} (x y z : Ground) (hy : Secret (view tags (cls y))) :
    Secret (view tags (cls (kdf (pairTerm x (pairTerm y z))))) := by
  change (_ || DHObservation.marked (view tags (cls y)).1) = true
  simp only [hy,Bool.or_true]

theorem safePair {tags : Tags} {x y : Ground} (hx : Safe (view tags (cls x))) (hy : Safe (view tags (cls y))) :
    Safe (view tags (cls (pairTerm x y))) := by
  refine ⟨pairPublic hx.1 hy.1,?_⟩
  change visible (fork (view tags (cls x)).2 (view tags (cls y)).2) = _
  rw [visible_fork,hx.2,hy.2,Exposure.branch_clear]

theorem shareSafe (tags : Tags) (n : FV) : Safe (view tags (cls (share (.fresh n)))) :=
  ⟨sharePublic _,rfl⟩

theorem sealedSafe {tags : Tags} {x k : Ground} (hx : Public (view tags (cls x)).1)
    (guard : Secret (view tags (cls k)) ∨ visible (view tags (cls x)).2 = Exposure.clear) :
    Safe (view tags (cls (.app "senc" [x,k]))) := by
  refine ⟨hx,?_⟩
  change visible (if DHObservation.marked (view tags (cls k)).1 then close _ else _) = _
  by_cases h : Secret (view tags (cls k))
  · rw [if_pos h,visible_close]
  · rw [if_neg h]; exact guard.resolve_left h

private theorem keyPublic (f : FunctionSymbolName) (xs : List View) (hx : ∀ x ∈ xs, Public x) :
    Public (keyOp f xs) := by
  unfold keyOp
  split
  · rename_i x _
    intro p
    have h := hx x (by simp)
    exact ⟨rfl,by simp [derive,(h []).2,(h [false]).2,(h [true]).2,(h [true,false]).2]⟩
  all_goals first | exact hx _ (by simp) | exact publicOperation _ _ hx

private theorem payloadClear (f : FunctionSymbolName) (xs : List Observation) (hs : ∀ x ∈ xs, Safe x) :
    visible (payloadOp f xs) = Exposure.clear := by
  unfold payloadOp
  split
  · rename_i m k _
    rw [if_neg (by rw [show DHObservation.marked k.1 = false from ((hs k (by simp)).1 []).2]; decide)]
    exact (hs m (by simp)).2
  · rename_i c k _
    rw [if_neg (by rw [show DHObservation.marked k.1 = false from ((hs k (by simp)).1 []).2]; decide)]
    exact (hs c (by simp)).2
  · rename_i a b _
    rw [visible_fork,(hs a (by simp)).2,(hs b (by simp)).2,Exposure.branch_clear]
  · rename_i a _
    exact funext fun p => congrFun (hs a (by simp)).2 (false::p)
  · rename_i a _
    exact funext fun p => congrFun (hs a (by simp)).2 (true::p)
  · exact (hs _ (by simp)).2
  · exact (hs _ (by simp)).2
  · rename_i a b _
    funext p
    change Bool.xor (visible a.2 p) (visible b.2 p) = false
    rw [(hs a (by simp)).2,(hs b (by simp)).2]; rfl
  · rfl

theorem safeApp (tags : Tags) (f : FunctionSymbolName) (xs : List Ground)
    (hs : ∀ x ∈ xs, Safe (view tags (cls x))) : Safe (view tags (cls (.app f xs))) := by
  change Safe ((algebra tags).app f ((algebra tags).evalList xs))
  rw [EquationModel.evalList_eq_map]
  have ok : ∀ x ∈ xs.map (algebra tags).eval, Safe x := by
    rintro _ h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact hs x hx
  refine ⟨keyPublic _ _ ?_,payloadClear _ _ ok⟩
  rintro _ h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact (ok x hx).1

end SignalSecrecy
