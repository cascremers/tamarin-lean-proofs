import TamarinShared.ProtocolProofs.AllocationConclusion
import TamarinShared.ProtocolProofs.EquationModel
import TamarinShared.ProtocolProofs.TupleTags

namespace MPAuthSafety
open Tamarin.Semantics

abbrev M := Msg FV PV
abbrev GS := GSubst FV PV

-- Mark the fresh values allocated by the setup rule. A symmetric
-- ciphertext under a hidden key can carry the server's pair, but it
-- cannot carry the device's response unless that response was emitted.
inductive View where
  | plain
  | label (p : PV)
  | marked (secret : Prop)
  | pair (x y : View)
  | digest (x : View)
  | cipher (x k : View)

def paired : View → Prop
  | .pair _ _ => True
  | _ => False

def Safe : View → Prop
  | .plain | .label _ => True
  | .marked secret => ¬ secret
  | .pair x y => Safe x ∧ Safe y
  | .digest x => Safe x
  | .cipher x k => (Safe k ∧ Safe x) ∨ (¬ Safe k ∧ paired x)

open Classical in
noncomputable def observe (f : FunctionSymbolName) (xs : List View) :=
  match f.text, xs with
  | "pair", [x,y] => View.pair x y
  | "fst", [.pair x _] | "snd", [.pair _ x] => x
  | "f", [x] => .digest x
  | "senc", [x,k] => .cipher x k
  | "sdec", [.cipher x k,t] => if k = t then x else .plain
  | "aenc", [x,_] | "adec", [x,_] => x
  | _, _ => .plain

noncomputable def model (mark : FV → Prop) : EquationModel FV PV View where
  fresh n := .marked (mark n)
  pub p := .label p
  app := observe

theorem decrypt (x k : View) (h : Safe x) (hk : Safe k) : Safe (observe "sdec" [x,k]) := by
  cases x <;> try exact True.intro
  rename_i a t
  classical
  change Safe (if t = k then a else .plain)
  split
  · next eq =>
      subst t
      exact h.elim And.right (fun bad => (bad.1 hk).elim)
  · exact True.intro

theorem project (x : View) (h : Safe x) :
    Safe (observe "fst" [x]) ∧ Safe (observe "snd" [x]) := by
  cases x <;> first | exact h | exact ⟨True.intro,True.intro⟩

abbrev pub (x : String) : M := .pub x.toUTF8
abbrev varP (σ : GS) (x : String) := σ ⟨x,.pub⟩
abbrev varF (σ : GS) (x : String) := σ ⟨x,.fresh⟩
abbrev varM (σ : GS) (x : String) := σ ⟨x,.msg⟩
abbrev time (i : Nat) := ((i+1 : Nat) : Rat)

end MPAuthSafety
