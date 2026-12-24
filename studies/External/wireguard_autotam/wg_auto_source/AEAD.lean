import External.wireguard_autotam.wg_auto_source.StaticDH
import TamarinDyLean.ProtocolProofs.ConstructorFields

namespace Wireguard.AEAD
set_option maxHeartbeats 1500000
open Tamarin.Semantics StaticDH ConstructorOccurrence
open Exposure (Bits Op clear)

def operations (f : Tamarin.Semantics.FunctionSymbolName) : Op :=
  match f.text with
  | "aead_enc" | "aead_decr" => .third
  | _ => Exposure.operation f

def pattern (name : String) : Pattern := {name,operation := operations}
abbrev mac := pattern "aead_mac"

private theorem sound (g : Guard E) (name : String)
    (allowed : name = "aead_mac" ∨ name = "keyhash" ∨ name = "hmac") :
    (model (pattern name) g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases allowed with rfl | rfl | rfl <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact Bool.xor_comm ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

theorem macSound (g : Guard E) : (model mac g).Respects E := sound g _ (.inl rfl)

theorem fields {name : String} (allowed : name = "aead_mac" ∨ name = "keyhash" ∨ name = "hmac")
    {xs ys : List M} (eq : cls (.app name xs) = cls (.app name ys)) :
    xs.map cls = ys.map cls := application_fields (pattern name) _ _ (sound _ _ allowed) eq

abbrev Filter := StaticDH.Q → StaticDH.Q → StaticDH.Q → Bool

def tag (g : Filter) : Guard E
  | [k,n,_,d] => g k n d
  | _ => false

private noncomputable def check (g : Filter) : EquationModel FV PV ((StaticDH.Q × Bits) × Bits) where
  fresh n := ((cls (.fresh n),clear),clear)
  pub p := ((cls (.pub p),clear),clear)
  app f xs := ((model mac (tag g)).app f (xs.map Prod.fst),
    match f.text,xs with
    | "true",[] => fun _ => true
    | "aead_validate",[k,n,_,d,s] => fun _ => !(g k.1.1 n.1.1 d.1.1) || s.1.2 []
    | _,_ => (operations f).run (xs.map Prod.snd))

private theorem first (g : Filter) (x : M) :
    ((check g).eval x).1 = (model mac (tag g)).eval x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change (model mac (tag g)).app f (((check g).evalList xs).map Prod.fst) = _
    rw [EquationModel.eval,EquationModel.evalList_eq_map,EquationModel.evalList_eq_map,List.map_map]
    exact congrArg ((model mac (tag g)).app f) (List.map_congr_left ih)

private theorem checkSound (g : Filter) : (check g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [first,first]
    exact macSound _ e he σ
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact Bool.xor_comm ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..
      | funext p; exact Bool.not_or_self ..

theorem validated (g : Filter) {k n c d s : M}
    (eq : cls (.app "aead_validate" [k,n,c,d,s]) = cls (.app "true" []))
    (selected : g (cls k) (cls n) (cls d) = true) : ((model mac (tag g)).eval s).2 [] = true := by
  have yes := congrFun (congrArg Prod.snd ((check g).sound (checkSound g) (Msg.cls_eq_iff.mp eq))) []
  change (!(g ((check g).eval k).1.1 ((check g).eval n).1.1 ((check g).eval d).1.1) || ((check g).eval s).1.2 []) = true at yes
  simpa only [first,payload,selected,Bool.not_true,Bool.false_or] using yes

noncomputable def matchFields (k n d : StaticDH.Q) : Filter := by
  classical
  exact fun a b c => decide (a = k ∧ b = n ∧ c = d)

theorem matched {k n d} {σ : GSubst FV PV} {a b c e : TheoryTerm}
    (hit : value mac (tag (matchFields k n d)) σ (.application [a,b,c,e]) ≠ clear) :
    cls (a.inst σ) = k ∧ cls (b.inst σ) = n ∧ cls (e.inst σ) = d := by
  classical
  apply Classical.byContradiction
  intro no
  exact hit (by funext p; simpa [value,tag,matchFields,clear] using no)

end Wireguard.AEAD
