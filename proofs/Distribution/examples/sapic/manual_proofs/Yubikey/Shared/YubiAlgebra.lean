import Distribution.examples.sapic.manual_proofs.Yubikey.Shared.YubiManualBase

namespace Yubikey.Counter
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Each union adds one to the sum of its child observations. The other
operations retain pair projections and respect the decryption equation. -/
def measure : EquationModel FV PV (List Bool → Nat) where
  fresh _ := fun _ => 0
  pub p := fun _ => p.size
  app f xs := match f.text,xs with
    | "pair",[a,b] => fun | [] => 0 | false::p => a p | true::p => b p
    | "fst",[a] => fun p => a (false::p)
    | "snd",[a] => fun p => a (true::p)
    | "union",[a,b] => fun p => a p + b p + 1
    | _,a::_ => a
    | _,_ => fun _ => 0

theorem measure_ok : measure.Respects E := by
  intro e he ρ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try rfl
  · funext p
    let x := measure.eval (ρ 0) p
    let y := measure.eval (ρ 1) p
    let z := measure.eval (ρ 2) p
    change x + (y + z + 1) + 1 = x + y + 1 + z + 1
    omega
  · funext p
    let x := measure.eval (ρ 0) p
    let y := measure.eval (ρ 1) p
    change x + y + 1 = y + x + 1
    omega

theorem other_store {x y : M} (h : cls (pair (lit "L_Yubikey") x) = cls (server y)) : False := by
  have bad : 9 = 6 := congrFun (measure.sound measure_ok (Msg.cls_eq_iff.mp (parts h).1)) []
  contradiction

theorem other_lock {x y : M} (h : cls (pair (lit "Yubikey") x) = cls (server y)) : False := by
  have bad : 7 = 6 := congrFun (measure.sound measure_ok (Msg.cls_eq_iff.mp (parts h).1)) []
  contradiction

theorem Ext.irrefl {x : C} (h : Ext x x) : False := by
  obtain ⟨a,b,_,_,rfl,eq⟩ := h
  have bad : measure.eval a [] + measure.eval b [] + 1 = measure.eval a [] :=
    congrFun (measure.sound measure_ok (Msg.cls_eq_iff.mp eq)) []
  omega

theorem Ext.trans {x y z : C} (h : Ext x y) (g : Ext y z) : Ext x z := by
  obtain ⟨a,b,ha,hb,rfl,rfl⟩ := h
  obtain ⟨c,d,hc,hd,eq,rfl⟩ := g
  refine ⟨a,plus b d,ha,.app _ _ rfl (by simpa using And.intro hb hd),rfl,?_⟩
  have assoc : EqE E (plus a (plus b d)) (plus (plus a b) d) :=
    EqE.inst (List.getElem_mem (l := E) (n := 5) (by decide))
      (fun i => match i with | 0 => a | 1 => b | _ => d)
  exact Msg.cls_eq_iff.mpr (assoc.trans (.cong "union" [] [d] (Msg.cls_eq_iff.mp eq.symm)))

def fst (x : M) : M := .app "fst" [x]
def snd (x : M) : M := .app "snd" [x]

theorem proj1 {x a b : M} (h : cls x = cls (pair a b)) : cls (fst x) = cls a := by
  have e : EqE E (fst (pair a b)) a :=
    EqE.inst (List.getElem_mem (l := E) (n := 0) (by decide)) (fun i => if i = 0 then a else b)
  exact Msg.cls_eq_iff.mpr ((EqE.cong "fst" [] [] (Msg.cls_eq_iff.mp h)).trans e)

theorem proj2 {x a b : M} (h : cls x = cls (pair a b)) : cls (snd x) = cls b := by
  have e : EqE E (snd (pair a b)) b :=
    EqE.inst (List.getElem_mem (l := E) (n := 1) (by decide)) (fun i => if i = 0 then a else b)
  exact Msg.cls_eq_iff.mpr ((EqE.cong "snd" [] [] (Msg.cls_eq_iff.mp h)).trans e)

theorem fstBuilt {a : M} (h : a.Built T.sig) : (fst a).Built T.sig := .app _ _ rfl (by simpa using h)
theorem sndBuilt {a : M} (h : a.Built T.sig) : (snd a).Built T.sig := .app _ _ rfl (by simpa using h)

end Yubikey.Counter
