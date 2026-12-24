import External.tls13_draft21.Shared.Secrecy.Release

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Knowledge
open Tamarin.Semantics Marks Credentials
open Tamarin.Semantics.ConstructorOccurrence hiding Q
open Transcript (join)

def selected : Exposure.Columns := [("K",[0]),("In",[0]),("Out",[0]),
  ("ClientPSK",[4,5]),("ServerPSK",[4,5]),("F_CachePSK",[4,5,6,17]),
  ("F_State_C1",[5,6,17]),("F_State_S1",[5,6,17]),("F_State_S0",[5,6,17]),
  ("L_ClientCertReq",[3]),("L_ServerCertReq",[3])]
def visible (s : String) : Pattern := { name := s }

def Tag (s : String) := s = "Extract" ∨ s = "Expand" ∨ s = "hmac"
noncomputable def pick (xs : List Q) : Guard E := by
  classical
  exact fun ys => decide (ys = xs)

theorem picked {xs ys : List Q} : pick xs ys = true ↔ ys = xs := by
  classical
  simp [pick]

private theorem cancelA (x y : Bool) : ((x ^^ y) ^^ x) = y := by revert x y; decide

theorem respects {s : String} (tag : Tag s) (g : Guard E) :
    (ConstructorOccurrence.model (visible s) g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [ConstructorOccurrence.payload,ConstructorOccurrence.payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases tag with rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
    | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact cancelA ..
    | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
    | funext p; exact (Bool.xor_assoc ..).symm
    | funext p; exact Bool.xor_comm ..
    | funext p; exact Bool.xor_false ..
    | funext p; exact Bool.xor_self ..

def Uses (T : Theory) (ex : Exe) (i : Rat) (x : Q) :=
  ∃ j r σ p, tick j ≤ i ∧ Fired T ex j r σ ∧ p ∈ r.premises ∧ (p.inst E σ) = ⟨"K",true,[x]⟩

def Access (T : Theory) (ex : Exe) (i : Rat) (x : Q) :=
  Uses T ex i x ∨ ∃ y, Uses T ex i (join x y)

noncomputable def bits {s : String} (tag : Tag s) (xs : List Q) (x : Q) :=
  ((ConstructorOccurrence.model (visible s) (pick xs)).onClass (respects tag _) x).2

theorem marked {s : String} (tag : Tag s) (xs : List Q) :
    bits tag xs (Fields.app s xs) [] = true := by
  let ys := xs.map (fun x => (Quotient.exists_rep x).choose)
  change ((ConstructorOccurrence.model (visible s) (pick xs)).eval (.app (visible s).name ys)).2 [] = true
  rw [observedApplication (visible s) (pick xs) ys rfl,picked]
  simp only [ys,List.map_map,Function.comp_def,Exists.choose_spec (Quotient.exists_rep _)]
  exact List.map_id xs

theorem left {s : String} (tag : Tag s) (xs : List Q) (x y : Q) :
    bits tag xs (join x y) [false] = bits tag xs x [] := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep x
  obtain ⟨b,rfl⟩ := Quotient.exists_rep y
  rw [← Transcript.make]
  rcases tag with rfl | rfl | rfl <;> rfl

variable {T : Theory} {ex : Exe} {t : Rat} {s : String} {xs : List Q}

def Origin (T : Theory) (ex : Exe) (t : Rat) (s : String) (xs : List Q) :=
  ∃ ep ∈ obligations (visible s) selected (allRules T), ∃ σ j,
    tick j < t ∧ Fired T ex j ep.1 σ ∧ value (visible s) (pick xs) σ ep.2 ≠ Exposure.clear

theorem earlier (valid : Valid T ex) (tag : Tag s)
    (access : Access T ex t (Fields.app s xs)) : Origin T ex t s xs := by
  obtain ⟨x,path,⟨j,r,σ,p,le,fire,hp,h⟩,hit⟩ :
      ∃ x path, Uses T ex t x ∧ bits tag xs x path = true := by
    rcases access with used | ⟨y,used⟩
    · exact ⟨_,[],used,marked tag xs⟩
    · exact ⟨_,[false],used,(left tag xs _ y).trans (marked tag xs)⟩
  have dirty : ¬ Clear (pick xs) (respects tag _) selected (p.inst E σ) := by
    intro ok
    rw [h] at ok
    have no : bits tag xs x = Exposure.clear := ok x (by exact .head _)
    rw [no] at hit
    exact Bool.noConfusion hit
  obtain ⟨ep,mem,τ,k,lt,made,bad⟩ := ConstructorOccurrence.earlier (T := theory T)
    (visible s) (pick xs) (respects tag _) selected valid fire p hp dirty
  exact ⟨ep,mem,τ,k,Std.lt_of_lt_of_le (Tickets.earlier lt) le,made,bad⟩

#tamarin_check_axioms earlier
end TLS13Draft21.Knowledge
