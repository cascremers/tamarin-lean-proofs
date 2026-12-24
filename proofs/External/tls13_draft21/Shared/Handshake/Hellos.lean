import External.tls13_draft21.Shared.Secrecy.Erasure

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Hellos
open Tamarin.Semantics Marks
open Transcript (join enc parts)
open Signed (ttPair)

inductive Prefix (client server : Q) : Q → Prop where
  | start : Prefix client server (join client (join (lit "2") server))
  | more {x : Q} (prev : Prefix client server x) {tag : Q} (other : tag ≠ lit "2") (rest : Q) :
      Prefix client server (join x (join tag rest))

theorem same {a b c d x y : Q} (l : Prefix a b x) (r : Prefix c d y) (eq : x = y) :
    a = c ∧ b = d := by
  induction l generalizing y with
  | start =>
    cases r with
    | start => exact ⟨(parts eq).1,(parts (parts eq).2).2⟩
    | more _ diff _ => exact False.elim (diff (parts (parts eq).2).1.symm)
  | more _ other _ ih =>
    cases r with
    | start => exact False.elim (other (parts (parts eq).2).1)
    | more h _ _ => exact ih h (parts eq).1

theorem extend {prev : TheoryTerm} {a b : Q} {σ : Sub} {k : Nat}
    (chain : Prefix a b (enc σ prev)) {t} (checked : Transcript.step prev k t = true) :
    Prefix a b (enc σ t) := by
  induction k generalizing t with
  | zero =>
    have eq : t = prev := beq_iff_eq.mp checked
    exact eq.symm ▸ chain
  | succ k ih =>
    simp only [Transcript.step,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at checked
    rcases checked with rfl | ⟨⟨shape,tag⟩,rest⟩
    · exact chain
    obtain ⟨s,hs,eq⟩ := tag
    have ne : s ≠ "2" := by rintro rfl; contradiction
    rw [shape]
    simp only [Transcript.encPair]
    apply Prefix.more (ih rest)
    rw [eq]
    exact different ne

/-- Pair projections on message classes, used only at syntactically checked positions. -/
noncomputable def project (right : Bool) (x : Q) : Q := by
  classical
  exact if h : ∃ a b, x = join a b then
    if right then h.choose_spec.choose else h.choose
  else x

theorem projected (right : Bool) (x y : Q) : project right (join x y) = if right then y else x := by
  have h : ∃ a b, join x y = join a b := ⟨x,y,rfl⟩
  rw [project,dite_eq_left h]
  obtain ⟨l,r⟩ := parts h.choose_spec.choose_spec
  cases right
  · exact l.symm
  · exact r.symm

noncomputable def atPath : List Bool → Q → Q
  | [],q => q
  | b::bs,q => atPath bs (project b q)
def loc : List Bool → TheoryTerm → Option TheoryTerm
  | [],t => some t
  | b::bs,t => if t == ttPair (component t 0) (component t 1) then
      loc bs (if b then component t 1 else component t 0) else none

theorem found {p : List Bool} {t v : TheoryTerm} (σ : Sub) (h : loc p t = some v) :
    atPath p (enc σ t) = enc σ v := by
  induction p generalizing t with
  | nil => exact congrArg (enc σ) (Option.some.inj h)
  | cons b bs ih =>
    simp only [loc] at h
    split at h
    · rename_i eq
      conv => lhs; arg 2; rw [beq_iff_eq.mp eq]
      rw [atPath,show ttPair _ _ = .app "pair" [_,_] from rfl,Transcript.encPair,projected]
      cases b <;> exact ih h
    · contradiction

def right (n : Nat) := List.replicate n true
def ext (n : Nat) := right n ++ [false]
def nested (n : Nat) := ext n ++ [false]
def share (n : Nat) := ext n ++ [true,true]
def clientCheck (m x : TheoryTerm) :=
  (loc (nested 9) m == some (.pub "13") && loc (right 12) m == some x) ||
  (loc (nested 9) m == some (.pub "40") && loc (share 9) m == some x)
def serverCheck (m y mode : TheoryTerm) :=
  (loc (ext 4) m == some (.pub "40") && loc (right 6) m == some y && mode == .pub "na") ||
  (loc (nested 4) m == some (.pub "40") && loc (share 4) m == some y && mode == .pub "1") ||
  (loc (nested 4) m == some (.pub "41") && mode == .pub "0")

noncomputable def clientShare (m : Q) : Q := by
  classical
  exact if atPath (nested 9) m = lit "13" then atPath (right 12) m else atPath (share 9) m
noncomputable def serverShare (m : Q) : Q := by
  classical
  exact if atPath (ext 4) m = lit "40" then atPath (right 6) m else atPath (share 4) m
noncomputable def mode (m : Q) : Q := by
  classical
  exact if atPath (ext 4) m = lit "40" then lit "na"
    else if atPath (nested 4) m = lit "40" then lit "1" else lit "0"

theorem clientRead {m x} (σ : Sub) (ok : clientCheck m x = true) :
    clientShare (enc σ m) = enc σ x := by
  simp only [clientCheck,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rw [clientShare]
  rcases ok with ⟨tag,h⟩ | ⟨tag,h⟩
  · rw [ite_eq_left (show atPath (nested 9) (enc σ m) = lit "13" from found σ tag)]
    exact found σ h
  · have ne := (different (a := "40") (b := "13") (by decide)) ∘ (found σ tag).symm.trans
    rw [ite_eq_right ne]
    exact found σ h

private theorem inner {p : List Bool} {v m : TheoryTerm} (σ : Sub) (s : String)
    (tag : loc (p ++ [false]) m = some v) : atPath p (enc σ m) ≠ lit s := by
  intro clash
  induction p generalizing m with
  | nil =>
    simp only [List.nil_append,loc] at tag
    split at tag
    · rename_i eq
      change enc σ m = lit s at clash
      rw [beq_iff_eq.mp eq] at clash
      have no := congrArg (fun z => (Weights.view (fun _ => false) z []).2 2) clash
      exact Bool.noConfusion (show false = true from no)
    · contradiction
  | cons b bs ih =>
    simp only [List.cons_append,loc] at tag
    split at tag
    · rename_i eq
      rw [atPath,beq_iff_eq.mp eq,show ttPair _ _ = .app "pair" [_,_] from rfl,Transcript.encPair,projected] at clash
      cases b <;> exact ih tag clash
    · contradiction

theorem serverRead {m y k} (σ : Sub) (ok : serverCheck m y k = true) :
    mode (enc σ m) = enc σ k ∧ (enc σ k ≠ lit "0" → serverShare (enc σ m) = enc σ y) := by
  simp only [serverCheck,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rw [mode,serverShare]
  rcases ok with (⟨⟨tag,h⟩,rfl⟩ | ⟨⟨tag,h⟩,rfl⟩) | ⟨tag,rfl⟩
  · simp only [ite_eq_left (show atPath (ext 4) (enc σ m) = lit "40" from found σ tag)]
    exact ⟨rfl,fun _ => found σ h⟩
  · have field : atPath (nested 4) (enc σ m) = lit "40" := found σ tag
    have ne := inner (p := ext 4) σ "40" tag
    simp only [ite_eq_right ne,ite_eq_left field]
    exact ⟨rfl,fun _ => found σ h⟩
  · have field : atPath (nested 4) (enc σ m) = lit "41" := found σ tag
    have ne := inner (p := ext 4) σ "40" tag
    have other : atPath (nested 4) (enc σ m) ≠ lit "40" :=
      fun h => different (a := "41") (b := "40") (by decide) (field.symm.trans h)
    rw [ite_eq_right ne,ite_eq_right other]
    exact ⟨rfl,fun h => False.elim (h rfl)⟩

#tamarin_check_axioms clientRead
#tamarin_check_axioms serverRead
end TLS13Draft21.Hellos
