import External.tls13_draft21.Shared.Authentication.Credentials

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Ordinary
open Tamarin.Semantics Marks Credentials

/-- A message together with its well-formedness proof. -/
abbrev Value := {m : M // m.Built sig}
def publicName (s : String) : Value := ⟨.pub s.toUTF8,.pub _⟩
def nonce (n : Nat) : Value := ⟨.fresh n,.fresh _⟩
def make (f : FunctionSymbolName) (xs : List Value) (ok : sig.hasSym f xs.length = true) : Value :=
  ⟨.app f (xs.map Subtype.val),.app _ _ (by simpa using ok) (by
    intro x h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    exact v.property)⟩

structure Binding where
  names : List (String × String)
  fresh : List (String × Nat)
  messages : List (String × Value)

def assign (b : Binding) (z : Var) : M :=
  match z.sort with
  | .msg => ((b.messages.lookup z.name).getD (publicName "0")).val
  | .pub => .pub ((b.names.lookup z.name).getD "0").toUTF8
  | .fresh => .fresh ((b.fresh.lookup z.name).getD 0)
  | .nat => .app BuiltinConstant.natOne []

theorem sorted (b : Binding) : GSubst.RespectsSorts (assign b) sig := by
  rintro ⟨s,k⟩
  cases k
  · exact ((b.messages.lookup s).getD (publicName "0")).property
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · exact .one

abbrev Instance := GroundRuleInstance FV PV E
abbrev Store := List G
abbrev Seq := StepSequence FV PV E

/-- The selected indices are read in order, each in the list remaining after
the previous selection. Persistent premises are restored by nextStore. -/
def remove : Store → List Nat → Store
  | s, [] => s
  | s, n :: ns => remove (s.eraseIdx n) ns

def present : Store → List Nat → Store → Prop
  | _, [], [] => True
  | s, n :: ns, p :: ps => s[n]? = some p ∧ present (s.eraseIdx n) ns ps
  | _, _, _ => False

private theorem removed {s : Store} {n p} (h : s[n]? = some p) :
    s.Perm (p :: s.eraseIdx n) := by
  induction s generalizing n with
  | nil => simp at h
  | cons a xs ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst p
      exact .refl _
    | succ k => exact (List.Perm.cons a (ih (n := k) h)).trans (.swap _ _ _)

private theorem separate {s : Store} {ns ps} (h : present s ns ps) :
    s.Perm (ps ++ remove s ns) := by
  induction ns generalizing s ps with
  | nil =>
    cases ps
    · exact .refl _
    · contradiction
  | cons n ns ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      change s[n]? = some p ∧ present (s.eraseIdx n) ns ps at h
      exact (removed h.1).trans (.cons p (ih h.2))

structure Frame where
  rule : Rule
  bindings : Binding
  take : List Nat

def Frame.run (f : Frame) : Instance := f.rule.inst E (assign f.bindings)
def nextStore (s : Store) (f : Frame) :=
  f.run.conclusions ++ f.run.premises.filter (·.persistent) ++ remove s f.take
def Enabled (s : Store) (f : Frame) := present s f.take f.run.premises

private theorem countBoth (xs : Store) (a : G) :
    Multiset.ofList xs a = lfacts xs a + pfacts xs a := by
  classical
  unfold lfacts pfacts Multiset.ofList
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : x.persistent <;> simp only [List.filter_cons,hx,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,List.count_cons] <;> omega

private theorem partitionCount {α : Type} {s l r : List α} (perm : s.Perm (l ++ r)) (a : α) :
    Multiset.ofList s a = Multiset.ofList l a + Multiset.ofList r a := by
  classical
  unfold Multiset.ofList
  rw [perm.count_eq a,List.count_append]

theorem step {T : Theory} {s : Store} {f : Frame} (member : f.rule ∈ allRules T)
    (h : Enabled s f) : Steps sig (theory T).protocolAndDeductionRules
      (Multiset.ofList s) f.run (Multiset.ofList (nextStore s f)) := by
  classical
  have split (a : G) : Multiset.ofList s a =
      lfacts f.run.premises a + pfacts f.run.premises a + Multiset.ofList (remove s f.take) a := by
    rw [← countBoth]
    exact partitionCount (separate h) a
  refine ⟨⟨f.rule,member,_,sorted f.bindings,rfl⟩,?_,?_,?_⟩
  · funext a
    unfold Multiset.union Multiset.diff
    rw [split]
    simp only [nextStore,pfacts,Multiset.ofList,List.count_append]
    omega
  · intro a
    rw [split]
    omega
  · intro a ha
    unfold Multiset.toSet at *
    rw [split]
    omega

#tamarin_check_axioms step
end TLS13Draft21.Ordinary
