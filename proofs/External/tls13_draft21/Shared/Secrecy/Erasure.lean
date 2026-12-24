import External.tls13_draft21.Shared.Secrecy.HiddenDH
import External.tls13_draft21.Shared.ModelChecks.Order

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Erasure
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg field)

def Uncompromised (ex : Exe) (a : Q) (bound : Rat) :=
  ∀ tid x t, t < bound → ¬ ex.trace.actionOccursAt (row "RevDHExp" [tid,a,x]) t

def Key (T : Theory) (ex : Exe) (id a x : Q) :=
  (∃ n, x = cls (.fresh n)) ∧ ∃ i r σ, Fired T ex i r σ ∧
  row "Fr" [x] ∈ (r.inst E σ).premises ∧ row "DH" [id,a,x] ∈ (r.inst E σ).actions ∧
  ex.trace.actionOccursAt (row "DH" [id,a,x]) (tick i)

def tagged (s : String) := s == "DHExp" || s == "RevDHExp" || s == "DeleteDH"
def pos (s : String) (i : Nat) := if s == "DHExp" then (i+1)%3 else i
def get (p : Fact TheoryTerm) (i : Nat) := arg p (pos p.name i)
def tracked (T : Theory) (ex : Exe) (p : G) :=
  tagged p.name = true → Key T ex (field p (pos p.name 0)) (field p (pos p.name 1)) (field p (pos p.name 2))

def generate (r : Rule) (a b x : TheoryTerm) :=
  r.actions.contains ⟨"DH",false,[a,b,x]⟩ && r.premises.contains (HiddenDH.fr x) &&
  match x with | .var z => z.sort == .fresh | _ => false
def check (r : Rule) (p : Fact TheoryTerm) :=
  !tagged p.name || generate r (get p 0) (get p 1) (get p 2) ||
    r.premises.contains ⟨"DHExp",false,[get p 2,get p 0,get p 1]⟩
def checked (r : Rule) := (r.conclusions ++ r.actions).all (check r)
def slots : IndexedBudget.Fields := [("DHExp",0)]
structure Layout (T : Theory) : Prop extends HiddenDH.Layout T where
  track : (allRules T).all Erasure.checked = true
  once : one T "DH" = true
  balanced : (allRules T).all (IndexedBudget.balanced slots [("DeleteDH",2)]) = true
  read : (allRules T).all (reads slots "RevDHExp" 2) = true
  apart : ((theory T).emitters "DeleteDH").all (fun ep => ep.1.actions.all (·.name != "RevDHExp")) = true

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)

include valid in
private theorem generated {i r σ} (fire : Fired T ex i r σ) {id actor x : TheoryTerm}
    (gen : generate r id actor x = true) : Key T ex (enc σ id) (enc σ actor) (enc σ x) := by
  simp only [generate,Bool.and_eq_true,List.contains_iff_mem] at gen
  obtain ⟨⟨dh,slot⟩,fresh⟩ := gen
  refine ⟨?_,i,r,σ,fire,List.mem_map_of_mem (f := Fact.inst E σ) slot,
    List.mem_map_of_mem (f := Fact.inst E σ) dh,(fire.firingAt valid).action _ dh⟩
  cases x with
  | var z =>
    have d := fire.sorted z
    rw [beq_iff_eq.mp fresh] at d
    obtain ⟨n,h⟩ := d
    exact ⟨n,congrArg cls h⟩
  | _ => contradiction

include layout valid

theorem issued {p : G} {t} (seen : ex.trace.actionOccursAt p t) : tracked T ex p := by
  refine Execution.valid_action_invariant (T := theory T) valid (tracked T ex) ?_ seen
  intro i r σ fire member pre q hq tag
  have checkQ := List.all_eq_true.mp (List.all_eq_true.mp layout.track r member) q hq
  change tagged q.name = true at tag
  simp only [check,tag,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at checkQ
  simp only [Transcript.atField,show (q.inst E σ).name = q.name from rfl]
  rcases checkQ with gen | copy
  · exact generated valid fire gen
  have h := pre _ copy rfl
  simp only [Transcript.atField] at h
  exact h

theorem unique {id a x id' a'} (first : Key T ex id a x) (second : Key T ex id' a' x) : a = a' := by
  obtain ⟨_,i,r,σ,here,used,_,dh⟩ := first
  obtain ⟨_,j,s,τ,there,used',_,dh'⟩ := second
  obtain rfl := here.sameAllocationTime there valid layout.clean rfl used used'
  have tr : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  have eq := Theory.sameTimeAction (T := theory T) tr "DH" layout.once rfl rfl dh dh'
  exact Option.some.inj (col eq 1)

/-- The last consumption of the linear DH slot prevents later disclosures.
Its fresh allocation also fixes the owner in any prior disclosure. -/
theorem protectedKey {id a x t u} (done : ex.trace.actionOccursAt (row "DeleteDH" [id,a,x]) t)
    (lt : t < u) (clean : Uncompromised ex a u) :
    (∃ n, x = cls (.fresh n)) ∧ HiddenDH.Protected ex x := by
  have key : Key T ex id a x := issued layout valid done rfl
  obtain ⟨n,i,r,σ,fire,slot,dh,_⟩ := key
  refine ⟨n,⟨id,a,(fire.allocation_action valid layout.clean _ slot _).mpr dh⟩,?_⟩
  intro id' b j seen
  have owner : Key T ex id' b x := issued layout valid seen rfl
  have other : Key T ex id a x := issued layout valid done rfl
  have same := unique layout valid owner other
  subst b
  have early := before (T := theory T) ⟨ex,valid,rfl⟩ slots "DeleteDH" 2 "RevDHExp" 2
    layout.clean layout.balanced layout.read layout.apart rfl rfl rfl rfl done seen
  exact clean id' x j (Std.lt_trans early lt) seen

#tamarin_check_axioms protectedKey
end TLS13Draft21.Erasure
