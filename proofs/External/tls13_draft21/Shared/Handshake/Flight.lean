import External.tls13_draft21.Shared.Handshake.Enrollment

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Flight
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg field)
open Exchange (client slot)
open Derivation (hs Has)

def Bound (T : Theory) (ex : Exe) (t : Rat) (c : Bool) (id a k m mode : Q) :=
  ∃ psk x xy, k = hs psk xy ∧ Has ex.trace id a (lit (side c)) k ∧ Exchange.Opened c m mode x xy ∧
  (mode ≠ lit "na" → Enrollment.Source T ex t c a psk) ∧
  ∃ d, d < t ∧ ex.trace.actionOccursAt (row "DeleteDH" [id,a,x]) d

def mature (s : String) := Transcript.stages s && !Tickets.middle s
def Held (T : Theory) (ex : Exe) (t : Rat) (p : G) :=
  mature p.name = true → Bound T ex t (client p.name) (field p 0) (field p 1) (field p 19) (field p 4) (field p 15)

def matchesState (p f : Fact TheoryTerm) :=
  client p.name == client f.name && arg p 0 == arg f 0 && arg p 1 == arg f 1 && arg p 15 == arg f 15
def generate (r : Rule) (p f : Fact TheoryTerm) :=
  Tickets.middle p.name && Derivation.prior p.name && Enrollment.active p.name &&
  Enrollment.client p.name == client p.name && Enrollment.mode p == arg p 15 &&
  (Tickets.entry p).actor == arg p 1 && (Tickets.entry p).key == arg p 3 &&
  arg f 4 == arg p 4 && arg f 19 == Derivation.extract (arg p 14) (arg p 18) &&
  r.actions.contains ⟨"RHS",false,[arg p 0,arg p 1,.pub (side (client p.name)),arg f 19]⟩ &&
  r.actions.contains ⟨"DeleteDH",false,[arg p 0,arg p 1,arg p (slot (client p.name))]⟩
def copy (p f : Fact TheoryTerm) :=
  mature p.name && arg p 19 == arg f 19 && Transcript.step (arg p 4) 3 (arg f 4)
def check (r : Rule) (f : Fact TheoryTerm) :=
  !mature f.name || r.premises.any (fun p => matchesState p f && (generate r p f || copy p f))
def checked (r : Rule) := r.conclusions.all (check r)

structure Layout (T : Theory) : Prop where
  external : External.Layout T
  erase : Erasure.Layout T
  inputs : Inputs.Layout T
  enrollment : (allRules T).all Enrollment.checked = true
  openKeys : (allRules T).all Exchange.checked = true
  kdf : (allRules T).all Derivation.checked = true
  states : (allRules T).all checked = true

variable {T : Theory} {ex : Exe} {t u : Rat} {c : Bool} {id a k m mode : Q}

theorem extend {σ : Sub} {p q : TheoryTerm} {n}
    (h : Bound T ex t c id a k (enc σ p) mode) (step : Transcript.step p n q = true) :
    Bound T ex t c id a k (enc σ q) mode := by
  obtain ⟨psk,x,xy,secret,rhs,⟨ch,sh,messages,bind,share⟩,rest⟩ := h
  exact ⟨psk,x,xy,secret,rhs,⟨ch,sh,Hellos.extend messages step,bind,share⟩,rest⟩

theorem shift (lt : t < u) (h : Bound T ex t c id a k m mode) :
    Bound T ex u c id a k m mode := by
  obtain ⟨psk,x,xy,secret,rhs,opened,src,d,prior,done⟩ := h
  exact ⟨psk,x,xy,secret,rhs,opened,fun ne => Enrollment.shift lt (src ne),d,Std.lt_trans prior lt,done⟩

theorem held {σ : Sub} {p : Fact TheoryTerm} :
    Held T ex t (p.inst E σ) ↔ (mature p.name = true →
      Bound T ex t (client p.name) (enc σ (arg p 0)) (enc σ (arg p 1)) (enc σ (arg p 19))
        (enc σ (arg p 4)) (enc σ (arg p 15))) := by
  simp only [Held,show (p.inst E σ).name = p.name from rfl,Transcript.atField]

variable (layout : Layout T) (valid : Valid T ex)
include layout valid

private theorem initial {i j : Nat} {r σ} (fire : Fired T ex i r σ) (lt : i < j)
    (p f : Fact TheoryTerm) (mem : p ∈ r.premises) (h : generate r p f = true) :
    Bound T ex (tick j) (client p.name) (enc σ (arg p 0)) (enc σ (arg p 1))
      (enc σ (arg f 19)) (enc σ (arg f 4)) (enc σ (arg p 15)) := by
  simp only [generate,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨mid,prior⟩,active⟩,role⟩,md⟩,actor⟩,key⟩,messages⟩,derive⟩,rhs⟩,del⟩ := h
  have good := Execution.Fired.premise_invariant (T := theory T) valid (Derivation.Good ex.trace) (by
    intro l q τ fired member pre a ha
    exact Derivation.step pre (fun b hb => ⟨_,(fired.firingAt valid).action b hb⟩)
      (List.all_eq_true.mp (List.all_eq_true.mp layout.kdf q member) a ha)) fire p mem
  have early := good.1 prior
  simp only [Transcript.atField] at early
  rw [messages]
  refine ⟨enc σ (arg p 3),_,enc σ (arg p 14),?_,⟨_,(fire.firingAt valid).action _ rhs⟩,
    Exchange.opened valid layout.openKeys fire p mem mid,?_,_,Tickets.earlier lt,(fire.firingAt valid).action _ del⟩
  · rw [derive,Derivation.encExt,early]
  · have source := Enrollment.read.mp (Enrollment.acquire valid layout.external layout.enrollment fire p mem) active
    rw [role,md,actor,key] at source
    exact fun ne => Enrollment.shift (Tickets.earlier lt) (source ne)

theorem atState {j r σ} (fire : Fired T ex j r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    Held T ex (tick j) (p.inst E σ) := by
  induction j using Nat.strongRecOn generalizing r σ p with
  | ind j ih =>
    obtain ⟨ep,he,τ,i,lt,here,same⟩ := fire.origin valid p mem
    obtain ⟨q,hq,mc⟩ := List.mem_flatMap.mp he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mc
    rw [← same,held]
    intro on
    have h := List.all_eq_true.mp (List.all_eq_true.mp layout.states q hq) _ (List.mem_filter.mp hf).1
    simp only [check,on,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,
      matchesState,beq_iff_eq] at h
    obtain ⟨x,mx,⟨⟨⟨role,id⟩,actor⟩,mode⟩,next⟩ := h
    rw [← role,← id,← actor,← mode]
    rcases next with start | copied
    · exact initial layout valid here lt x f mx start
    simp only [copy,Bool.and_eq_true,beq_iff_eq] at copied
    obtain ⟨⟨active,key⟩,step⟩ := copied
    rw [← key]
    exact shift (Tickets.earlier lt) (extend (held.mp (ih i lt here x mx) active) step)

/-- Matching transcripts of opposite roles bind one received share to
the share sent by the peer. Erasure therefore protects both exponents. -/
theorem hidden {id' b k' m' mode'}
    (own : Bound T ex t c id a k m mode) (other : Bound T ex u (!c) id' b k' m' mode')
    (eq : m = m') (dh : mode ≠ lit "0") (safe : Erasure.Uncompromised ex a t)
    (safe' : Erasure.Uncompromised ex b u) (w : Rat) : ¬ Knowledge.Uses T ex w k := by
  obtain ⟨psk,x,xy,rfl,_,⟨ch,sh,m₁,key,bound⟩,_,d,lt,done⟩ := own
  obtain ⟨_,y,_,_,_,⟨ch',sh',m₂,_,bound'⟩,_,e,lt',done'⟩ := other
  obtain ⟨rfl,rfl⟩ := Hellos.same m₁ m₂ eq
  have ne := fun h => dh (key.symm.trans h)
  obtain ⟨_,rfl⟩ := bound ne
  obtain ⟨g,share⟩ := (bound' ne).1
  obtain ⟨⟨n,rfl⟩,protected₁⟩ := Erasure.protectedKey layout.erase valid done lt safe
  obtain ⟨⟨l,rfl⟩,protected₂⟩ := Erasure.protectedKey layout.erase valid done' lt' safe'
  intro used
  obtain ⟨s,_,known,_⟩ := Inputs.extract layout.inputs valid (.inl used)
  rw [Exchange.received,share] at known
  exact HiddenDH.secret layout.erase.toLayout valid protected₂ protected₁ known

#tamarin_check_axioms atState
#tamarin_check_axioms hidden
end TLS13Draft21.Flight
