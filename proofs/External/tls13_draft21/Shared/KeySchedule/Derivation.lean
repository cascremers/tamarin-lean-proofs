import External.tls13_draft21.Shared.Resumption.Tickets

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Derivation
open Tamarin.Semantics Marks Credentials
open Transcript (arg enc Tr join field)
open Tickets (keyed middle)

abbrev extract (x y : TheoryTerm) : TheoryTerm := .app "Extract" [x,y]
noncomputable abbrev ext (x y : Q) := Fields.app "Extract" [x,y]
noncomputable abbrev early (psk : Q) := ext psk (lit "0")
noncomputable abbrev hs (psk xy : Q) := ext xy (early psk)
noncomputable abbrev ms (h : Q) := ext (lit "0") h
noncomputable abbrev rms (h m : Q) :=
  Fields.app "Expand" [ms h,join (lit "rms") (Fields.app "h" [m]),lit "32"]

theorem encExt (σ : Sub) (x y : TheoryTerm) :
    enc σ (extract x y) = ext (enc σ x) (enc σ y) := Fields.applied "Extract" [x.inst σ,y.inst σ]

theorem sameRms {h k m n : Q} (eq : rms h m = rms k n) : h = k ∧ m = n := by
  have ⟨master,rest⟩ := List.cons.inj (Fields.args rfl eq)
  have dig := (Transcript.parts (List.cons.inj rest).1).2
  exact ⟨(List.cons.inj (List.cons.inj (Fields.args rfl master)).2).1,
    (List.cons.inj (Fields.args rfl dig)).1⟩

theorem sameHs {x y a b : Q} (eq : hs x a = hs y b) : x = y := by
  have earlyEq := (List.cons.inj (List.cons.inj (Fields.args rfl eq)).2).1
  exact (List.cons.inj (Fields.args rfl earlyEq)).1

def prior (s : String) := s == "F_State_C1" || middle s
def initial (r : Rule) (f : Fact TheoryTerm) :=
  arg f 18 == extract (arg f 3) (.pub "0") ||
  r.premises.any (fun p => prior p.name && arg p 3 == arg f 3 && arg p 18 == arg f 18)
def event (p : Fact TheoryTerm) : Fact TheoryTerm :=
  ⟨"RHS",false,[arg p 0,arg p 1,.pub (Tickets.side p.name),arg p 19]⟩
def generated (r : Rule) (f : Fact TheoryTerm) :=
  r.actions.contains (event f) &&
  arg f 20 == extract (.pub "0") (arg f 19) &&
  r.premises.any (fun p => middle p.name && arg p 3 == arg f 3 &&
    arg f 19 == extract (arg p 14) (arg p 18))
def copied (r : Rule) (f : Fact TheoryTerm) :=
  r.premises.any fun p => keyed p.name && arg p 3 == arg f 3 &&
    arg p 19 == arg f 19 && arg p 20 == arg f 20 && event p == event f
def check (r : Rule) (f : Fact TheoryTerm) :=
  (!prior f.name || initial r f) && (!keyed f.name || generated r f || copied r f)
def checked (r : Rule) := (r.conclusions ++ r.actions).all (check r)
def Has (tr : Tr) (tid actor role key : Q) :=
  ∃ t, tr.actionOccursAt (row "RHS" [tid,actor,role,key]) t
def Good (tr : Tr) (f : G) :=
  (prior f.name = true → field f 18 = early (field f 3)) ∧
  (keyed f.name = true → (∃ xy, field f 19 = hs (field f 3) xy) ∧
     field f 20 = ms (field f 19) ∧ Has tr (field f 0) (field f 1) (lit (Tickets.side f.name)) (field f 19))

variable {r : Rule} {σ : Sub} {tr : Tr}
private theorem carry {p : Fact TheoryTerm} (pre : Good tr (p.inst E σ))
    (stage : keyed p.name = true) :
    (∃ xy, enc σ (arg p 19) = hs (enc σ (arg p 3)) xy) ∧
    enc σ (arg p 20) = ms (enc σ (arg p 19)) ∧
    ∃ t, tr.actionOccursAt ((event p).inst E σ) t := by
  have h := pre.2 stage
  simp only [Transcript.atField] at h
  exact h

theorem step (pre : ∀ p ∈ r.premises, Good tr (p.inst E σ))
    (actions : ∀ a ∈ r.actions, ∃ t, tr.actionOccursAt (a.inst E σ) t)
    {f} (out : check r f = true) : Good tr (f.inst E σ) := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at out
  simp only [Good,Transcript.atField,show (f.inst E σ).name = f.name from rfl]
  constructor
  · intro stage
    have chk := out.1.resolve_left (by simp [stage])
    simp only [initial,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at chk
    rcases chk with init | ⟨p,hp,⟨fromP,psk⟩,es⟩
    · rw [init,encExt]
      rfl
    have h := (pre p hp).1 fromP
    rw [Transcript.atField,Transcript.atField,psk,es] at h
    exact h
  · intro stage
    rcases out.2 with (no | gen) | copy
    · simp [stage] at no
    · simp only [generated,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,List.any_eq_true] at gen
      obtain ⟨⟨seen,master⟩,p,hp,⟨fromP,psk⟩,key⟩ := gen
      have es := (pre p hp).1 (show prior p.name = true by simp [prior,fromP])
      rw [Transcript.atField,Transcript.atField,psk] at es
      refine ⟨⟨enc σ (arg p 14),?_⟩,?_,actions _ seen⟩
      · rw [key,encExt,es]
      · rw [master,encExt]
        rfl
    · simp only [copied,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at copy
      obtain ⟨p,hp,⟨⟨⟨stageP,psk⟩,key⟩,master⟩,same⟩ := copy
      have h := carry (pre p hp) stageP
      rw [psk,key,master,same] at h
      exact h

theorem chain {T : Theory} {ex : Exe} (valid : Valid T ex)
    (layout : (allRules T).all checked = true)
    {i} (fire : Fired T ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (stage : keyed p.name = true) :
    (∃ xy, enc σ (arg p 19) = hs (enc σ (arg p 3)) xy) ∧
    enc σ (arg p 20) = ms (enc σ (arg p 19)) ∧
    Has ex.trace (enc σ (arg p 0)) (enc σ (arg p 1)) (lit (Tickets.side p.name)) (enc σ (arg p 19)) := by
  exact carry (Execution.Fired.premise_invariant (T := theory T) valid (Good ex.trace) (by
    intro j q τ fired mem pre f hf
    exact step pre (fun b hb => ⟨_,(fired.firingAt valid).action b hb⟩)
      (List.all_eq_true.mp (List.all_eq_true.mp layout q mem) f hf)) fire p hp) stage

#tamarin_check_axioms chain
#tamarin_check_axioms sameRms
#tamarin_check_axioms sameHs
end TLS13Draft21.Derivation
