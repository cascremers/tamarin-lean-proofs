import External.tls13_draft21.Shared.Secrecy.Knowledge

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Inputs
open Tamarin.Semantics Marks Credentials Knowledge
open Tamarin.Semantics.ConstructorOccurrence hiding Q
open Transcript (join enc)
open Derivation (ext ms hs rms)

def releaseSite : Rule × Site := (R[52],.variable ⟨"res_psk",.msg⟩)
def arg (n : String) : TheoryTerm := .var ⟨n,.msg⟩

structure Layout (T : Theory) : Prop where
  keys : Release.Sources T
  extraction : obligations (visible "Extract") selected (allRules T) =
    [releaseSite,(rules[66],.application [arg "x1",arg "x2"])]
  expansion : obligations (visible "Expand") selected (allRules T) =
    [releaseSite,(rules[65],.application [arg "x1",arg "x2",arg "x3"])]

private theorem trueOfNe {a : Bool} (h : a ≠ false) : a = true := by cases a <;> simp_all

theorem hit {s : String} {xs : List Q} {σ : Sub} {ts : List TheoryTerm}
    (h : value (visible s) (pick xs) σ (.application ts) ≠ Exposure.clear) :
    ts.map (enc σ) = xs := by
  apply picked.mp
  apply trueOfNe
  intro no
  apply h
  change (fun _ => pick xs (ts.map (enc σ))) = Exposure.clear
  rw [no]
  rfl

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)

def Released (ex : Exe) (t : Rat) (key : Q) :=
  ∃ (e : Tickets.Entry Q), ∃ u, u < t ∧ Tickets.Prior ex.trace u e ∧
    e.key = key ∧ Release.leaked ex e.actor key u

include layout valid

theorem release {s : String} (tag : Tag s) {xs : List Q} {σ : Sub} {j}
    (fire : Fired T ex j R[52] σ)
    (bad : value (visible s) (pick xs) σ releaseSite.2 ≠ Exposure.clear) :
    s = "Expand" ∧ ∃ (e : Tickets.Entry Q), ∃ τ, Tickets.Prior ex.trace (tick j) e ∧
      e.key = cls (Release.raw τ) ∧ Release.leaked ex e.actor e.key (tick j) ∧
      xs = [cls (v τ "ms"),join (lit "rms") (Fields.app "h" [cls (v τ "messages")]),lit "32"] := by
  change bits tag xs (cls (v σ "res_psk")) ≠ Exposure.clear at bad
  rcases Release.source layout.keys valid fire with ⟨n,eq⟩ | ⟨e,τ,prior,eq,k,seen⟩
  · rw [eq] at bad
    exact (bad rfl).elim
  rw [eq] at bad
  rcases tag with rfl | rfl | rfl
  · exact (bad rfl).elim
  · refine ⟨rfl,e,τ,prior,k,seen,?_⟩
    let ys : List M := [v τ "ms",pair (.pub "rms".toUTF8) (.app "h" [v τ "messages"]),.pub "32".toUTF8]
    change ((ConstructorOccurrence.model (visible "Expand") (pick xs)).eval
      (.app (visible "Expand").name ys)).2 ≠ Exposure.clear at bad
    rw [observedApplication (visible "Expand") _ ys rfl] at bad
    have eq : ys.map cls = xs := by
      apply picked.mp
      apply trueOfNe
      intro h
      exact bad (funext fun _ => h)
    subst xs
    simp only [ys,List.map_cons,List.map_nil,Fields.applied]
    rfl
  · exact (bad rfl).elim

theorem extract {t x y} (access : Access T ex t (ext x y)) :
    ∃ u, u < t ∧ Uses T ex u x ∧ Uses T ex u y := by
  obtain ⟨ep,mem,σ,j,lt,made,bad⟩ := earlier valid (.inl rfl : Tag "Extract") access
  rw [layout.extraction] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact (by decide : "Extract" ≠ "Expand") (release layout valid (.inl rfl) made bad).1 |>.elim
  have eq : [cls (v σ "x1"),cls (v σ "x2")] = [x,y] := hit bad
  simp only [List.cons.injEq,and_true] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨tick j,lt,⟨j,rules[66],σ,_,Std.le_refl _,made,List.getElem_mem (n := 0) (by decide),rfl⟩,
    ⟨j,rules[66],σ,_,Std.le_refl _,made,List.getElem_mem (n := 1) (by decide),rfl⟩⟩

theorem expand {t x y z} (access : Access T ex t (Fields.app "Expand" [x,y,z])) :
    (∃ u, u < t ∧ Uses T ex u x) ∨
    (Released ex t (Fields.app "Expand" [x,y,z]) ∧ ∃ m, y = join (lit "rms") m) := by
  obtain ⟨ep,mem,σ,j,lt,made,bad⟩ := earlier valid (.inr (.inl rfl) : Tag "Expand") access
  rw [layout.expansion] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · obtain ⟨_,e,τ,prior,k,seen,args⟩ := release layout valid (.inr (.inl rfl)) made bad
    have eq : e.key = Fields.app "Expand" [x,y,z] := by
      rw [args,k]
      simp only [Release.raw,Fields.applied,List.map_cons,List.map_nil]
      rfl
    rw [eq] at seen
    exact .inr ⟨⟨e,tick j,lt,prior,eq,seen⟩,_,(List.cons.inj (List.cons.inj args).2).1⟩
  have eq : [cls (v σ "x1"),cls (v σ "x2"),cls (v σ "x3")] = [x,y,z] := hit bad
  rw [← (List.cons.inj eq).1]
  exact .inl ⟨tick j,lt,j,rules[65],σ,_,Std.le_refl _,made,List.getElem_mem (n := 0) (by decide),rfl⟩

#tamarin_check_axioms extract
#tamarin_check_axioms expand
end TLS13Draft21.Inputs
