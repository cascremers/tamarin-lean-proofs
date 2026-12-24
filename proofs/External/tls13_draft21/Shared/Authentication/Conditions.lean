import External.tls13_draft21.Shared.Authentication.SessionAuthentication

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Conditions
open Tamarin.Semantics Marks Credentials

def types (T : Theory) (name : String) (arity : Nat) :=
  ((theory T).actionPatterns name).all (fun a =>
    !a.persistent && a.args.length == arity && a.args.all (Term.declared sig))
structure Layout (T : Theory) : Prop where
  traffic : Traffic.Layout T
  dh : types T "RevDHExp" 3 = true
  psk : types T "RevealPSK" 2 = true

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)
include layout valid

theorem protectedDH {a : Q} {t : Rat}
    (no : ¬ ∃ (tid : M), tid.Built sig ∧ ∃ x : M, x.Built sig ∧ ∃ j,
      ex.trace.actionOccursAt (row "RevDHExp" [cls tid,a,cls x]) j ∧ j < t) :
    Erasure.Uncompromised ex a t := by
  intro id x j lt seen
  obtain ⟨xs,built,eq⟩ := (theory T).action_arguments "RevDHExp" 3 ok.natsyms layout.dh
    ⟨ex,valid,rfl⟩ seen rfl
  change row "RevDHExp" [id,a,x] = row "RevDHExp" [cls (xs 0),cls (xs 1),cls (xs 2)] at eq
  have tid : id = cls (xs 0) := Option.some.inj (col eq 0)
  have key : x = cls (xs 2) := Option.some.inj (col eq 2)
  rw [tid,key] at seen
  exact no ⟨xs 0,built 0,xs 2,built 2,j,seen,lt⟩

theorem protectedPSK {a b : Q} {t : Rat}
    (one : ∀ (k : M), k.Built sig → ∀ u, Release.leaked ex a (cls k) u → u < t → False)
    (two : ∀ (k : M), k.Built sig → ∀ u, Release.leaked ex b (cls k) u → u < t → False) :
    Inheritance.Private ex a b t := by
  intro x key u who lt seen
  obtain ⟨xs,built,eq⟩ := (theory T).action_arguments "RevealPSK" 2 ok.natsyms layout.psk
    ⟨ex,valid,rfl⟩ seen rfl
  have value : key = cls (xs 1) := Option.some.inj (col eq 1)
  rw [value] at seen
  rcases who with rfl | rfl
  · exact one _ (built 1) u seen lt
  · exact two _ (built 1) u seen lt

#tamarin_check_axioms protectedDH
#tamarin_check_axioms protectedPSK
end TLS13Draft21.Conditions
