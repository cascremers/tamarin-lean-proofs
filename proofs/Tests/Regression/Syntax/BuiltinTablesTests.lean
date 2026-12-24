/-
  The tables of the builtins agree with the builtins' signatures.

  `Tamarin.Signature.builtin?` (`TamarinDyLean/Semantics/Term.lean`) gives each builtin its
  function symbols, equations and destructors. Other places state a part of this once more, for
  a use of their own. This file checks each of them against the signatures, so that a change of
  one without the other fails the build:

  * `Signature.builtinNames`: every name has a signature, and no other name of Tamarin's builtins;
  * `Elab.builtinLean` (the constant that the generated `sig` merges): it is the signature;
  * `Elab.builtinSymbols`, `Elab.allBuiltinSymbols` (the symbols that D72 renames): function
    symbols of the builtin, and all of them together;
  * `Elab.builtinEqsCanon`: the five equations, as text;
  * `TamarinDyLean.dhSymbols` (the fragment's check of Diffie-Hellman and bilinear pairing): the function
    symbols of the two signatures;
  * the symbols that `Semantics.isReducible` counts as reducible for a builtin: symbols of the builtin.
-/
import TamarinDyLean.ProofFixture
import TamarinDyLean.Correspondence.Fragment

set_option autoImplicit false

open Tamarin Tamarin.Elab Lean Elab Command

namespace BuiltinTablesTests

/-! ## The names -/

#guard Signature.builtinNames.all fun b => (Signature.builtin? b).isSome
#guard Signature.builtinNames.eraseDups.length == Signature.builtinNames.length
-- Tamarin's other builtins and a misspelling have no signature.
#guard ["locations-report", "reliable-channel", "hashing ", "Hashing", "dest-hashing", ""].all
  fun b => (Signature.builtin? b).isNone

/-! ## The constant that the generated `sig` merges -/

/-- For every builtin `b`: `Signature.builtin? b = some c`, with `c` the constant `builtinLean b`. -/
elab "#check_builtin_lean" : command => do
  for b in Signature.builtinNames do
    let text := s!"example : Tamarin.Signature.builtin? {repr b} = some {builtinLean b} := rfl"
    match Parser.runParserCategory (← getEnv) `command text with
    | .ok stx => elabCommand stx
    | .error e => throwError "{b}: {e}"

#check_builtin_lean

/-! ## The symbols that are renamed (D72) -/

def funNames (b : String) : List String := ((Signature.builtin? b).map (·.funs.map (·.name))).getD []

#guard Signature.builtinNames.all fun b => (builtinSymbols b).all (funNames b).contains
#guard allBuiltinSymbols.all fun f => Signature.builtinNames.any fun b => (builtinSymbols b).contains f
#guard Signature.builtinNames.all fun b => (builtinSymbols b).all allBuiltinSymbols.contains
-- A name without a signature has no symbols.
#guard (builtinSymbols "locations-report").isEmpty

/-! ## The equations, as text -/

#guard builtinEqsCanon ==
  ["sdec(senc(v0,v1),v1)=v0", "adec(aenc(v0,pk(v1)),v1)=v0",
   "verify(sign(v0,v1),v0,pk(v1))=true", "revealVerify(revealSign(v0,v1),v0,pk(v1))=true",
   "getMessage(revealSign(v0,v1))=v0"]

/-! ## The semantics fragment -/

def arities (s : Semantics.Signature) : List (String × Nat) := s.funs.map fun f => (f.name, f.arity)

#guard TamarinDyLean.dhSymbols Semantics.Signature.diffieHellman == arities Semantics.Signature.diffieHellman
#guard TamarinDyLean.dhSymbols Semantics.Signature.bilinearPairing == arities Semantics.Signature.bilinearPairing
-- every builtin's function symbols are public
#guard Signature.builtinNames.all fun b => ((Signature.builtin? b).map (·.funs.all (!·.priv))).getD false

/-- The symbols of the builtins that the model normalises itself. -/
def normalised : List String := Semantics.Signature.dhSyms ++ Semantics.Signature.bpSyms ++ Semantics.Signature.xorSyms ++ ["union"]

-- `dhSyms`, `bpSyms` and `xorSyms` are the function symbols of their signatures.
#guard Semantics.Signature.dhSyms == Semantics.Signature.diffieHellman.funs.map (·.name)
#guard Semantics.Signature.dhSyms ++ Semantics.Signature.bpSyms == Semantics.Signature.bilinearPairing.funs.map (·.name)
#guard Semantics.Signature.xorSyms == Semantics.Signature.exclusiveOr.funs.map (·.name)

-- For a builtin's signature, the reducible symbols are symbols of the builtin: the roots of its
-- equations, or symbols that the model normalises.
#guard Signature.builtinNames.all fun b =>
  match Signature.builtin? b with
  | some s => (s.funs.map (·.name)).all fun f =>
      !Semantics.isReducible s f || normalised.contains f ||
        s.rules.any fun r => match r.lhs with | .app g _ => g == f | .var _ => false
  | none => false
-- and no symbol outside the builtin is reducible for it
#guard Signature.builtinNames.all fun b =>
  match Signature.builtin? b with
  | some s => normalised.all fun f => !Semantics.isReducible s f || (s.funs.map (·.name)).contains f
  | none => false

end BuiltinTablesTests
