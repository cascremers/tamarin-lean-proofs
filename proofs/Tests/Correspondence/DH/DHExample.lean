/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/cav13/DH_example.spthy` (`builtins: diffie-hellman`): a Diffie-Hellman exchange
  authenticated with a MAC under a private key, and the secrecy of `Y^~x`.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.manual.code.example.DHExample
import TamarinDyLean.SemanticsIff

open Tamarin

namespace ex1
#tamarin_semantics_iff
end ex1

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) ex1.deep
    ex1.Accept_Secret.deep ↔ ex1.Accept_Secret :=
  ex1.Accept_Secret.semantics_iff
