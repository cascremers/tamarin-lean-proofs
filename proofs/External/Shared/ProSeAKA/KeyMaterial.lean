import External.Shared.ProSeAKA.RegisteredDerivations

namespace CorpusLarge.Prose.Derivation
open Tamarin.Semantics

inductive Material | master | identifier | network | session | encryption | integrity deriving DecidableEq, Repr
def Material.stage : Material → Stage
  | .master | .identifier => .master
  | .network => .network
  | .session => .session
  | .encryption | .integrity => .traffic

abbrev AtKey {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    (home : M) (field : Material) (x : M) := Held valid field.stage (m.cls home) (m.cls x)

theorem transportKey {m : Variant} {ex : m.Exe} {valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules}
    {a b k l : M} {f : Material} (h : AtKey valid a f k) (home : m.cls a = m.cls b) (key : m.cls k = m.cls l) :
    AtKey valid b f l := by
  change Held valid _ _ _ at h ⊢
  rwa [← home,← key]

end CorpusLarge.Prose.Derivation
