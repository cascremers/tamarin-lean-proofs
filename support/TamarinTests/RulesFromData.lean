/-
  Tests: a theory's rules are derived from their data (D229, D240–D243). Each rule `R` is
  `R.derive ()`, the derivation `Tamarin.Semantics.Rule.exec` of `R.deep`; the kernel checks that it is
  the rule as written (`R.eq_1`) and that its facts are the model's (`R.agrees`), and proofs see
  the rule as written (`simp only [R]`, unification).
-/
import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

theory RulesFromData begin
builtins: hashing, asymmetric-encryption
rule Setup: [ Fr(~k) ] -[ Key($A, ~k) ]-> [ !Ltk($A, ~k), Out(pk(~k)) ]
rule Send:
  let m = ⟨"1", n, h(n)⟩
  in
  [ !Ltk(A, k), Fr(~n2), In(n) ]
  -[ Sent(A, m), _restrict(n = n) ]->
  [ St(A, ~n2, m), Out(aenc(m, pk(k))) ]
rule Twice: [ Fr(~x), Fr(~x) ] -> [ ]
lemma sent: exists-trace Ex A m #i. Sent(A, m) @ i
end

namespace RulesFromData.Tests

open DY Tamarin

-- The rules are their data's derivation, by definition.
example : Send = Send.derive () := rfl
example : Send.derive () = Tamarin.Semantics.Rule.exec sig Send.deep Send.Vars Send.vals Fact.decode? Action.decode? :=
  rfl
-- The rule as written, and the agreement with the model, for all instantiations.
#check (Send.eq_1 : Send = _)
#check (Send.agrees : Tamarin.Semantics.Rule.AgreesE Fact.toSemantics Action.toSemantics sig Send.deep Send.Vars Send.vals
  Fact.decode? Action.decode?)
-- A variable in two `Fr` premises: the rule never fires.
example (σ : Twice.Vars) : ¬ Twice.wf σ := id

-- `simp only [R]` gives the rule as written.
example (σ : Send.Vars) (fr : Vector Bytes Send.nFresh) :
    Send.concs σ fr = [Fact.St σ.A (Send.n2 fr) (Send.m σ fr)] := by
  simp only [Send]

-- Unification sees the rule as written: the witness is the rule's own term.
example (σ : Setup.Vars) (fr : Vector Bytes Setup.nFresh) :
    ∃ x, Setup.concs σ fr = [Fact.Ltk σ.A x] ∧ x = Setup.k fr := by
  refine ⟨_, rfl, ?_⟩
  rfl

-- The precondition destructs as written.
example (σ : Send.Vars) (h : Send.wf σ) : IsNormal sig σ.A := by
  obtain ⟨hA, -, -⟩ := h
  exact hA

end RulesFromData.Tests
