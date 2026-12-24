/- Proofs about `Chen_Kudla.spthy` read with `-D=attack` `-D=executable` `-D=secure`
(`examples/sp14/Chen_Kudla+attack+executable+secure.spthy`,
design decisions D414, D415).

`examples/ake/bilinear/Chen_Kudla.spthy` states the same protocol, except that its
`Reveal_session_key` reveals any stored `sessKey` where this one reveals a stored `kdf(sek)`. Each
instance of this rule is one of that rule, so an all-traces lemma that holds there holds here too
(`Tamarin.Semantics.Holds.of_rule_instances`). The proof takes that file's theorem in Tamarin's
semantics (`Generated.SemanticResults`), and Lean checks that the signature is that file's (`rfl`), that
the rules are its rules or instances of them, in their order (`rfl` for eight rules,
`reveal_session_key_instance` for `Reveal_session_key`), that its restrictions are among the
configuration's, in their order (`restrictions_sublist`), and that the lemma is an all-traces lemma
(`rfl`). -/
import Distribution.examples.sp14.Chen_Kudla.Variants.attack_executable_secure.Theory
import Generated.SemanticResults.Distribution.examples.ake.bilinear.Chen_Kudla.Proofs
import Tamarin.Proofs.Restrictions
import Tamarin.Proofs.Instances

namespace Chen_Kudla_attack_executable_secure

open Tamarin.Semantics in
/-- `Reveal_session_key` reveals a stored key `kdf(sek)`; in `examples/ake/bilinear/Chen_Kudla.spthy`
it reveals a stored key `sessKey`. So each of its instances is one of that rule, with `sessKey`
the instance of `kdf(sek)`. -/
theorem reveal_session_key_instance {FreshValue PublicConstant : Type} [PubConst PublicConstant]
    (θ' : GSubst FreshValue PublicConstant) (hθ' : θ'.RespectsSorts Chen_Kudla.deep.sig) :
    ∃ θ : GSubst FreshValue PublicConstant, θ.RespectsSorts Chen_Kudla.deep.sig ∧
      Reveal_session_key.deep.inst Chen_Kudla.deep.sig.equations θ' =
        Chen_Kudla.Reveal_session_key.deep.inst Chen_Kudla.deep.sig.equations θ := by
  let k : TheoryTerm := .app (FunctionSymbolName.mk "kdf") [.var ⟨"sek", .msg⟩]
  refine ⟨fun x => if x = ⟨"sessKey", .msg⟩ then k.inst θ' else θ' x, ?_, ?_⟩
  · intro x
    by_cases hx : x = ⟨"sessKey", .msg⟩
    · subst hx
      have hs : (θ' ⟨"sek", .msg⟩).Built Chen_Kudla.deep.sig := hθ' ⟨"sek", .msg⟩
      simp only [ite_true, InDomain, k, Term.inst, Term.subst, Term.substList]
      exact .app _ _ (by simp only [List.length_singleton]; decide) (by simpa using hs)
    · simp only [hx, ite_false]
      exact hθ' x
  · simp [Rule.inst, Fact.inst, Reveal_session_key.deep, Chen_Kudla.Reveal_session_key.deep, k, Term.inst,
      Term.subst]

/-- **`key_secrecy_ephemeral_no_WPFS`**: the proof for `examples/ake/bilinear/Chen_Kudla.spthy`, whose
    rules are these or have these as instances (`Distribution/examples/ake/bilinear/Chen_Kudla/Proofs.lean`). -/
theorem key_secrecy_ephemeral_no_WPFS_of_instances : key_secrecy_ephemeral_no_WPFS :=
  Chen_Kudla.key_secrecy_ephemeral_no_WPFS.holds.of_rule_instances rfl rfl
    (by
      intro p hp
      simp only [deep, Chen_Kudla.deep, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact Or.inl rfl | exact Or.inr reveal_session_key_instance)
    (by restrictions_sublist) rfl

end Chen_Kudla_attack_executable_secure
