import Distribution.examples.idbased.proofs.BP_IBS_1_full_without_secrecy.Theory
import Distribution.examples.idbased.proofs.BP_IBS_1_full_without_secrecy.IdBasedPrintedIBS1SecretSessions

namespace BP_IBS_1__BPIBS_1_ORACLE_auth_4004
open Tamarin.Semantics Signature Secrecy

theorem secrecy_session_key_proof : secrecy_session_key := by
  classical
  intro tr adm θ ht a ha s hs t event
  obtain ⟨ex, ok, rfl⟩ := adm.1
  by_cases reveal : ∃ k : M, Msg.Built deep.sig k ∧ ∃ x : M, Msg.Built deep.sig x ∧ ∃ u,
    ex.trace.actionOccursAt ⟨"Reveal", false, [cls k, cls x]⟩ u
  · exact Or.inr reveal
  have authority : NoAuthority ex := fun k h t rv => reveal ⟨lit "PKG", .pub _, k, h, t, rv⟩
  have users : ∀ id, Msg.Built deep.sig id → NoUser ex (cls id) :=
    fun id h t rv => reveal ⟨lit "ID_SIGN", .pub _, id, h, t, rv⟩
  have nm : NoMaster ex := authority (lit "SIGN") (.pub _)
  have hidden := negativeIndex ok authority (honestSecret ok adm θ ht event users nm)
  exact Or.inl (fun ⟨u, h⟩ => privateKey ok authority hidden u h)

end BP_IBS_1__BPIBS_1_ORACLE_auth_4004
