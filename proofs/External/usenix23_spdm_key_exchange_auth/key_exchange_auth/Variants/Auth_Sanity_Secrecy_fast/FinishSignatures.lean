import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.StatePhases
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace spdm_kex.FinishSignatures
open Tamarin.Semantics GroundExecution Certificates SignatureOccurrence SignedRecord TranscriptTerms
open RootProtection (T E cls)
open PeerCredentials (row)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev signedI := arg (arg (arg (tail 2 R[27].conclusions[1].args[0]) 0) 0) 0
abbrev checkedR := R[28].actions[14].args[0]
abbrev initiatorBag := arg (tail 2 FinishSignatures.signedI) 0
abbrev responderBag := arg (tail 2 checkedR) 0
private abbrev sites := obligations rules

theorem authenticated {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i j σ n oid pk} (step : Execution.Fired T ex i R[28] σ)
    (honest : ex.trace.actionOccursAt (row "Honest" [oid,cls (.fresh n),pk]) j)
    (key : pk = cls (.app "pk" [.fresh n])) (used : cls (v σ "somepkI") = pk) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[27] τ ∧ cls (fresh τ "ltkI") = cls (.fresh n) ∧
      cls (FinishSignatures.signedI.inst τ) = cls (checkedR.inst σ) := by
  let fire := step.firingAt valid
  have crypto := ResponseSignatures.checked adm fire R[28].actions[11] (List.getElem_mem ..)
    R[28].actions[11].args[0] R[28].actions[11].args[1] (by decide +kernel) (by decide +kernel) rfl
  let transcript := v σ "K2_Transcript_sign"
  have publicEq := (signed_fields (E := E) (by decide +kernel) (.app "h" [transcript])
    (fresh σ "ltkI") (.app "h" [transcript]) (v σ "somepkI") crypto).2
  have signer := publicKey_injective (by decide +kernel) (publicEq.trans (used.trans key))
  change cls (fresh σ "ltkI") = cls (.fresh n) at signer
  have shape := ResponseSignatures.checked adm fire R[28].actions[14] (List.getElem_mem ..)
      R[28].actions[14].args[0] R[28].actions[14].args[1] (by decide +kernel) (by decide +kernel) rfl
  change cls (checkedR.inst σ) = cls transcript at shape
  let mark := exactPair (cls (.app "h" [transcript])) (cls (.fresh n))
  have ok := SignatureOccurrence.respects mark (by decide +kernel)
  have matched : mark (cls (.app "h" [transcript])) (cls (fresh σ "ltkI")) = true := by
    classical
    rw [signer]
    simp [mark,exactPair]
  obtain ⟨ep,he,τ,k,lt,sent,hit⟩ := earlierIn mark ok valid step R[28].premises[2] (List.getElem_mem ..)
    (dirty_signature ok σ (t := R[28].premises[2].args[0])
      (m := .app "h" [.var ⟨"K2_Transcript_sign",.msg⟩]) (k := .var ⟨"ltkI",.fresh⟩)
      (List.getElem_mem ..) (by decide +kernel) matched)
  change ep ∈ [sites[0],sites[0],sites[2],sites[3],sites[3],sites[5],sites[5],sites[7]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact (hash_ne_pair (by decide +kernel) _ _ _ (exact_hit hit).1.symm).elim
  · exact (hash_ne_pair (by decide +kernel) _ _ _ (exact_hit hit).1.symm).elim
  · have eq := (hash_injective (by decide +kernel) (exact_hit hit).1).trans shape.symm
    exact (TamarinDyLean.public_ne_free_app Transcripts.laws.ok (by decide) _ (f := "h") (by decide +kernel)
      [v σ "certR"] (by decide : T.sig.hasSym "h" 1 = true) (parts (parts eq).2).1).elim
  · exact ⟨τ,k,lt,sent,(exact_hit hit).2,(hash_injective (by decide +kernel) (exact_hit hit).1).trans shape.symm⟩
  · exact (PeerCredentials.excluded honest (sent.firingAt valid) (exact_hit hit).2).elim

end spdm_kex.FinishSignatures
