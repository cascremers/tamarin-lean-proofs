import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.ResponseSignatures

namespace spdm_kex.ResponseSignatures
open Tamarin.Semantics GroundExecution Certificates SignatureOccurrence
open RootProtection (T E cls)
open PeerCredentials (row)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {tr : Trace FV PV E}

theorem validatedTranscript {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i j σ n oid pk}
    (step : Execution.Fired T ex i R[17] σ) (honest : ex.trace.actionOccursAt (row "Honest" [oid,cls (.fresh n),pk]) j)
    (key : pk = cls (.app "pk" [.fresh n])) (used : cls (σ ⟨"somepkR",.msg⟩) = pk) :
    ∃ τ u, u < i ∧ Execution.Fired T ex u R[16] τ ∧ cls (τ ⟨"ltkR",.fresh⟩) = cls (.fresh n) ∧
      cls (TranscriptTerms.signedR.inst τ) = cls (TranscriptTerms.signedI.inst σ) := by
  have fire := step.firingAt valid
  have crypto := checked adm fire R[17].actions[7] (List.getElem_mem ..)
    R[17].actions[7].args[0] R[17].actions[7].args[1] (by decide +kernel) (by decide +kernel) rfl
  let transcript := σ ⟨"K1_Transcript_Sign",.msg⟩
  have publicEq := (signed_fields (E := E) (by decide +kernel) (.app "h" [transcript])
    (σ ⟨"ltkR",.fresh⟩) (.app "h" [transcript]) (σ ⟨"somepkR",.msg⟩) crypto).2
  have signer := publicKey_injective (by decide +kernel) (publicEq.trans (used.trans key))
  change cls (σ ⟨"ltkR",.fresh⟩) = cls (.fresh n) at signer
  obtain ⟨a,b,c,d,e,shape⟩ : ∃ a b c d e, cls transcript = cls (block a b c d e) :=
    ⟨_,_,_,_,_,checked adm fire R[17].actions[8] (List.getElem_mem ..)
      R[17].actions[8].args[0] R[17].actions[8].args[1] (by decide +kernel) (by decide +kernel) rfl⟩
  have hashed : cls (.app "h" [transcript]) = cls (.app "h" [block a b c d e]) :=
    Msg.cls_eq_iff.mpr (EqE.cong "h" [] [] (Msg.cls_eq_iff.mp shape))
  let mark := exactPair (cls (.app "h" [block a b c d e])) (cls (.fresh n))
  have ok := SignatureOccurrence.respects mark (by decide +kernel)
  have matched : mark (cls (.app "h" [transcript])) (cls (σ ⟨"ltkR",.fresh⟩)) = true := by
    classical
    rw [hashed,signer]
    simp [mark,exactPair]
  obtain ⟨ep,hm,τ,t,lt,hf,hit⟩ := earlierIn mark ok valid step R[17].premises[1] (List.getElem_mem ..)
    (dirty_signature ok σ (t := R[17].premises[1].args[0])
      (m := .app "h" [.var ⟨"K1_Transcript_Sign",.msg⟩]) (k := .var ⟨"ltkR",.fresh⟩)
      (List.getElem_mem ..) (by decide +kernel) matched)
  obtain ⟨κ,l,before,sent,keyEq,body⟩ := originIn valid honest hm lt hf hit
  have expected := checked adm fire R[17].actions[8] (List.getElem_mem ..)
    R[17].actions[8].args[0] R[17].actions[8].args[1] (by decide +kernel) (by decide +kernel) rfl
  exact ⟨κ,l,before,sent,keyEq,(body.trans shape.symm).trans expected⟩

theorem validated (adm : T.IsAdmissibleTrace tr) {i j σ n oid pk}
    (fire : FiringAt T tr i R[17] σ) (honest : tr.actionOccursAt (row "Honest" [oid,cls (.fresh n),pk]) j)
    (key : pk = cls (.app "pk" [.fresh n])) (used : cls (σ ⟨"somepkR",.msg⟩) = pk) :
    ∃ τ u, u < i ∧ FiringAt T tr u R[16] τ ∧ cls (τ ⟨"ltkR",.fresh⟩) = cls (.fresh n) := by
  obtain ⟨sorted,ex,valid,rfl,k,hk,rfl,instanceEq⟩ := fire
  obtain ⟨τ,u,lt,sent,signer,_⟩ := validatedTranscript valid adm ⟨sorted,hk,instanceEq⟩ honest key used
  refine ⟨τ,((u+1 : Nat) : Rat),?_,sent.firingAt valid,signer⟩
  exact_mod_cast Nat.add_lt_add_right lt 1

theorem freshBuilt {i r σ} (fire : FiringAt T tr i r σ) (name : String) :
    (σ ⟨name,.fresh⟩).Built T.sig := by
  obtain ⟨n,value⟩ := fire.sorted ⟨name,.fresh⟩
  exact value ▸ (Value.fresh n).built

end spdm_kex.ResponseSignatures
