import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Signatures
namespace composition_spdm_fix.FinishSignatures
open Tamarin.Semantics GroundExecution Options Signatures SignatureOccurrence Credential
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
abbrev v (σ : GSubst FV PV) (s : String) := σ ⟨s,.msg⟩
abbrev fr (σ : GSubst FV PV) (s : String) := σ ⟨s,.fresh⟩
abbrev signedBody (r : Nat) := argument (argument (argument (tail 2 (((R[r]?.bind (·.conclusions[1]?)).bind (·.args[0]?)).getD (.pub ""))) 0) 0) 0
abbrev sites := obligations Credential.rules
private theorem parts {a b c d : Message} (h : cls (pair a b) = cls (pair c d)) :
    cls a = cls c ∧ cls b = cls d := pairClassParts (by decide +kernel) (by decide +kernel) h

abbrev Matches (ex : Exe) (i : Nat) (k body : Q) :=
  ∃ τ j, j < i ∧ cls (fr τ "ltkI") = k ∧
    ((Execution.Fired T ex j R[43] τ ∧ cls ((signedBody 43).inst τ) = body) ∨
     (Execution.Fired T ex j R[57] τ ∧ cls ((signedBody 57).inst τ) = body))

private theorem classify {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j ep τ key}
    (sec : Protected ex.trace (cls key)) {a b c d : Message}
    (member : ep ∈ sites) (lt : j < i) (fire : Execution.Fired T ex j ep.1 τ)
    (hit : value (exactPair (cls (hash (pair a (pair (hash b) (pair c d))))) (cls key)) τ ep.2 ≠ Exposure.clear) :
    Matches ex i (cls key) (cls (pair a (pair (hash b) (pair c d)))) := by
  change ep ∈ [sites[0],sites[0],sites[2],sites[3],sites[4],sites[5],sites[5],
    sites[7],sites[7],sites[9],sites[9],sites[11],sites[11],sites[13]] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hash_ne_pair (by decide +kernel) _ _ _ (exact_hit hit).1.symm).elim
  · exact (hash_ne_pair (by decide +kernel) _ _ _ (exact_hit hit).1.symm).elim
  · have eq := hash_injective (by decide +kernel) (exact_hit hit).1
    exact (TamarinDyLean.public_ne_free_app Transcripts.laws.ok (by decide) _ (f := "h")
      (by decide +kernel) [b] (by decide : T.sig.hasSym "h" 1 = true) (parts (parts eq).2).1).elim
  · have eq := hash_injective (by decide +kernel) (exact_hit hit).1
    exact (TamarinDyLean.public_ne_free_app Transcripts.laws.ok (by decide) _ (f := "h")
      (by decide +kernel) [b] (by decide : T.sig.hasSym "h" 1 = true) (parts (parts eq).2).1).elim
  · have eq := hash_injective (by decide +kernel) (exact_hit hit).1
    exact (TamarinDyLean.public_ne_free_app Transcripts.laws.ok (by decide) _ (f := "h")
      (by decide +kernel) [b] (by decide : T.sig.hasSym "h" 1 = true) (parts (parts eq).2).1).elim
  · exact ⟨τ,j,lt,(exact_hit hit).2,Or.inl ⟨fire,hash_injective (by decide +kernel) (exact_hit hit).1⟩⟩
  · have eq := hash_injective (by decide +kernel) (exact_hit hit).1
    exact (TamarinDyLean.public_ne_free_app Transcripts.laws.ok (by decide) _ (f := "h")
      (by decide +kernel) [b] (by decide : T.sig.hasSym "h" 1 = true) (parts (parts eq).2).1).elim
  · exact ⟨τ,j,lt,(exact_hit hit).2,Or.inr ⟨fire,hash_injective (by decide +kernel) (exact_hit hit).1⟩⟩
  · exact (sec (fire.firingAt valid) (exact_hit hit).2).elim

private theorem authenticated {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (signer : Var)
    (arg : TheoryTerm) (field : arg ∈ p.args) (site : .signature (.app "h" [.var ⟨"K2_Transcript_sign",.msg⟩]) (.var signer) ∈ (SignatureOccurrence.encode arg).fields)
    {key pk a b c d : Message} (sec : Protected ex.trace (cls key)) (pubEq : cls pk = cls (.app "pk" [key]))
    (crypto : cls (.app "verify" [signed (v σ "K2_Transcript_sign") (σ signer),hash (v σ "K2_Transcript_sign"),pk]) = cls (.app "true" []))
    (shape : cls (pair a (pair (hash b) (pair c d))) = cls (v σ "K2_Transcript_sign")) :
    Matches ex i (cls key) (cls (pair a (pair (hash b) (pair c d)))) := by
  have check := (signed_fields (E := E) (by decide +kernel) (hash (v σ "K2_Transcript_sign"))
    (σ signer) (hash (v σ "K2_Transcript_sign")) pk crypto).2
  have signerEq : cls (σ signer) = cls key := publicKey_injective (by decide +kernel) (check.trans pubEq)
  have hashes : cls (hash (v σ "K2_Transcript_sign")) = cls (hash (pair a (pair (hash b) (pair c d)))) :=
    Msg.cls_eq_iff.mpr (EqE.cong "h" [] [] (Msg.cls_eq_iff.mp shape.symm))
  let mark := exactPair (cls (hash (pair a (pair (hash b) (pair c d))))) (cls key)
  have ok := SignatureOccurrence.respects mark (by decide +kernel)
  have use : mark (cls (hash (v σ "K2_Transcript_sign"))) (cls (σ signer)) = true := by
    classical
    rw [hashes,signerEq]
    simp [mark,exactPair]
  obtain ⟨ep,he,τ,j,lt,sender,hit⟩ := earlierIn mark ok valid fire p mem (dirty_signature ok σ field site use)
  exact classify valid sec he lt sender hit

theorem checked44 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ key} (fire : Execution.Fired T ex i R[44] σ) (sec : Protected ex.trace (cls key))
    (pubEq : cls (v σ "somepkI") = cls (.app "pk" [key])) :
    Matches ex i (cls key) (cls (R[44].actions[16].args[0].inst σ)) := by
  have crypto := eqEvent adm (fire.firingAt valid) R[44].actions[13] (List.getElem_mem ..)
    R[44].actions[13].args[0] R[44].actions[13].args[1] (by decide +kernel) (by decide +kernel) rfl
  have shape := eqEvent adm (fire.firingAt valid) R[44].actions[16] (List.getElem_mem ..)
    R[44].actions[16].args[0] R[44].actions[16].args[1] (by decide +kernel) (by decide +kernel) rfl
  exact authenticated valid fire R[44].premises[2] (List.getElem_mem ..) ⟨"ltkI",.fresh⟩
    R[44].premises[2].args[0] (List.getElem_mem ..) (by decide +kernel) sec pubEq crypto shape

theorem checked58 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ key} (fire : Execution.Fired T ex i R[58] σ) (sec : Protected ex.trace (cls key))
    (pubEq : cls ((.app "pk" [fr σ "ltkI"])) = cls (.app "pk" [key])) :
    Matches ex i (cls key) (cls (R[58].actions[15].args[0].inst σ)) := by
  have crypto := eqEvent adm (fire.firingAt valid) R[58].actions[12] (List.getElem_mem ..)
    R[58].actions[12].args[0] R[58].actions[12].args[1] (by decide +kernel) (by decide +kernel) rfl
  have shape := eqEvent adm (fire.firingAt valid) R[58].actions[15] (List.getElem_mem ..)
    R[58].actions[15].args[0] R[58].actions[15].args[1] (by decide +kernel) (by decide +kernel) rfl
  exact authenticated valid fire R[58].premises[2] (List.getElem_mem ..) ⟨"someltkI",.fresh⟩
    R[58].premises[2].args[0] (List.getElem_mem ..) (by decide +kernel) sec pubEq crypto shape

end composition_spdm_fix.FinishSignatures
