import External.usenix23_spdm_preshared_psk_auth.preshared_psk_auth.Variants.Auth_Sanity_Secrecy.FinishKeys
import External.usenix23_spdm_preshared_psk_auth.preshared_psk_auth.Variants.Auth_Sanity_Secrecy.Transcripts

namespace spdm_psk_auth.Finish
open Tamarin.Semantics GroundExecution PskProtection TamarinDyLean.Transcript
open Transcripts (laws)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def field (t : TheoryTerm) (i : Nat) := (args t)[i]?.getD (.pub "")
private abbrev signedRecord := field (field (field (field initMac 1) 1) 0) 0
private abbrev checkedRecord := R[20].actions[10].args[0]
private abbrev tags := ["Get_Key_Exchange","Key_Exchange_Resp","Finish","Finish_Rsp"]
private abbrev item (t : TheoryTerm) := ((Pattern.read t).fields.lookup "Finish").getD (.pub "")

/-- The MAC authenticates the record with a NULL placeholder. The two
roles put the same received Finish message into that slot. -/
theorem record {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i j σ τ} (accept : Execution.Fired T ex i R[20] σ) (sent : Execution.Fired T ex j R[19] τ)
    (same : cls (initMac.inst τ) = cls (recvMac.inst σ)) :
    cls (R[19].actions[6].args[3].inst τ) = cls (R[20].actions[7].args[3].inst σ) := by
  let a := field signedRecord 1
  let b := R[19].actions[6].args[3]
  let c := field checkedRecord 1
  let d := R[20].actions[7].args[3]
  have prior := accept.firingAt valid
  let base : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨base.subst,fun _ => 0⟩
  have law := adm.2 equality.deep (List.getElem_mem (l := T.restrictions) (n := 5) (by decide)) θ base.sorted
  have verified : cls (checkedRecord.inst σ) = cls (v σ "K2_Transcript_HMAC") :=
    Msg.cls_eq_iff.mpr (law _ (T.built_term (by intro h; contradiction) accept.sorted checkedRecord (by decide +kernel))
      _ (accept.sorted ⟨"K2_Transcript_HMAC",.msg⟩) _ (prior.action R[20].actions[10] (List.getElem_mem ..)))
  have hashEq : cls (.app "h" [signedRecord.inst τ]) = cls (.app "h" [v σ "K2_Transcript_HMAC"]) :=
    (macParts (parts (parts same).2).2).1
  have whole := (SignatureOccurrence.hash_injective (by decide +kernel) hashEq).trans verified.symm
  have bags : cls (a.inst τ) = cls (c.inst σ) := (parts whole).2
  have inv := invariant laws tags "KeyExchangeResp" "KETranscriptR" 8 (by decide +kernel)
    (q := cls (R[20].actions[5].args[0].inst σ)) ⟨ex,valid,rfl⟩ (prior.action R[20].actions[5] (List.getElem_mem ..))
  have shaped := Pattern.replace_sound laws (a := R[20].actions[5].args[0]) (b := c) (by decide +kernel) σ accept.sorted inv
  have old := Pattern.field_mem laws τ sent.sorted a rfl (by decide +kernel) "Finish" (item a) (by decide +kernel) (by decide +kernel)
  have now := Pattern.field_mem laws σ accept.sorted c rfl (by decide +kernel) "Finish" (item c) (by decide +kernel) (by decide +kernel)
  change Msg.cls Transcripts.T.sig.equations (a.inst τ) = Msg.cls Transcripts.T.sig.equations (c.inst σ) at bags
  rw [bags] at old
  have before := Pattern.field_eq laws (by decide : tags.Nodup) shaped old now
  exact Pattern.edit_congr laws sent.sorted accept.sorted (a := a) (b := b) (c := c) (d := d)
    (k := "Finish") (x := item a) (y := item b) (u := item c) (v := item d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) bags before same

end spdm_psk_auth.Finish
