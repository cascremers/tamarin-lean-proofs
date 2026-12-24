import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.ResponseValidation
import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Transcripts
import TamarinDyLean.ProtocolProofs.TranscriptInvariant

namespace spdm_kex.SignedRecord
open Tamarin.Semantics GroundExecution TamarinDyLean.Transcript Certificates TranscriptTerms
open RootProtection (T E cls)
open Transcripts (laws)
abbrev tags := ["Get_Key_Exchange","Key_Exchange_Resp","Finish","Finish_Rsp"]
abbrev item (t : TheoryTerm) (s : String) := ((Pattern.read t).fields.lookup s).getD (.pub "")
abbrev v (σ : GSubst FV PV) (s : String) := σ ⟨s,.msg⟩
abbrev fresh (σ : GSubst FV PV) (s : String) := σ ⟨s,.fresh⟩
abbrev share (x : Message) : Message := .app "exp" [.pub "g".toUTF8,x]
abbrev Exe := Execution FV PV E
abbrev Q := MsgE FV PV E

theorem parts {a b c d : Message} (h : cls (.app "pair" [a,b]) = cls (.app "pair" [c,d])) :
    cls a = cls c ∧ cls b = cls d := pairClassParts (by decide +kernel) (by decide +kernel) h

theorem bagEq {σ τ : GSubst FV PV} (signed : cls (signedR.inst τ) = cls (signedI.inst σ)) :
    cls (responseBag.inst τ) = cls (acceptedBag.inst σ) := (parts (parts (parts (parts signed).2).2).2).2

theorem initiatorSeesShare {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (accept : Execution.Fired T ex i R[17] σ) (_send : Execution.Fired T ex j R[16] τ)
    (signed : cls (signedR.inst τ) = cls (signedI.inst σ)) : cls (v σ "respPublicKey") = cls (share (fresh τ "respPrivKey")) := by
  let input := R[17].actions[4].args[0]
  have prior := invariant laws tags "KeyExchangeInit" "KETranscriptI" 8 (by decide +kernel)
    (q := cls (input.inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[17].actions[4] (List.getElem_mem ..))
  have record :=  Pattern.replace_sound laws (a := input) (b := acceptedBag) (by decide +kernel) σ accept.sorted prior
  have x := Pattern.field_mem laws σ accept.sorted acceptedBag rfl (by decide +kernel) "Key_Exchange_Resp"
    (item acceptedBag "Key_Exchange_Resp") (by decide +kernel) (by decide +kernel)
  have y := Pattern.field_mem laws τ _send.sorted responseBag rfl (by decide +kernel) "Key_Exchange_Resp"
    (item responseBag "Key_Exchange_Resp") (by decide +kernel) (by decide +kernel)
  have same := bagEq signed
  change Msg.cls T.sig.equations _ = Msg.cls T.sig.equations _ at same
  rw [same] at y
  have data := Pattern.field_eq laws (by decide : tags.Nodup) record x y
  exact (parts (parts (parts (parts (parts (parts data).2).2).2).2).2).1

end spdm_kex.SignedRecord
