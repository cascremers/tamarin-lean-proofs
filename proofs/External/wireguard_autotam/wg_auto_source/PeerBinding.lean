import External.wireguard_autotam.wg_auto_source.TagOrigin
import External.wireguard_autotam.wg_auto_source.PacketFields

namespace Wireguard.PeerBinding
open Tamarin.Semantics StaticDH TagOrigin PacketFields
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def operands : ConstructorOccurrence.Site → List TheoryTerm
  | .application xs => xs
  | _ => []

abbrev offered (i field : Nat) (σ : GSubst FV PV) : M :=
  ((operands (sites.getD i sites[0]).2).getD field (.pub "")).inst σ

abbrev received (r a field : Nat) (σ : GSubst FV PV) : M :=
  ((args (((R.getD r R[0]).actions.getD a R[8].actions[0]).args.getD 0 (.pub ""))).getD field (.pub "")).inst σ

abbrev initiatorPk (σ : GSubst FV PV) := dh g (fvar σ "sk_i")
abbrev responderPk (σ : GSubst FV PV) := dh g (fvar σ "sk_r")

/-- The timestamp's associated data covers both the recipient and the encrypted
sender identity. The receiver checks the static tag before accepting that identity. -/
theorem identities {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fire : Execution.Fired T ex i R[8] σ) (τ : GSubst FV PV)
    (same : cls (offered 1 3 τ) = cls (received 8 7 3 σ)) :
    cls (initiatorPk τ) = cls (v σ "pk_i") ∧ cls (v τ "pk_r") = cls (responderPk σ) := by
  let common := shareContext (v τ "pk_r") (dh g (fvar τ "i_ephemeral_private"))
  let other := shareContext (responderPk σ) (v σ "i_unencrypted_ephemeral")
  let senderKey := offered 0 0 τ
  let recipientKey := received 8 5 0 σ
  change cls (context common (cipher senderKey (lit "0") (initiatorPk τ) common)
    (tag senderKey (lit "0") (initiatorPk τ) common)) =
    cls (context other (v σ "encrypted_static") (v σ "encrypted_static_mac")) at same
  obtain ⟨header,ciphertext,auth⟩ := contextParts same
  have check := checked adm valid fire R[8].actions[5] (List.getElem_mem ..)
    R[8].actions[5].args[0] R[8].actions[5].args[1] (by decide +kernel) (by decide +kernel) rfl
  change cls (.app "aead_validate" [recipientKey,lit "0",v σ "encrypted_static",other,v σ "encrypted_static_mac"]) =
    cls (.app "true" []) at check
  have key := checkedKey check auth.symm
  have peer := checked adm valid fire R[8].actions[6] (List.getElem_mem ..)
    R[8].actions[6].args[0] R[8].actions[6].args[1] (by decide +kernel) (by decide +kernel) rfl
  change cls (v σ "pk_i") = cls (decrypt recipientKey (lit "0") (v σ "encrypted_static")) at peer
  have plain := decryptSame key (rfl (a := cls (lit "0"))) ciphertext
  exact ⟨(openCipher ..).symm.trans (plain.trans peer.symm),(peers header).1⟩

theorem receiverKey {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fire : Execution.Fired T ex i R[8] σ)
    (own : ¬ Leaked ex (cls (responderPk σ))) (peer : ¬ Leaked ex (cls (v σ "pk_i"))) :
    Marked ex (received 8 7 0 σ) := by
  have safe := sharedSecret valid fire R[8].premises[1] R[8].premises[3]
    (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl (sk := fvar σ "sk_r") (pk := v σ "pk_i") rfl rfl own peer
  have eq := checked adm valid fire R[8].actions[6] (List.getElem_mem ..)
    R[8].actions[6].args[0] R[8].actions[6].args[1] (by decide +kernel) (by decide +kernel) rfl
  have inherited : Marked ex (dh (R[8].actions[6].args[1].inst σ) (fvar σ "sk_r")) :=
    HandshakeKeys.transfer (Msg.cls_eq_iff.mpr (EqE.cong "exp" [] [fvar σ "sk_r"] (Msg.cls_eq_iff.mp eq))) safe
  exact macLeft (macRight inherited)

theorem sender {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fire : Execution.Fired T ex i R[8] σ)
    (own : ¬ Leaked ex (cls (responderPk σ))) (peer : ¬ Leaked ex (cls (v σ "pk_i"))) :
    ∃ τ j, j < i ∧ Execution.Fired T ex j R[2] τ ∧
      cls (initiatorPk τ) = cls (v σ "pk_i") ∧ cls (v τ "pk_r") = cls (responderPk σ) := by
  have check := checked adm valid fire R[8].actions[7] (List.getElem_mem ..)
    R[8].actions[7].args[0] R[8].actions[7].args[1] (by decide +kernel) (by decide +kernel) rfl
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := origin valid fire R[8].premises[6] (List.getElem_mem ..)
    R[8].premises[6].args[0] (List.mem_singleton_self _) ⟨"encrypted_timestamp_mac",.msg⟩ (by decide +kernel)
    (k := received 8 7 0 σ) (n := lit "0") (c := v σ "encrypted_timestamp") (d := received 8 7 3 σ)
    check (receiverKey adm valid fire own peer)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  all_goals have nonce := (List.cons.inj (List.cons.inj eq).2).1
  all_goals have ad := (List.cons.inj (List.cons.inj (List.cons.inj eq).2).2).1
  · have collision := (parts (hashPart ad)).2
    exact (distinct (a := dh g (fvar τ "i_ephemeral_private")) rfl (b := pair _ _) rfl collision).elim
  · exact ⟨τ,j,lt,made,identities adm valid fire τ ad⟩
  · exact (distinct (a := lit "0") rfl (b := pair _ _) rfl nonce.symm).elim
  · have collision := (parts (hashPart ad)).2
    exact (distinct (a := StaticDH.mac _ _) rfl (b := pair _ _) rfl collision).elim

end Wireguard.PeerBinding
