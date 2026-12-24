import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.LocalKeySchedule
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.RelaySession

namespace CP_5G_Prose_authentication_protocol.NetworkKeySchedule
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.cp
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (clean : NoChannelLeak m ex)

include valid clean in
theorem servingKeys {i0 σ0} (f0 : Execution.Fired T ex i0 R[31] σ0) :
    AtKey valid (v σ0 "idHN") .identifier (v σ0 "CP_PRUKID") ∧
    AtKey valid (v σ0 "idHN") .network (v σ0 "K_NRprose") := by
  obtain ⟨ep,he,σ1,i1,_,f1,args⟩ := Path.sessionTransmission valid clean f0 R[31].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse2" (RelaySession.content R[31].premises[1] σ0) rfl
  change ep ∈ [(R[30],R[30].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have hn : m.cls (fr σ1 "idHN") = m.cls (v σ0 "idHN") := Option.some.inj (col args 1)
  obtain ⟨_,senderIdentifier,senderNetwork⟩ := LocalKeySchedule.home valid f1
  have body := (AgreementEvents.parts m (Option.some.inj (col args 3))).2
  have identifier : AtKey valid (v σ0 "idHN") .identifier (v σ0 "CP_PRUKID") := transportKey senderIdentifier hn (AgreementEvents.parts m body).1
  have network : AtKey valid (v σ0 "idHN") .network (v σ0 "K_NRprose") := transportKey senderNetwork hn (AgreementEvents.parts m (AgreementEvents.parts m body).2).1
  exact ⟨identifier,network⟩

include valid clean in
theorem relayKeys {i0 σ0} (f0 : Execution.Fired T ex i0 R[32] σ0) :
    AtKey valid (v σ0 "idHN") .identifier (v σ0 "CP_PRUKID") ∧
    AtKey valid (v σ0 "idHN") .network (v σ0 "K_NRprose") ∧
    AtKey valid (v σ0 "idHN") .session (R[32].conclusions[0].args[16].inst σ0) ∧
    AtKey valid (v σ0 "idHN") .encryption (R[32].conclusions[0].args[17].inst σ0) ∧
    AtKey valid (v σ0 "idHN") .integrity (R[32].conclusions[0].args[18].inst σ0) := by
  obtain ⟨_,σ1,_,f1,hn,args⟩ := RelaySession.serving valid clean f0
  obtain ⟨senderIdentifier,senderNetwork⟩ := servingKeys valid clean f1
  have body := (AgreementEvents.parts m (Option.some.inj (col args 3))).2
  have identifier : AtKey valid (v σ0 "idHN") .identifier (v σ0 "CP_PRUKID") := transportKey senderIdentifier hn (AgreementEvents.parts m body).1
  have network : AtKey valid (v σ0 "idHN") .network (v σ0 "K_NRprose") := transportKey senderNetwork hn (AgreementEvents.parts m (AgreementEvents.parts m body).2).1
  have session : AtKey valid (v σ0 "idHN") .session (R[32].conclusions[0].args[16].inst σ0) := Held.session valid network (pair (v σ0 "Nonce1") (fr σ0 "Nonce2"))
  have encryption : AtKey valid (v σ0 "idHN") .encryption (R[32].conclusions[0].args[17].inst σ0) := Held.traffic valid session (pair (lit "0x00") (lit "confidential_algorithm"))
  have integrity : AtKey valid (v σ0 "idHN") .integrity (R[32].conclusions[0].args[18].inst σ0) := Held.traffic valid session (pair (lit "0x01") (lit "integrity_algorithm"))
  exact ⟨identifier,network,session,encryption,integrity⟩

include valid clean in
theorem servingEnd {i0 σ0} (f0 : Execution.Fired T ex i0 R[37] σ0) :
    AtKey valid (v σ0 "idHN") .identifier (v σ0 "CP_PRUKID") ∧
    AtKey valid (v σ0 "idHN") .network (v σ0 "K_NRprose") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[37].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[31],R[31].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨oldidentifier,oldnetwork⟩ := servingKeys valid clean f1
  have identifier : AtKey valid (v σ0 "idHN") .identifier (v σ0 "CP_PRUKID") := transportKey oldidentifier (Option.some.inj (col a1 4)) (Option.some.inj (col a1 10))
  have network : AtKey valid (v σ0 "idHN") .network (v σ0 "K_NRprose") := transportKey oldnetwork (Option.some.inj (col a1 4)) (Option.some.inj (col a1 9))
  exact ⟨identifier,network⟩

include valid clean in
theorem relayEnd {i0 σ0} (f0 : Execution.Fired T ex i0 R[35] σ0) :
    AtKey valid (v σ0 "idHN") .identifier (v σ0 "CP_PRUKID") ∧
    AtKey valid (v σ0 "idHN") .network (v σ0 "K_NRprose") ∧
    AtKey valid (v σ0 "idHN") .session (v σ0 "K_relay_sess") ∧
    AtKey valid (v σ0 "idHN") .encryption (v σ0 "K_relay_enc") ∧
    AtKey valid (v σ0 "idHN") .integrity (v σ0 "K_relay_int") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[35].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[32],R[32].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨oldidentifier,oldnetwork,oldsession,oldencryption,oldintegrity⟩ := relayKeys valid clean f1
  have identifier : AtKey valid (v σ0 "idHN") .identifier (v σ0 "CP_PRUKID") := transportKey oldidentifier (Option.some.inj (col a1 5)) (Option.some.inj (col a1 14))
  have network : AtKey valid (v σ0 "idHN") .network (v σ0 "K_NRprose") := transportKey oldnetwork (Option.some.inj (col a1 5)) (Option.some.inj (col a1 13))
  have session : AtKey valid (v σ0 "idHN") .session (v σ0 "K_relay_sess") := transportKey oldsession (Option.some.inj (col a1 5)) (Option.some.inj (col a1 16))
  have encryption : AtKey valid (v σ0 "idHN") .encryption (v σ0 "K_relay_enc") := transportKey oldencryption (Option.some.inj (col a1 5)) (Option.some.inj (col a1 17))
  have integrity : AtKey valid (v σ0 "idHN") .integrity (v σ0 "K_relay_int") := transportKey oldintegrity (Option.some.inj (col a1 5)) (Option.some.inj (col a1 18))
  exact ⟨identifier,network,session,encryption,integrity⟩

end CP_5G_Prose_authentication_protocol.NetworkKeySchedule
