import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.LocalKeySchedule
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.RelaySession

namespace UP_5G_Prose_authentication_protocol.NetworkKeySchedule
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.up
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (clean : NoChannelLeak m ex)

include valid clean in
theorem servingKeys {i0 σ0} (f0 : Execution.Fired T ex i0 R[22] σ0) :
    AtKey valid (v σ0 "idHN") .network (v σ0 "K_NRp") := by
  obtain ⟨ep,he,σ1,i1,_,f1,args⟩ := Path.sessionTransmission valid clean f0 R[22].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse" (RelaySession.content R[22].premises[1] σ0) rfl
  change ep ∈ [(R[21],R[21].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have hn : m.cls (fr σ1 "idHN") = m.cls (v σ0 "idHN") := Option.some.inj (col args 1)
  have senderNetwork := (LocalKeySchedule.home valid f1).2
  have body := (AgreementEvents.parts m (Option.some.inj (col args 3))).2
  have network : AtKey valid (v σ0 "idHN") .network (v σ0 "K_NRp") := transportKey senderNetwork hn (AgreementEvents.parts m body).1
  exact network

include valid clean in
theorem relayKeys {i0 σ0} (f0 : Execution.Fired T ex i0 R[23] σ0) :
    AtKey valid (v σ0 "idHN") .network (v σ0 "K_NRp") ∧
    AtKey valid (v σ0 "idHN") .session (R[23].conclusions[0].args[17].inst σ0) ∧
    AtKey valid (v σ0 "idHN") .encryption (R[23].conclusions[0].args[18].inst σ0) ∧
    AtKey valid (v σ0 "idHN") .integrity (R[23].conclusions[0].args[19].inst σ0) := by
  obtain ⟨_,σ1,_,f1,hn,args⟩ := RelaySession.serving valid clean f0
  have senderNetwork := servingKeys valid clean f1
  have body := (AgreementEvents.parts m (Option.some.inj (col args 3))).2
  have network : AtKey valid (v σ0 "idHN") .network (v σ0 "K_NRp") := transportKey senderNetwork hn (AgreementEvents.parts m body).1
  have session : AtKey valid (v σ0 "idHN") .session (R[23].conclusions[0].args[17].inst σ0) := Held.session valid network (pair (v σ0 "Nonce1") (fr σ0 "Nonce2"))
  have encryption : AtKey valid (v σ0 "idHN") .encryption (R[23].conclusions[0].args[18].inst σ0) := Held.traffic valid session (pair (lit "0x00") (lit "confidential_algorithm"))
  have integrity : AtKey valid (v σ0 "idHN") .integrity (R[23].conclusions[0].args[19].inst σ0) := Held.traffic valid session (pair (lit "0x01") (lit "integrity_algorithm"))
  exact ⟨network,session,encryption,integrity⟩

include valid clean in
theorem relayEnd {i0 σ0} (f0 : Execution.Fired T ex i0 R[25] σ0) :
    AtKey valid (v σ0 "idHN") .network (v σ0 "K_NRp") ∧
    AtKey valid (v σ0 "idHN") .session (v σ0 "K_relay_sess") ∧
    AtKey valid (v σ0 "idHN") .encryption (v σ0 "K_relay_enc") ∧
    AtKey valid (v σ0 "idHN") .integrity (v σ0 "K_relay_int") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[25].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨oldnetwork,oldsession,oldencryption,oldintegrity⟩ := relayKeys valid clean f1
  have network : AtKey valid (v σ0 "idHN") .network (v σ0 "K_NRp") := transportKey oldnetwork (Option.some.inj (col a1 5)) (Option.some.inj (col a1 14))
  have session : AtKey valid (v σ0 "idHN") .session (v σ0 "K_relay_sess") := transportKey oldsession (Option.some.inj (col a1 5)) (Option.some.inj (col a1 17))
  have encryption : AtKey valid (v σ0 "idHN") .encryption (v σ0 "K_relay_enc") := transportKey oldencryption (Option.some.inj (col a1 5)) (Option.some.inj (col a1 18))
  have integrity : AtKey valid (v σ0 "idHN") .integrity (v σ0 "K_relay_int") := transportKey oldintegrity (Option.some.inj (col a1 5)) (Option.some.inj (col a1 19))
  exact ⟨network,session,encryption,integrity⟩

end UP_5G_Prose_authentication_protocol.NetworkKeySchedule
