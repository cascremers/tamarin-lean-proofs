import External.Shared.ProSeAKA.KeyMaterial
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.AuthenticationResponse

namespace CP_5G_Prose_authentication_protocol.LocalKeySchedule
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.cp
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem home {i0 σ0} (f0 : Execution.Fired T ex i0 R[30] σ0) :
    AtKey valid (fr σ0 "idHN") .master (R[30].conclusions[0].args[14].inst σ0) ∧
    AtKey valid (fr σ0 "idHN") .identifier (R[30].conclusions[0].args[13].inst σ0) ∧
    AtKey valid (fr σ0 "idHN") .network (R[30].conclusions[0].args[15].inst σ0) := by
  obtain ⟨_,τ,_,send,id,_,_⟩ := AuthenticationResponse.challenge valid f0
  obtain ⟨j,ρ,registered,link⟩ := homeRecord (m := m) valid send
  have record : Record m ex σ0 := ⟨j,ρ,registered,link.trans id⟩
  have master : AtKey valid (fr σ0 "idHN") .master (R[30].conclusions[0].args[14].inst σ0) :=
    handsetMaster valid record (fr σ0 "RAND") (pair (pair (lit "5G") (v σ0 "idSN")) (call "xor" (v σ0 "SqnNext") (call "f5" (fr σ0 "k") (fr σ0 "RAND")))) (fr σ0 "supi") (pair (fr σ0 "supi") (v σ0 "RSC"))
  have identifier : AtKey valid (fr σ0 "idHN") .identifier (R[30].conclusions[0].args[13].inst σ0) :=
    handsetMaster valid record (fr σ0 "RAND") (pair (pair (lit "5G") (v σ0 "idSN")) (call "xor" (v σ0 "SqnNext") (call "f5" (fr σ0 "k") (fr σ0 "RAND")))) (fr σ0 "supi") (pair (lit "CP_PRUKID") (pair (v σ0 "RSC") (fr σ0 "supi")))
  have network : AtKey valid (fr σ0 "idHN") .network (R[30].conclusions[0].args[15].inst σ0) :=
    Held.network valid master (pair (v σ0 "Nonce1") (fr σ0 "Nonce2"))
  exact ⟨master,identifier,network⟩

include valid in
theorem hand {i0 σ0} (f0 : Execution.Fired T ex i0 R[24] σ0) :
    AtKey valid (fr σ0 "idHN") .master (R[24].conclusions[0].args[16].inst σ0) ∧
    AtKey valid (fr σ0 "idHN") .identifier (R[24].conclusions[0].args[17].inst σ0) := by
  have record := clientRecord (m := m) valid f0
  have master : AtKey valid (fr σ0 "idHN") .master (R[24].conclusions[0].args[16].inst σ0) :=
    handsetMaster valid record (v σ0 "RAND") (pair (pair (lit "5G") (v σ0 "idSN")) (call "xor" (call "union" (v σ0 "SqnUE") (v σ0 "dif")) (call "f5" (fr σ0 "k") (v σ0 "RAND")))) (fr σ0 "supi") (pair (fr σ0 "supi") (fr σ0 "RSC"))
  have identifier : AtKey valid (fr σ0 "idHN") .identifier (R[24].conclusions[0].args[17].inst σ0) :=
    handsetMaster valid record (v σ0 "RAND") (pair (pair (lit "5G") (v σ0 "idSN")) (call "xor" (call "union" (v σ0 "SqnUE") (v σ0 "dif")) (call "f5" (fr σ0 "k") (v σ0 "RAND")))) (fr σ0 "supi") (pair (lit "CP_PRUKID") (pair (fr σ0 "RSC") (fr σ0 "supi")))
  exact ⟨master,identifier⟩

include valid in
theorem handTraffic {i0 σ0} (f0 : Execution.Fired T ex i0 R[34] σ0) :
    AtKey valid (fr σ0 "idHN") .master (R[34].conclusions[0].args[16].inst σ0) ∧
    AtKey valid (fr σ0 "idHN") .identifier (R[34].conclusions[0].args[17].inst σ0) ∧
    AtKey valid (fr σ0 "idHN") .network (R[34].conclusions[0].args[18].inst σ0) ∧
    AtKey valid (fr σ0 "idHN") .session (R[34].conclusions[0].args[19].inst σ0) ∧
    AtKey valid (fr σ0 "idHN") .encryption (R[34].conclusions[0].args[20].inst σ0) ∧
    AtKey valid (fr σ0 "idHN") .integrity (R[34].conclusions[0].args[21].inst σ0) := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[34].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨oldmaster,oldidentifier⟩ := hand valid f1
  have master : AtKey valid (fr σ0 "idHN") .master (v σ0 "CP_PRUK") := transportKey oldmaster (Option.some.inj (col a1 4)) (Option.some.inj (col a1 16))
  have identifier : AtKey valid (fr σ0 "idHN") .identifier (v σ0 "CP_PRUKID") := transportKey oldidentifier (Option.some.inj (col a1 4)) (Option.some.inj (col a1 17))
  have network : AtKey valid (fr σ0 "idHN") .network (R[34].conclusions[0].args[18].inst σ0) :=
    Held.network valid master (pair (fr σ0 "Nonce1") (fr σ0 "Nonce2"))
  have session : AtKey valid (fr σ0 "idHN") .session (R[34].conclusions[0].args[19].inst σ0) :=
    Held.session valid network (pair (fr σ0 "Nonce1") (fr σ0 "Nonce2"))
  have encryption : AtKey valid (fr σ0 "idHN") .encryption (R[34].conclusions[0].args[20].inst σ0) :=
    Held.traffic valid session (pair (lit "0x00") (lit "confidential_algorithm"))
  have integrity : AtKey valid (fr σ0 "idHN") .integrity (R[34].conclusions[0].args[21].inst σ0) :=
    Held.traffic valid session (pair (lit "0x01") (lit "integrity_algorithm"))
  exact ⟨master,identifier,network,session,encryption,integrity⟩

include valid in
theorem homeEnd {i0 σ0} (f0 : Execution.Fired T ex i0 R[38] σ0) :
    AtKey valid (fr σ0 "idHN") .master (v σ0 "CP_PRUK") ∧
    AtKey valid (fr σ0 "idHN") .identifier (v σ0 "CP_PRUKID") ∧
    AtKey valid (fr σ0 "idHN") .network (v σ0 "K_NRprose") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[38].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[30],R[30].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨oldmaster,oldidentifier,oldnetwork⟩ := home valid f1
  have master : AtKey valid (fr σ0 "idHN") .master (v σ0 "CP_PRUK") := transportKey oldmaster (Option.some.inj (col a1 0)) (Option.some.inj (col a1 14))
  have identifier : AtKey valid (fr σ0 "idHN") .identifier (v σ0 "CP_PRUKID") := transportKey oldidentifier (Option.some.inj (col a1 0)) (Option.some.inj (col a1 13))
  have network : AtKey valid (fr σ0 "idHN") .network (v σ0 "K_NRprose") := transportKey oldnetwork (Option.some.inj (col a1 0)) (Option.some.inj (col a1 15))
  exact ⟨master,identifier,network⟩

include valid in
theorem handEnd {i0 σ0} (f0 : Execution.Fired T ex i0 R[36] σ0) :
    AtKey valid (fr σ0 "idHN") .master (v σ0 "CP_PRUK") ∧
    AtKey valid (fr σ0 "idHN") .identifier (v σ0 "CP_PRUKID") ∧
    AtKey valid (fr σ0 "idHN") .network (v σ0 "K_NRprose") ∧
    AtKey valid (fr σ0 "idHN") .session (v σ0 "K_relay_sess") ∧
    AtKey valid (fr σ0 "idHN") .encryption (v σ0 "K_relay_enc") ∧
    AtKey valid (fr σ0 "idHN") .integrity (v σ0 "K_relay_int") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[36].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[34],R[34].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨oldmaster,oldidentifier,oldnetwork,oldsession,oldencryption,oldintegrity⟩ := handTraffic valid f1
  have master : AtKey valid (fr σ0 "idHN") .master (v σ0 "CP_PRUK") := transportKey oldmaster (Option.some.inj (col a1 4)) (Option.some.inj (col a1 16))
  have identifier : AtKey valid (fr σ0 "idHN") .identifier (v σ0 "CP_PRUKID") := transportKey oldidentifier (Option.some.inj (col a1 4)) (Option.some.inj (col a1 17))
  have network : AtKey valid (fr σ0 "idHN") .network (v σ0 "K_NRprose") := transportKey oldnetwork (Option.some.inj (col a1 4)) (Option.some.inj (col a1 18))
  have session : AtKey valid (fr σ0 "idHN") .session (v σ0 "K_relay_sess") := transportKey oldsession (Option.some.inj (col a1 4)) (Option.some.inj (col a1 19))
  have encryption : AtKey valid (fr σ0 "idHN") .encryption (v σ0 "K_relay_enc") := transportKey oldencryption (Option.some.inj (col a1 4)) (Option.some.inj (col a1 20))
  have integrity : AtKey valid (fr σ0 "idHN") .integrity (v σ0 "K_relay_int") := transportKey oldintegrity (Option.some.inj (col a1 4)) (Option.some.inj (col a1 21))
  exact ⟨master,identifier,network,session,encryption,integrity⟩

end CP_5G_Prose_authentication_protocol.LocalKeySchedule
