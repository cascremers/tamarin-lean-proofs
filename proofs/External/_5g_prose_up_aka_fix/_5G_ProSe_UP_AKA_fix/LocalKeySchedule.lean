import External.Shared.ProSeAKA.KeyMaterial

namespace UP_5G_Prose_authentication_protocol.LocalKeySchedule
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.up
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem home {i0 σ0} (f0 : Execution.Fired T ex i0 R[21] σ0) :
    AtKey valid (fr σ0 "idHN") .master (R[21].conclusions[0].args[14].inst σ0) ∧
    AtKey valid (fr σ0 "idHN") .network (R[21].actions[7].args[2].inst σ0) := by
  have record := homeRecord (m := m) valid f0
  have master : AtKey valid (fr σ0 "idHN") .master (R[21].conclusions[0].args[14].inst σ0) :=
    handsetMaster valid record (fr σ0 "RAND") (pair (fr σ0 "RAND") (pair (fr σ0 "supi") (fr σ0 "idHN"))) (lit "") (lit "")
  have network : AtKey valid (fr σ0 "idHN") .network (R[21].actions[7].args[2].inst σ0) :=
    Held.network valid master (pair (fr σ0 "RSC") (pair (v σ0 "Nonce1") (fr σ0 "Nonce2")))
  exact ⟨master,network⟩

include valid in
theorem hand {i0 σ0} (f0 : Execution.Fired T ex i0 R[24] σ0) :
    AtKey valid (fr σ0 "idHN") .master (R[24].conclusions[0].args[16].inst σ0) ∧
    AtKey valid (fr σ0 "idHN") .network (R[24].conclusions[0].args[18].inst σ0) ∧
    AtKey valid (fr σ0 "idHN") .session (R[24].conclusions[0].args[20].inst σ0) ∧
    AtKey valid (fr σ0 "idHN") .encryption (R[24].conclusions[0].args[21].inst σ0) ∧
    AtKey valid (fr σ0 "idHN") .integrity (R[24].conclusions[0].args[22].inst σ0) := by
  have record := clientRecord (m := m) valid f0
  have master : AtKey valid (fr σ0 "idHN") .master (R[24].conclusions[0].args[16].inst σ0) :=
    handsetMaster valid record (v σ0 "RAND") (pair (v σ0 "RAND") (pair (fr σ0 "supi") (fr σ0 "idHN"))) (lit "") (lit "")
  have network : AtKey valid (fr σ0 "idHN") .network (R[24].conclusions[0].args[18].inst σ0) :=
    Held.network valid master (pair (fr σ0 "RSC") (pair (v σ0 "Nonce1") (fr σ0 "Nonce2")))
  have session : AtKey valid (fr σ0 "idHN") .session (R[24].conclusions[0].args[20].inst σ0) :=
    Held.session valid network (pair (v σ0 "Nonce1") (fr σ0 "Nonce2"))
  have encryption : AtKey valid (fr σ0 "idHN") .encryption (R[24].conclusions[0].args[21].inst σ0) :=
    Held.traffic valid session (pair (lit "0x00") (lit "confidential_algorithm"))
  have integrity : AtKey valid (fr σ0 "idHN") .integrity (R[24].conclusions[0].args[22].inst σ0) :=
    Held.traffic valid session (pair (lit "0x01") (lit "integrity_algorithm"))
  exact ⟨master,network,session,encryption,integrity⟩

include valid in
theorem handEnd {i0 σ0} (f0 : Execution.Fired T ex i0 R[26] σ0) :
    AtKey valid (fr σ0 "idHN") .master (v σ0 "UP_PRUK") ∧
    AtKey valid (fr σ0 "idHN") .network (v σ0 "K_NRp") ∧
    AtKey valid (fr σ0 "idHN") .session (v σ0 "K_relay_sess") ∧
    AtKey valid (fr σ0 "idHN") .encryption (v σ0 "K_relay_enc") ∧
    AtKey valid (fr σ0 "idHN") .integrity (v σ0 "K_relay_int") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨oldmaster,oldnetwork,oldsession,oldencryption,oldintegrity⟩ := hand valid f1
  have master : AtKey valid (fr σ0 "idHN") .master (v σ0 "UP_PRUK") := transportKey oldmaster (Option.some.inj (col a1 4)) (Option.some.inj (col a1 16))
  have network : AtKey valid (fr σ0 "idHN") .network (v σ0 "K_NRp") := transportKey oldnetwork (Option.some.inj (col a1 4)) (Option.some.inj (col a1 18))
  have session : AtKey valid (fr σ0 "idHN") .session (v σ0 "K_relay_sess") := transportKey oldsession (Option.some.inj (col a1 4)) (Option.some.inj (col a1 20))
  have encryption : AtKey valid (fr σ0 "idHN") .encryption (v σ0 "K_relay_enc") := transportKey oldencryption (Option.some.inj (col a1 4)) (Option.some.inj (col a1 21))
  have integrity : AtKey valid (fr σ0 "idHN") .integrity (v σ0 "K_relay_int") := transportKey oldintegrity (Option.some.inj (col a1 4)) (Option.some.inj (col a1 22))
  exact ⟨master,network,session,encryption,integrity⟩

end UP_5G_Prose_authentication_protocol.LocalKeySchedule
