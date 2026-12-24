import External.Shared.ProSeAKA.IssuedIdentifier
import External.Shared.ProSeAKA.TrafficOrigins
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.IdentifierAuthentication
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.RelaySession

namespace UP_5G_Prose_authentication_protocol.IdentifierOrigins
open Tamarin.Semantics CorpusLarge.Prose Derivation
abbrev m := Variant.up
abbrev R := m.theory.rules
abbrev E := m.equations
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)

abbrev Issued (ex : m.Exe) (home id : m.Q) := ∃ j τ, Execution.Fired m.theory ex j R[21] τ ∧
  m.cls (fr τ "idHN") = home ∧ m.cls (v τ "UP_PRUKID") = id

include valid in
theorem serving (clean : NoChannelLeak m ex) {i σ} (recv : Execution.Fired m.theory ex i R[22] σ) :
    Issued ex (m.cls (v σ "idHN")) (m.cls (v σ "UP_PRUKID")) := by
  obtain ⟨ep,he,τ,j,_,send,args⟩ := Path.sessionTransmission valid clean recv R[22].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse" (RelaySession.content R[22].premises[1] σ) rfl
  change ep ∈ [(R[21],R[21].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨j,τ,send,Option.some.inj (col args 1),(AgreementEvents.parts m (AgreementEvents.parts m (AgreementEvents.parts m (AgreementEvents.parts m (Option.some.inj (col args 3))).2).2).2).1⟩

include valid in
theorem relay (clean : NoChannelLeak m ex) {i0 σ0} (f0 : Execution.Fired m.theory ex i0 R[25] σ0) :
    Issued ex (m.cls (v σ0 "idHN")) (m.cls (v σ0 "UP_PRUKID")) := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[25].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨_,ρ,_,sent,home,args⟩ := RelaySession.serving valid clean f1
  obtain ⟨j,τ,issued,network,identifier⟩ := serving valid clean sent
  exact ⟨j,τ,issued,network.trans (home.trans (Option.some.inj (col a1 5))),
    identifier.trans ((AgreementEvents.parts m (AgreementEvents.parts m (AgreementEvents.parts m (AgreementEvents.parts m (Option.some.inj (col args 3))).2).2).2).1.trans (Option.some.inj (col a1 15)))⟩

include valid in
theorem remote {i0 σ0} (f0 : Execution.Fired m.theory ex i0 R[26] σ0) (quiet : QuietHome m ex (m.cls (fr σ0 "idHN"))) :
    Issued ex (m.cls (fr σ0 "idHN")) (m.cls (v σ0 "UP_PRUKID")) := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  have home : m.cls (fr σ1 "idHN") = m.cls (fr σ0 "idHN") := Option.some.inj (col a1 4)
  obtain ⟨j,τ,_,issued,id,identifier⟩ := IdentifierAuthentication.sender valid f1 (quiet (clientRecord (m := m) valid f1) home)
  exact ⟨j,τ,issued,id.home.trans home,identifier.trans (Option.some.inj (col a1 17))⟩

include valid in
theorem privateAt {x : M} {home t} (channel : NoChannelLeak m ex) (quiet : QuietHome m ex home)
    (bound : Issued ex home (m.cls x)) (known : ex.trace.actionOccursAt (row "K" [m.cls x]) t) : False := by
  obtain ⟨_,τ,issued,homeEq,idEq⟩ := bound
  rw [← idEq] at known
  exact PrivateIdentifiers.issuedPrivate valid issued (quiet (homeRecord (m := m) valid issued) homeEq) channel known

end UP_5G_Prose_authentication_protocol.IdentifierOrigins
