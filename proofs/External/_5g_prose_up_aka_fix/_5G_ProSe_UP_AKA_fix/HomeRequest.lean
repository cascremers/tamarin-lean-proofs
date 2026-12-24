import External.Shared.ProSeAKA.SinglePacket
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.RelaySession

namespace UP_5G_Prose_authentication_protocol.HomeRequest
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.up
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (clean : NoChannelLeak m ex)

include valid clean in
theorem serving {i j σ τ} (one : Execution.Fired T ex i R[20] σ) (two : Execution.Fired T ex j R[20] τ)
    (key : m.cls (v σ "transactionid") = m.cls (v τ "transactionid")) : R[20].inst E σ = R[20].inst E τ := by
  have count := SinglePacket.receive valid clean .relay (m.cls (v σ "transactionid"))
  have same := LinearStages.unique count one two (p := R[20].premises[3]) (q := R[20].premises[3])
    (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl rfl rfl
    ⟨rfl,RelaySession.content R[20].premises[3] σ,rfl⟩
    ⟨congrArg some key.symm,RelaySession.content R[20].premises[3] τ,rfl⟩
  subst j
  exact one.same.symm.trans two.same

include valid clean in
theorem request {i j σ τ} (one : Execution.Fired T ex i R[21] σ) (two : Execution.Fired T ex j R[21] τ)
    (key : m.cls (fr σ "cid") = m.cls (fr τ "cid")) : R[21].inst E σ = R[21].inst E τ := by
  have count := SinglePacket.receive valid clean .home (m.cls (fr σ "cid"))
  have same := LinearStages.unique count one two (p := R[21].premises[1]) (q := R[21].premises[1])
    (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl rfl rfl
    ⟨rfl,RelaySession.content R[21].premises[1] σ,rfl⟩
    ⟨congrArg some key.symm,RelaySession.content R[21].premises[1] τ,rfl⟩
  subst j
  exact one.same.symm.trans two.same

end UP_5G_Prose_authentication_protocol.HomeRequest
