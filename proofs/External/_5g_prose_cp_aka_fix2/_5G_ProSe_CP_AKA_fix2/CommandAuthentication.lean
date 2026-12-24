import External.Shared.ProSeAKA.TrafficOrigins
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.LocalKeySchedule

namespace CP_5G_Prose_authentication_protocol.CommandAuthentication
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation ConstructorOccurrence Exposure
abbrev m := Variant.cp
abbrev T := m.theory
abbrev R := T.rules
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
/-- Each accepted secure-mode command was authenticated by an earlier relay. -/
theorem sender {i σ} (recv : Execution.Fired T ex i R[34] σ) (clean : NoChannelLeak m ex)
    (hidden : QuietHome m ex (m.cls (fr σ "idHN"))) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[32] τ ∧
      (argumentList "KDF" R[32].conclusions[1].args[0]).map (fun t => m.cls (t.inst τ)) =
      (argumentList "KDF" R[34].premises[1].args[0]).map (fun t => m.cls (t.inst σ)) := by
  classical
  let input := R[34].premises[1].args[0]
  let xs := argumentList "KDF" input
  let want := xs.map fun t => m.cls (t.inst σ)
  let law := cryptoLaws m "KDF" (by decide) (exactArgs want)
  have dirty := dirtyAt law (columns m) (σ := σ) (p := R[34].premises[1]) (t := input)
    (by decide +kernel) (args := xs) (by decide +kernel) (decide_eq_true rfl)
  have held := (LocalKeySchedule.handTraffic valid recv).2.2.2.2.2
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := trafficOrigin valid clean hidden held "KDF" want rfl law recv R[34].premises[1] (List.getElem_mem ..) dirty
  change ep ∈ [(R[32],.application (argumentList "KDF" R[32].conclusions[1].args[0]))] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨j,τ,lt,made,arguments_of_hit hit⟩

end CP_5G_Prose_authentication_protocol.CommandAuthentication
