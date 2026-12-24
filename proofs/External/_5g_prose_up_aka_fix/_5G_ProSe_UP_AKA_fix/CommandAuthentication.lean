import External.Shared.ProSeAKA.TrafficOrigins
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.LocalKeySchedule

namespace UP_5G_Prose_authentication_protocol.CommandAuthentication
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation ConstructorOccurrence Exposure
abbrev m := Variant.up
abbrev T := m.theory
abbrev R := T.rules
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
/-- Each accepted secure-mode command was authenticated by an earlier relay. -/
theorem sender {i σ} (recv : Execution.Fired T ex i R[24] σ) (clean : NoChannelLeak m ex)
    (hidden : QuietHome m ex (m.cls (fr σ "idHN"))) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[23] τ ∧
      (argumentList "KDF" R[23].conclusions[1].args[0]).map (fun t => m.cls (t.inst τ)) =
      (argumentList "KDF" R[24].premises[3].args[0]).map (fun t => m.cls (t.inst σ)) := by
  classical
  let input := R[24].premises[3].args[0]
  let xs := argumentList "KDF" input
  let want := xs.map fun t => m.cls (t.inst σ)
  let law := cryptoLaws m "KDF" (by decide) (exactArgs want)
  have dirty := dirtyAt law (columns m) (σ := σ) (p := R[24].premises[3]) (t := input)
    (by decide +kernel) (args := xs) (by decide +kernel) (decide_eq_true rfl)
  have held := (LocalKeySchedule.hand valid recv).2.2.2.2
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := trafficOrigin valid clean hidden held "KDF" want rfl law recv R[24].premises[3] (List.getElem_mem ..) dirty
  change ep ∈ [(R[23],.application (argumentList "KDF" R[23].conclusions[1].args[0]))] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨j,τ,lt,made,arguments_of_hit hit⟩

end UP_5G_Prose_authentication_protocol.CommandAuthentication
