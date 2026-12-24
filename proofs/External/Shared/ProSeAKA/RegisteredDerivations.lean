import External.Shared.ProSeAKA.TrafficKeys
import External.Shared.ProSeAKA.SubscriberDisclosure

namespace CorpusLarge.Prose.Derivation
open Tamarin.Semantics ConstructorOccurrence
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)

/-- The home network and the value are quotient classes because they are
carried by local states and the authenticated network channel. -/
def Held (stage : Stage) (home key : m.Q) : Prop :=
  ∃ σ, ∃ reg : Record m ex σ, m.cls (fr σ "idHN") = home ∧
    ∀ (clean : NoChannelLeak m ex) (quiet : Uncompromised m ex σ),
      bit ((Context.mk valid σ reg quiet).layer clean stage) key = true

theorem handsetMaster {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    {σ} (reg : Record m ex σ) (nonce info sub last : M) :
    Held valid .master (m.cls (fr σ "idHN"))
      (m.cls (match m with | .cp => cpMaster (fr σ "k") nonce info sub last | .up => upMaster (fr σ "k") nonce info)) := by
  refine ⟨σ,reg,rfl,?_⟩
  intro clean quiet
  let C : Context m ex := ⟨valid,σ,reg,quiet⟩
  cases m with
  | cp => exact C.controlMaster clean nonce info sub last
  | up => exact C.userMaster clean nonce info

theorem Held.network {home} {k : M} (h : Held valid .master home (m.cls k)) (data : M) :
    Held valid .network home (m.cls (deriveKey k data)) := by
  obtain ⟨σ,reg,eq,src⟩ := h
  refine ⟨σ,reg,eq,?_⟩
  intro clean quiet
  let C : Context m ex := ⟨valid,σ,reg,quiet⟩
  exact C.networkMarked clean (src clean quiet) data

theorem Held.session {home} {k : M} (h : Held valid .network home (m.cls k)) (data : M) :
    Held valid .session home (m.cls (deriveKey k data)) := by
  obtain ⟨σ,reg,eq,src⟩ := h
  refine ⟨σ,reg,eq,?_⟩
  intro clean quiet
  let C : Context m ex := ⟨valid,σ,reg,quiet⟩
  exact C.sessionMarked clean (src clean quiet) data

theorem Held.traffic {home} {k : M} (h : Held valid .session home (m.cls k)) (data : M) :
    Held valid .traffic home (m.cls (deriveKey k data)) := by
  obtain ⟨σ,reg,eq,src⟩ := h
  refine ⟨σ,reg,eq,?_⟩
  intro clean quiet
  let C : Context m ex := ⟨valid,σ,reg,quiet⟩
  exact C.trafficMarked clean (src clean quiet) data

theorem Held.private {stage home} {x : M} (h : Held valid stage home (m.cls x)) (clean : NoChannelLeak m ex)
    {t u} (honest : ex.trace.actionOccursAt (row "Honest" [home]) t)
    (safe : ¬ AgreementEvents.Compromised m ex t) (known : ex.trace.actionOccursAt (row "K" [m.cls x]) u) : False := by
  obtain ⟨σ,reg,eq,source⟩ := h
  rw [← eq] at honest
  let q := homeQuiet valid reg honest safe
  let C : Context m ex := ⟨valid,σ,reg,q⟩
  exact C.privateAt clean stage (source clean q) known

end CorpusLarge.Prose.Derivation
