import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.CardMasterKey
import TamarinDyLean.ProtocolProofs.ScheduledOrigins
namespace Visa_PinPlasticAppleSamsung.CardCryptograms
open Tamarin.Semantics GroundExecution CardAccounts CardMasterKey ConstructorOccurrence Exposure
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
def cipher : Pattern := { name := "aenc", retained := some (.arg 0), views := fun f => if f.text == "adec" then some (.project true (.arg 0)) else none }
def mac : Pattern := { name := "MAC" }
abbrev cols := columns []
def sources := (obligations mac cols rules).filter fun ep => !(checkedInputs (fromPremises cipher cols) 0 ep.1 ep.2)

theorem cipherLaws (guard : Guard E) : (model cipher guard).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl

theorem macLaws (guard : Guard E) : (model mac guard).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl

abbrev ks (a k : M) : M := .app "aenc" [a,k]

theorem sameMaster {a b k l} (eq : cls (ks a k) = cls (ks b l)) : cls k = cls l :=
  Option.some.inj (argCol (application_fields cipher [a,k] [b,l] (cipherLaws _) eq) 1)

noncomputable def master (k : CardAccounts.Q) : Guard E := by
  classical
  exact fun xs => decide (xs[1]? = some k)

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
private theorem shield {σ} (reg : Issued ex σ) (quiet : Quiet ex (cls (fr σ "Track2"))) :
    Protected ex cipher (master (cls (fr σ "KM"))) (cipherLaws _) cols := by
  classical
  apply protect valid
  intro ep he j τ fire
  change ep ∈ [(rules[47],.application [.var ⟨"x1",.msg⟩,.var ⟨"x2",.msg⟩])] at he
  obtain rfl := List.mem_singleton.mp he
  funext p
  apply decide_eq_false
  intro eq
  exact privateKey valid reg quiet fire rules[47].premises[1] (List.getElem_mem ..) rfl eq

include valid in
theorem origin {σ} (reg : Issued ex σ) (quiet : Quiet ex (cls (fr σ "Track2")))
    (atc k body : M) (key : cls k = cls (fr σ "KM")) {i r τ} (fire : Execution.Fired T ex i r τ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (dirty : ¬ Clear (exactArgs [cls (ks atc k),cls body]) (macLaws _) cols (p.inst E τ)) :
    ∃ ep ∈ sources, ∃ ρ j, j < i ∧ Execution.Fired T ex j ep.1 ρ ∧
      value mac (exactArgs [cls (ks atc k),cls body]) ρ ep.2 ≠ clear := by
  classical
  let L := baseLayer (shield valid reg quiet)
  apply L.origin valid mac cols _ (macLaws _) 0 [false] _ fire p mem dirty
  change ((model cipher (master (cls (fr σ "KM")))).eval (.app cipher.name [atc,k])).2 [false] = true
  rw [applicationMark]
  exact decide_eq_true (congrArg some key)

end Visa_PinPlasticAppleSamsung.CardCryptograms
