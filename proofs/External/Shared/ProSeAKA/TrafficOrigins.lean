import External.Shared.ProSeAKA.KeyMaterial

namespace CorpusLarge.Prose.Derivation
open Tamarin.Semantics ConstructorOccurrence Exposure

/-- Only registration keys for this home network must be undisclosed. -/
def QuietHome (m : Variant) (ex : m.Exe) (home : m.Q) :=
  ∀ {σ}, Record m ex σ → m.cls (fr σ "idHN") = home → Uncompromised m ex σ

theorem quietHome {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    {home t} (honest : ex.trace.actionOccursAt (row "Honest" [home]) t) (clean : ¬ AgreementEvents.Compromised m ex t) :
    QuietHome m ex home := fun reg eq => homeQuiet valid reg (eq ▸ honest) clean

def trafficCheck (m : Variant) := (policy m .traffic).checkTerm (observe "KDF") (checkedInputs (sessionCheck m) 0)
def trafficSources (m : Variant) (op : String) := (obligations (observe op) (columns m) (allRules m)).filter fun ep =>
  !(checkedInputs (trafficCheck m) 0 ep.1 ep.2)

theorem Context.trafficCheckEq {m : Variant} {ex : m.Exe} (C : Context m ex) (clean : NoChannelLeak m ex) :
    (C.traffic clean).check = trafficCheck m := by
  change (policy m .traffic).checkTerm _ (checkedInputs (C.session clean).check 0) = _
  rw [C.sessionCheckEq clean]
  rfl

theorem trafficOrigin {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    (clean : NoChannelLeak m ex) {home key} (hidden : QuietHome m ex home) (held : Held valid .traffic home key)
    (op : String) (want : List m.Q) (first : want[0]? = some key) (law : (model (observe op) (exactArgs want)).Respects m.equations)
    {i r σ} (fire : Execution.Fired m.theory ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (dirty : ¬ Clear (exactArgs want) law (columns m) (p.inst m.equations σ)) :
    ∃ ep ∈ trafficSources m op, ∃ τ j, j < i ∧ Execution.Fired m.theory ex j ep.1 τ ∧
        value (observe op) (exactArgs want) τ ep.2 ≠ clear := by
  obtain ⟨ρ,reg,eq,bound⟩ := held
  let C : Context m ex := ⟨valid,ρ,reg,hidden reg eq⟩
  let L := C.traffic clean
  have marked : guardedBy L.symbol L.guard L.laws 0 [] want = true := by
    unfold guardedBy
    rw [first]
    exact bound clean (hidden reg eq)
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := L.origin valid (observe op) (columns m) want law 0 [] marked fire p mem dirty
  change ep ∈ (obligations (observe op) (columns m) (allRules m)).filter (fun ep => !(checkedInputs (C.traffic clean).check 0 ep.1 ep.2)) at he
  rw [C.trafficCheckEq clean] at he
  exact ⟨ep,he,τ,j,lt,made,hit⟩

end CorpusLarge.Prose.Derivation
