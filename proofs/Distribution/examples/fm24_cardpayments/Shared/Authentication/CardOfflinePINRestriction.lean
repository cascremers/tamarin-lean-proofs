import Distribution.examples.fm24_cardpayments.Shared.Terminal.CardTerminalResponseHistory

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def cvmStates := ["Terminal_Processed_CVM_C8","Terminal_Sent_Transaction_to_Issuer_C8",
  "Terminal_Requested_Online_Authz_C8"]
private def compatibleCID (p : GFact FV PV E) := p.name ∈ cvmStates →
  ¬ (p.args[6]? = some (cls (lit "OnlinePIN")) ∧ p.args[7]? = some (cls (lit "TC")))

private theorem cvmStep {ex i r σ} (_ : Fire ex i r σ) (mem : r ∈ allRules ++ [freshRule])
    (pre : ∀ p ∈ r.premises, compatibleCID (p.inst E σ))
    (p : Fact TheoryTerm) (hm : p ∈ r.conclusions ++ r.actions) : compatibleCID (p.inst E σ) := by
  intro hn
  have main : (r,p) ∈ deep.namedOutputs cvmStates := List.mem_flatMap.mpr ⟨r,mem,List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨hm,List.contains_iff_mem.mpr hn⟩,rfl⟩⟩
  change (r,p) ∈ [(R[28],R[28].conclusions[0]),(R[29],R[29].conclusions[0]),
    (R[30],R[30].conclusions[0]),(R[31],R[31].conclusions[0])] at main
  simp only [List.mem_cons,List.not_mem_nil,or_false] at main
  rcases main with h|h|h|h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · exact fun h => publicApart "NoCVM".toUTF8 "OnlinePIN".toUTF8 (by decide +kernel) (Option.some.inj h.1)
  · exact fun h => publicApart "ARQC".toUTF8 "TC".toUTF8 (by decide +kernel) (Option.some.inj h.2)
  · exact fun h => publicApart "ODCVM".toUTF8 "OnlinePIN".toUTF8 (by decide +kernel) (Option.some.inj h.1)
  · exact pre R[31].premises[0] (.head _) (by change "Terminal_Processed_CVM_C8" ∈ cvmStates; decide +kernel)

def offlineRules := (allRules ++ [freshRule]).filter (·.name == "Terminal_Commits_TC_C8")
private def offlinePINPremise (p : Fact TheoryTerm) := cvmStates.contains p.name &&
  p.args[6]? == some (.pub "OnlinePIN") && p.args[7]? == some (.pub "TC")

/-- The selected model either has no offline commit rule or its offline rule
requires an OnlinePIN transaction bearing a TC cryptogram. -/
def offlineNeedsPIN := offlineRules.all fun r => r.premises.any offlinePINPremise

theorem offlineImpossible {ex i r σ} (valid : Valid ex) (check : offlineNeedsPIN = true)
    (member : r ∈ offlineRules) (f : Fire ex i r σ) : False := by
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp check r member)
  simp only [offlinePINPremise,Bool.and_eq_true_iff,List.contains_iff_mem,beq_iff_eq] at h
  have impossible := Execution.Fired.premise_invariant valid compatibleCID (fun fire => cvmStep fire) f p hp h.1.1
  apply impossible
  constructor
  · change (p.args.map (fun x => cls (x.inst σ)))[6]? = _
    rw [List.getElem?_map,h.1.2]; rfl
  · change (p.args.map (fun x => cls (x.inst σ)))[7]? = _
    rw [List.getElem?_map,h.2]; rfl

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
