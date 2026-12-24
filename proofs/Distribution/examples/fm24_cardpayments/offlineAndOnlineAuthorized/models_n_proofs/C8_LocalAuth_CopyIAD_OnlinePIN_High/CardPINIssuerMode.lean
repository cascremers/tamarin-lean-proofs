import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_LocalAuth_CopyIAD_OnlinePIN_High.CardPINIssuerBase

namespace C8_LocalAuth_CopyIAD_OnlinePIN_High.IssuerSafety
open Tamarin.Semantics
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def modeFacts := ["Terminal_Processed_CVM_C8","Terminal_Sent_Transaction_to_Issuer_C8"]

/-- Once an online PIN is processed, its cryptogram type remains ARQC until commitment. -/
def pinMode (f : GFact FV PV E) := f.name ∈ modeFacts →
  f.args[6]? = some (cls (lit "OnlinePIN")) → f.args[7]? = some (cls (lit "ARQC"))

theorem pinModeStep {ex : Exe} {i r σ} (_ : Fire ex i r σ)
    (mem : r ∈ allRules ++ [freshRule]) (pre : ∀ p ∈ r.premises, pinMode (p.inst E σ))
    (p : Fact TheoryTerm) (hm : p ∈ r.conclusions ++ r.actions) : pinMode (p.inst E σ) := by
  intro hn pin
  have found : (r,p) ∈ deep.namedOutputs modeFacts := List.mem_flatMap.mpr ⟨r,mem,List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨hm,List.contains_iff_mem.mpr hn⟩,rfl⟩⟩
  change (r,p) ∈ [(R[28],R[28].conclusions[0]),(R[29],R[29].conclusions[0]),
    (R[30],R[30].conclusions[0]),(R[31],R[31].conclusions[0])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with h|h|h|h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · exact False.elim (publicApart "NoCVM".toUTF8 "OnlinePIN".toUTF8 (by decide +kernel) (Option.some.inj pin))
  · rfl
  · exact False.elim (publicApart "ODCVM".toUTF8 "OnlinePIN".toUTF8 (by decide +kernel) (Option.some.inj pin))
  · exact pre R[31].premises[0] (.head _) (by change "Terminal_Processed_CVM_C8" ∈ modeFacts; decide +kernel) pin

theorem pinOfflineSafe {ex : Exe} (valid : Valid ex) : OfflineSafe ex := by
  intro ep found i σ fire
  change ep ∈ [(allRules[33],allRules[33].actions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have mode := fire.premise_invariant valid pinMode pinModeStep allRules[33].premises[0] (.head _)
  have impossible : cls (lit "TC") = cls (lit "ARQC") :=
    Option.some.inj (mode (by change "Terminal_Sent_Transaction_to_Issuer_C8" ∈ modeFacts; decide +kernel) rfl)
  exact False.elim (publicApart _ _ (by decide +kernel) impossible)

end
end C8_LocalAuth_CopyIAD_OnlinePIN_High.IssuerSafety
