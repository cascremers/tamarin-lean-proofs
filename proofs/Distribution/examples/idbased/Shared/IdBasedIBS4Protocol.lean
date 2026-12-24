import Distribution.examples.idbased.Shared.IdBasedIBS4Preservation
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace BP_IBS_4.Signature
open Tamarin.Semantics Exposure
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
noncomputable section

theorem protectedSign {c : Context} {i σ} (f : Fire c.ex i R[4] σ) :
    danger c.w (cls (F σ "IBMasterPrivateKey")) = true := by
  classical
  have b := freshBits c.valid f "IBMasterPrivateKey" c.id c.msg (.head _)
  unfold danger
  rw [b]
  exact @decide_eq_true _ (Classical.propDecidable _) (.head _)

theorem publicAuth {c : Context} {i σ} (f : Fire c.ex i R[3] σ) :
    Safe c.w (cls (F σ "IBMasterPrivateKey")) := by
  classical
  have b := freshBits c.valid f "IBMasterPrivateKey" c.id c.msg (.head _)
  unfold Safe
  rw [b]
  apply (flagSafe _).mpr
  apply @decide_eq_false _ (Classical.propDecidable _)
  intro act
  have eq := List.mem_singleton.mp act
  exact separation c.w (List.cons.inj (congrArg Fact.args eq.symm)).1

theorem protocol {c : Context} {r : Rule} (hr : r ∈ R.take 10) : Preserves c r := by
  classical
  intro i σ fire pre p hm
  change r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9]] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := pre R[0].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    have key := h0.1.2.2
    have unseen : cls (V σ "A") ≠ c.id := by
      intro hit
      have seen := (fire.firingAt c.valid).action _ (.head _)
      change c.ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "ID_SIGN"),cls (V σ "A")]⟩ _ at seen
      rw [hit] at seen
      exact c.hiddenUser _ seen
    change (bits c.w (cls (V σ "Sign_sk"))).1 = clear
    change (bits c.w (cls (V σ "Sign_sk"))).1 = flag (idFlag (cls (V σ "A")) c.id) at key
    rw [key]
    exact (flagSafe _).mpr (decide_eq_false unseen)
  · have h0 := pre R[1].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact h0.2
  · have h0 := pre R[2].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    have publicKey := h0
    by_cases sig : cls (V σ "PKG") = cls (lit "SIGN")
    · have h := (fire.firingAt c.valid).action _ (.head _)
      change c.ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "PKG"),cls (V σ "PKG")]⟩ _ at h
      rw [sig] at h
      exact (c.hiddenMaster _ h).elim
    · exact publicKey.1 sig
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    · exact ⟨fun _ => publicAuth fire,fun eq => (separation c.w eq).elim⟩
    · exact (normalPair c.w _ _).mpr ⟨rfl,rfl⟩
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    · exact ⟨fun eq => (eq rfl).elim,fun _ => protectedSign fire⟩
    · exact (normalPair c.w _ _).mpr ⟨rfl,rfl⟩
  · have h0 := pre R[5].premises[0] (.head _)
    have h1 := pre R[5].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    obtain ⟨_,pubId⟩ := fire.sorted ⟨"A",.pub⟩
    have idSafe : Safe c.w (cls (P σ "A")) := by unfold P; rw [pubId]; rfl
    have skSafe := h0.1 (separation c.w)
    have pkHint := h1.2 rfl
    refine ⟨⟨idSafe,pkHint,?_⟩,privateSafe _ _ _ skSafe⟩
    change flag (decide (((model c.w).eval (P σ "A")).1 = c.id) &&
      danger c.w (cls (V σ "Sign_IBMasterPrivateKey"))) = _
    change danger c.w (cls (V σ "Sign_IBMasterPrivateKey")) = true at pkHint
    rw [payload,pkHint,Bool.and_true]; rfl
  · have h0 := pre R[6].premises[0] (.head _)
    have h1 := pre R[6].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    · exact (normalPair c.w _ _).mpr ⟨rfl,h1.1.1⟩
    · exact h1.1
  · have h0 := pre R[7].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    · apply (normalPair c.w _ _).mpr
      exact ⟨h0.1.1,(normalPair c.w _ _).mpr ⟨rfl,honestSignature h0.1.2.2 (c.noR fire)⟩⟩
    · exact h0.1.2.1
  · have h0 := pre R[8].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact honestSignature h0.2.2 (c.noI fire)
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
  
theorem preserves (c : Context) {r} (mem : r ∈ R ++ [freshRule]) : Preserves c r := by
  rcases List.mem_append.mp mem with a | b
  · rw [← List.take_append_drop 10 R] at a
    rcases List.mem_append.mp a with left | right
    · exact protocol (c := c) left
    · exact deduce (c := c) (List.mem_append_left _ right)
  · exact deduce (List.mem_append_right _ b)

end
end BP_IBS_4.Signature
