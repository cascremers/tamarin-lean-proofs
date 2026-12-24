import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4KeyIndices

namespace BP_IBS_4.Signature.Exponent
open Tamarin.Semantics
noncomputable section

theorem separateWeight {ex : Exe} {tag : Nat} (valid : Valid ex) (own : Ephemeral ex tag)
    {i r σ} (f : Fire ex i r σ) (s : String) (used : ⟨"Fr",false,[cls (F σ s)]⟩ ∈ (r.inst E σ).premises)
    (diff : r.actions.length ≠ own.rule.actions.length) : weight tag (cls (F σ s)) = 0 := by
  obtain ⟨x,hx⟩ := f.sorted ⟨s,.fresh⟩
  change F σ s = .fresh x at hx
  rw [hx] at used ⊢
  rw [weightFresh,if_neg]
  rintro rfl
  have eq := freshIndex valid f own.fired used own.used
  subst i
  have size := congrArg (fun gr : GroundRuleInstance FV PV E => gr.actions.length) (f.same.symm.trans own.fired.same)
  exact diff (by simpa only [Rule.inst,List.length_map] using size)

theorem masterWeight {ex : Exe} {tag : Nat} (valid : Valid ex) (own : Ephemeral ex tag)
    {m : C} (master : Master ex m) : weight tag m = 0 := by
  obtain ⟨i,σ,f,rfl⟩ := master
  exact ((foreignFresh valid own f "IBMasterPrivateKey" (.head _) (by decide)) []).1

/-- A second initiator committing on an honest pair of shares must have consumed
the same linear initiator state. Mark its exponent and compare index zero on
both keys. A network input cannot contribute a negative marked index. -/
theorem uniqueInitiatorKey {ex : Exe} (valid : Valid ex) {i j k σ τ ρ}
    (init : Fire ex i R[8] σ) (resp : Fire ex j R[7] τ) (other : Fire ex k R[8] ρ)
    (reply : cls (share (F τ "b")) = cls (V σ "resp_share"))
    (same : cls (kI σ) = cls (kI ρ)) : i = k := by
  classical
  by_cases eq : cls (F σ "a") = cls (F ρ "a")
  · exact uniqueI valid init other eq
  obtain ⟨l,υ,start,exponent⟩ := stateStart valid other
  obtain ⟨tag,h⟩ := start.sorted ⟨"a",.fresh⟩
  change F υ "a" = .fresh tag at h
  rw [h] at exponent
  let own : Ephemeral ex tag := ⟨l,R[6],υ,start,by rw [← h]; exact .head _,Or.inl rfl⟩
  have oldA : weight tag (cls (F σ "a")) = 0 := by
    obtain ⟨x,hx⟩ := init.sorted ⟨"a",.fresh⟩
    change F σ "a" = .fresh x at hx
    rw [hx,weightFresh,if_neg]
    rintro rfl
    exact eq ((congrArg cls hx).trans exponent)
  have oldB : weight tag (cls (F τ "b")) = 0 :=
    separateWeight valid own resp "b" (.tail _ (.head _)) (by change 7 ≠ 2; decide)
  have newA : weight tag (cls (F ρ "a")) = 1 := by rw [← exponent,weightFresh,if_pos rfl]
  obtain ⟨m,master,pk⟩ := authorityOfI valid init
  obtain ⟨n,master',pk'⟩ := authorityOfI valid other
  have m0 := masterWeight valid own master
  have n0 := masterWeight valid own master'
  unfold kI at same
  rw [keyClass,keyClass,pk,pk',← reply] at same
  have shareEq : cls (share (F τ "b")) = pmQ (cls (F τ "b")) base := (binaryClass _ _ _).symm
  rw [shareEq] at same
  have positive : supports tag (derived (cls (F σ "a")) (pmQ m base) (pmQ (cls (F τ "b")) base)) 0 :=
    (keyIndex ..).mpr ⟨0,(supportedShare ..).mpr oldB.symm,by rw [oldA,m0]; decide⟩
  rw [same] at positive
  obtain ⟨v,hv,idx⟩ := (keyIndex ..).mp positive
  have bad := (replyClean valid own other []).2 v (by omega)
  exact False.elim ((by decide : true ≠ false) (hv.symm.trans bad))

end
end BP_IBS_4.Signature.Exponent
