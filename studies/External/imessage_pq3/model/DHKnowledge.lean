import External.imessage_pq3.model.DHDisclosures
import External.imessage_pq3.model.RatchetDH
import External.imessage_pq3.model.RatchetDerivation

namespace iMessagePQ3.DHKnowledge
open Tamarin.Semantics GroundExecution SessionIndex Exposure DHProjection SignatureViews DHDisclosures PeerShares
open SessionEvents (T R Q row)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def cols : Columns := IdentityKeys.cols.filter (fun x => x.1 != "ECDHKey" && x.1 != "ECDHPreKey") ++ [("IdentityKey",[1])]
private noncomputable def chosen {ex} (a b : Issued ex) (n : Nat) : Bool := by
  classical
  exact decide (cls (.fresh n) = cls a.key ∨ cls (.fresh n) = cls b.key)

private def other (a b : Issuer) (r : Rule) : SealedExposure.Atom → Bool
  | .variable v => Execution.otherByActions a.rule ⟨a.secret,.fresh⟩ r v && Execution.otherByActions b.rule ⟨b.secret,.fresh⟩ r v
  | .box .. => false
private def sites (a b : Issuer) := (OpaqueFlow.exceptions RatchetDH.operations cols rules).filter fun (r,s) => !(other a b r s)

private theorem freshClear {ex} (a b : Issued ex) {m : M} (fresh : ∃ n, m = .fresh n) (unrelated : cls m ≠ cls a.key ∧ cls m ≠ cls b.key) :
    visible (RatchetDH.view (chosen a b) (cls m)) = clear := by
  classical
  obtain ⟨n,rfl⟩ := fresh
  have off : chosen a b n = false := decide_eq_false (fun h => h.elim unrelated.1 unrelated.2)
  change visible (DHObservation.atom (chosen a b n)) = clear
  rw [off]; rfl

private theorem released {ex} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a b : Issued ex) {m : M}
    (fresh : ∃ n, m = .fresh n) (ha : ¬ a.leaked) (hb : ¬ b.leaked)
    (leak : ∃ g : Issued ex, cls g.key = cls m ∧ g.leaked) : visible (RatchetDH.view (chosen a b) (cls m)) = clear := by
  obtain ⟨g,key,time,logged⟩ := leak
  apply freshClear a b fresh
  exact ⟨fun eq => ha ⟨time,g.same valid a (key.trans eq) ▸ logged⟩,
    fun eq => hb ⟨time,g.same valid b (key.trans eq) ▸ logged⟩⟩

private theorem freshShare {ex} (a b : Issued ex) {i r σ} (fire : Execution.Fired T ex i r σ) (v : String) :
    visible (RatchetDH.view (chosen a b) (cls (share (fr σ v)))) = clear := by
  obtain ⟨n,raw⟩ := (show ∃ n, fr σ v = .fresh n from fire.sorted ⟨v,.fresh⟩)
  rw [raw]
  exact RatchetDH.share (b := chosen a b n) rfl

abbrev PQ (ex : Exe) := ∃ t, ex.trace.actionOccursAt (row "PQAttack" []) t

private theorem noPostQuantum {ex} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[1] σ) (no : ¬ PQ ex) : False := by
  obtain ⟨ep,he,τ,j,_,start,_⟩ := fire.origin valid R[1].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[0],R[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact no ⟨_,(start.firingAt valid).action R[0].actions[0] (List.getElem_mem ..)⟩

private theorem checkedSites (a b : Issuer) : sites a b = [(sites .registration .registration)[0],(sites .registration .registration)[1],(sites .registration .registration)[2],(sites .registration .registration)[3],(sites .registration .registration)[4],(sites .registration .registration)[5],(sites .registration .registration)[6],(sites .registration .registration)[7],(sites .registration .registration)[8],(sites .registration .registration)[9],(sites .registration .registration)[10],(sites .registration .registration)[11]] := by
  rcases a with _ | (_ | _ | _) <;> rcases b with _ | (_ | _ | _) <;> rfl

private theorem safe {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a b : Issued ex)
    (noPQ : ¬ PQ ex) (ha : ¬ a.leaked) (hb : ¬ b.leaked)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    OpaqueFlow.Safe (RatchetDH.observer (chosen a b)) cols (p.inst E σ) := by
  let obs := RatchetDH.observer (chosen a b)
  apply fire.premiseBefore valid (cutoff := i) (OpaqueFlow.Safe obs cols) _ (Nat.le_refl _) p mem
  intro u r ρ _ current member pre
  apply OpaqueFlow.preserves (T := T) obs cols member current.sorted (fun x hx => by cases hx <;> rfl) pre
  intro s hs
  by_cases oth : other a.kind b.kind r s = true
  · cases s with
    | box => contradiction
    | «variable» v =>
      obtain ⟨u,vv⟩ := Bool.and_eq_true_iff.mp oth
      have sort : v.sort = .fresh := by
        simp only [Execution.otherByActions,Bool.and_eq_true,beq_iff_eq] at u
        exact u.1.1
      have typed := current.sorted v
      rw [sort] at typed
      exact freshClear a b typed ⟨a.other valid current member u,b.other valid current member vv⟩
  have he : (r,s) ∈ sites a.kind b.kind := List.mem_filter.mpr ⟨hs,by simp [oth]⟩
  rw [checkedSites] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  · exact (noPostQuantum valid current noPQ).elim
  · exact freshShare a b current "preKey"
  · exact released valid a b (current.sorted ⟨"preKey",.fresh⟩) ha hb (prekey valid current)
  · exact released valid a b (current.sorted ⟨"ecdhSk",.fresh⟩) ha hb (ephemeral valid current)
  · exact freshShare a b current "ecdhSk"
  · exact freshShare a b current "ecdhSk"
  · exact freshShare a b current "ecdhSk"
  · exact freshShare a b current "ecdhSk"
  · apply RatchetDH.publicPower (x := msg ρ "x1") (y := msg ρ "x2")
    · exact obs.input cols pre (.variable ⟨"x1",.msg⟩) (by decide +kernel)
    · exact obs.input cols pre (.variable ⟨"x2",.msg⟩) (by decide +kernel)
  · apply RatchetDH.publicMul (x := msg ρ "x1") (y := msg ρ "x2")
    · exact obs.input cols pre (.variable ⟨"x1",.msg⟩) (by decide +kernel)
    · exact obs.input cols pre (.variable ⟨"x2",.msg⟩) (by decide +kernel)
  · apply RatchetDH.publicInv (x := msg ρ "x1")
    exact obs.input cols pre (.variable ⟨"x1",.msg⟩) (by decide +kernel)
  · apply RatchetDH.defaultClear (x := msg ρ "x1") (y := msg ρ "x2")
    · exact obs.input cols pre (.variable ⟨"x1",.msg⟩) (by decide +kernel)
    · exact obs.input cols pre (.variable ⟨"x2",.msg⟩) (by decide +kernel)

theorem compromise {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a b : Issued ex)
    (use : RatchetDerivation.Input ex (cls (RatchetDH.dh (share a.key) b.key))) :
    PQ ex ∨ a.leaked ∨ b.leaked := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨i,σ,fire,key⟩ := use
  have pre (p : Fact TheoryTerm) (hp : p ∈ rules[40].premises) :=
    safe valid a b (fun h => no (.inl h)) (fun h => no (.inr (.inl h))) (fun h => no (.inr (.inr h))) fire p hp
  have clean : visible (RatchetDH.view (chosen a b) (cls (RatchetDH.dh (share a.key) b.key))) = clear := by
    rcases key with k | k <;> rw [← k]
    · exact pre rules[40].premises[0] (List.getElem_mem ..) _ (List.mem_singleton_self _)
    · exact pre rules[40].premises[1] (List.getElem_mem ..) _ (List.mem_singleton_self _)
  obtain ⟨n,rawA⟩ := (show ∃ n, a.key = .fresh n from a.fire.sorted ⟨a.kind.secret,.fresh⟩)
  obtain ⟨p,rawB⟩ := (show ∃ n, b.key = .fresh n from b.fire.sorted ⟨b.kind.secret,.fresh⟩)
  have pickA : chosen a b n = true := decide_eq_true (Or.inl (congrArg cls rawA.symm))
  have pickB : chosen a b p = true := decide_eq_true (Or.inr (congrArg cls rawB.symm))
  rw [rawA,rawB] at clean
  have bit := ((clear_iff _).mp clean []).2
  change (DHObservation.power (DHObservation.power DHObservation.publicName (DHObservation.atom (chosen a b n)))
    (DHObservation.atom (chosen a b p)) []).2 0 = false at bit
  rw [pickA,pickB] at bit
  exact Bool.noConfusion (show true = false from bit)

end iMessagePQ3.DHKnowledge
