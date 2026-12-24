/-
  Design document §16, step 4 (D51 batch): the lemma `nonce_secret_initiator` of
  `manual/code/ChannelExample_conf.spthy` (a confidential channel, which the attacker may also
  write to), proven with Bob DyLean's methodology. Nothing is ever sent, so the facts need
  no invariant; the initiator's nonce is secret. (The other two lemmas are false; the replay
  refutes them.)
-/
import Distribution.manual.code.ChannelExample_conf.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin

namespace ChannelExample_conf

#tamarin_proof_traces

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

instance factInv : FactInv Fact where
  inv _ _ := True
  inv_later := fun _ _ _ _ _ => trivial

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret_I n => n.Invariant tr ∧ n.label tr = Label.secret
    | _ => True

#tamarin_proof_invariant

/-- A rule without outputs and without `Secret_I`, whose facts need no invariant. -/
theorem trivial_ok (r : Rule Fact Action) (hout : ∀ σ fr, r.outs σ fr = [])
    (hact : ∀ σ fr n, Action.Secret_I n ∉ r.actions σ fr) :
    RuleInv r (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨?_, fun _ _ _ _ => ⟨fun _ _ => trivial, by simp [hout]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  cases a with
  | Secret_I n => exact absurd ha (hact σ fr n)
  | _ => trivial⟩

theorem i1_ok : RuleInv I_1 (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  have hn := hfr 0 (by decide)
  refine ⟨?_, fun _ _ _ _ => ⟨fun _ _ => trivial, by simp [I_1]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [I_1, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · trivial
  · exact ⟨hn.1, hn.2.1⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, trivial_ok _ (fun _ _ => rfl) (by simp [ChanOut_C])⟩
  · exact ⟨_, trivial_ok _ (fun _ _ => rfl) (by simp [ChanIn_C])⟩
  · exact ⟨_, trivial_ok _ (fun _ _ => rfl) (by simp [ChanIn_CAdv])⟩
  · exact ⟨_, i1_ok⟩
  · exact ⟨_, trivial_ok _ (fun _ _ => rfl) (by simp [R_1])⟩

/-- **`nonce_secret_initiator`**, proven with Bob DyLean's methodology. -/
theorem nonce_secret_initiator_proof : nonce_secret_initiator := by
  intro tr h _ _ n i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨hni, hnl⟩ : _ ∧ _ := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  exact not_K_of_secret hinv hni hnl hj

end ChannelExample_conf
