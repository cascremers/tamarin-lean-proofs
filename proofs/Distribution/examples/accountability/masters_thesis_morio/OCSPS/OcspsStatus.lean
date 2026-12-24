import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OcspsLookup

namespace OCSPS.Accountability
open Tamarin.Semantics ConstructorOccurrence CausalPredecessor
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev Write (ex : Exe) (n : Nat) (c s : C) (t : Rat) := ∃ i σ, Fire ex i (ruleAt n) σ ∧ t = tick i ∧
  Q (certificate (P σ "x.2")) = c ∧ Q (lit (if n = 49 then "good" else "revoked")) = s

theorem originOfStatus {ex c s t} (ctx : Context ex) (ins : Seen ex "Insert" [Q (entry c),s] t) :
    Write ex 49 (Q c) s t ∨ Write ex 69 (Q c) s t := by
  obtain ⟨ep,found,τ,u,made,atTime,same⟩ := Execution.fired_of_action (T := deep) ctx.valid ins
  change ep ∈ [(ruleAt 7,act0 7),(ruleAt 48,act0 48),(ruleAt 49,act0 49),(ruleAt 69,act0 69),(ruleAt 77,act0 77),(ruleAt 88,act0 88)] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have raw : field 0 _ = Q (entry c) := congrArg (field 0) same
  all_goals try exact (different (pairParts raw).1 (some (.inl "roles".toUTF8)) (some (.inl "cert_status".toUTF8)) rfl rfl (by decide)).elim
  all_goals try exact (different raw (some (.inl "time".toUTF8)) (some (.inr "pair")) rfl rfl (by decide)).elim
  · exact .inl ⟨u,τ,made,atTime,(pairParts raw).2,congrArg (field 1) same⟩
  · exact .inr ⟨u,τ,made,atTime,(pairParts raw).2,congrArg (field 1) same⟩

theorem status {ex i σ} (ctx : Context ex) (fire : Fire ex i (ruleAt 15) σ) :
    ∃ t, t < tick i ∧ (Write ex 49 (Q (V σ "cert.1")) (Q (V σ "status.1")) t ∨
      Write ex 69 (Q (V σ "cert.1")) (Q (V σ "status.1")) t) ∧
      ∀ (u : Rat) (z : M), z.Built deep.sig → Seen ex "Insert" [Q (entry (V σ "cert.1")),Q z] u → u ≤ t ∨ tick i < u := by
  have built (j : Nat) (hj : j < 2) : ((TArg 15 j).inst σ).Built deep.sig := by
    apply deep.built_term (by intro h; contradiction) fire.sorted
    match j,hj with | 0,_ | 1,_ => decide +kernel
  obtain ⟨t,lt,ins,last⟩ := lookup ctx (entry (V σ "cert.1")) (V σ "status.1") (built 0 (by decide)) (built 1 (by decide)) (tick i)
    ((fire.firingAt ctx.valid).action (act0 15) (.head _))
  exact ⟨t,lt,originOfStatus ctx ins,last⟩

theorem statusLiteral {ex i σ} (ctx : Context ex) (fire : Fire ex i (ruleAt 15) σ) :
    ∃ s : String, Q (V σ "status.1") = Q (lit s) := by
  obtain ⟨_,_,write,_⟩ := status ctx fire
  rcases write with ⟨_,_,_,_,_,eq⟩|⟨_,_,_,_,_,eq⟩
  · exact ⟨"good",eq.symm⟩
  · exact ⟨"revoked",eq.symm⟩

theorem cleanLiteral {ex i σ} (s : Pattern) (which : s = keyMark ∨ s = sigMark) (g : Guard E) (ctx : Context ex)
    (fire : Fire ex i (ruleAt 15) σ) :
    value s g σ (.variable (mv "status.1")) = Exposure.clear := by
  obtain ⟨name,eq⟩ := statusLiteral ctx fire
  exact congrArg Prod.snd ((model s g).sound (laws s which g) (Msg.cls_eq_iff.mp eq))

end
end OCSPS.Accountability
