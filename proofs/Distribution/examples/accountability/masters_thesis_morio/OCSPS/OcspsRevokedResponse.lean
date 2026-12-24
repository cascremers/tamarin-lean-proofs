import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OcspsRevocationOrder

namespace OCSPS.Accountability
open Tamarin.Semantics CausalPredecessor
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem clockAfterChange {ex i j k σ τ ρ} (ctx : Context ex)
    (changed : Fire ex i (ruleAt 77) σ) (revealed : Fire ex j (ruleAt 70) τ)
    (clock : Fire ex k (ruleAt 88) ρ) (latest : tick i ≤ tick k) :
    ∃ t, tick j < t ∧ Seen ex "Time" [Q (F ρ "t.5")] t := by
  obtain ⟨h,π,prior,writer,_⟩ := LocalStateHistory.earlier 68 77 [] ctx.valid changed (.head _) (by decide +kernel)
  obtain ⟨v,χ,_,time,carry⟩ := LocalStateHistory.earlier 87 88 [mv "lock.2",fv "t.5"] ctx.valid clock (.head _) (by decide +kernel)
  obtain ⟨u,η,started,reader,shared⟩ := LocalStateHistory.earlier 84 87 [mv "lock.2"] ctx.valid time (.head _) (by decide +kernel)
  have before : h < u := by
    by_cases earlier : u < h
    · obtain ⟨t,done_,lt⟩ := lockBetween ctx 2 1 reader writer earlier
      have fixKey : Q (V η "lock.2") = Q (V ρ "lock.2") := (shared _ (.head _)).trans (carry _ (.head _))
      have interval := clockWriteBeforeUnlock ctx clock done_ fixKey
      exact (Std.not_lt_of_ge latest (Std.lt_trans interval (Std.lt_trans lt (tick_lt prior)))).elim
    · have diff := distinctActions 68 84 writer reader (by decide)
      omega
  obtain ⟨t,done_,lt⟩ := lockBetween ctx 1 2 writer reader before
  refine ⟨tick v,Std.lt_trans (revealBeforeUnlock ctx revealed done_) (Std.lt_trans lt (tick_lt started)),?_⟩
  rw [← show Q (F χ "t.5") = Q (F ρ "t.5") from carry _ (.tail _ (.head _))]
  exact (time.firingAt ctx.valid).action (act0 87) (.head _)

theorem observedAfterChange {ex i j k σ τ ρ} (ctx : Context ex)
    (read : Fire ex i (ruleAt 13) σ) (change : Fire ex j (ruleAt 77) τ) (revealed : Fire ex k (ruleAt 70) ρ)
    (before : tick j < tick i) : ∃ t, tick k < t ∧ Seen ex "Time" [Q (F σ "t.1")] t := by
  obtain ⟨s,_,write,last⟩ := readClock ctx read
  have built : (F τ "t.4").Built deep.sig := deep.built_term (by intro h; contradiction) change.sorted (TArg 77 1) (by decide +kernel)
  rcases last (tick j) (F τ "t.4") built ((change.firingAt ctx.valid).action (act0 77) (.head _)) with latest|after
  · rcases write with ⟨v,χ,rfl,writer,stamp⟩|⟨v,χ,rfl,clock,stamp⟩
    · obtain ⟨u,η,_,time,carry⟩ := LocalStateHistory.earlier 76 77 [fv "t.4"] ctx.valid writer (.head _) (by decide +kernel)
      obtain ⟨a,π,leaked,other,_⟩ := LocalStateHistory.earlier 70 76 [] ctx.valid time (.head _) (by decide +kernel)
      obtain rfl := sameReveal ctx other revealed
      refine ⟨tick u,tick_lt leaked,?_⟩
      rw [← (show Q (F η "t.4") = Q (F σ "t.1") from (carry _ (.head _)).trans stamp)]
      exact (time.firingAt ctx.valid).action (act0 76) (.head _)
    · rw [← stamp]
      exact clockAfterChange ctx change revealed clock latest
  · exact (Std.not_lt_of_ge (Rat.le_of_lt before) after).elim

abbrev Evidence (ex : Exe) (cert stamp : C) := ∃ key : M, key.Built deep.sig ∧ ∃ a b c,
  Seen ex "Secret" [cert,Q key] a ∧ Seen ex "Revealed" [Q key] b ∧ Seen ex "Time" [stamp] c ∧ b < c

theorem evidenceOfRevoked {ex i σ} (ctx : Context ex) (read : Fire ex i (ruleAt 15) σ)
    (result : Q (V σ "status.1") = Q (lit "revoked")) : Evidence ex (Q (V σ "cert.1")) (Q (F σ "t.1")) := by
  obtain ⟨k,ρ,prior,change,cert⟩ := revocation ctx read result
  obtain ⟨j,τ,_,clock,stamp⟩ := LocalStateHistory.earlier 13 15 [fv "t.1"] ctx.valid read (.head _) (by decide +kernel)
  obtain ⟨w,χ,write,lt⟩ := changeBeforeRead ctx read clock change prior
  obtain ⟨b,η,_,leak,_⟩ := LocalStateHistory.earlier 70 77 [] ctx.valid write (.head _) (by decide +kernel)
  obtain ⟨v,π,_,other,carry⟩ := LocalStateHistory.earlier 69 70 [pv "x.2"] ctx.valid leak (.head _) (by decide +kernel)
  obtain rfl := sameControl 69 69 ctx change other (by decide +kernel) rfl (.head _) (.head _) rfl rfl rfl
  have eq : Q (P π "x.2") = Q (P ρ "x.2") := congrArg (fun g : GroundRuleInstance FV PV E =>
    field 1 (g.premises.getD 0 (row "" []))) (other.same.symm.trans change.same)
  obtain ⟨a,ψ,_,secret,owner⟩ := LocalStateHistory.earlier 50 69 [pv "x.2"] ctx.valid change (.head _) (by decide +kernel)
  have keyEq := (show Q (P ψ "x.2") = Q (P ρ "x.2") from owner _ (.head _)).trans (eq.symm.trans (carry _ (.head _)))
  obtain ⟨t,after,time⟩ := observedAfterChange ctx clock write leak lt
  have built : (sk (P η "x.2")).Built deep.sig := deep.built_term (by intro h; contradiction) leak.sorted (TArg 70 0) (by decide +kernel)
  refine ⟨_,built,tick a,tick b,t,?_,(leak.firingAt ctx.valid).action (act0 70) (.head _),?_,after⟩
  · rw [← ((certificateCong (owner _ (.head _))).trans cert),← unary "sk" keyEq]
    exact (secret.firingAt ctx.valid).action (act0 50) (.head _)
  · rw [← show Q (F τ "t.1") = Q (F σ "t.1") from stamp _ (.head _)]
    exact time

end
end OCSPS.Accountability
