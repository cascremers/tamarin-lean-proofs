import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnPreparationSubscriber

namespace «5G_xn_handover».KeySecurity
open Tamarin.Semantics GroundExecution ConstructorOccurrence
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private theorem parentCong {ex : Exe} (m : Handover) {a b : Epoch ex} (base : cls a.kamf = cls b.kamf) :
    cls (m.parent a) = cls (m.parent b) := by
  cases m
  · exact kCong base rfl
  · exact kCong base (kCong base rfl)

abbrev Compromised (ex : Exe) (time : Rat) := ∃ x : M, x.Built T.sig ∧ ∃ data : M, data.Built T.sig ∧ ∃ k,
  ex.trace.actionOccursAt (row "Rev" [cls x,cls data]) k ∧ ex.trace.actionOccursAt (row "Honest" [cls x]) time

/-- All three disclosures needed to break initial radio secrecy identify
the subscriber marked honest at the UE commitment. -/
theorem protectedForAgreement {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    {t : Rat} (quiet : ¬ Compromised ex t) (honest : ex.trace.actionOccursAt (row "Honest" [cls (e.subst supi)]) t) :
    Protected ex patternK (radioGuard e) (modelLaws _) network := by
  have ub := T.built_term (by intro h; contradiction) e.fired.sorted (.var supi) rfl
  have excluded (label : String) (key : M) (built : (tag label key).Built T.sig) : ¬ Rev ex (cls (e.subst supi)) label key := by
    rintro ⟨k,rev⟩
    exact quiet ⟨e.subst supi,ub,_,built,k,rev,honest⟩
  apply protectRadio valid e
  · exact excluded "K_gNB" _ (T.built_term (by intro h; contradiction) e.fired.sorted
      (.app "pair" [.pub "K_gNB",.app "KDF" [.app "KDF" [.var seed,.var supi],.pub "MAX_NAS_COUNT"]]) (by decide +kernel))
  · exact excluded "K_AMF" _ (T.built_term (by intro h; contradiction) e.fired.sorted
      (.app "pair" [.pub "K_AMF",.app "KDF" [.var seed,.var supi]]) (by decide +kernel))
  · exact blockSeed valid e (excluded "K_SEAF" _ (T.built_term (by intro h; contradiction) e.fired.sorted
      (.app "pair" [.pub "K_SEAF",.var seed]) (by decide +kernel)))

/-- A UE handover with a protected initial radio key and uncompromised Xn
endpoints has a target peer that reports the same subscriber and target key. -/
theorem authenticatedPeer {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (typed : θ.RespectsSorts T.sig) (l : Handover) {i σ}
    (used : Execution.Fired T ex i l.rule σ) (e : Epoch ex) (sub : cls (e.subst supi) = cls (σ supi))
    (radio : cls e.kgnb = cls (msg σ "K_gNB")) (parent : cls (l.parent e) = cls (l.old σ))
    (protectedKey : Protected ex patternK (radioGuard e) (modelLaws _) network)
    (targetQuiet : ¬ ChannelRelease ex (cls (σ target))) (sourceQuiet : ¬ ChannelRelease ex (cls (σ sran))) :
    ∃ τ j, Execution.Fired T ex j R[17] τ ∧ cls (τ target) = cls (σ target) ∧ cls (τ supi) = cls (σ supi) ∧
      cls (star τ) = cls (kd (l.old σ) (σ target)) := by
  obtain ⟨δ,v,sent,old,counter,dest⟩ := commandAuthenticated valid l used e radio.symm protectedKey
  obtain ⟨p⟩ := preparation valid sent
  obtain ⟨b,base,src,id,zero,start⟩ := servingSettings valid adm θ typed p.branch p.sent
  obtain ⟨a,ue,ueSrc,userZero⟩ := ueSettings valid l used
  have same := base.trans (p.old.trans old)
  have sender := p.source.symm.trans (src.symm.trans ((sameServing valid (same.trans (radio.trans ue.symm))).trans ueSrc))
  obtain ⟨τ,j,peer,node,key,session⟩ := preparationPeer valid p (dest.symm ▸ targetQuiet) (sender.symm ▸ sourceQuiet)
  have modes := sameMode p.branch.mode l zero userZero (p.counter.trans counter)
  have participant := preparationSubscriber valid b peer (id.trans session)
  have amf := (fieldsK same).1
  have basis := (fieldsK amf).2
  have left := start.symm
  rw [modes] at left
  exact ⟨τ,j,peer,node.trans dest,participant.symm.trans (basis.trans sub),
    key.symm.trans (kCong (left.trans ((parentCong l amf).trans parent)) (p.dest.trans dest))⟩

/-- The matching peer emits the concrete Running action in the UE's
agreement formula. The event is bound to the key computed by this UE. -/
theorem peerRunning {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (typed : θ.RespectsSorts T.sig) (l : Handover) {i σ}
    (used : Execution.Fired T ex i l.rule σ) (quiet : ¬ Compromised ex ((i+1 : Nat) : Rat)) :
    ∃ j, ex.trace.actionOccursAt (row "Running" [cls (σ target),cls (σ supi),
      cls (tag "UE" (tag "TRAN" (tag "K_gNB_star" (kd (l.old σ) (σ target)))))]) j := by
  obtain ⟨e,sub,_,base,parent⟩ := starStart valid l used
  obtain ⟨b,_,amf,radio⟩ := radioBasis valid l used
  have rad : cls e.kgnb = cls (msg σ "K_gNB") := (kCong (base.trans amf.symm) rfl).trans radio
  let honest := fun v : Var => ex.trace.actionOccursAt (row "Honest" [cls (σ v)]) ((i+1 : Nat) : Rat)
  have marks : honest supi ∧ honest target ∧ honest sran := by
    cases l
    · exact ⟨(used.firingAt valid).action R[20].actions[7] (List.getElem_mem ..),(used.firingAt valid).action R[20].actions[5] (List.getElem_mem ..),(used.firingAt valid).action R[20].actions[6] (List.getElem_mem ..)⟩
    · exact ⟨(used.firingAt valid).action R[21].actions[7] (List.getElem_mem ..),(used.firingAt valid).action R[21].actions[5] (List.getElem_mem ..),(used.firingAt valid).action R[21].actions[6] (List.getElem_mem ..)⟩
  have noChannel (v : Var) (built : (σ v).Built T.sig) (h : honest v) : ¬ ChannelRelease ex (cls (σ v)) := by
    rintro ⟨k,rev⟩
    exact quiet ⟨σ v,built,lit "secureChannel",.pub _,k,rev,h⟩
  obtain ⟨τ,j,peer,node,user,key⟩ := authenticatedPeer valid adm θ typed l used e sub rad parent
    (protectedForAgreement valid e quiet (sub.symm ▸ marks.1))
    (noChannel target (T.built_term (by intro h; contradiction) used.sorted (.var target) rfl) marks.2.1)
    (noChannel sran (T.built_term (by intro h; contradiction) used.sorted (.var sran) rfl) marks.2.2)
  have ev := (peer.firingAt valid).action R[17].actions[0] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Running" [cls (τ target),cls (τ supi),cls (tag "UE" (tag "TRAN" (tag "K_gNB_star" (star τ))))]) _ at ev
  have tagEq : cls (tag "UE" (tag "TRAN" (tag "K_gNB_star" (star τ)))) =
      cls (tag "UE" (tag "TRAN" (tag "K_gNB_star" (kd (l.old σ) (σ target))))) := pairClassCong rfl (pairClassCong rfl (pairClassCong rfl key))
  rw [node,user,tagEq] at ev
  exact ⟨_,ev⟩

end «5G_xn_handover».KeySecurity
