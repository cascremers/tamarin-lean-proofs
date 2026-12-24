import External._5g_eap_tls.pk_ausf_source.SessionKeyOrigin

namespace «5G_EAP_TLS».AusfAgreement
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev label (k : M) := pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "Kseaf") k))
private abbrev digest (m : M) : M := .app "hash" [m]
private abbrev mac (k : M) := digest (digest (pair k (lit "SEAF")))
private abbrev wireTag : Tag := ⟨3,[.left],"seaf_key_confirm"⟩
private def tags : List Tag := [⟨2,[.left],"AUSF"⟩,⟨2,[.right,.left],"SEAF"⟩,⟨2,[.right,.right,.left],"Kseaf"⟩]

private theorem capture {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {au sn key : M} {t}
    (seen : ex.trace.actionOccursAt (row "CommitConf" [cls au,cls sn,cls (label key)]) t) :
    ∃ i σ, Execution.Fired T ex i R[32] σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (v σ "idAUSF") = cls au ∧
      cls (v σ "idSN") = cls sn ∧ cls (v σ "Kseaf") = cls key := by
  obtain ⟨ep,he,σ,i,fire,time,args⟩ := Execution.firedTagged valid signature seen tags (by
    intro tag mem
    simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [Tag.holds,label,field,fstPair,sndPair,lit,PubConst.const])
  change ep ∈ [(R[32],R[32].actions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have data : cls (label (v σ "Kseaf")) = cls (label key) := Option.some.inj (col args 2)
  exact ⟨i,σ,fire,time,Option.some.inj (col args 0),Option.some.inj (col args 1),(parts (parts (parts data).2).2).2⟩

private theorem hashInj {x y : M} (h : cls (digest x) = cls (digest y)) (bx : x.Built T.sig) (by' : y.Built T.sig) :
    cls x = cls y := TamarinDyLean.free_application_argument sessionSig (f := "hash") (xs := [x]) (ys := [y])
      (by decide) (by decide : T.sig.hasSym "hash" 1 = true) (by decide : T.sig.hasSym "hash" 1 = true) h 0 rfl rfl bx by'

private theorem signedKey {ex : Exe} {i j r r' σ τ} (f : Execution.Fired T ex i r σ) (g : Execution.Fired T ex j r' τ)
    (same : cls (mac (v σ "Kseaf")) = cls (mac (v τ "Kseaf"))) : cls (v σ "Kseaf") = cls (v τ "Kseaf") := by
  let body : TheoryTerm := .app "pair" [.var ⟨"Kseaf",.msg⟩,.pub "SEAF"]
  let inner : TheoryTerm := .app "hash" [body]
  have first := hashInj same (T.built_term (by intro h; contradiction) f.sorted inner (by decide))
    (T.built_term (by intro h; contradiction) g.sorted inner (by decide))
  exact (parts (hashInj first (T.built_term (by intro h; contradiction) f.sorted body (by decide))
    (T.built_term (by intro h; contradiction) g.sorted body (by decide)))).1

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
private theorem keySource {i σ} (finish : Execution.Fired T ex i R[32] σ) :
    ∃ s : Schedule, cls s.key = cls (v σ "Kseaf") := by
  obtain ⟨ep,he,τ,j,_,send,eq⟩ := finish.origin valid R[32].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[28],R[28].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨s,hs⟩ := schedule valid send
  exact ⟨s,hs.trans (Option.some.inj (col (congrArg (fun f : GFact FV PV E => f.args) eq) 14))⟩

include valid in
private theorem running {i σ} (finish : Execution.Fired T ex i R[32] σ) :
    ∃ j, j < i ∧ ex.trace.actionOccursAt (row "Running" [cls (v σ "idSN"),cls (v σ "idAUSF"),cls (label (v σ "Kseaf"))]) ((j+1 : Nat) : Rat) := by
  obtain ⟨ep,he,τ,j,lt1,send,args⟩ := sessionTransmission valid finish R[32].premises[1] (List.getElem_mem ..) rfl
    [wireTag] (by
      intro tag member
      obtain rfl := List.mem_singleton.mp member
      change some (field [.left] (cls (pair (lit "seaf_key_confirm") (mac (v σ "Kseaf"))))) = some (cls (lit "seaf_key_confirm"))
      simp [field,fstPair])
  change ep ∈ [(R[31],R[31].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have tag : cls (pair (lit "seaf_key_confirm") (mac (v τ "Kseaf"))) = cls (pair (lit "seaf_key_confirm") (mac (v σ "Kseaf"))) := Option.some.inj (col args 3)
  have key := signedKey send finish (parts tag).2
  obtain ⟨ep,he,ρ,k,lt2,accept,eq⟩ := send.origin valid R[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[29],R[29].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have fields := congrArg (fun f : GFact FV PV E => f.args) eq
  have sn : cls (v ρ "idSN") = cls (v σ "idSN") := (Option.some.inj (col fields 1)).trans (Option.some.inj (col args 1))
  have au : cls (v ρ "idAUSF") = cls (v σ "idAUSF") := (Option.some.inj (col fields 4)).trans (Option.some.inj (col args 2))
  have ks : cls (v ρ "Kseaf") = cls (v σ "Kseaf") := (Option.some.inj (col fields 12)).trans key
  have data : cls (label (v ρ "Kseaf")) = cls (label (v σ "Kseaf")) := pairClassCong rfl (pairClassCong rfl (pairClassCong rfl ks))
  refine ⟨k,by omega,?_⟩
  rw [← sn,← au,← data]
  exact (accept.firingAt valid).action R[29].actions[7] (List.getElem_mem ..)

include valid in
theorem agreement {au sn key : M} {t} (seen : ex.trace.actionOccursAt (row "CommitConf" [cls au,cls sn,cls (label key)]) t) :
    (∃ u, ex.trace.actionOccursAt (row "Running" [cls sn,cls au,cls (label key)]) u ∧ u < t) ∧
      ∀ a b u, ex.trace.actionOccursAt (row "CommitConf" [cls a,cls b,cls (label key)]) u → u = t := by
  obtain ⟨i,σ,finish,rfl,auEq,snEq,keyEq⟩ := capture valid seen
  obtain ⟨j,lt,run⟩ := running valid finish
  obtain ⟨s,hs⟩ := keySource valid finish
  constructor
  · have data : cls (label (v σ "Kseaf")) = cls (label key) := pairClassCong rfl (pairClassCong rfl (pairClassCong rfl keyEq))
    rw [snEq,auEq,data] at run
    exact ⟨((j+1 : Nat) : Rat),run,by exact_mod_cast Nat.add_lt_add_right lt 1⟩
  · intro a b u other
    obtain ⟨j,τ,next,rfl,_,_,eq⟩ := capture valid other
    have single : LinearStages.Single ex "St_5_AUSF" (At 14 (cls s.key)) := by
      apply LinearStages.transfer valid (authState valid s)
      intro ep he k ρ fire hit
      change ep ∈ [(R[28],R[28].conclusions[0])] at he
      obtain rfl := List.mem_singleton.mp he
      have seed := sessionField (s := s) (T.built_term (by intro h; contradiction) fire.sorted
        (.app "pair" [.var ⟨"Ksession",.msg⟩,.var ⟨"idSN",.msg⟩]) (by decide)) (Option.some.inj hit)
      exact ⟨by decide,R[28].premises[0],List.getElem_mem ..,rfl,rfl,congrArg some seed⟩
    have time := LinearStages.unique single next finish (p := R[32].premises[0]) (q := R[32].premises[0])
      (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl rfl rfl (congrArg some (eq.trans (hs.trans keyEq).symm)) (congrArg some hs.symm)
    exact congrArg (fun n : Nat => ((n+1 : Nat) : Rat)) time

end «5G_EAP_TLS».AusfAgreement
