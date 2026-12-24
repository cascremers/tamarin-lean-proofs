import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2HomeKeys
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2SeafSecrecyProofs

namespace «5G_n2_handover».Subscriber
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence SealedExposure Seaf
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private theorem sigOK : TamarinDyLean.SigOK T.sig := TamarinDyLean.SigOK.of_fragment
  SeafModel.bytes_disjoint SeafModel.confluent (TamarinDyLean.parts_of_report SeafModel.fragment).1
private theorem packets : PacketLaws E := by
  refine ⟨⟨by decide +kernel,by decide +kernel,?_⟩,?_⟩
  · intro a b h
    exact String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective sigOK (by decide)
      (a := .pub a.toUTF8) (b := .pub b.toUTF8) rfl rfl h))
  · intro s t x
    exact TamarinDyLean.public_ne_free_app sigOK (by decide) s.toUTF8
      (by decide : TamarinDyLean.freeSym T.sig "pair" = true) [.pub t.toUTF8,x] (by decide : T.sig.hasSym "pair" 2 = true)

private def policy : PacketPolicy := ⟨
[("HSS",[0,1]),
  ("In",[0]),
  ("Intermediate_key",[3]),
  ("K",[0]),
  ("Ltk_sym",[2]),
  ("N2",[0,1]),
  ("NG_RAN",[0]),
  ("Out",[0]),
  ("PDU_Session",[0]),
  ("Sec",[0,3]),
  ("Session_key",[2]),
  ("SndS",[0,3]),
  ("St_1_CN",[3,5]),
  ("St_1_SRAN",[0,2,3]),
  ("St_1_UE",[1,10]),
  ("St_2_SRAN",[2]),
  ("St_2_UE",[1,10]),
  ("St_3_CN",[5]),
  ("St_3_UE",[1,10]),
  ("St_4_TRAN",[0]),
  ("St_4_UE",[1,10]),
  ("St_4a_UE",[1,10]),
  ("St_4b_UE",[1,10]),
  ("St_5_UE",[1,5]),
  ("UE",[1])],[],0,fun _ => []⟩
private abbrev nonce := var "R"
private abbrev concealed : List TheoryTerm := [.app "pair" [.var supi,.var nonce],.var ⟨"pk_HN",.msg⟩]
private def extra (r : Rule) : SealedExposure.Atom → Bool
  | .variable v => Execution.otherAllocation R[7] supi r v || (r.name == R[11].name && v == supi)
  | .box f xs => r.name == R[33].name && (f,xs) == ("aenc",concealed)
private theorem checked : rules.all (SealedExposure.check .asymmetric policy extra) = true := by decide +kernel

abbrev Released (ex : Exe) (x : Seaf.M) :=
  ∃ t, ex.trace.actionOccursAt (row "Rev" [cls x,cls (tag "SUPI" x)]) t
abbrev HomeCompromise (ex : Exe) (target : Seaf.Q) := ∃ k : Seaf.M, k.Built T.sig ∧
  ∃ t, ex.trace.actionOccursAt (row "SendSUCI" [target,cls k]) t ∧ RevHN ex k
private abbrev SentTo (ex : Exe) (target k : Seaf.Q) := ∃ i σ,
  Execution.Fired T ex i R[33] σ ∧ cls (σ supi) = target ∧ cls (pk (σ sk)) = k
private noncomputable def observer (ex : Exe) (target : Seaf.Q) : Observer E := by
  classical
  exact ⟨.asymmetric,fun k => decide (SentTo ex target k),fun n => decide (cls (.fresh n) = target),
    SealedExposure.respects (by decide +kernel) _ _ _⟩

private theorem freshClear {ex : Exe} {target : Seaf.Q} {i r σ} (fire : Execution.Fired T ex i r σ)
    (v : Var) (sort : v.sort = .fresh) (dis : cls (σ v) ≠ target) : (observer ex target).term (σ v) = clear := by
  classical
  have dom := fire.sorted v
  rw [sort] at dom
  obtain ⟨n,value⟩ := dom
  rw [value] at dis ⊢
  funext p
  exact decide_eq_false dis

/-- An adversary premise cannot contain the subscriber identity unless it was
revealed directly or a home-network key used to conceal that identity was revealed. -/
theorem privateInput {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {j ρ}
    (issued : Execution.Fired T ex j R[7] ρ) (direct : ¬ Released ex (ρ supi))
    (home : ¬ HomeCompromise ex (cls (ρ supi))) {i r σ} (fire : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (persist : Bool)
    (input : p.inst E σ = ⟨"K",persist,[cls (ρ supi)]⟩) : False := by
  classical
  let target := cls (ρ supi)
  let O := observer ex target
  have safe := SealedExposure.premise valid O policy packets extra
    (fun _ m => List.all_eq_true.mp checked _ m) (by
      intro i s τ step member a allow
      have independent (v : Var) (other : Execution.otherAllocation R[7] supi s v = true) : O.term (τ v) = clear :=
        freshClear step v (Execution.otherAllocation_fresh other)
          (step.otherAllocation_ne issued valid clean (by rfl) (slot := 0) rfl member other)
      cases a with
      | «variable» v =>
        simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allow
        rcases allow with other | ⟨label,rfl⟩
        · exact independent v other
        · have found : s ∈ rules.filter (fun r => r.name == R[11].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr label⟩
          change s ∈ [R[11]] at found
          obtain rfl := List.mem_singleton.mp found
          apply freshClear step supi rfl
          intro same
          have seen := (step.firingAt valid).action R[11].actions[0] (List.getElem_mem ..)
          change ex.trace.actionOccursAt (row "Rev" [cls (τ supi),cls (tag "SUPI" (τ supi))]) _ at seen
          have tagged : cls (tag "SUPI" (τ supi)) = cls (tag "SUPI" (ρ supi)) := pairClassCong rfl same
          rw [same,tagged] at seen
          exact direct ⟨_,seen⟩
      | box f xs =>
        simp only [extra,Bool.and_eq_true,beq_iff_eq] at allow
        obtain ⟨label,eq⟩ := allow
        cases eq
        have found : s ∈ rules.filter (fun r => r.name == R[33].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr label⟩
        change s ∈ [R[33]] at found
        obtain rfl := List.mem_singleton.mp found
        by_cases same : cls (τ supi) = target
        · apply sealProtected O
          exact decide_eq_true ⟨i,τ,step,same,(recipient valid step).2.symm⟩
        · apply sealClear O
          let body : TheoryTerm := .app "pair" [.var supi,.var nonce]
          change O.term (body.inst τ) = clear
          rw [← SealedExposure.sound]
          change branch (O.term (τ supi)) (O.term (τ nonce)) = clear
          rw [show O.term (τ supi) = clear from freshClear step supi rfl same,independent nonce (by decide +kernel),branch_clear]) (by
      intro i s τ step k persistent used
      change decide (SentTo ex target (MsgE.applySym "pk" [cls (k.inst τ)])) = false
      apply decide_eq_false
      rintro ⟨u,η,sent,same,packed⟩
      obtain ⟨⟨j,δ,setup,eq⟩,_⟩ := recipient valid sent
      have eqKey : cls (η sk) = cls (k.inst τ) := SignatureOccurrence.publicKey_injective (by decide +kernel)
        (packed.trans (show cls (pk (k.inst τ)) = MsgE.applySym "pk" [cls (k.inst τ)] from Msg.cls_app ..).symm)
      have quiet : ¬ RevHN ex (δ sk) := by
        rintro ⟨x,built,t,seen⟩
        have tagged : cls (tag "SK_HN" (δ sk)) = cls (tag "SK_HN" (η sk)) := pairClassCong rfl eq
        have action := (sent.firingAt valid).action R[33].actions[0] (List.getElem_mem ..)
        change ex.trace.actionOccursAt (row "SendSUCI" [cls (η supi),cls (η sk)]) _ at action
        exact home ⟨η sk,T.built_term (by intro h; contradiction) sent.sorted (.var sk) rfl,_,same ▸ action,
          x,built,t,tagged ▸ seen⟩
      apply privateKeyUnavailable valid setup quiet step ⟨"K",persistent,[k]⟩ used persistent
      change (⟨"K",persistent,[cls (k.inst τ)]⟩ : GFact FV PV E) = _
      rw [← eqKey,← eq]) fire p mem
  rw [input] at safe
  have clearAt := safe.fields target (List.mem_singleton_self _)
  obtain ⟨n,value⟩ := issued.sorted supi
  have bit := congrFun clearAt []
  change (observer ex (cls (ρ supi))).term (ρ supi) [] = false at bit
  rw [value] at bit
  change decide (cls (.fresh n) = cls (.fresh n)) = false at bit
  simp at bit

end «5G_n2_handover».Subscriber
