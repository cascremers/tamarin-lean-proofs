import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2KeyOrigins

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber Exposure ConstructorOccurrence
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev patternK : Pattern := "KDF"
theorem modelLaws (guard : Guard E) : (model patternK guard).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | funext p; exact (Bool.or_assoc ..).symm | funext p; exact Bool.or_comm ..

theorem fieldsK {a b c d : M} (eq : cls (kd a b) = cls (kd c d)) : cls a = cls c ∧ cls b = cls d := by
  have xs := application_fields patternK [a,b] [c,d] (modelLaws _) eq
  exact ⟨(List.cons.inj xs).1,(List.cons.inj (List.cons.inj xs).2).1⟩

theorem markedPairFields (left right : M) {x a b : M}
    (eq : cls x = cls (kd a b)) (hit : ((model patternK (exactArgs [cls left,cls right])).eval x).2 ≠ clear) :
    cls a = cls left ∧ cls b = cls right := by
  classical
  have image := congrArg Prod.snd ((model patternK (exactArgs [cls left,cls right])).sound (modelLaws _) (Msg.cls_eq_iff.mp eq))
  rw [image,observedApplication patternK (exactArgs [cls left,cls right]) [a,b] rfl] at hit
  have same : [cls a,cls b] = [cls left,cls right] := by
    apply Classical.byContradiction
    intro absent
    apply hit
    funext p
    exact decide_eq_false absent
  exact ⟨(List.cons.inj same).1,(List.cons.inj (List.cons.inj same).2).1⟩

theorem freshNotLiteral {r i σ ex} (fire : Execution.Fired T ex i r σ) (v s : String) :
    cls (σ (var v)) ≠ cls (lit s) := by
  obtain ⟨n,value⟩ := fire.sorted (var v)
  rw [value]
  exact TamarinDyLean.fresh_ne_public signatureOK _ _
theorem kdNotFresh {r i σ ex} (fire : Execution.Fired T ex i r σ) (v : String) (a b : Seaf.M) :
    cls (kd a b) ≠ cls (σ (var v)) := by
  obtain ⟨n,value⟩ := fire.sorted (var v)
  rw [value]
  exact Ne.symm (TamarinDyLean.fresh_ne_constructor signatureOK _ (f := "KDF") (by decide +kernel) [a,b]
    (by change T.sig.hasSym "KDF" 2 = true; decide +kernel))
theorem kdNotLiteral (a b : Seaf.M) (s : String) : cls (kd a b) ≠ cls (lit s) :=
  Ne.symm (TamarinDyLean.public_ne_constructor signatureOK _ (f := "KDF") (by decide +kernel) [a,b]
    (by change T.sig.hasSym "KDF" 2 = true; decide +kernel))
theorem distinctTags {s t : String} (different : s.toUTF8 ≠ t.toUTF8) : cls (lit s) ≠ cls (lit t) :=
  fun eq => different (Term.pub.inj (TamarinDyLean.freeMessage_injective signatureOK (by decide) rfl rfl eq))

def Mode.left {ex : Exe} (m : Mode) (e : Basis ex) := match m with | .keep => e.subst key | .change => e.base
def Mode.right {ex : Exe} (m : Mode) (e : Basis ex) := match m with | .keep => e.subst supi | .change => rekey
theorem Mode.shape {ex : Exe} (m : Mode) (e : Basis ex) :
    m.value e.base = kd (m.left e) (m.right e) := by cases m <;> rfl
noncomputable abbrev guard {ex} (m : Mode) (e : Basis ex) := exactArgs [cls (m.left e),cls (m.right e)]

theorem decode {ex : Exe} {m n : Mode} {a b : Basis ex} (eq : cls (m.value a.base) = cls (n.value b.base)) :
    m = n ∧ cls (a.subst key) = cls (b.subst key) ∧ cls (a.subst supi) = cls (b.subst supi) := by
  cases m <;> cases n
  · exact ⟨rfl,fieldsK eq⟩
  · exact (freshNotLiteral a.made "SUPI" "0x01" (fieldsK eq).2).elim
  · exact (freshNotLiteral b.made "SUPI" "0x01" (fieldsK eq).2.symm).elim
  · exact ⟨rfl,fieldsK (fieldsK eq).1⟩

abbrev Disclosure (ex : Exe) (owner : Seaf.Q) (label : String) (x : Seaf.M) :=
  ∃ t, ex.trace.actionOccursAt (row "Rev" [owner,cls (tag label x)]) t
abbrev Quiet {ex : Exe} (m : Mode) (e : Basis ex) := ¬ Disclosure ex (cls (e.subst supi)) "K_AMF" (m.value e.base)
abbrev sessionSources := [(R[8],R[8].conclusions[1]),(R[8],R[8].conclusions[2]),
  (R[17],R[17].conclusions[2]),(R[18],R[18].conclusions[3]),(R[18],R[18].conclusions[4]),
  (R[44],R[44].conclusions[1]),(R[44],R[44].conclusions[2])]

/-- Every stored AMF credential specifies the subscriber whose base key
was derived at setup or reset, including a credential created by rekeying. -/
theorem revealSource {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[13] σ) : ∃ (e : Basis ex) (m : Mode),
    cls (e.subst supi) = cls (σ supi) ∧ cls (m.value e.base) = cls (amf σ) := by
  obtain ⟨ep,found,τ,j,_,step,eq⟩ := fire.origin valid R[13].premises[0] (List.getElem_mem ..)
  change ep ∈ sessionSources at found
  simp only [sessionSources,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
  all_goals first
    | exact False.elim ((by decide : "K_gNB".toUTF8 ≠ "K_AMF".toUTF8) (tagParts (s := "K_gNB") (t := "K_AMF") (Option.some.inj (col 2))).1)
    | exact ⟨⟨.initial,τ,j,step⟩,.keep,Option.some.inj (col 0),(tagParts (s := "K_AMF") (t := "K_AMF") (Option.some.inj (col 2))).2⟩
    | exact ⟨⟨.reset,τ,j,step⟩,.keep,Option.some.inj (col 0),(tagParts (s := "K_AMF") (t := "K_AMF") (Option.some.inj (col 2))).2⟩
    | skip
  obtain ⟨base,fields⟩ := coreStart valid .change step
  exact ⟨base,.change,fields.subscriber.trans (Option.some.inj (col 0)),
    (kCong fields.amf rfl).trans (tagParts (s := "K_AMF") (t := "K_AMF") (Option.some.inj (col 2))).2⟩

theorem revealClear {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (e : Basis ex) (m : Mode) (quiet : Quiet m e) {i σ} (step : Execution.Fired T ex i R[13] σ) :
    ((model patternK (guard m e)).eval (amf σ)).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨b,n,owner,eq⟩ := revealSource valid step
  rw [n.shape b] at eq
  have parts := markedPairFields (m.left e) (m.right e) eq.symm hit
  have same := kCong parts.1 parts.2
  rw [← n.shape b,← m.shape e] at same
  have id := (decode same).2.2
  have seen := (step.firingAt valid).action R[13].actions[0] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Rev" [cls (σ supi),cls (tag "K_AMF" (amf σ))]) _ at seen
  have tagEq : cls (tag "K_AMF" (amf σ)) = cls (tag "K_AMF" (m.value e.base)) := by
    rw [← n.shape b] at eq
    exact pairClassCong rfl (eq.symm.trans same)
  rw [← owner,id,tagEq] at seen
  exact quiet ⟨_,seen⟩

end «5G_n2_handover».Amf
