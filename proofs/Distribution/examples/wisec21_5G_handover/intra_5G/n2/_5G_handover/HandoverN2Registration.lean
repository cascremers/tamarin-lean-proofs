import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2StarOrigins
import TamarinDyLean.ProtocolProofs.IndexedBudget

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber CausalPredecessor
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

abbrev agreement (a b k : String) (m : Seaf.M) := tag a (tag b (tag k m))
abbrev agreementCong (a b k : String) {x y : Seaf.M} (eq : cls x = cls y) :
    cls (agreement a b k x) = cls (agreement a b k y) := pairClassCong rfl (pairClassCong rfl (pairClassCong rfl eq))
abbrev coreAgreement := agreement "CN" "UE" "K_AMF"

def RegistrationRun (ex : Exe) (user core : Seaf.Q) (k : Seaf.M) := ∃ j,
  ex.trace.actionOccursAt (row "Running" [user,core,cls (coreAgreement k)]) j

private def views : List TermProjection :=
  ["St_2_UE","St_3_UE","St_4_UE","St_4a_UE","St_4b_UE"].map fun name => ⟨name,false,[.arg 4]⟩
private abbrev starts := [(R[23],R[23].conclusions[0]),(R[24],R[24].conclusions[0])]

theorem registrationRun {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ r}
    (sender : Execution.Fired T ex i r σ) (stage : r = R[37] ∨ r = R[38]) (e : Basis ex) (m : Mode)
    (keyEq : cls (amf σ) = cls (m.value e.base)) :
    RegistrationRun ex (cls (e.subst supi)) (cls (e.subst cn)) (m.value e.base) := by
  obtain ⟨ep,found,τ,u,_,made,eq⟩ := StateProvenance.originIn views starts (by decide +kernel) valid sender
    (r.premises[0]'(by rcases stage with rfl|rfl <;> decide)) (List.getElem_mem (h := by rcases stage with rfl|rfl <;> decide))
    (k := [cls (amf σ)]) (by rcases stage with rfl|rfl <;> rfl)
  have relate (n : Mode) (f : Execution.Fired T ex u n.user τ) (value : cls (n.value (amf τ)) = cls (amf σ)) :
      RegistrationRun ex (cls (e.subst supi)) (cls (e.subst cn)) (m.value e.base) := by
    obtain ⟨b,user,_,base,_,core⟩ := userAtStart valid n f
    have left : cls (n.value b.base) = cls (n.value (amf τ)) := by cases n <;> first | exact base | exact kCong base rfl
    have same := value.trans keyEq
    obtain ⟨_,seed,sub⟩ := decode (left.trans same)
    have owner := sameCore valid seed
    have seen : ex.trace.actionOccursAt (row "Running" [cls (τ supi),cls (τ cn),cls (coreAgreement (n.value (amf τ)))]) ((u+1 : Nat) : Rat) := by
      cases n
      · exact (f.firingAt valid).action R[23].actions[3] (List.getElem_mem ..)
      · exact (f.firingAt valid).action R[24].actions[4] (List.getElem_mem ..)
    rw [← user,← core,sub,owner,agreementCong "CN" "UE" "K_AMF" same] at seen
    exact ⟨_,seen⟩
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl
  · exact relate .keep made (List.cons.inj (Option.some.inj eq)).1
  · exact relate .change made (List.cons.inj (Option.some.inj eq)).1

/-- Each fresh seed funds one path through the CN's linear states. Emitting
the registration commitment produces its eighth state and spends that path. -/
theorem oneRegistration {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (f : Execution.Fired T ex i R[39] σ) (g : Execution.Fired T ex j R[39] τ)
    (same : cls (amf σ) = cls (amf τ)) : i = j := by
  obtain ⟨e,m,_,_,seed,key⟩ := coreBasis valid f (.inl rfl)
  obtain ⟨b,n,_,_,other,raw⟩ := coreBasis valid g (.inl rfl)
  have alloc := (decode (key.trans (same.trans raw.symm))).2.1
  let states : IndexedBudget.Fields :=
    ["St_1_CN","St_2_CN","St_3_CN","St_4_CN","St_5_CN","St_6_CN","St_6a_CN","St_6b_CN","St_7_CN"].map (·,1)
  apply IndexedBudget.uniqueOutput valid states [("St_8_CN",1)] (by decide +kernel) clean (cls (σ Seaf.key))
      f.within g.within (p := R[39].conclusions[0].inst E σ) (q := R[39].conclusions[0].inst E τ)
  · rw [f.same]; exact .head _
  · rw [g.same]; exact .head _
  · rfl
  · exact congrArg some (other.symm.trans (alloc.symm.trans seed))

end «5G_n2_handover».Amf
