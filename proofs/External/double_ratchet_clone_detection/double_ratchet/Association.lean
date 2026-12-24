import External.double_ratchet_clone_detection.double_ratchet.ThreadOrigin
import TamarinDyLean.ProtocolProofs.MarkedSupply
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.ProtocolProofs.Coaction

namespace double_ratchet.Association
open Tamarin.Semantics ThreadOrigin
private abbrev T := double_ratchet.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
private noncomputable def mark (u v : Q) (f : GFact FV PV E) : Bool := by
  classical
  exact decide (f.name = "StartUser" ∧ f.args.take 2 = [u,v])
private def consumed (u v : Q) (f : GFact FV PV E) :=
  f.name = "StartChain" ∧ f.args.drop 1 = [u,v]

private theorem budget {tr : Trace FV PV E} (u v : Q)
    (self : ∀ t, ¬tr.actionOccursAt (row "AssociateUsers" [u,u]) t)
    (r : Rule) (hr : r ∈ rules) (σ : GSubst FV PV) (t : Rat) (fire : FiringAt T tr t r σ) :
    let n := (r.inst E σ).conclusions.countP (mark u v)
    n ≤ 1 ∧ (0 < n → tr.actionOccursAt (row "AssociateUsers" [u,v]) t) := by
  classical
  by_cases emit : r.conclusions.any (·.name == "StartUser") = true
  · have mem : r ∈ rules.filter (fun r => r.conclusions.any (·.name == "StartUser")) := List.mem_filter.mpr ⟨hr,emit⟩
    change r ∈ [R[1]] at mem
    obtain rfl := List.mem_singleton.mp mem
    let a := cls (σ ⟨"userA",.fresh⟩)
    let b := cls (σ ⟨"userB",.fresh⟩)
    have ab : tr.actionOccursAt (row "AssociateUsers" [a,b]) t := fire.action R[1].actions[0] (List.getElem_mem ..)
    have ba : tr.actionOccursAt (row "AssociateUsers" [b,a]) t := fire.action R[1].actions[1] (List.getElem_mem ..)
    change ([R[1].conclusions[0].inst E σ,R[1].conclusions[1].inst E σ].countP _ ≤ 1) ∧ _
    let n := [R[1].conclusions[0].inst E σ,R[1].conclusions[1].inst E σ].countP (mark u v)
    change n ≤ 1 ∧ (0 < n → _)
    have count : n = (if a = u ∧ b = v then 1 else 0) + (if b = u ∧ a = v then 1 else 0) := by
      change [row "StartUser" [a,b,_],row "StartUser" [b,a,_]].countP _ = _
      simp [mark,List.countP_cons,Nat.add_comm]
    by_cases left : a = u ∧ b = v
    · by_cases right : b = u ∧ a = v
      · exact (self t (by simpa only [left.1,right.1] using ab)).elim
      · exact ⟨by rw [count,if_pos left,if_neg right]; decide,fun _ => by simpa only [left.1,left.2] using ab⟩
    · by_cases right : b = u ∧ a = v
      · exact ⟨by rw [count,if_neg left,if_pos right]; decide,fun _ => by simpa only [right.1,right.2] using ba⟩
      · simp [count,left,right]
  · have zero : (r.inst E σ).conclusions.countP (mark u v) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨f,hf,marked⟩ := List.countP_pos_iff.mp h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
      have names := (of_decide_eq_true marked).1
      exact emit (List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr names⟩)
    simp [zero]

private theorem spends (u v : Q) (r : Rule) (hr : r ∈ rules) (σ : GSubst FV PV)
    (f : GFact FV PV E) (used : consumed u v f) (seen : f ∈ (r.inst E σ).actions) :
    0 < ((r.inst E σ).premises.filter (fun p => !p.persistent)).countP (mark u v) := by
  classical
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp seen
  have hn : a.name = "StartChain" := used.1
  have mem : (r,a) ∈ T.emitters "StartChain" :=
    List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr hn⟩,rfl⟩⟩
  change (r,a) ∈ [(R[2],R[2].actions[0])] at mem
  have same := List.mem_singleton.mp mem
  obtain rfl := congrArg Prod.fst same
  obtain rfl := congrArg Prod.snd same
  exact List.countP_pos_iff.mpr ⟨R[2].premises[0].inst E σ,
    List.mem_filter.mpr ⟨List.mem_map_of_mem (List.getElem_mem ..),rfl⟩,decide_eq_true ⟨rfl,used.2⟩⟩

theorem steps {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV)
    (sorted : θ.RespectsSorts T.sig) (user partner : Msg FV PV) (hu : user.Built T.sig) (hp : partner.Built T.sig)
    {t1 t2 : Q} {j1 j2 : Rat} (a : tr.actionOccursAt (row "Step" [t1,cls user,cls partner]) j1)
    (b : tr.actionOccursAt (row "Step" [t2,cls user,cls partner]) j2) (different : t1 ≠ t2) :
    ∃ i, (i < j1 ∨ i < j2) ∧ tr.actionOccursAt (row "CloneUser" [cls user,cls partner]) i := by
  obtain ⟨q,qa,first | copy⟩ := start_or_clone adm.1 a
  case inr => exact ⟨q,Or.inl qa,copy⟩
  obtain ⟨w,wb,second | copy⟩ := start_or_clone adm.1 b
  case inr => exact ⟨w,Or.inr wb,copy⟩
  have one := adm.2 double_ratchet.at_most_one_association_per_pair_of_users.deep
    (List.getElem_mem (l := T.restrictions) (n := 0) (by decide)) θ sorted user hu partner hp
  have self := adm.2 double_ratchet.users_cannot_associate_with_themselves.deep
    (List.getElem_mem (l := T.restrictions) (n := 1) (by decide)) θ sorted user hu
  have same := Theory.time_of_marked_supply adm.1 (mark (cls user) (cls partner)) (row "AssociateUsers" [cls user,cls partner])
    (fun i j x y => one i j ⟨x,y⟩) (budget _ _ self) (consumed (cls user) (cls partner))
    (spends _ _) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ first second
  subst w
  have equal := Theory.sameTimeAction adm.1 "StartChain" (by decide +kernel) rfl rfl first second
  exact (different (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) equal))).elim

end double_ratchet.Association
