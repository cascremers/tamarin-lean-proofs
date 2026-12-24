import External.double_ratchet_clone_detection.double_ratchet.ReplaySetup
import External.double_ratchet_clone_detection.double_ratchet.step_must_be_preceded_by_associate
import TamarinDyLean.ProtocolProofs.LinearBudget
import TamarinDyLean.ProtocolProofs.FiringOrigin
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.Coaction

namespace double_ratchet.EpochBudget
open Tamarin.Semantics
open scoped Classical
private abbrev T := double_ratchet.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev M := Msg FV PV
private abbrev Q := MsgE FV PV E
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private abbrev row (s : String) (xs : List Q) : GFact FV PV E := ⟨s,false,xs⟩
private abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
private abbrev kdf (k : M) : M := .app "KDF" [.pub "1".toUTF8,.pub "RK".toUTF8,k]
private abbrev hash (k : M) : M := .app "h" [k]
private theorem ok : TamarinDyLean.SigOK T.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem kdf_built {k : M} (h : k.Built T.sig) : (kdf k).Built T.sig := by
  apply Msg.Built.app _ _ (by decide : T.sig.hasSym "KDF" 3 = true)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact .pub _
  · exact .pub _
  · exact h

private theorem hash_inj {a b : M} (ha : a.Built T.sig) (hb : b.Built T.sig)
    (eq : cls (hash a) = cls (hash b)) : cls a = cls b :=
  TamarinDyLean.free_application_argument ok (f := "h") (xs := [a]) (ys := [b]) (by decide) (by decide : T.sig.hasSym "h" 1 = true) (by decide : T.sig.hasSym "h" 1 = true)
    eq 0 rfl rfl ha hb
private theorem kdf_inj {a b : M} (ha : a.Built T.sig) (hb : b.Built T.sig)
    (eq : cls (kdf a) = cls (kdf b)) : cls a = cls b :=
  TamarinDyLean.free_application_argument ok (f := "KDF") (xs := [.pub "1".toUTF8,.pub "RK".toUTF8,a]) (ys := [.pub "1".toUTF8,.pub "RK".toUTF8,b]) (by decide) (by decide : T.sig.hasSym "KDF" 3 = true) (by decide : T.sig.hasSym "KDF" 3 = true)
    eq 2 rfl rfl ha hb

private theorem root_source {tr : Trace FV PV E} {t σ} (fire : FiringAt T tr t R[4] σ) :
    ∃ k : M, k.Built T.sig ∧ cls (σ ⟨"rootKey",.msg⟩) = cls (kdf k) := by
  obtain ⟨ep,he,ρ,_,_,origin,eq⟩ := fire.origin R[4].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[3],R[3].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨ρ ⟨"rk",.fresh⟩,T.built_term (by intro h; contradiction) origin.sorted (.var ⟨"rk",.fresh⟩) rfl,
    (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq)).symm⟩

private theorem epoch_source {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t th a b e} (seen : tr.actionOccursAt (row "Initialized" [th,a,b,e]) t) :
    ∃ k : M, k.Built T.sig ∧ e = cls (hash (kdf k)) := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[4],R[4].actions[1]),(R[5],R[5].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨k,hk,root⟩ := root_source fire
    have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) eq)
    exact ⟨k,hk,field.symm.trans (Msg.cls_eq_iff.mpr (EqE.cong "h" [] [] (Msg.cls_eq_iff.mp root)))⟩
  · obtain ⟨ep,he,ρ,_,_,prev,same⟩ := fire.origin R[5].premises[1] (List.getElem_mem ..)
    change ep ∈ [(R[4],R[4].conclusions[2])] at he
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨k,hk,root⟩ := root_source prev
    have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) eq)
    have matchRoot := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) same)
    exact ⟨k,hk,field.symm.trans (Msg.cls_eq_iff.mpr (EqE.cong "h" [] [] (Msg.cls_eq_iff.mp (matchRoot.symm.trans root))))⟩

private noncomputable def token (u v root : Q) (f : GFact FV PV E) : Bool := by
  classical
  exact if f.name = "InitDataInitiator" then decide (f.args[2]? = some root)
    else if f.name = "InitDataResponder" then decide (f.args.take 2 = [u,v] ∧ f.args[2]? = some root) else false
private noncomputable def event (u v epoch : Q) (f : GFact FV PV E) : Bool := by
  classical
  exact if f.name = "Initialized" then decide (f.args.drop 1 = [u,v,epoch]) else false

private theorem missToken {u v root : Q} {f : GFact FV PV E}
    (hi : f.name ≠ "InitDataInitiator") (hr : f.name ≠ "InitDataResponder") : token u v root f = false := by
  simp [token,hi,hr]
private theorem missEvent {u v e : Q} {f : GFact FV PV E}
    (h : f.name ≠ "Initialized") : event u v e f = false := by simp [event,h]
private theorem firstToken {u v root x : Q} {f : GFact FV PV E}
    (hi : f.name = "InitDataInitiator") (arg : f.args[2]? = some x) :
    token u v root f = decide (x = root) := by
  classical
  simp [token,hi,arg]
private theorem lastToken {u v root a b x : Q} {f : GFact FV PV E}
    (hi : f.name = "InitDataResponder") (args : f.args.take 2 = [a,b]) (arg : f.args[2]? = some x) :
    token u v root f = decide (a = u ∧ b = v ∧ x = root) := by
  classical
  simp [token,hi,args,arg,Bool.and_assoc]
private theorem observed {u v e a b x : Q} {f : GFact FV PV E}
    (hi : f.name = "Initialized") (args : f.args.drop 1 = [a,b,x]) :
    event u v e f = decide (a = u ∧ b = v ∧ x = e) := by
  classical
  simp [event,hi,args]

private theorem balance (u v : Q) (different : u ≠ v) (k : M) (hk : k.Built T.sig) (g : GroundRuleInstance FV PV E)
    (hg : IsGroundInstance T.sig rules g) :
    g.actions.countP (event u v (cls (hash (kdf k)))) + g.conclusions.countP (token u v (cls (kdf k))) ≤
    (g.premises.filter (fun f => !f.persistent)).countP (token u v (cls (kdf k))) + lfacts g.premises ⟨"Fr",false,[cls k]⟩ := by
  classical
  obtain ⟨r,hr,σ,sorted,rfl⟩ := hg
  let relevant := fun (r : Rule) => r.actions.any (·.name == "Initialized") ||
    r.conclusions.any (fun f => f.name == "InitDataInitiator" || f.name == "InitDataResponder")
  by_cases used : relevant r
  · have mem : r ∈ rules.filter relevant := List.mem_filter.mpr ⟨hr,used⟩
    change r ∈ [R[3],R[4],R[5]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · let y := σ ⟨"rk",.fresh⟩
      have hy := T.built_term (by intro h; contradiction) sorted (.var ⟨"rk",.fresh⟩) rfl
      have pay (same : cls (kdf y) = cls (kdf k)) :
          0 < lfacts (R[3].inst E σ).premises ⟨"Fr",false,[cls k]⟩ := by
        have eq : cls y = cls k := kdf_inj hy hk same
        have p : row "Fr" [cls y] ∈ (R[3].inst E σ).premises := List.mem_map_of_mem (List.getElem_mem (l := R[3].premises) (n := 1) (by decide))
        rw [eq] at p
        exact Multiset.toSet_ofList.mpr (List.mem_filter.mpr ⟨p,rfl⟩)
      change [R[3].actions[0].inst E σ,R[3].actions[1].inst E σ,R[3].actions[2].inst E σ].countP (event u v (cls (hash (kdf k)))) + [R[3].conclusions[0].inst E σ,R[3].conclusions[1].inst E σ,R[3].conclusions[2].inst E σ].countP (token u v (cls (kdf k))) ≤ [R[3].premises[0].inst E σ,R[3].premises[1].inst E σ,R[3].premises[2].inst E σ,R[3].premises[3].inst E σ].countP (token u v (cls (kdf k))) + lfacts (R[3].inst E σ).premises _
      have a0 : event u v (cls (hash (kdf k))) (R[3].actions[0].inst E σ) = false := missEvent (by decide : "Step" ≠ "Initialized")
      have a1 : event u v (cls (hash (kdf k))) (R[3].actions[1].inst E σ) = false := missEvent (by decide : "StartInitialize" ≠ "Initialized")
      have a2 : event u v (cls (hash (kdf k))) (R[3].actions[2].inst E σ) = false := missEvent (by decide : "SendPayload" ≠ "Initialized")
      have c0 : token u v (cls (kdf k)) (R[3].conclusions[0].inst E σ) = false := missToken (by decide : "UserState" ≠ "InitDataInitiator") (by decide : "UserState" ≠ "InitDataResponder")
      have c1 : token u v (cls (kdf k)) (R[3].conclusions[1].inst E σ) = false := missToken (by decide : "UserData" ≠ "InitDataInitiator") (by decide : "UserData" ≠ "InitDataResponder")
      have c2 : token u v (cls (kdf k)) (R[3].conclusions[2].inst E σ) = decide (cls (kdf y) = cls (kdf k)) := firstToken rfl rfl
      have p0 : token u v (cls (kdf k)) (R[3].premises[0].inst E σ) = false := missToken (by decide : "UserState" ≠ "InitDataInitiator") (by decide : "UserState" ≠ "InitDataResponder")
      have p1 : token u v (cls (kdf k)) (R[3].premises[1].inst E σ) = false := missToken (by decide : "Fr" ≠ "InitDataInitiator") (by decide : "Fr" ≠ "InitDataResponder")
      have p2 : token u v (cls (kdf k)) (R[3].premises[2].inst E σ) = false := missToken (by decide : "Fr" ≠ "InitDataInitiator") (by decide : "Fr" ≠ "InitDataResponder")
      have p3 : token u v (cls (kdf k)) (R[3].premises[3].inst E σ) = false := missToken (by decide : "Fr" ≠ "InitDataInitiator") (by decide : "Fr" ≠ "InitDataResponder")
      simp only [List.countP_cons,List.countP_nil,a0,a1,a2,c0,c1,c2,p0,p1,p2,p3,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.add_zero,decide_eq_true_eq]
      by_cases h : cls (kdf y) = cls (kdf k)
      · rw [if_pos h]; exact pay h
      · simp [h]
    · let x := σ ⟨"rootKey",.msg⟩
      have hx : x.Built T.sig := sorted ⟨"rootKey",.msg⟩
      let a := cls (σ ⟨"user",.fresh⟩)
      let b := cls (σ ⟨"partner",.fresh⟩)
      have key (h : cls (hash x) = cls (hash (kdf k))) := hash_inj hx (kdf_built hk) h
      change [R[4].actions[0].inst E σ,R[4].actions[1].inst E σ,R[4].actions[2].inst E σ,R[4].actions[3].inst E σ,R[4].actions[4].inst E σ].countP (event u v (cls (hash (kdf k)))) + [R[4].conclusions[0].inst E σ,R[4].conclusions[1].inst E σ,R[4].conclusions[2].inst E σ].countP (token u v (cls (kdf k))) ≤ [R[4].premises[0].inst E σ,R[4].premises[1].inst E σ,R[4].premises[2].inst E σ,R[4].premises[3].inst E σ].countP (token u v (cls (kdf k))) + lfacts (R[4].inst E σ).premises _
      have a0 : event u v (cls (hash (kdf k))) (R[4].actions[0].inst E σ) = false := missEvent (by decide : "StartInitialize" ≠ "Initialized")
      have a1 : event u v (cls (hash (kdf k))) (R[4].actions[1].inst E σ) = decide (a = u ∧ b = v ∧ cls (hash x) = cls (hash (kdf k))) := observed rfl rfl
      have a2 : event u v (cls (hash (kdf k))) (R[4].actions[2].inst E σ) = false := missEvent (by decide : "Step" ≠ "Initialized")
      have a3 : event u v (cls (hash (kdf k))) (R[4].actions[3].inst E σ) = false := missEvent (by decide : "ReceivePayload" ≠ "Initialized")
      have a4 : event u v (cls (hash (kdf k))) (R[4].actions[4].inst E σ) = false := missEvent (by decide : "SendPayload" ≠ "Initialized")
      have c0 : token u v (cls (kdf k)) (R[4].conclusions[0].inst E σ) = false := missToken (by decide : "UserState" ≠ "InitDataInitiator") (by decide : "UserState" ≠ "InitDataResponder")
      have c1 : token u v (cls (kdf k)) (R[4].conclusions[1].inst E σ) = false := missToken (by decide : "UserData" ≠ "InitDataInitiator") (by decide : "UserData" ≠ "InitDataResponder")
      have c2 : token u v (cls (kdf k)) (R[4].conclusions[2].inst E σ) = decide (b = u ∧ a = v ∧ cls x = cls (kdf k)) := lastToken rfl rfl rfl
      have p0 : token u v (cls (kdf k)) (R[4].premises[0].inst E σ) = false := missToken (by decide : "UserState" ≠ "InitDataInitiator") (by decide : "UserState" ≠ "InitDataResponder")
      have p1 : token u v (cls (kdf k)) (R[4].premises[1].inst E σ) = decide (cls x = cls (kdf k)) := firstToken rfl rfl
      have p2 : token u v (cls (kdf k)) (R[4].premises[2].inst E σ) = false := missToken (by decide : "Fr" ≠ "InitDataInitiator") (by decide : "Fr" ≠ "InitDataResponder")
      have p3 : token u v (cls (kdf k)) (R[4].premises[3].inst E σ) = false := missToken (by decide : "Fr" ≠ "InitDataInitiator") (by decide : "Fr" ≠ "InitDataResponder")
      simp only [List.countP_cons,List.countP_nil,a0,a1,a2,a3,a4,c0,c1,c2,p0,p1,p2,p3,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.add_zero,decide_eq_true_eq]
      split <;> split <;> split <;> simp_all only [decide_eq_true_eq,decide_eq_false_iff_not] <;> grind
    · let x := σ ⟨"rootKey",.msg⟩
      have hx : x.Built T.sig := sorted ⟨"rootKey",.msg⟩
      let a := cls (σ ⟨"user",.fresh⟩)
      let b := cls (σ ⟨"partner",.fresh⟩)
      have key (h : cls (hash x) = cls (hash (kdf k))) := hash_inj hx (kdf_built hk) h
      change [R[5].actions[0].inst E σ,R[5].actions[1].inst E σ,R[5].actions[2].inst E σ,R[5].actions[3].inst E σ].countP (event u v (cls (hash (kdf k)))) + [R[5].conclusions[0].inst E σ,R[5].conclusions[1].inst E σ].countP (token u v (cls (kdf k))) ≤ [R[5].premises[0].inst E σ,R[5].premises[1].inst E σ].countP (token u v (cls (kdf k))) + lfacts (R[5].inst E σ).premises _
      have a0 : event u v (cls (hash (kdf k))) (R[5].actions[0].inst E σ) = decide (a = u ∧ b = v ∧ cls (hash x) = cls (hash (kdf k))) := observed rfl rfl
      have a1 : event u v (cls (hash (kdf k))) (R[5].actions[1].inst E σ) = false := missEvent (by decide : "ChainStep" ≠ "Initialized")
      have a2 : event u v (cls (hash (kdf k))) (R[5].actions[2].inst E σ) = false := missEvent (by decide : "Step" ≠ "Initialized")
      have a3 : event u v (cls (hash (kdf k))) (R[5].actions[3].inst E σ) = false := missEvent (by decide : "ReceivePayload" ≠ "Initialized")
      have c0 : token u v (cls (kdf k)) (R[5].conclusions[0].inst E σ) = false := missToken (by decide : "UserState" ≠ "InitDataInitiator") (by decide : "UserState" ≠ "InitDataResponder")
      have c1 : token u v (cls (kdf k)) (R[5].conclusions[1].inst E σ) = false := missToken (by decide : "UserData" ≠ "InitDataInitiator") (by decide : "UserData" ≠ "InitDataResponder")
      have p0 : token u v (cls (kdf k)) (R[5].premises[0].inst E σ) = false := missToken (by decide : "UserState" ≠ "InitDataInitiator") (by decide : "UserState" ≠ "InitDataResponder")
      have p1 : token u v (cls (kdf k)) (R[5].premises[1].inst E σ) = decide (a = u ∧ b = v ∧ cls x = cls (kdf k)) := lastToken rfl rfl rfl
      simp only [List.countP_cons,List.countP_nil,a0,a1,a2,a3,c0,c1,p0,p1,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.add_zero,decide_eq_true_eq]
      split <;> split <;> simp_all only [decide_eq_true_eq,decide_eq_false_iff_not] <;> grind
  · have noAct : (r.inst E σ).actions.countP (event u v (cls (hash (kdf k)))) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨f,hf,hit⟩ := List.countP_pos_iff.mp h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
      have hn : p.name = "Initialized" := by
        apply Classical.byContradiction
        intro h
        simp [event,Fact.inst,h] at hit
      exact used (Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr hn⟩)))
    have noToken : (r.inst E σ).conclusions.countP (token u v (cls (kdf k))) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨f,hf,hit⟩ := List.countP_pos_iff.mp h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
      have hn : p.name = "InitDataInitiator" ∨ p.name = "InitDataResponder" := by
        by_cases i : p.name = "InitDataInitiator"
        · exact Or.inl i
        · apply Or.inr
          apply Classical.byContradiction
          intro z
          simp [token,Fact.inst,i,z] at hit
      exact used (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨p,hp,by simpa using hn⟩)))
    simp [noAct,noToken]

theorem unique {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    (thread user partner epoch : M) (ht : thread.Built T.sig) (hu : user.Built T.sig) (hp : partner.Built T.sig)
    {i j} (a : tr.actionOccursAt (row "Initialized" [cls thread,cls user,cls partner,cls epoch]) i)
    (b : tr.actionOccursAt (row "Initialized" [cls thread,cls user,cls partner,cls epoch]) j) : i = j := by
  obtain ⟨k,hk,equal⟩ := epoch_source adm.1 a
  have step := Theory.coaction_prefix adm.1 "Initialized" "Step" 3 (by decide +kernel) a
  obtain ⟨q,_,assoc⟩ := step_must_be_preceded_by_associate.proof tr adm θ sorted thread ht user hu partner hp i step
  have distinct : cls user ≠ cls partner := by
    intro same
    change tr.actionOccursAt (row "AssociateUsers" [cls user,cls partner]) q at assoc
    rw [← same] at assoc
    exact adm.2 double_ratchet.users_cannot_associate_with_themselves.deep
      (List.getElem_mem (l := T.restrictions) (n := 1) (by decide)) θ sorted user hu q assoc
  exact Theory.action_time_of_budget adm.1 (by decide +kernel) (cls k)
    (token (cls user) (cls partner) (cls (kdf k))) (event (cls user) (cls partner) (cls (hash (kdf k))))
    (balance _ _ distinct k hk) (by simp [event,equal]) (by simp [event,equal]) a b

/-- The response token and the initiator's start event have opposite ordered users. -/
private noncomputable def startToken (u v root : Q) (f : GFact FV PV E) : Bool :=
  f.name == "InitDataInitiator" && decide (f.args.take 2 = [u,v] ∧ f.args[2]? = some root)
private noncomputable def startEvent (u v epoch : Q) (f : GFact FV PV E) : Bool :=
  f.name == "StartInitialize" && decide (f.args.drop 1 = [u,v,epoch])

private theorem startSource {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t th a b e} (seen : tr.actionOccursAt (row "StartInitialize" [th,a,b,e]) t) :
    ∃ k : M, k.Built T.sig ∧ e = cls (hash (kdf k)) := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[3],R[3].actions[1]),(R[4],R[4].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact ⟨_,T.built_term (by intro h; contradiction) fire.sorted (.var ⟨"rk",.fresh⟩) rfl,
      (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) eq)).symm⟩
  · obtain ⟨k,hk,root⟩ := root_source fire
    have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) eq)
    exact ⟨k,hk,field.symm.trans (Msg.cls_eq_iff.mpr (EqE.cong "h" [] [] (Msg.cls_eq_iff.mp root)))⟩

private theorem startBalance (u v : Q) (different : u ≠ v) (k : M) (hk : k.Built T.sig) (g : GroundRuleInstance FV PV E)
    (hg : IsGroundInstance T.sig rules g) :
    g.actions.countP (startEvent u v (cls (hash (kdf k)))) + g.conclusions.countP (startToken u v (cls (kdf k))) ≤
    (g.premises.filter (fun f => !f.persistent)).countP (startToken u v (cls (kdf k))) + lfacts g.premises ⟨"Fr",false,[cls k]⟩ := by
  classical
  obtain ⟨r,hr,σ,sorted,rfl⟩ := hg
  let relevant := fun (r : Rule) => r.actions.any (·.name == "StartInitialize") || r.conclusions.any (·.name == "InitDataInitiator")
  by_cases used : relevant r
  · have mem : r ∈ rules.filter relevant := List.mem_filter.mpr ⟨hr,used⟩
    change r ∈ [R[3],R[4]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · let a := cls (σ ⟨"user",.fresh⟩)
      let b := cls (σ ⟨"partner",.fresh⟩)
      let y := σ ⟨"rk",.fresh⟩
      have hy := T.built_term (by intro h; contradiction) sorted (.var ⟨"rk",.fresh⟩) rfl
      have key (h : cls (hash (kdf y)) = cls (hash (kdf k))) := hash_inj (kdf_built hy) (kdf_built hk) h
      have pay (same : cls (kdf y) = cls (kdf k)) :
          0 < lfacts (R[3].inst E σ).premises ⟨"Fr",false,[cls k]⟩ := by
        have eq : cls y = cls k := kdf_inj hy hk same
        have p : row "Fr" [cls y] ∈ (R[3].inst E σ).premises := List.mem_map_of_mem (List.getElem_mem (l := R[3].premises) (n := 1) (by decide))
        rw [eq] at p
        exact Multiset.toSet_ofList.mpr (List.mem_filter.mpr ⟨p,rfl⟩)
      change [R[3].actions[0].inst E σ,R[3].actions[1].inst E σ,R[3].actions[2].inst E σ].countP (startEvent u v (cls (hash (kdf k)))) + [R[3].conclusions[0].inst E σ,R[3].conclusions[1].inst E σ,R[3].conclusions[2].inst E σ].countP (startToken u v (cls (kdf k))) ≤ [R[3].premises[0].inst E σ,R[3].premises[1].inst E σ,R[3].premises[2].inst E σ,R[3].premises[3].inst E σ].countP (startToken u v (cls (kdf k))) + lfacts (R[3].inst E σ).premises _
      have a0 : startEvent u v (cls (hash (kdf k))) (R[3].actions[0].inst E σ) = false := by
        rfl
      have a1 : startEvent u v (cls (hash (kdf k))) (R[3].actions[1].inst E σ) = decide (a = u ∧ b = v ∧ cls (hash (kdf y)) = cls (hash (kdf k))) := by
        change decide ([a,b,_] = [u,v,_]) = _
        simp only [List.cons.injEq,and_true] <;> rfl
      have a2 : startEvent u v (cls (hash (kdf k))) (R[3].actions[2].inst E σ) = false := by
        rfl
      have c0 : startToken u v (cls (kdf k)) (R[3].conclusions[0].inst E σ) = false := by
        rfl
      have c1 : startToken u v (cls (kdf k)) (R[3].conclusions[1].inst E σ) = false := by
        rfl
      have c2 : startToken u v (cls (kdf k)) (R[3].conclusions[2].inst E σ) = decide (b = u ∧ a = v ∧ cls (kdf y) = cls (kdf k)) := by
        change decide ([_,_] = [u,v] ∧ some _ = some _) = _
        simp only [List.cons.injEq,and_true,Option.some.injEq,and_assoc] <;> rfl
      have p0 : startToken u v (cls (kdf k)) (R[3].premises[0].inst E σ) = false := by
        rfl
      have p1 : startToken u v (cls (kdf k)) (R[3].premises[1].inst E σ) = false := by
        rfl
      have p2 : startToken u v (cls (kdf k)) (R[3].premises[2].inst E σ) = false := by
        rfl
      have p3 : startToken u v (cls (kdf k)) (R[3].premises[3].inst E σ) = false := by
        rfl
      simp only [List.countP_cons,List.countP_nil,a0,a1,a2,c0,c1,c2,p0,p1,p2,p3,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.add_zero,decide_eq_true_eq]
      by_cases source : cls (kdf y) = cls (kdf k)
      · have positive := pay source
        split <;> split <;> grind
      · have differentEpoch : cls (hash (kdf y)) ≠ cls (hash (kdf k)) := fun h => source (key h)
        simp [source,differentEpoch]
    · let a := cls (σ ⟨"user",.fresh⟩)
      let b := cls (σ ⟨"partner",.fresh⟩)
      let x := σ ⟨"rootKey",.msg⟩
      have hx : x.Built T.sig := sorted ⟨"rootKey",.msg⟩
      have key (h : cls (hash x) = cls (hash (kdf k))) := hash_inj hx (kdf_built hk) h
      change [R[4].actions[0].inst E σ,R[4].actions[1].inst E σ,R[4].actions[2].inst E σ,R[4].actions[3].inst E σ,R[4].actions[4].inst E σ].countP (startEvent u v (cls (hash (kdf k)))) + [R[4].conclusions[0].inst E σ,R[4].conclusions[1].inst E σ,R[4].conclusions[2].inst E σ].countP (startToken u v (cls (kdf k))) ≤ [R[4].premises[0].inst E σ,R[4].premises[1].inst E σ,R[4].premises[2].inst E σ,R[4].premises[3].inst E σ].countP (startToken u v (cls (kdf k))) + lfacts (R[4].inst E σ).premises _
      have a0 : startEvent u v (cls (hash (kdf k))) (R[4].actions[0].inst E σ) = decide (a = u ∧ b = v ∧ cls (hash x) = cls (hash (kdf k))) := by
        change decide ([a,b,_] = [u,v,_]) = _
        simp only [List.cons.injEq,and_true] <;> rfl
      have a1 : startEvent u v (cls (hash (kdf k))) (R[4].actions[1].inst E σ) = false := by
        rfl
      have a2 : startEvent u v (cls (hash (kdf k))) (R[4].actions[2].inst E σ) = false := by
        rfl
      have a3 : startEvent u v (cls (hash (kdf k))) (R[4].actions[3].inst E σ) = false := by
        rfl
      have a4 : startEvent u v (cls (hash (kdf k))) (R[4].actions[4].inst E σ) = false := by
        rfl
      have c0 : startToken u v (cls (kdf k)) (R[4].conclusions[0].inst E σ) = false := by
        rfl
      have c1 : startToken u v (cls (kdf k)) (R[4].conclusions[1].inst E σ) = false := by
        rfl
      have c2 : startToken u v (cls (kdf k)) (R[4].conclusions[2].inst E σ) = false := by
        rfl
      have p0 : startToken u v (cls (kdf k)) (R[4].premises[0].inst E σ) = false := by
        rfl
      have p1 : startToken u v (cls (kdf k)) (R[4].premises[1].inst E σ) = decide (a = u ∧ b = v ∧ cls x = cls (kdf k)) := by
        change decide ([_,_] = [u,v] ∧ some _ = some _) = _
        simp only [List.cons.injEq,and_true,Option.some.injEq,and_assoc] <;> rfl
      have p2 : startToken u v (cls (kdf k)) (R[4].premises[2].inst E σ) = false := by
        rfl
      have p3 : startToken u v (cls (kdf k)) (R[4].premises[3].inst E σ) = false := by
        rfl
      simp only [List.countP_cons,List.countP_nil,a0,a1,a2,a3,a4,c0,c1,c2,p0,p1,p2,p3,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.add_zero,decide_eq_true_eq]
      split <;> split <;> grind
  · have noAct : (r.inst E σ).actions.countP (startEvent u v (cls (hash (kdf k)))) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨_,hf,hit⟩ := List.countP_pos_iff.mp h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
      exact used (Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨p,hp,(Bool.and_eq_true_iff.mp hit).1⟩)))
    have noToken : (r.inst E σ).conclusions.countP (startToken u v (cls (kdf k))) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨_,hf,hit⟩ := List.countP_pos_iff.mp h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
      exact used (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨p,hp,(Bool.and_eq_true_iff.mp hit).1⟩)))
    simp [noAct,noToken]

theorem uniqueStart {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    (thread user partner epoch : M) (ht : thread.Built T.sig) (hu : user.Built T.sig) (hp : partner.Built T.sig)
    {i j} (a : tr.actionOccursAt (row "StartInitialize" [cls thread,cls user,cls partner,cls epoch]) i)
    (b : tr.actionOccursAt (row "StartInitialize" [cls thread,cls user,cls partner,cls epoch]) j) : i = j := by
  obtain ⟨k,hk,equal⟩ := startSource adm.1 a
  have step := Theory.coaction_prefix adm.1 "StartInitialize" "Step" 3 (by decide +kernel) a
  obtain ⟨q,_,assoc⟩ := step_must_be_preceded_by_associate.proof tr adm θ sorted thread ht user hu partner hp i step
  have distinct : cls user ≠ cls partner := by
    intro same
    change tr.actionOccursAt (row "AssociateUsers" [cls user,cls partner]) q at assoc
    rw [← same] at assoc
    exact adm.2 double_ratchet.users_cannot_associate_with_themselves.deep
      (List.getElem_mem (l := T.restrictions) (n := 1) (by decide)) θ sorted user hu q assoc
  exact Theory.action_time_of_budget adm.1 (by decide +kernel) (cls k)
    (startToken (cls user) (cls partner) (cls (kdf k))) (startEvent (cls user) (cls partner) (cls (hash (kdf k))))
    (startBalance _ _ distinct k hk) (by simp [startEvent,equal]) (by simp [startEvent,equal]) a b

end double_ratchet.EpochBudget
