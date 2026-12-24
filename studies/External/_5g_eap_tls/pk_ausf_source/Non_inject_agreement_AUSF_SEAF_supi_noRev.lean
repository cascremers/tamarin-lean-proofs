import External._5g_eap_tls.pk_ausf_source.SessionPaths

namespace «5G_EAP_TLS».Non_inject_agreement_AUSF_SEAF_supi_noRev
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : «5G_EAP_TLS».Non_inject_agreement_AUSF_SEAF_supi_noRev := by
  intro tr adm θ _ msg_AUSF hmsg_AUSF msg_SEAF hmsg_SEAF msg_t hmsg_t time_i seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  apply Or.inl
  obtain ⟨ep,he,σ1,i1,fire1,tm1,args1⟩ := Execution.firedTagged valid signature seen
    [⟨2, [.left], "AUSF"⟩, ⟨2, [.right, .left], "SEAF"⟩, ⟨2, [.right, .right, .left], "supi"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl
      · change some (field [.left] (cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") msg_t))))) = some (cls (lit "AUSF"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") msg_t))))) = some (cls (lit "SEAF"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .right, .left] (cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") msg_t))))) = some (cls (lit "supi"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[32], sourceTheory.rules[32].actions[3])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep,member,σ2,i2,lt2,fire2,fact2⟩ := fire1.origin valid sourceTheory.rules[32].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,member,σ3,i3,lt3,fire3,args3⟩ := sessionTransmission valid fire1 sourceTheory.rules[32].premises[1] (List.getElem_mem ..) rfl
    [⟨3, [.left], "seaf_key_confirm"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl
      change some (field [.left] (cls (pair (lit "seaf_key_confirm") (.app "hash" [(.app "hash" [(pair (σ1 ⟨"Kseaf", .msg⟩) (lit "SEAF"))])])))) = some (cls (lit "seaf_key_confirm"))
      simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[31], sourceTheory.rules[31].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨ep,member,σ4,i4,lt4,fire4,fact4⟩ := fire2.origin valid sourceTheory.rules[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[24], sourceTheory.rules[24].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
  obtain ⟨ep,member,σ6,i6,lt6,fire6,fact6⟩ := fire3.origin valid sourceTheory.rules[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[29], sourceTheory.rules[29].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args6 := congrArg (fun f : GFact FV PV E => f.args) fact6
  obtain ⟨ep,member,σ7,i7,lt7,fire7,fact7⟩ := fire4.origin valid sourceTheory.rules[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args7 := congrArg (fun f : GFact FV PV E => f.args) fact7
  obtain ⟨ep,member,σ11,i11,lt11,fire11,args11⟩ := sessionTransmission valid fire6 sourceTheory.rules[29].premises[1] (List.getElem_mem ..) rfl
    [⟨3, [.left], "authReq_succ"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl
      change some (field [.left] (cls (pair (lit "authReq_succ") (pair (lit "Success") (pair (σ6 ⟨"idUE", .msg⟩) (pair (σ6 ⟨"supi", .msg⟩) (σ6 ⟨"Kseaf", .msg⟩))))))) = some (cls (lit "authReq_succ"))
      simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨ep,member,σ18,i18,lt18,fire18,fact18⟩ := fire11.origin valid sourceTheory.rules[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[24], sourceTheory.rules[24].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args18 := congrArg (fun f : GFact FV PV E => f.args) fact18
  obtain ⟨ep,member,σ30,i30,lt30,fire30,fact30⟩ := fire18.origin valid sourceTheory.rules[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args30 := congrArg (fun f : GFact FV PV E => f.args) fact30
  have eq0 : cls (σ6 ⟨"idSN", .msg⟩) = cls (σ3 ⟨"idSN", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[1]?) args6)
  have eq1 : cls (σ3 ⟨"idSN", .msg⟩) = cls (σ1 ⟨"idSN", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[1]?) args3)
  have eq2 : cls (σ1 ⟨"idSN", .msg⟩) = cls msg_SEAF := Option.some.inj (congrArg (fun xs : List Q => xs[1]?) args1)
  have eq3 : cls (σ6 ⟨"idSN", .msg⟩) = cls msg_SEAF := ((eq0.trans eq1).trans eq2)
  have eq4 : cls (σ6 ⟨"idAUSF", .msg⟩) = cls (σ3 ⟨"idAUSF", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[4]?) args6)
  have eq5 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls (σ1 ⟨"idAUSF", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[2]?) args3)
  have eq6 : cls (σ1 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := Option.some.inj (congrArg (fun xs : List Q => xs[0]?) args1)
  have eq7 : cls (σ6 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := ((eq4.trans eq5).trans eq6)
  have eq8 : cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") (σ1 ⟨"supi", .msg⟩)))) = cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") msg_t))) := Option.some.inj (congrArg (fun xs : List Q => xs[2]?) args1)
  have eq9 : cls (pair (lit "SEAF") (pair (lit "supi") msg_t)) = cls (pair (lit "SEAF") (pair (lit "supi") (σ1 ⟨"supi", .msg⟩))) := (parts eq8.symm).2
  have eq10 : cls (pair (lit "supi") msg_t) = cls (pair (lit "supi") (σ1 ⟨"supi", .msg⟩)) := (parts eq9).2
  have eq11 : cls msg_t = cls (σ1 ⟨"supi", .msg⟩) := (parts eq10).2
  have eq12 : cls (σ2 ⟨"supi", .msg⟩) = cls (σ1 ⟨"supi", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[9]?) args2)
  have eq13 : cls (σ4 ⟨"supi", .msg⟩) = cls (σ2 ⟨"supi", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[9]?) args4)
  have eq14 : cls (σ7 ⟨"supi", .msg⟩) = cls (σ4 ⟨"supi", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[9]?) args7)
  have eq15 : cls (σ7 ⟨"Rausf", .fresh⟩) = cls (σ4 ⟨"Rausf", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[6]?) args7)
  have eq16 : cls (.app "PRF" [(σ4 ⟨"Rue1", .msg⟩), (σ4 ⟨"Rprekey", .msg⟩), (σ4 ⟨"Rausf", .msg⟩)]) = cls (σ2 ⟨"Ksession", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[13]?) args4)
  have eq17 : cls (.app "KDF" [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))]) = cls (σ1 ⟨"Kseaf", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[14]?) args2)
  have eq18 : cls (pair (lit "seaf_key_confirm") (.app "hash" [(.app "hash" [(pair (σ3 ⟨"Kseaf", .msg⟩) (lit "SEAF"))])])) = cls (pair (lit "seaf_key_confirm") (.app "hash" [(.app "hash" [(pair (σ1 ⟨"Kseaf", .msg⟩) (lit "SEAF"))])])) := Option.some.inj (congrArg (fun xs : List Q => xs[3]?) args3)
  have eq19 : cls (.app "hash" [(.app "hash" [(pair (σ1 ⟨"Kseaf", .msg⟩) (lit "SEAF"))])]) = cls (.app "hash" [(.app "hash" [(pair (σ3 ⟨"Kseaf", .msg⟩) (lit "SEAF"))])]) := (parts eq18.symm).2
  have eq20 : cls (.app "hash" [(pair (σ1 ⟨"Kseaf", .msg⟩) (lit "SEAF"))]) = cls (.app "hash" [(pair (σ3 ⟨"Kseaf", .msg⟩) (lit "SEAF"))]) := TamarinDyLean.free_application_argument sessionSig (f := "hash") (xs := [(.app "hash" [(pair (σ1 ⟨"Kseaf", .msg⟩) (lit "SEAF"))])]) (ys := [(.app "hash" [(pair (σ3 ⟨"Kseaf", .msg⟩) (lit "SEAF"))])]) (by decide +kernel) (by decide : sourceTheory.sig.hasSym "hash" 1 = true) (by decide : sourceTheory.sig.hasSym "hash" 1 = true) eq19 0 rfl rfl (sourceTheory.built_term (by intro h; contradiction) fire1.sorted (.app "hash" [(.app "pair" [(.var ⟨"Kseaf", .msg⟩), (.pub "SEAF")])]) (by decide +kernel)) (sourceTheory.built_term (by intro h; contradiction) fire3.sorted (.app "hash" [(.app "pair" [(.var ⟨"Kseaf", .msg⟩), (.pub "SEAF")])]) (by decide +kernel))
  have eq21 : cls (pair (σ1 ⟨"Kseaf", .msg⟩) (lit "SEAF")) = cls (pair (σ3 ⟨"Kseaf", .msg⟩) (lit "SEAF")) := TamarinDyLean.free_application_argument sessionSig (f := "hash") (xs := [(pair (σ1 ⟨"Kseaf", .msg⟩) (lit "SEAF"))]) (ys := [(pair (σ3 ⟨"Kseaf", .msg⟩) (lit "SEAF"))]) (by decide +kernel) (by decide : sourceTheory.sig.hasSym "hash" 1 = true) (by decide : sourceTheory.sig.hasSym "hash" 1 = true) eq20 0 rfl rfl (sourceTheory.built_term (by intro h; contradiction) fire1.sorted (.app "pair" [(.var ⟨"Kseaf", .msg⟩), (.pub "SEAF")]) (by decide +kernel)) (sourceTheory.built_term (by intro h; contradiction) fire3.sorted (.app "pair" [(.var ⟨"Kseaf", .msg⟩), (.pub "SEAF")]) (by decide +kernel))
  have eq22 : cls (σ1 ⟨"Kseaf", .msg⟩) = cls (σ3 ⟨"Kseaf", .msg⟩) := (parts eq21).1
  have eq23 : cls (σ6 ⟨"Kseaf", .msg⟩) = cls (σ3 ⟨"Kseaf", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[12]?) args6)
  have eq24 : cls (pair (lit "authReq_succ") (pair (lit "Success") (pair (σ11 ⟨"idUE", .msg⟩) (pair (σ11 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ11 ⟨"Ksession", .msg⟩) (σ11 ⟨"idSN", .msg⟩))]))))) = cls (pair (lit "authReq_succ") (pair (lit "Success") (pair (σ6 ⟨"idUE", .msg⟩) (pair (σ6 ⟨"supi", .msg⟩) (σ6 ⟨"Kseaf", .msg⟩))))) := Option.some.inj (congrArg (fun xs : List Q => xs[3]?) args11)
  have eq25 : cls (pair (lit "Success") (pair (σ6 ⟨"idUE", .msg⟩) (pair (σ6 ⟨"supi", .msg⟩) (σ6 ⟨"Kseaf", .msg⟩)))) = cls (pair (lit "Success") (pair (σ11 ⟨"idUE", .msg⟩) (pair (σ11 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ11 ⟨"Ksession", .msg⟩) (σ11 ⟨"idSN", .msg⟩))])))) := (parts eq24.symm).2
  have eq26 : cls (pair (σ6 ⟨"idUE", .msg⟩) (pair (σ6 ⟨"supi", .msg⟩) (σ6 ⟨"Kseaf", .msg⟩))) = cls (pair (σ11 ⟨"idUE", .msg⟩) (pair (σ11 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ11 ⟨"Ksession", .msg⟩) (σ11 ⟨"idSN", .msg⟩))]))) := (parts eq25).2
  have eq27 : cls (pair (σ6 ⟨"supi", .msg⟩) (σ6 ⟨"Kseaf", .msg⟩)) = cls (pair (σ11 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ11 ⟨"Ksession", .msg⟩) (σ11 ⟨"idSN", .msg⟩))])) := (parts eq26).2
  have eq28 : cls (σ6 ⟨"Kseaf", .msg⟩) = cls (.app "KDF" [(pair (σ11 ⟨"Ksession", .msg⟩) (σ11 ⟨"idSN", .msg⟩))]) := (parts eq27).2
  have eq29 : cls (.app "KDF" [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))]) = cls (.app "KDF" [(pair (σ11 ⟨"Ksession", .msg⟩) (σ11 ⟨"idSN", .msg⟩))]) := (((eq17.trans eq22).trans eq23.symm).trans eq28)
  have eq30 : cls (pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩)) = cls (pair (σ11 ⟨"Ksession", .msg⟩) (σ11 ⟨"idSN", .msg⟩)) := TamarinDyLean.free_application_argument sessionSig (f := "KDF") (xs := [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))]) (ys := [(pair (σ11 ⟨"Ksession", .msg⟩) (σ11 ⟨"idSN", .msg⟩))]) (by decide +kernel) (by decide : sourceTheory.sig.hasSym "KDF" 1 = true) (by decide : sourceTheory.sig.hasSym "KDF" 1 = true) eq29 0 rfl rfl (sourceTheory.built_term (by intro h; contradiction) fire2.sorted (.app "pair" [(.var ⟨"Ksession", .msg⟩), (.var ⟨"idSN", .msg⟩)]) (by decide +kernel)) (sourceTheory.built_term (by intro h; contradiction) fire11.sorted (.app "pair" [(.var ⟨"Ksession", .msg⟩), (.var ⟨"idSN", .msg⟩)]) (by decide +kernel))
  have eq31 : cls (σ2 ⟨"Ksession", .msg⟩) = cls (σ11 ⟨"Ksession", .msg⟩) := (parts eq30).1
  have eq32 : cls (.app "PRF" [(σ18 ⟨"Rue1", .msg⟩), (σ18 ⟨"Rprekey", .msg⟩), (σ18 ⟨"Rausf", .msg⟩)]) = cls (σ11 ⟨"Ksession", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[13]?) args18)
  have eq33 : cls (.app "PRF" [(σ4 ⟨"Rue1", .msg⟩), (σ4 ⟨"Rprekey", .msg⟩), (σ4 ⟨"Rausf", .msg⟩)]) = cls (.app "PRF" [(σ18 ⟨"Rue1", .msg⟩), (σ18 ⟨"Rprekey", .msg⟩), (σ18 ⟨"Rausf", .msg⟩)]) := ((eq16.trans eq31).trans eq32.symm)
  have eq34 : cls (σ4 ⟨"Rausf", .msg⟩) = cls (σ18 ⟨"Rausf", .msg⟩) := TamarinDyLean.free_application_argument sessionSig (f := "PRF") (xs := [(σ4 ⟨"Rue1", .msg⟩), (σ4 ⟨"Rprekey", .msg⟩), (σ4 ⟨"Rausf", .msg⟩)]) (ys := [(σ18 ⟨"Rue1", .msg⟩), (σ18 ⟨"Rprekey", .msg⟩), (σ18 ⟨"Rausf", .msg⟩)]) (by decide +kernel) (by decide : sourceTheory.sig.hasSym "PRF" 3 = true) (by decide : sourceTheory.sig.hasSym "PRF" 3 = true) eq33 2 rfl rfl (sourceTheory.built_term (by intro h; contradiction) fire4.sorted (.var ⟨"Rausf", .msg⟩) (by decide +kernel)) (sourceTheory.built_term (by intro h; contradiction) fire18.sorted (.var ⟨"Rausf", .msg⟩) (by decide +kernel))
  have eq35 : cls (σ30 ⟨"Rausf", .fresh⟩) = cls (σ18 ⟨"Rausf", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[6]?) args30)
  have eq36 : cls (σ7 ⟨"Rausf", .fresh⟩) = cls (σ30 ⟨"Rausf", .fresh⟩) := ((eq15.trans eq34).trans eq35.symm)
  have same7_30 := fire7.sameAllocation fire30 valid (by decide +kernel) eq36 (List.getElem_mem (n := 1) (by change 1 < 3; decide)) (List.getElem_mem (n := 1) (by change 1 < 3; decide))
  have project38 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[0]?.bind (fun (f : GFact FV PV E) => f.args[8]?)) same7_30
  change some (cls (σ7 ⟨"supi", .msg⟩)) = some (cls (σ30 ⟨"supi", .msg⟩)) at project38
  have eq40 : cls (σ7 ⟨"supi", .msg⟩) = cls (σ30 ⟨"supi", .msg⟩) := Option.some.inj project38
  have eq41 : cls (σ30 ⟨"supi", .msg⟩) = cls (σ18 ⟨"supi", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[9]?) args30)
  have eq42 : cls (σ18 ⟨"supi", .msg⟩) = cls (σ11 ⟨"supi", .msg⟩) := Option.some.inj (congrArg (fun xs : List Q => xs[9]?) args18)
  have eq43 : cls (σ6 ⟨"supi", .msg⟩) = cls (σ11 ⟨"supi", .msg⟩) := (parts eq27).1
  have eq44 : cls msg_t = cls (σ6 ⟨"supi", .msg⟩) := (((((((eq11.trans eq12.symm).trans eq13.symm).trans eq14.symm).trans eq40).trans eq41).trans eq42).trans eq43.symm)
  have eq45 : cls (pair (lit "supi") msg_t) = cls (pair (lit "supi") (σ6 ⟨"supi", .msg⟩)) := TamarinDyLean.cls_app_congr "pair" [] [(lit "supi"), msg_t] [(lit "supi"), (σ6 ⟨"supi", .msg⟩)] (show [cls (lit "supi"), cls msg_t] = [cls (lit "supi"), cls (σ6 ⟨"supi", .msg⟩)] from (congr (congrArg List.cons rfl) (congr (congrArg List.cons eq44) rfl)))
  have eq46 : cls (pair (lit "SEAF") (pair (lit "supi") msg_t)) = cls (pair (lit "SEAF") (pair (lit "supi") (σ6 ⟨"supi", .msg⟩))) := TamarinDyLean.cls_app_congr "pair" [] [(lit "SEAF"), (pair (lit "supi") msg_t)] [(lit "SEAF"), (pair (lit "supi") (σ6 ⟨"supi", .msg⟩))] (show [cls (lit "SEAF"), cls (pair (lit "supi") msg_t)] = [cls (lit "SEAF"), cls (pair (lit "supi") (σ6 ⟨"supi", .msg⟩))] from (congr (congrArg List.cons rfl) (congr (congrArg List.cons eq45) rfl)))
  have eq47 : cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") msg_t))) = cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") (σ6 ⟨"supi", .msg⟩)))) := TamarinDyLean.cls_app_congr "pair" [] [(lit "AUSF"), (pair (lit "SEAF") (pair (lit "supi") msg_t))] [(lit "AUSF"), (pair (lit "SEAF") (pair (lit "supi") (σ6 ⟨"supi", .msg⟩)))] (show [cls (lit "AUSF"), cls (pair (lit "SEAF") (pair (lit "supi") msg_t))] = [cls (lit "AUSF"), cls (pair (lit "SEAF") (pair (lit "supi") (σ6 ⟨"supi", .msg⟩)))] from (congr (congrArg List.cons rfl) (congr (congrArg List.cons eq46) rfl)))
  have witness := (fire6.firingAt valid).action sourceTheory.rules[29].actions[6] (List.getElem_mem ..)
  change ex.trace.actionOccursAt ⟨"Running",false,[cls (σ6 ⟨"idSN", .msg⟩), cls (σ6 ⟨"idAUSF", .msg⟩), cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") (σ6 ⟨"supi", .msg⟩))))]⟩ ((i6+1 : Nat) : Rat) at witness
  have argsEq : [cls (σ6 ⟨"idSN", .msg⟩), cls (σ6 ⟨"idAUSF", .msg⟩), cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") (σ6 ⟨"supi", .msg⟩))))] = [cls msg_SEAF, cls msg_AUSF, cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") msg_t)))] := (congr (congrArg List.cons eq3) (congr (congrArg List.cons eq7) (congr (congrArg List.cons eq47.symm) rfl)))
  rw [argsEq] at witness
  exact ⟨((i6+1 : Nat) : Rat), witness⟩

#tamarin_check_axioms proof
end «5G_EAP_TLS».Non_inject_agreement_AUSF_SEAF_supi_noRev
