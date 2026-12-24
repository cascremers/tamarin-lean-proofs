import External._5g_eap_tls.pk_ausf_source.ProtectedChannel
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace «5G_EAP_TLS».Registration
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Each subscriber observation can be traced through registration, including
the ones delivered to the serving network over a tagged channel. -/
def Registered (tr : Trace FV PV E) (x : M) : Prop :=
  ∃ (id : M) (u : Rat), tr.actionOccursAt ⟨"UE_Init",false,[cls id,cls x]⟩ u

theorem Secret_supiUE {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {msg_n : M} {time_i : Rat} (seen : tr.actionOccursAt ⟨"Secret_supiUE",false,[cls msg_n]⟩ time_i) : Registered tr msg_n := by
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission valid seen
    []
    (by simp)
  change ep ∈ [(sourceTheory.rules[12], sourceTheory.rules[12].actions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[12].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[11], sourceTheory.rules[11].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[11].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[4], sourceTheory.rules[4].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  have eq0 : cls (σ1 ⟨"supi", .msg⟩) = cls msg_n := (List.cons.inj args1).1
  have eq2 : cls (σ2 ⟨"supi", .fresh⟩) = cls (σ1 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj args2).2).1
  have eq9 : cls (σ3 ⟨"supi", .fresh⟩) = cls (σ2 ⟨"supi", .fresh⟩) := (List.cons.inj (List.cons.inj args3).2).1
  have witness := fire3.action sourceTheory.rules[4].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"UE_Init",false,[cls (σ3 ⟨"idUE", .pub⟩), cls (σ3 ⟨"supi", .fresh⟩)]⟩ t3 at witness
  have arg1 : cls (σ3 ⟨"supi", .fresh⟩) = cls msg_n := ((eq9.trans eq2).trans eq0)
  have argsEq : [cls (σ3 ⟨"idUE", .pub⟩), cls (σ3 ⟨"supi", .fresh⟩)] = [cls (σ3 ⟨"idUE", .pub⟩), cls msg_n] := (congr (congrArg List.cons rfl) (congr (congrArg List.cons arg1) rfl))
  rw [argsEq] at witness
  exact ⟨(σ3 ⟨"idUE", .pub⟩), t3, witness⟩


theorem Secret_supiSEAF {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {msg_n : M} {time_i : Rat} (seen : tr.actionOccursAt ⟨"Secret_supiSEAF",false,[cls msg_n]⟩ time_i) : Registered tr msg_n := by
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission valid seen
    []
    (by simp)
  change ep ∈ [(sourceTheory.rules[29], sourceTheory.rules[29].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep, member, σ2, t2, lt2, fire2, args2⟩ := transmission fire1 sourceTheory.rules[29].premises[1] (List.getElem_mem ..) rfl
    [⟨3, [.left], "authReq_succ"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl
      change some (field [.left] (cls (pair (lit "authReq_succ") (pair (lit "Success") (pair (σ1 ⟨"idUE", .msg⟩) (pair (σ1 ⟨"supi", .msg⟩) (σ1 ⟨"Kseaf", .msg⟩))))))) = some (cls (lit "authReq_succ"))
      simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[24], sourceTheory.rules[24].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  obtain ⟨ep,member,σ4,t4,lt4,fire4,fact4⟩ := fire3.origin sourceTheory.rules[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
  obtain ⟨ep,member,σ5,t5,lt5,fire5,fact5⟩ := fire4.origin sourceTheory.rules[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[16], sourceTheory.rules[16].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args5 := congrArg (fun f : GFact FV PV E => f.args) fact5
  obtain ⟨ep, member, σ6, t6, lt6, fire6, args6⟩ := transmission fire5 sourceTheory.rules[16].premises[1] (List.getElem_mem ..) rfl
    [⟨3, [.left], "agresp"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl
      change some (field [.left] (cls (pair (lit "agresp") (pair (σ5 ⟨"idUE", .msg⟩) (pair (σ5 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))))) = some (cls (lit "agresp"))
      simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[15], sourceTheory.rules[15].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨ep,member,σ7,t7,lt7,fire7,fact7⟩ := fire6.origin sourceTheory.rules[15].premises[2] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[11], sourceTheory.rules[11].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args7 := congrArg (fun f : GFact FV PV E => f.args) fact7
  obtain ⟨ep,member,σ8,t8,lt8,fire8,fact8⟩ := fire7.origin sourceTheory.rules[11].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[4], sourceTheory.rules[4].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args8 := congrArg (fun f : GFact FV PV E => f.args) fact8
  have eq0 : cls (σ1 ⟨"supi", .msg⟩) = cls msg_n := (List.cons.inj args1).1
  have eq3 : cls (pair (lit "authReq_succ") (pair (lit "Success") (pair (σ2 ⟨"idUE", .msg⟩) (pair (σ2 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))]))))) = cls (pair (lit "authReq_succ") (pair (lit "Success") (pair (σ1 ⟨"idUE", .msg⟩) (pair (σ1 ⟨"supi", .msg⟩) (σ1 ⟨"Kseaf", .msg⟩))))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).1
  have eq4 : cls (pair (lit "Success") (pair (σ2 ⟨"idUE", .msg⟩) (pair (σ2 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))])))) = cls (pair (lit "Success") (pair (σ1 ⟨"idUE", .msg⟩) (pair (σ1 ⟨"supi", .msg⟩) (σ1 ⟨"Kseaf", .msg⟩)))) := (parts eq3).2
  have eq5 : cls (pair (σ2 ⟨"idUE", .msg⟩) (pair (σ2 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))]))) = cls (pair (σ1 ⟨"idUE", .msg⟩) (pair (σ1 ⟨"supi", .msg⟩) (σ1 ⟨"Kseaf", .msg⟩))) := (parts eq4).2
  have eq7 : cls (pair (σ2 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))])) = cls (pair (σ1 ⟨"supi", .msg⟩) (σ1 ⟨"Kseaf", .msg⟩)) := (parts eq5).2
  have eq8 : cls (σ2 ⟨"supi", .msg⟩) = cls (σ1 ⟨"supi", .msg⟩) := (parts eq7).1
  have eq21 : cls (σ3 ⟨"supi", .msg⟩) = cls (σ2 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).2).2).2).2).2).2).1
  have eq42 : cls (σ4 ⟨"supi", .msg⟩) = cls (σ3 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).2).2).2).2).2).2).2).1
  have eq54 : cls (σ5 ⟨"supi", .msg⟩) = cls (σ4 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args5).2).2).2).2).2).2).2).2).1
  have eq57 : cls (pair (lit "agresp") (pair (σ6 ⟨"idUE", .msg⟩) (pair (σ6 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))) = cls (pair (lit "agresp") (pair (σ5 ⟨"idUE", .msg⟩) (pair (σ5 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args6).2).2).2).1
  have eq58 : cls (pair (σ6 ⟨"idUE", .msg⟩) (pair (σ6 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS"))) = cls (pair (σ5 ⟨"idUE", .msg⟩) (pair (σ5 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS"))) := (parts eq57).2
  have eq60 : cls (pair (σ6 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")) = cls (pair (σ5 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")) := (parts eq58).2
  have eq61 : cls (σ6 ⟨"supi", .msg⟩) = cls (σ5 ⟨"supi", .msg⟩) := (parts eq60).1
  have eq64 : cls (σ7 ⟨"supi", .fresh⟩) = cls (σ6 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args7).2).2).1
  have eq68 : cls (σ8 ⟨"supi", .fresh⟩) = cls (σ7 ⟨"supi", .fresh⟩) := (List.cons.inj (List.cons.inj args8).2).1
  have witness := fire8.action sourceTheory.rules[4].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"UE_Init",false,[cls (σ8 ⟨"idUE", .pub⟩), cls (σ8 ⟨"supi", .fresh⟩)]⟩ t8 at witness
  have arg1 : cls (σ8 ⟨"supi", .fresh⟩) = cls msg_n := (((((((eq68.trans eq64).trans eq61).trans eq54).trans eq42).trans eq21).trans eq8).trans eq0)
  have argsEq : [cls (σ8 ⟨"idUE", .pub⟩), cls (σ8 ⟨"supi", .fresh⟩)] = [cls (σ8 ⟨"idUE", .pub⟩), cls msg_n] := (congr (congrArg List.cons rfl) (congr (congrArg List.cons arg1) rfl))
  rw [argsEq] at witness
  exact ⟨(σ8 ⟨"idUE", .pub⟩), t8, witness⟩


theorem Secret_supiAUSF {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {msg_n : M} {time_i : Rat} (seen : tr.actionOccursAt ⟨"Secret_supiAUSF",false,[cls msg_n]⟩ time_i) : Registered tr msg_n := by
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission valid seen
    []
    (by simp)
  change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[24], sourceTheory.rules[24].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  obtain ⟨ep,member,σ4,t4,lt4,fire4,fact4⟩ := fire3.origin sourceTheory.rules[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[16], sourceTheory.rules[16].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
  obtain ⟨ep, member, σ5, t5, lt5, fire5, args5⟩ := transmission fire4 sourceTheory.rules[16].premises[1] (List.getElem_mem ..) rfl
    [⟨3, [.left], "agresp"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl
      change some (field [.left] (cls (pair (lit "agresp") (pair (σ4 ⟨"idUE", .msg⟩) (pair (σ4 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))))) = some (cls (lit "agresp"))
      simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[15], sourceTheory.rules[15].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨ep,member,σ6,t6,lt6,fire6,fact6⟩ := fire5.origin sourceTheory.rules[15].premises[2] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[11], sourceTheory.rules[11].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args6 := congrArg (fun f : GFact FV PV E => f.args) fact6
  obtain ⟨ep,member,σ7,t7,lt7,fire7,fact7⟩ := fire6.origin sourceTheory.rules[11].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[4], sourceTheory.rules[4].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args7 := congrArg (fun f : GFact FV PV E => f.args) fact7
  have eq0 : cls (σ1 ⟨"supi", .msg⟩) = cls msg_n := (List.cons.inj args1).1
  have eq12 : cls (σ2 ⟨"supi", .msg⟩) = cls (σ1 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).2).2).2).2).2).1
  have eq33 : cls (σ3 ⟨"supi", .msg⟩) = cls (σ2 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).2).2).2).2).2).2).1
  have eq45 : cls (σ4 ⟨"supi", .msg⟩) = cls (σ3 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).2).2).2).2).2).2).1
  have eq48 : cls (pair (lit "agresp") (pair (σ5 ⟨"idUE", .msg⟩) (pair (σ5 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))) = cls (pair (lit "agresp") (pair (σ4 ⟨"idUE", .msg⟩) (pair (σ4 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args5).2).2).2).1
  have eq49 : cls (pair (σ5 ⟨"idUE", .msg⟩) (pair (σ5 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS"))) = cls (pair (σ4 ⟨"idUE", .msg⟩) (pair (σ4 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS"))) := (parts eq48).2
  have eq51 : cls (pair (σ5 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")) = cls (pair (σ4 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")) := (parts eq49).2
  have eq52 : cls (σ5 ⟨"supi", .msg⟩) = cls (σ4 ⟨"supi", .msg⟩) := (parts eq51).1
  have eq55 : cls (σ6 ⟨"supi", .fresh⟩) = cls (σ5 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args6).2).2).1
  have eq59 : cls (σ7 ⟨"supi", .fresh⟩) = cls (σ6 ⟨"supi", .fresh⟩) := (List.cons.inj (List.cons.inj args7).2).1
  have witness := fire7.action sourceTheory.rules[4].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"UE_Init",false,[cls (σ7 ⟨"idUE", .pub⟩), cls (σ7 ⟨"supi", .fresh⟩)]⟩ t7 at witness
  have arg1 : cls (σ7 ⟨"supi", .fresh⟩) = cls msg_n := ((((((eq59.trans eq55).trans eq52).trans eq45).trans eq33).trans eq12).trans eq0)
  have argsEq : [cls (σ7 ⟨"idUE", .pub⟩), cls (σ7 ⟨"supi", .fresh⟩)] = [cls (σ7 ⟨"idUE", .pub⟩), cls msg_n] := (congr (congrArg List.cons rfl) (congr (congrArg List.cons arg1) rfl))
  rw [argsEq] at witness
  exact ⟨(σ7 ⟨"idUE", .pub⟩), t7, witness⟩


theorem Secret_supiUDM {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {msg_n : M} {time_i : Rat} (seen : tr.actionOccursAt ⟨"Secret_supiUDM",false,[cls msg_n]⟩ time_i) : Registered tr msg_n := by
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission valid seen
    []
    (by simp)
  change ep ∈ [(sourceTheory.rules[15], sourceTheory.rules[15].actions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[15].premises[2] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[11], sourceTheory.rules[11].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[11].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[4], sourceTheory.rules[4].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  have eq0 : cls (σ1 ⟨"supi", .msg⟩) = cls msg_n := (List.cons.inj args1).1
  have eq3 : cls (σ2 ⟨"supi", .fresh⟩) = cls (σ1 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).1
  have eq7 : cls (σ3 ⟨"supi", .fresh⟩) = cls (σ2 ⟨"supi", .fresh⟩) := (List.cons.inj (List.cons.inj args3).2).1
  have witness := fire3.action sourceTheory.rules[4].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"UE_Init",false,[cls (σ3 ⟨"idUE", .pub⟩), cls (σ3 ⟨"supi", .fresh⟩)]⟩ t3 at witness
  have arg1 : cls (σ3 ⟨"supi", .fresh⟩) = cls msg_n := ((eq7.trans eq3).trans eq0)
  have argsEq : [cls (σ3 ⟨"idUE", .pub⟩), cls (σ3 ⟨"supi", .fresh⟩)] = [cls (σ3 ⟨"idUE", .pub⟩), cls msg_n] := (congr (congrArg List.cons rfl) (congr (congrArg List.cons arg1) rfl))
  rw [argsEq] at witness
  exact ⟨(σ3 ⟨"idUE", .pub⟩), t3, witness⟩


theorem Secret_supiUEConf {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {msg_n : M} {time_i : Rat} (seen : tr.actionOccursAt ⟨"Secret_supiUEConf",false,[cls msg_n]⟩ time_i) : Registered tr msg_n := by
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission valid seen
    []
    (by simp)
  change ep ∈ [(sourceTheory.rules[35], sourceTheory.rules[35].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[35].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[30], sourceTheory.rules[30].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[30].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[26], sourceTheory.rules[26].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  obtain ⟨ep,member,σ4,t4,lt4,fire4,fact4⟩ := fire3.origin sourceTheory.rules[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[22], sourceTheory.rules[22].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
  obtain ⟨ep,member,σ5,t5,lt5,fire5,fact5⟩ := fire4.origin sourceTheory.rules[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[18], sourceTheory.rules[18].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args5 := congrArg (fun f : GFact FV PV E => f.args) fact5
  obtain ⟨ep,member,σ6,t6,lt6,fire6,fact6⟩ := fire5.origin sourceTheory.rules[18].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[12], sourceTheory.rules[12].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args6 := congrArg (fun f : GFact FV PV E => f.args) fact6
  obtain ⟨ep,member,σ7,t7,lt7,fire7,fact7⟩ := fire6.origin sourceTheory.rules[12].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[11], sourceTheory.rules[11].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  have args7 := congrArg (fun f : GFact FV PV E => f.args) fact7
  obtain ⟨ep,member,σ8,t8,lt8,fire8,fact8⟩ := fire7.origin sourceTheory.rules[11].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[4], sourceTheory.rules[4].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args8 := congrArg (fun f : GFact FV PV E => f.args) fact8
  have eq0 : cls (σ1 ⟨"supi", .msg⟩) = cls msg_n := (List.cons.inj args1).1
  have eq7 : cls (σ2 ⟨"supi", .msg⟩) = cls (σ1 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).2).2).1
  have eq25 : cls (σ3 ⟨"supi", .msg⟩) = cls (σ2 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).2).2).2).1
  have eq41 : cls (σ4 ⟨"supi", .msg⟩) = cls (σ3 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).2).2).2).2).1
  have eq56 : cls (σ5 ⟨"supi", .msg⟩) = cls (σ4 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args5).2).2).2).2).2).1
  have eq66 : cls (σ6 ⟨"supi", .msg⟩) = cls (σ5 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args6).2).2).2).2).2).1
  have eq71 : cls (σ7 ⟨"supi", .fresh⟩) = cls (σ6 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj args7).2).1
  have eq78 : cls (σ8 ⟨"supi", .fresh⟩) = cls (σ7 ⟨"supi", .fresh⟩) := (List.cons.inj (List.cons.inj args8).2).1
  have witness := fire8.action sourceTheory.rules[4].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"UE_Init",false,[cls (σ8 ⟨"idUE", .pub⟩), cls (σ8 ⟨"supi", .fresh⟩)]⟩ t8 at witness
  have arg1 : cls (σ8 ⟨"supi", .fresh⟩) = cls msg_n := (((((((eq78.trans eq71).trans eq66).trans eq56).trans eq41).trans eq25).trans eq7).trans eq0)
  have argsEq : [cls (σ8 ⟨"idUE", .pub⟩), cls (σ8 ⟨"supi", .fresh⟩)] = [cls (σ8 ⟨"idUE", .pub⟩), cls msg_n] := (congr (congrArg List.cons rfl) (congr (congrArg List.cons arg1) rfl))
  rw [argsEq] at witness
  exact ⟨(σ8 ⟨"idUE", .pub⟩), t8, witness⟩


theorem Secret_supiSEAFConf {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {msg_n : M} {time_i : Rat} (seen : tr.actionOccursAt ⟨"Secret_supiSEAFConf",false,[cls msg_n]⟩ time_i) : Registered tr msg_n := by
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission valid seen
    []
    (by simp)
  change ep ∈ [(sourceTheory.rules[34], sourceTheory.rules[34].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[34].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[31], sourceTheory.rules[31].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[29], sourceTheory.rules[29].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  obtain ⟨ep, member, σ4, t4, lt4, fire4, args4⟩ := transmission fire3 sourceTheory.rules[29].premises[1] (List.getElem_mem ..) rfl
    [⟨3, [.left], "authReq_succ"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl
      change some (field [.left] (cls (pair (lit "authReq_succ") (pair (lit "Success") (pair (σ3 ⟨"idUE", .msg⟩) (pair (σ3 ⟨"supi", .msg⟩) (σ3 ⟨"Kseaf", .msg⟩))))))) = some (cls (lit "authReq_succ"))
      simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨ep,member,σ5,t5,lt5,fire5,fact5⟩ := fire4.origin sourceTheory.rules[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[24], sourceTheory.rules[24].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args5 := congrArg (fun f : GFact FV PV E => f.args) fact5
  obtain ⟨ep,member,σ6,t6,lt6,fire6,fact6⟩ := fire5.origin sourceTheory.rules[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args6 := congrArg (fun f : GFact FV PV E => f.args) fact6
  obtain ⟨ep,member,σ7,t7,lt7,fire7,fact7⟩ := fire6.origin sourceTheory.rules[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[16], sourceTheory.rules[16].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args7 := congrArg (fun f : GFact FV PV E => f.args) fact7
  obtain ⟨ep, member, σ8, t8, lt8, fire8, args8⟩ := transmission fire7 sourceTheory.rules[16].premises[1] (List.getElem_mem ..) rfl
    [⟨3, [.left], "agresp"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl
      change some (field [.left] (cls (pair (lit "agresp") (pair (σ7 ⟨"idUE", .msg⟩) (pair (σ7 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))))) = some (cls (lit "agresp"))
      simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[15], sourceTheory.rules[15].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨ep,member,σ9,t9,lt9,fire9,fact9⟩ := fire8.origin sourceTheory.rules[15].premises[2] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[11], sourceTheory.rules[11].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args9 := congrArg (fun f : GFact FV PV E => f.args) fact9
  obtain ⟨ep,member,σ10,t10,lt10,fire10,fact10⟩ := fire9.origin sourceTheory.rules[11].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[4], sourceTheory.rules[4].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args10 := congrArg (fun f : GFact FV PV E => f.args) fact10
  have eq0 : cls (σ1 ⟨"supi", .msg⟩) = cls msg_n := (List.cons.inj args1).1
  have eq12 : cls (σ2 ⟨"supi", .msg⟩) = cls (σ1 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).2).2).2).2).2).2).2).1
  have eq25 : cls (σ3 ⟨"supi", .msg⟩) = cls (σ2 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).2).2).2).2).2).2).2).2).1
  have eq29 : cls (pair (lit "authReq_succ") (pair (lit "Success") (pair (σ4 ⟨"idUE", .msg⟩) (pair (σ4 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ4 ⟨"Ksession", .msg⟩) (σ4 ⟨"idSN", .msg⟩))]))))) = cls (pair (lit "authReq_succ") (pair (lit "Success") (pair (σ3 ⟨"idUE", .msg⟩) (pair (σ3 ⟨"supi", .msg⟩) (σ3 ⟨"Kseaf", .msg⟩))))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).2).1
  have eq30 : cls (pair (lit "Success") (pair (σ4 ⟨"idUE", .msg⟩) (pair (σ4 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ4 ⟨"Ksession", .msg⟩) (σ4 ⟨"idSN", .msg⟩))])))) = cls (pair (lit "Success") (pair (σ3 ⟨"idUE", .msg⟩) (pair (σ3 ⟨"supi", .msg⟩) (σ3 ⟨"Kseaf", .msg⟩)))) := (parts eq29).2
  have eq31 : cls (pair (σ4 ⟨"idUE", .msg⟩) (pair (σ4 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ4 ⟨"Ksession", .msg⟩) (σ4 ⟨"idSN", .msg⟩))]))) = cls (pair (σ3 ⟨"idUE", .msg⟩) (pair (σ3 ⟨"supi", .msg⟩) (σ3 ⟨"Kseaf", .msg⟩))) := (parts eq30).2
  have eq33 : cls (pair (σ4 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ4 ⟨"Ksession", .msg⟩) (σ4 ⟨"idSN", .msg⟩))])) = cls (pair (σ3 ⟨"supi", .msg⟩) (σ3 ⟨"Kseaf", .msg⟩)) := (parts eq31).2
  have eq34 : cls (σ4 ⟨"supi", .msg⟩) = cls (σ3 ⟨"supi", .msg⟩) := (parts eq33).1
  have eq47 : cls (σ5 ⟨"supi", .msg⟩) = cls (σ4 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args5).2).2).2).2).2).2).2).2).2).1
  have eq68 : cls (σ6 ⟨"supi", .msg⟩) = cls (σ5 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args6).2).2).2).2).2).2).2).2).2).1
  have eq80 : cls (σ7 ⟨"supi", .msg⟩) = cls (σ6 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args7).2).2).2).2).2).2).2).2).1
  have eq83 : cls (pair (lit "agresp") (pair (σ8 ⟨"idUE", .msg⟩) (pair (σ8 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))) = cls (pair (lit "agresp") (pair (σ7 ⟨"idUE", .msg⟩) (pair (σ7 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args8).2).2).2).1
  have eq84 : cls (pair (σ8 ⟨"idUE", .msg⟩) (pair (σ8 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS"))) = cls (pair (σ7 ⟨"idUE", .msg⟩) (pair (σ7 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS"))) := (parts eq83).2
  have eq86 : cls (pair (σ8 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")) = cls (pair (σ7 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")) := (parts eq84).2
  have eq87 : cls (σ8 ⟨"supi", .msg⟩) = cls (σ7 ⟨"supi", .msg⟩) := (parts eq86).1
  have eq90 : cls (σ9 ⟨"supi", .fresh⟩) = cls (σ8 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args9).2).2).1
  have eq94 : cls (σ10 ⟨"supi", .fresh⟩) = cls (σ9 ⟨"supi", .fresh⟩) := (List.cons.inj (List.cons.inj args10).2).1
  have witness := fire10.action sourceTheory.rules[4].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"UE_Init",false,[cls (σ10 ⟨"idUE", .pub⟩), cls (σ10 ⟨"supi", .fresh⟩)]⟩ t10 at witness
  have arg1 : cls (σ10 ⟨"supi", .fresh⟩) = cls msg_n := (((((((((eq94.trans eq90).trans eq87).trans eq80).trans eq68).trans eq47).trans eq34).trans eq25).trans eq12).trans eq0)
  have argsEq : [cls (σ10 ⟨"idUE", .pub⟩), cls (σ10 ⟨"supi", .fresh⟩)] = [cls (σ10 ⟨"idUE", .pub⟩), cls msg_n] := (congr (congrArg List.cons rfl) (congr (congrArg List.cons arg1) rfl))
  rw [argsEq] at witness
  exact ⟨(σ10 ⟨"idUE", .pub⟩), t10, witness⟩


theorem Secret_supiAUSFConf {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {msg_n : M} {time_i : Rat} (seen : tr.actionOccursAt ⟨"Secret_supiAUSFConf",false,[cls msg_n]⟩ time_i) : Registered tr msg_n := by
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission valid seen
    []
    (by simp)
  change ep ∈ [(sourceTheory.rules[32], sourceTheory.rules[32].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[32].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[24], sourceTheory.rules[24].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  obtain ⟨ep,member,σ4,t4,lt4,fire4,fact4⟩ := fire3.origin sourceTheory.rules[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
  obtain ⟨ep,member,σ5,t5,lt5,fire5,fact5⟩ := fire4.origin sourceTheory.rules[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[16], sourceTheory.rules[16].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args5 := congrArg (fun f : GFact FV PV E => f.args) fact5
  obtain ⟨ep, member, σ6, t6, lt6, fire6, args6⟩ := transmission fire5 sourceTheory.rules[16].premises[1] (List.getElem_mem ..) rfl
    [⟨3, [.left], "agresp"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl
      change some (field [.left] (cls (pair (lit "agresp") (pair (σ5 ⟨"idUE", .msg⟩) (pair (σ5 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))))) = some (cls (lit "agresp"))
      simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[15], sourceTheory.rules[15].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨ep,member,σ7,t7,lt7,fire7,fact7⟩ := fire6.origin sourceTheory.rules[15].premises[2] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[11], sourceTheory.rules[11].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args7 := congrArg (fun f : GFact FV PV E => f.args) fact7
  obtain ⟨ep,member,σ8,t8,lt8,fire8,fact8⟩ := fire7.origin sourceTheory.rules[11].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[4], sourceTheory.rules[4].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args8 := congrArg (fun f : GFact FV PV E => f.args) fact8
  have eq0 : cls (σ1 ⟨"supi", .msg⟩) = cls msg_n := (List.cons.inj args1).1
  have eq12 : cls (σ2 ⟨"supi", .msg⟩) = cls (σ1 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).2).2).2).2).2).1
  have eq29 : cls (σ3 ⟨"supi", .msg⟩) = cls (σ2 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).2).2).2).2).2).2).1
  have eq50 : cls (σ4 ⟨"supi", .msg⟩) = cls (σ3 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).2).2).2).2).2).2).2).1
  have eq62 : cls (σ5 ⟨"supi", .msg⟩) = cls (σ4 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args5).2).2).2).2).2).2).2).2).1
  have eq65 : cls (pair (lit "agresp") (pair (σ6 ⟨"idUE", .msg⟩) (pair (σ6 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))) = cls (pair (lit "agresp") (pair (σ5 ⟨"idUE", .msg⟩) (pair (σ5 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args6).2).2).2).1
  have eq66 : cls (pair (σ6 ⟨"idUE", .msg⟩) (pair (σ6 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS"))) = cls (pair (σ5 ⟨"idUE", .msg⟩) (pair (σ5 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS"))) := (parts eq65).2
  have eq68 : cls (pair (σ6 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")) = cls (pair (σ5 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")) := (parts eq66).2
  have eq69 : cls (σ6 ⟨"supi", .msg⟩) = cls (σ5 ⟨"supi", .msg⟩) := (parts eq68).1
  have eq72 : cls (σ7 ⟨"supi", .fresh⟩) = cls (σ6 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args7).2).2).1
  have eq76 : cls (σ8 ⟨"supi", .fresh⟩) = cls (σ7 ⟨"supi", .fresh⟩) := (List.cons.inj (List.cons.inj args8).2).1
  have witness := fire8.action sourceTheory.rules[4].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"UE_Init",false,[cls (σ8 ⟨"idUE", .pub⟩), cls (σ8 ⟨"supi", .fresh⟩)]⟩ t8 at witness
  have arg1 : cls (σ8 ⟨"supi", .fresh⟩) = cls msg_n := (((((((eq76.trans eq72).trans eq69).trans eq62).trans eq50).trans eq29).trans eq12).trans eq0)
  have argsEq : [cls (σ8 ⟨"idUE", .pub⟩), cls (σ8 ⟨"supi", .fresh⟩)] = [cls (σ8 ⟨"idUE", .pub⟩), cls msg_n] := (congr (congrArg List.cons rfl) (congr (congrArg List.cons arg1) rfl))
  rw [argsEq] at witness
  exact ⟨(σ8 ⟨"idUE", .pub⟩), t8, witness⟩


theorem Secret_supiUDMConf {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {msg_n : M} {time_i : Rat} (seen : tr.actionOccursAt ⟨"Secret_supiUDMConf",false,[cls msg_n]⟩ time_i) : Registered tr msg_n := by
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission valid seen
    []
    (by simp)
  change ep ∈ [(sourceTheory.rules[33], sourceTheory.rules[33].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[33].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[15], sourceTheory.rules[15].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[15].premises[2] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[11], sourceTheory.rules[11].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  obtain ⟨ep,member,σ4,t4,lt4,fire4,fact4⟩ := fire3.origin sourceTheory.rules[11].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[4], sourceTheory.rules[4].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
  have eq0 : cls (σ1 ⟨"supi", .msg⟩) = cls msg_n := (List.cons.inj args1).1
  have eq6 : cls (σ2 ⟨"supi", .msg⟩) = cls (σ1 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).2).1
  have eq10 : cls (σ3 ⟨"supi", .fresh⟩) = cls (σ2 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).1
  have eq14 : cls (σ4 ⟨"supi", .fresh⟩) = cls (σ3 ⟨"supi", .fresh⟩) := (List.cons.inj (List.cons.inj args4).2).1
  have witness := fire4.action sourceTheory.rules[4].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"UE_Init",false,[cls (σ4 ⟨"idUE", .pub⟩), cls (σ4 ⟨"supi", .fresh⟩)]⟩ t4 at witness
  have arg1 : cls (σ4 ⟨"supi", .fresh⟩) = cls msg_n := (((eq14.trans eq10).trans eq6).trans eq0)
  have argsEq : [cls (σ4 ⟨"idUE", .pub⟩), cls (σ4 ⟨"supi", .fresh⟩)] = [cls (σ4 ⟨"idUE", .pub⟩), cls msg_n] := (congr (congrArg List.cons rfl) (congr (congrArg List.cons arg1) rfl))
  rw [argsEq] at witness
  exact ⟨(σ4 ⟨"idUE", .pub⟩), t4, witness⟩


end «5G_EAP_TLS».Registration
