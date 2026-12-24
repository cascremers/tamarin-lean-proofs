import External._5g_eap_tls.pk_ausf_source.ProtectedChannel
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace «5G_EAP_TLS».Non_inject_agreement_UDM_AUSF_supi_noRev
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : «5G_EAP_TLS».Non_inject_agreement_UDM_AUSF_supi_noRev := by
  intro tr adm θ _ msg_UDM _ msg_AUSF _ msg_t _ time_i seen
  apply Or.inl
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission adm.1 seen
    [⟨2, [.left], "UDM"⟩, ⟨2, [.right, .left], "AUSF"⟩, ⟨2, [.right, .right, .left], "supi"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl
      · change some (field [.left] (cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "supi") msg_t))))) = some (cls (lit "UDM"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "supi") msg_t))))) = some (cls (lit "AUSF"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .right, .left] (cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "supi") msg_t))))) = some (cls (lit "supi"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[33], sourceTheory.rules[33].actions[2])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep, member, σ2, t2, lt2, fire2, args2⟩ := transmission fire1 sourceTheory.rules[33].premises[1] (List.getElem_mem ..) rfl
    [⟨3, [.left], "succ_confirm"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl
      change some (field [.left] (cls (pair (lit "succ_confirm") (pair (σ1 ⟨"supi", .msg⟩) (lit "Success"))))) = some (cls (lit "succ_confirm"))
      simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[32], sourceTheory.rules[32].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[32].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  obtain ⟨ep,member,σ4,t4,lt4,fire4,fact4⟩ := fire3.origin sourceTheory.rules[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[24], sourceTheory.rules[24].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
  obtain ⟨ep,member,σ5,t5,lt5,fire5,fact5⟩ := fire4.origin sourceTheory.rules[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args5 := congrArg (fun f : GFact FV PV E => f.args) fact5
  obtain ⟨ep,member,σ6,t6,lt6,fire6,fact6⟩ := fire5.origin sourceTheory.rules[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[16], sourceTheory.rules[16].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args6 := congrArg (fun f : GFact FV PV E => f.args) fact6
  have eq0 : cls (σ1 ⟨"idUDM", .msg⟩) = cls msg_UDM := (List.cons.inj args1).1
  have eq1 : cls (σ1 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (List.cons.inj (List.cons.inj args1).2).1
  have eq2 : cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "supi") (σ1 ⟨"supi", .msg⟩)))) = cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "supi") msg_t))) := (List.cons.inj (List.cons.inj (List.cons.inj args1).2).2).1
  have eq3 : cls (pair (lit "AUSF") (pair (lit "supi") (σ1 ⟨"supi", .msg⟩))) = cls (pair (lit "AUSF") (pair (lit "supi") msg_t)) := (parts eq2).2
  have eq4 : cls (pair (lit "supi") (σ1 ⟨"supi", .msg⟩)) = cls (pair (lit "supi") msg_t) := (parts eq3).2
  have eq5 : cls (σ1 ⟨"supi", .msg⟩) = cls msg_t := (parts eq4).2
  have eq6 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls (σ1 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args2).2).1
  have eq7 : cls (σ2 ⟨"idUDM", .msg⟩) = cls (σ1 ⟨"idUDM", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).1
  have eq8 : cls (pair (lit "succ_confirm") (pair (σ2 ⟨"supi", .msg⟩) (lit "Success"))) = cls (pair (lit "succ_confirm") (pair (σ1 ⟨"supi", .msg⟩) (lit "Success"))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).1
  have eq9 : cls (pair (σ2 ⟨"supi", .msg⟩) (lit "Success")) = cls (pair (σ1 ⟨"supi", .msg⟩) (lit "Success")) := (parts eq8).2
  have eq10 : cls (σ2 ⟨"supi", .msg⟩) = cls (σ1 ⟨"supi", .msg⟩) := (parts eq9).1
  have eq12 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls (σ2 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args3).2).1
  have eq13 : cls (σ3 ⟨"idUDM", .msg⟩) = cls (σ2 ⟨"idUDM", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).1
  have eq22 : cls (σ3 ⟨"supi", .msg⟩) = cls (σ2 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).2).2).2).2).2).2).1
  have eq29 : cls (σ4 ⟨"idAUSF", .msg⟩) = cls (σ3 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args4).2).1
  have eq30 : cls (σ4 ⟨"idUDM", .msg⟩) = cls (σ3 ⟨"idUDM", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).1
  have eq39 : cls (σ4 ⟨"supi", .msg⟩) = cls (σ3 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).2).2).2).2).2).2).2).1
  have eq45 : cls (σ5 ⟨"idAUSF", .msg⟩) = cls (σ4 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args5).2).1
  have eq46 : cls (σ5 ⟨"idUDM", .msg⟩) = cls (σ4 ⟨"idUDM", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args5).2).2).1
  have eq60 : cls (σ5 ⟨"supi", .msg⟩) = cls (σ4 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args5).2).2).2).2).2).2).2).2).2).1
  have eq63 : cls (σ6 ⟨"idAUSF", .msg⟩) = cls (σ5 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args6).2).1
  have eq64 : cls (σ6 ⟨"idUDM", .msg⟩) = cls (σ5 ⟨"idUDM", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args6).2).2).1
  have eq72 : cls (σ6 ⟨"supi", .msg⟩) = cls (σ5 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args6).2).2).2).2).2).2).2).2).1
  have witness := fire6.action sourceTheory.rules[16].actions[4] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"Running",false,[cls (σ6 ⟨"idAUSF", .msg⟩), cls (σ6 ⟨"idUDM", .msg⟩), cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "supi") (σ6 ⟨"supi", .msg⟩))))]⟩ t6 at witness
  have arg0 : cls (σ6 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (((((eq63.trans eq45).trans eq29).trans eq12).trans eq6).trans eq1)
  have arg1 : cls (σ6 ⟨"idUDM", .msg⟩) = cls msg_UDM := (((((eq64.trans eq46).trans eq30).trans eq13).trans eq7).trans eq0)
  have arg2 : cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "supi") (σ6 ⟨"supi", .msg⟩)))) = cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "supi") msg_t))) := (pairClassCong rfl (pairClassCong rfl (pairClassCong rfl (((((eq72.trans eq60).trans eq39).trans eq22).trans eq10).trans eq5))))
  have argsEq : [cls (σ6 ⟨"idAUSF", .msg⟩), cls (σ6 ⟨"idUDM", .msg⟩), cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "supi") (σ6 ⟨"supi", .msg⟩))))] = [cls msg_AUSF, cls msg_UDM, cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "supi") msg_t)))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons arg2) rfl)))
  rw [argsEq] at witness
  exact ⟨t6, witness⟩

#tamarin_check_axioms proof
end «5G_EAP_TLS».Non_inject_agreement_UDM_AUSF_supi_noRev
