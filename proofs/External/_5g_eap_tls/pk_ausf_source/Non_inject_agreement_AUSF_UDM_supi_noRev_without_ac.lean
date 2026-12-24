import External._5g_eap_tls.pk_ausf_source.ProtectedChannel
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace «5G_EAP_TLS».Non_inject_agreement_AUSF_UDM_supi_noRev_without_ac
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : «5G_EAP_TLS».Non_inject_agreement_AUSF_UDM_supi_noRev_without_ac := by
  intro tr adm θ _ msg_AUSF _ msg_UDM _ msg_t _ time_i seen
  apply Or.inl
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission adm.1 seen
    [⟨2, [.left], "AUSF"⟩, ⟨2, [.right, .left], "UDM"⟩, ⟨2, [.right, .right, .left], "supi"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl
      · change some (field [.left] (cls (pair (lit "AUSF") (pair (lit "UDM") (pair (lit "supi") msg_t))))) = some (cls (lit "AUSF"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "AUSF") (pair (lit "UDM") (pair (lit "supi") msg_t))))) = some (cls (lit "UDM"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .right, .left] (cls (pair (lit "AUSF") (pair (lit "UDM") (pair (lit "supi") msg_t))))) = some (cls (lit "supi"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[16], sourceTheory.rules[16].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep, member, σ2, t2, lt2, fire2, args2⟩ := transmission fire1 sourceTheory.rules[16].premises[1] (List.getElem_mem ..) rfl
    [⟨3, [.left], "agresp"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl
      change some (field [.left] (cls (pair (lit "agresp") (pair (σ1 ⟨"idUE", .msg⟩) (pair (σ1 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))))) = some (cls (lit "agresp"))
      simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[15], sourceTheory.rules[15].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  have eq0 : cls (σ1 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (List.cons.inj args1).1
  have eq1 : cls (σ1 ⟨"idUDM", .msg⟩) = cls msg_UDM := (List.cons.inj (List.cons.inj args1).2).1
  have eq2 : cls (pair (lit "AUSF") (pair (lit "UDM") (pair (lit "supi") (σ1 ⟨"supi", .msg⟩)))) = cls (pair (lit "AUSF") (pair (lit "UDM") (pair (lit "supi") msg_t))) := (List.cons.inj (List.cons.inj (List.cons.inj args1).2).2).1
  have eq3 : cls (pair (lit "UDM") (pair (lit "supi") (σ1 ⟨"supi", .msg⟩))) = cls (pair (lit "UDM") (pair (lit "supi") msg_t)) := (parts eq2).2
  have eq4 : cls (pair (lit "supi") (σ1 ⟨"supi", .msg⟩)) = cls (pair (lit "supi") msg_t) := (parts eq3).2
  have eq5 : cls (σ1 ⟨"supi", .msg⟩) = cls msg_t := (parts eq4).2
  have eq6 : cls (σ2 ⟨"idUDM", .msg⟩) = cls (σ1 ⟨"idUDM", .msg⟩) := (List.cons.inj (List.cons.inj args2).2).1
  have eq7 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls (σ1 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).1
  have eq8 : cls (pair (lit "agresp") (pair (σ2 ⟨"idUE", .msg⟩) (pair (σ2 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))) = cls (pair (lit "agresp") (pair (σ1 ⟨"idUE", .msg⟩) (pair (σ1 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).1
  have eq9 : cls (pair (σ2 ⟨"idUE", .msg⟩) (pair (σ2 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS"))) = cls (pair (σ1 ⟨"idUE", .msg⟩) (pair (σ1 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS"))) := (parts eq8).2
  have eq11 : cls (pair (σ2 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")) = cls (pair (σ1 ⟨"supi", .msg⟩) (lit "Use_EAP_TLS")) := (parts eq9).2
  have eq12 : cls (σ2 ⟨"supi", .msg⟩) = cls (σ1 ⟨"supi", .msg⟩) := (parts eq11).1
  have witness := fire2.action sourceTheory.rules[15].actions[9] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"Running",false,[cls (σ2 ⟨"idUDM", .msg⟩), cls (σ2 ⟨"idAUSF", .msg⟩), cls (pair (lit "AUSF") (pair (lit "UDM") (pair (lit "supi") (σ2 ⟨"supi", .msg⟩))))]⟩ t2 at witness
  have arg0 : cls (σ2 ⟨"idUDM", .msg⟩) = cls msg_UDM := (eq6.trans eq1)
  have arg1 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (eq7.trans eq0)
  have arg2 : cls (pair (lit "AUSF") (pair (lit "UDM") (pair (lit "supi") (σ2 ⟨"supi", .msg⟩)))) = cls (pair (lit "AUSF") (pair (lit "UDM") (pair (lit "supi") msg_t))) := (pairClassCong rfl (pairClassCong rfl (pairClassCong rfl (eq12.trans eq5))))
  have argsEq : [cls (σ2 ⟨"idUDM", .msg⟩), cls (σ2 ⟨"idAUSF", .msg⟩), cls (pair (lit "AUSF") (pair (lit "UDM") (pair (lit "supi") (σ2 ⟨"supi", .msg⟩))))] = [cls msg_UDM, cls msg_AUSF, cls (pair (lit "AUSF") (pair (lit "UDM") (pair (lit "supi") msg_t)))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons arg2) rfl)))
  rw [argsEq] at witness
  exact ⟨t2, witness⟩

#tamarin_check_axioms proof
end «5G_EAP_TLS».Non_inject_agreement_AUSF_UDM_supi_noRev_without_ac
