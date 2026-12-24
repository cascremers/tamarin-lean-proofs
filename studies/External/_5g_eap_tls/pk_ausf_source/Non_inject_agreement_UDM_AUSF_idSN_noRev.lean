import External._5g_eap_tls.pk_ausf_source.ProtectedChannel
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace «5G_EAP_TLS».Non_inject_agreement_UDM_AUSF_idSN_noRev
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : «5G_EAP_TLS».Non_inject_agreement_UDM_AUSF_idSN_noRev := by
  intro tr adm θ _ msg_UDM _ msg_AUSF _ msg_t _ time_i seen
  apply Or.inl
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission adm.1 seen
    [⟨2, [.left], "UDM"⟩, ⟨2, [.right, .left], "AUSF"⟩, ⟨2, [.right, .right, .left], "idSN"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl
      · change some (field [.left] (cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") msg_t))))) = some (cls (lit "UDM"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") msg_t))))) = some (cls (lit "AUSF"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .right, .left] (cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") msg_t))))) = some (cls (lit "idSN"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[33], sourceTheory.rules[33].actions[4])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[33].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[15], sourceTheory.rules[15].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep, member, σ3, t3, lt3, fire3, args3⟩ := transmission fire2 sourceTheory.rules[15].premises[4] (List.getElem_mem ..) rfl
    [⟨3, [.left], "agr"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl
      change some (field [.left] (cls (pair (lit "agr") (pair (.app "aenc" [(pair (σ2 ⟨"supi", .msg⟩) (σ2 ⟨"Rue", .msg⟩)), (.app "pk" [(σ2 ⟨"sk_UDM", .msg⟩)])]) (pair (σ2 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩)))))))) = some (cls (lit "agr"))
      simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[14], sourceTheory.rules[14].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  have eq0 : cls (σ1 ⟨"idUDM", .msg⟩) = cls msg_UDM := (List.cons.inj args1).1
  have eq1 : cls (σ1 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (List.cons.inj (List.cons.inj args1).2).1
  have eq2 : cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") (σ1 ⟨"idSN", .msg⟩)))) = cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") msg_t))) := (List.cons.inj (List.cons.inj (List.cons.inj args1).2).2).1
  have eq3 : cls (pair (lit "AUSF") (pair (lit "idSN") (σ1 ⟨"idSN", .msg⟩))) = cls (pair (lit "AUSF") (pair (lit "idSN") msg_t)) := (parts eq2).2
  have eq4 : cls (pair (lit "idSN") (σ1 ⟨"idSN", .msg⟩)) = cls (pair (lit "idSN") msg_t) := (parts eq3).2
  have eq5 : cls (σ1 ⟨"idSN", .msg⟩) = cls msg_t := (parts eq4).2
  have eq7 : cls (σ2 ⟨"idUDM", .msg⟩) = cls (σ1 ⟨"idUDM", .msg⟩) := (List.cons.inj (List.cons.inj args2).2).1
  have eq9 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls (σ1 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).1
  have eq12 : cls (σ2 ⟨"idSN", .msg⟩) = cls (σ1 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).2).2).1
  have eq13 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls (σ2 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args3).2).1
  have eq14 : cls (σ3 ⟨"idUDM", .msg⟩) = cls (σ2 ⟨"idUDM", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).1
  have eq15 : cls (pair (lit "agr") (pair (σ3 ⟨"conc_supi", .msg⟩) (pair (σ3 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ3 ⟨"idSN", .msg⟩)))))) = cls (pair (lit "agr") (pair (.app "aenc" [(pair (σ2 ⟨"supi", .msg⟩) (σ2 ⟨"Rue", .msg⟩)), (.app "pk" [(σ2 ⟨"sk_UDM", .msg⟩)])]) (pair (σ2 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩)))))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).1
  have eq16 : cls (pair (σ3 ⟨"conc_supi", .msg⟩) (pair (σ3 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ3 ⟨"idSN", .msg⟩))))) = cls (pair (.app "aenc" [(pair (σ2 ⟨"supi", .msg⟩) (σ2 ⟨"Rue", .msg⟩)), (.app "pk" [(σ2 ⟨"sk_UDM", .msg⟩)])]) (pair (σ2 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩))))) := (parts eq15).2
  have eq18 : cls (pair (σ3 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ3 ⟨"idSN", .msg⟩)))) = cls (pair (σ2 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩)))) := (parts eq16).2
  have eq19 : cls (pair (lit "5G") (pair (lit "PLMNID") (σ3 ⟨"idSN", .msg⟩))) = cls (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩))) := (parts eq18).2
  have eq20 : cls (pair (lit "PLMNID") (σ3 ⟨"idSN", .msg⟩)) = cls (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩)) := (parts eq19).2
  have eq21 : cls (σ3 ⟨"idSN", .msg⟩) = cls (σ2 ⟨"idSN", .msg⟩) := (parts eq20).2
  have witness := fire3.action sourceTheory.rules[14].actions[1] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"Running",false,[cls (σ3 ⟨"idAUSF", .msg⟩), cls (σ3 ⟨"idUDM", .msg⟩), cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩))))]⟩ t3 at witness
  have arg0 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := ((eq13.trans eq9).trans eq1)
  have arg1 : cls (σ3 ⟨"idUDM", .msg⟩) = cls msg_UDM := ((eq14.trans eq7).trans eq0)
  have arg2 : cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩)))) = cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") msg_t))) := (pairClassCong rfl (pairClassCong rfl (pairClassCong rfl ((eq21.trans eq12).trans eq5))))
  have argsEq : [cls (σ3 ⟨"idAUSF", .msg⟩), cls (σ3 ⟨"idUDM", .msg⟩), cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩))))] = [cls msg_AUSF, cls msg_UDM, cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") msg_t)))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons arg2) rfl)))
  rw [argsEq] at witness
  exact ⟨t3, witness⟩

#tamarin_check_axioms proof
end «5G_EAP_TLS».Non_inject_agreement_UDM_AUSF_idSN_noRev
