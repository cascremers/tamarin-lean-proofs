import External._5g_eap_tls.pk_ausf_source.ProtectedChannel
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace «5G_EAP_TLS».Weak_agreement_UDM_SEAF_noRev_without_ac
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : «5G_EAP_TLS».Weak_agreement_UDM_SEAF_noRev_without_ac := by
  intro tr adm θ _ msg_UDM _ msg_SEAF _ msg_t _ time_i seen
  apply Or.inl
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission adm.1 seen
    [⟨2, [.left], "UDM"⟩, ⟨2, [.right, .left], "SEAF"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · change some (field [.left] (cls (pair (lit "UDM") (pair (lit "SEAF") msg_t)))) = some (cls (lit "UDM"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "UDM") (pair (lit "SEAF") msg_t)))) = some (cls (lit "SEAF"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[15], sourceTheory.rules[15].actions[6]), (sourceTheory.rules[15], sourceTheory.rules[15].actions[7])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨ep, member, σ2, t2, lt2, fire2, args2⟩ := transmission fire1 sourceTheory.rules[15].premises[4] (List.getElem_mem ..) rfl
      [⟨3, [.left], "agr"⟩]
      (by
        intro tag member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl
        change some (field [.left] (cls (pair (lit "agr") (pair (.app "aenc" [(pair (σ1 ⟨"supi", .msg⟩) (σ1 ⟨"Rue", .msg⟩)), (.app "pk" [(σ1 ⟨"sk_UDM", .msg⟩)])]) (pair (σ1 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ1 ⟨"idSN", .msg⟩)))))))) = some (cls (lit "agr"))
        simp only [field,fstPair,sndPair])
    change ep ∈ [(sourceTheory.rules[14], sourceTheory.rules[14].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep, member, σ3, t3, lt3, fire3, args3⟩ := transmission fire2 sourceTheory.rules[14].premises[2] (List.getElem_mem ..) rfl
      [⟨3, [.left], "air"⟩]
      (by
        intro tag member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl
        change some (field [.left] (cls (pair (lit "air") (pair (pair (σ2 ⟨"conc_supi", .msg⟩) (σ2 ⟨"idUDM", .msg⟩)) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩))))))) = some (cls (lit "air"))
        simp only [field,fstPair,sndPair])
    change ep ∈ [(sourceTheory.rules[13], sourceTheory.rules[13].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have eq0 : cls (σ1 ⟨"idUDM", .msg⟩) = cls msg_UDM := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"idSN", .msg⟩) = cls msg_SEAF := (List.cons.inj (List.cons.inj args1).2).1
    have eq6 : cls (σ2 ⟨"idUDM", .msg⟩) = cls (σ1 ⟨"idUDM", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).1
    have eq7 : cls (pair (lit "agr") (pair (σ2 ⟨"conc_supi", .msg⟩) (pair (σ2 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩)))))) = cls (pair (lit "agr") (pair (.app "aenc" [(pair (σ1 ⟨"supi", .msg⟩) (σ1 ⟨"Rue", .msg⟩)), (.app "pk" [(σ1 ⟨"sk_UDM", .msg⟩)])]) (pair (σ1 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ1 ⟨"idSN", .msg⟩)))))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).1
    have eq8 : cls (pair (σ2 ⟨"conc_supi", .msg⟩) (pair (σ2 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩))))) = cls (pair (.app "aenc" [(pair (σ1 ⟨"supi", .msg⟩) (σ1 ⟨"Rue", .msg⟩)), (.app "pk" [(σ1 ⟨"sk_UDM", .msg⟩)])]) (pair (σ1 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ1 ⟨"idSN", .msg⟩))))) := (parts eq7).2
    have eq10 : cls (pair (σ2 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩)))) = cls (pair (σ1 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ1 ⟨"idSN", .msg⟩)))) := (parts eq8).2
    have eq11 : cls (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩))) = cls (pair (lit "5G") (pair (lit "PLMNID") (σ1 ⟨"idSN", .msg⟩))) := (parts eq10).2
    have eq12 : cls (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩)) = cls (pair (lit "PLMNID") (σ1 ⟨"idSN", .msg⟩)) := (parts eq11).2
    have eq13 : cls (σ2 ⟨"idSN", .msg⟩) = cls (σ1 ⟨"idSN", .msg⟩) := (parts eq12).2
    have eq14 : cls (σ3 ⟨"idSN", .msg⟩) = cls (σ2 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj args3).2).1
    have eq16 : cls (pair (lit "air") (pair (pair (σ3 ⟨"conc_supi", .msg⟩) (σ3 ⟨"idUDM", .msg⟩)) (σ3 ⟨"SNName", .msg⟩))) = cls (pair (lit "air") (pair (pair (σ2 ⟨"conc_supi", .msg⟩) (σ2 ⟨"idUDM", .msg⟩)) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩))))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).1
    have eq17 : cls (pair (pair (σ3 ⟨"conc_supi", .msg⟩) (σ3 ⟨"idUDM", .msg⟩)) (σ3 ⟨"SNName", .msg⟩)) = cls (pair (pair (σ2 ⟨"conc_supi", .msg⟩) (σ2 ⟨"idUDM", .msg⟩)) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩)))) := (parts eq16).2
    have eq18 : cls (pair (σ3 ⟨"conc_supi", .msg⟩) (σ3 ⟨"idUDM", .msg⟩)) = cls (pair (σ2 ⟨"conc_supi", .msg⟩) (σ2 ⟨"idUDM", .msg⟩)) := (parts eq17).1
    have eq20 : cls (σ3 ⟨"idUDM", .msg⟩) = cls (σ2 ⟨"idUDM", .msg⟩) := (parts eq18).2
    have witness := fire3.action sourceTheory.rules[13].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ3 ⟨"idSN", .msg⟩), cls (σ3 ⟨"idUDM", .msg⟩), cls (pair (lit "UDM") (pair (lit "SEAF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩))))]⟩ t3 at witness
    have arg0 : cls (σ3 ⟨"idSN", .msg⟩) = cls msg_SEAF := ((eq14.trans eq13).trans eq1)
    have arg1 : cls (σ3 ⟨"idUDM", .msg⟩) = cls msg_UDM := ((eq20.trans eq6).trans eq0)
    have argsEq : [cls (σ3 ⟨"idSN", .msg⟩), cls (σ3 ⟨"idUDM", .msg⟩), cls (pair (lit "UDM") (pair (lit "SEAF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩))))] = [cls msg_SEAF, cls msg_UDM, cls (pair (lit "UDM") (pair (lit "SEAF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩)), sourceTheory.built_term (by intro h; contradiction) fire3.sorted (.app "pair" [(.pub "idSN"), (.var ⟨"idSN", .msg⟩)]) (by decide +kernel), t3, witness⟩
  · obtain ⟨ep, member, σ2, t2, lt2, fire2, args2⟩ := transmission fire1 sourceTheory.rules[15].premises[4] (List.getElem_mem ..) rfl
      [⟨3, [.left], "agr"⟩]
      (by
        intro tag member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl
        change some (field [.left] (cls (pair (lit "agr") (pair (.app "aenc" [(pair (σ1 ⟨"supi", .msg⟩) (σ1 ⟨"Rue", .msg⟩)), (.app "pk" [(σ1 ⟨"sk_UDM", .msg⟩)])]) (pair (σ1 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ1 ⟨"idSN", .msg⟩)))))))) = some (cls (lit "agr"))
        simp only [field,fstPair,sndPair])
    change ep ∈ [(sourceTheory.rules[14], sourceTheory.rules[14].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep, member, σ3, t3, lt3, fire3, args3⟩ := transmission fire2 sourceTheory.rules[14].premises[2] (List.getElem_mem ..) rfl
      [⟨3, [.left], "air"⟩]
      (by
        intro tag member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl
        change some (field [.left] (cls (pair (lit "air") (pair (pair (σ2 ⟨"conc_supi", .msg⟩) (σ2 ⟨"idUDM", .msg⟩)) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩))))))) = some (cls (lit "air"))
        simp only [field,fstPair,sndPair])
    change ep ∈ [(sourceTheory.rules[13], sourceTheory.rules[13].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have eq0 : cls (σ1 ⟨"idUDM", .msg⟩) = cls msg_UDM := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"idSN", .msg⟩) = cls msg_SEAF := (List.cons.inj (List.cons.inj args1).2).1
    have eq6 : cls (σ2 ⟨"idUDM", .msg⟩) = cls (σ1 ⟨"idUDM", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).1
    have eq7 : cls (pair (lit "agr") (pair (σ2 ⟨"conc_supi", .msg⟩) (pair (σ2 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩)))))) = cls (pair (lit "agr") (pair (.app "aenc" [(pair (σ1 ⟨"supi", .msg⟩) (σ1 ⟨"Rue", .msg⟩)), (.app "pk" [(σ1 ⟨"sk_UDM", .msg⟩)])]) (pair (σ1 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ1 ⟨"idSN", .msg⟩)))))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).1
    have eq8 : cls (pair (σ2 ⟨"conc_supi", .msg⟩) (pair (σ2 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩))))) = cls (pair (.app "aenc" [(pair (σ1 ⟨"supi", .msg⟩) (σ1 ⟨"Rue", .msg⟩)), (.app "pk" [(σ1 ⟨"sk_UDM", .msg⟩)])]) (pair (σ1 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ1 ⟨"idSN", .msg⟩))))) := (parts eq7).2
    have eq10 : cls (pair (σ2 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩)))) = cls (pair (σ1 ⟨"idUDM", .msg⟩) (pair (lit "5G") (pair (lit "PLMNID") (σ1 ⟨"idSN", .msg⟩)))) := (parts eq8).2
    have eq11 : cls (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩))) = cls (pair (lit "5G") (pair (lit "PLMNID") (σ1 ⟨"idSN", .msg⟩))) := (parts eq10).2
    have eq12 : cls (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩)) = cls (pair (lit "PLMNID") (σ1 ⟨"idSN", .msg⟩)) := (parts eq11).2
    have eq13 : cls (σ2 ⟨"idSN", .msg⟩) = cls (σ1 ⟨"idSN", .msg⟩) := (parts eq12).2
    have eq14 : cls (σ3 ⟨"idSN", .msg⟩) = cls (σ2 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj args3).2).1
    have eq16 : cls (pair (lit "air") (pair (pair (σ3 ⟨"conc_supi", .msg⟩) (σ3 ⟨"idUDM", .msg⟩)) (σ3 ⟨"SNName", .msg⟩))) = cls (pair (lit "air") (pair (pair (σ2 ⟨"conc_supi", .msg⟩) (σ2 ⟨"idUDM", .msg⟩)) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩))))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).1
    have eq17 : cls (pair (pair (σ3 ⟨"conc_supi", .msg⟩) (σ3 ⟨"idUDM", .msg⟩)) (σ3 ⟨"SNName", .msg⟩)) = cls (pair (pair (σ2 ⟨"conc_supi", .msg⟩) (σ2 ⟨"idUDM", .msg⟩)) (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩)))) := (parts eq16).2
    have eq18 : cls (pair (σ3 ⟨"conc_supi", .msg⟩) (σ3 ⟨"idUDM", .msg⟩)) = cls (pair (σ2 ⟨"conc_supi", .msg⟩) (σ2 ⟨"idUDM", .msg⟩)) := (parts eq17).1
    have eq20 : cls (σ3 ⟨"idUDM", .msg⟩) = cls (σ2 ⟨"idUDM", .msg⟩) := (parts eq18).2
    have witness := fire3.action sourceTheory.rules[13].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ3 ⟨"idSN", .msg⟩), cls (σ3 ⟨"idUDM", .msg⟩), cls (pair (lit "UDM") (pair (lit "SEAF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩))))]⟩ t3 at witness
    have arg0 : cls (σ3 ⟨"idSN", .msg⟩) = cls msg_SEAF := ((eq14.trans eq13).trans eq1)
    have arg1 : cls (σ3 ⟨"idUDM", .msg⟩) = cls msg_UDM := ((eq20.trans eq6).trans eq0)
    have argsEq : [cls (σ3 ⟨"idSN", .msg⟩), cls (σ3 ⟨"idUDM", .msg⟩), cls (pair (lit "UDM") (pair (lit "SEAF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩))))] = [cls msg_SEAF, cls msg_UDM, cls (pair (lit "UDM") (pair (lit "SEAF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩)), sourceTheory.built_term (by intro h; contradiction) fire3.sorted (.app "pair" [(.pub "idSN"), (.var ⟨"idSN", .msg⟩)]) (by decide +kernel), t3, witness⟩

#tamarin_check_axioms proof
end «5G_EAP_TLS».Weak_agreement_UDM_SEAF_noRev_without_ac
