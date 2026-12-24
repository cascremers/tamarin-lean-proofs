import External._5g_eap_tls.pk_ausf_source.ProtectedChannel
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace «5G_EAP_TLS».Weak_agreement_UDM_AUSF_noRev
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : «5G_EAP_TLS».Weak_agreement_UDM_AUSF_noRev := by
  intro tr adm θ _ msg_UDM _ msg_AUSF _ msg_t _ time_i seen
  apply Or.inl
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission adm.1 seen
    [⟨2, [.left], "UDM"⟩, ⟨2, [.right, .left], "AUSF"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · change some (field [.left] (cls (pair (lit "UDM") (pair (lit "AUSF") msg_t)))) = some (cls (lit "UDM"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "UDM") (pair (lit "AUSF") msg_t)))) = some (cls (lit "AUSF"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[33], sourceTheory.rules[33].actions[2]), (sourceTheory.rules[33], sourceTheory.rules[33].actions[4])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[33].premises[0] (List.getElem_mem ..)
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
    have eq6 : cls (σ2 ⟨"idUDM", .msg⟩) = cls (σ1 ⟨"idUDM", .msg⟩) := (List.cons.inj (List.cons.inj args2).2).1
    have eq8 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls (σ1 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).1
    have eq12 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls (σ2 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args3).2).1
    have eq13 : cls (σ3 ⟨"idUDM", .msg⟩) = cls (σ2 ⟨"idUDM", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).1
    have witness := fire3.action sourceTheory.rules[14].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ3 ⟨"idAUSF", .msg⟩), cls (σ3 ⟨"idUDM", .msg⟩), cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩))))]⟩ t3 at witness
    have arg0 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := ((eq12.trans eq8).trans eq1)
    have arg1 : cls (σ3 ⟨"idUDM", .msg⟩) = cls msg_UDM := ((eq13.trans eq6).trans eq0)
    have argsEq : [cls (σ3 ⟨"idAUSF", .msg⟩), cls (σ3 ⟨"idUDM", .msg⟩), cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩))))] = [cls msg_AUSF, cls msg_UDM, cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩)), sourceTheory.built_term (by intro h; contradiction) fire3.sorted (.app "pair" [(.pub "idSN"), (.var ⟨"idSN", .msg⟩)]) (by decide +kernel), t3, witness⟩
  · obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[33].premises[0] (List.getElem_mem ..)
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
    have eq6 : cls (σ2 ⟨"idUDM", .msg⟩) = cls (σ1 ⟨"idUDM", .msg⟩) := (List.cons.inj (List.cons.inj args2).2).1
    have eq8 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls (σ1 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).1
    have eq12 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls (σ2 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args3).2).1
    have eq13 : cls (σ3 ⟨"idUDM", .msg⟩) = cls (σ2 ⟨"idUDM", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).1
    have witness := fire3.action sourceTheory.rules[14].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ3 ⟨"idAUSF", .msg⟩), cls (σ3 ⟨"idUDM", .msg⟩), cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩))))]⟩ t3 at witness
    have arg0 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := ((eq12.trans eq8).trans eq1)
    have arg1 : cls (σ3 ⟨"idUDM", .msg⟩) = cls msg_UDM := ((eq13.trans eq6).trans eq0)
    have argsEq : [cls (σ3 ⟨"idAUSF", .msg⟩), cls (σ3 ⟨"idUDM", .msg⟩), cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩))))] = [cls msg_AUSF, cls msg_UDM, cls (pair (lit "UDM") (pair (lit "AUSF") (pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "idSN") (σ3 ⟨"idSN", .msg⟩)), sourceTheory.built_term (by intro h; contradiction) fire3.sorted (.app "pair" [(.pub "idSN"), (.var ⟨"idSN", .msg⟩)]) (by decide +kernel), t3, witness⟩

#tamarin_check_axioms proof
end «5G_EAP_TLS».Weak_agreement_UDM_AUSF_noRev
