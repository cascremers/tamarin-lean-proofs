import External._5g_eap_tls.pk_ausf_source.ProtectedChannel
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace «5G_EAP_TLS».Weak_agreement_SEAF_AUSF_noRev
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : «5G_EAP_TLS».Weak_agreement_SEAF_AUSF_noRev := by
  intro tr adm θ _ msg_SEAF _ msg_AUSF _ msg_t _ time_i seen
  apply Or.inl
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission adm.1 seen
    [⟨2, [.left], "SEAF"⟩, ⟨2, [.right, .left], "AUSF"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · change some (field [.left] (cls (pair (lit "SEAF") (pair (lit "AUSF") msg_t)))) = some (cls (lit "SEAF"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "SEAF") (pair (lit "AUSF") msg_t)))) = some (cls (lit "AUSF"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[34], sourceTheory.rules[34].actions[2]), (sourceTheory.rules[34], sourceTheory.rules[34].actions[4])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨ep, member, σ2, t2, lt2, fire2, args2⟩ := transmission fire1 sourceTheory.rules[34].premises[1] (List.getElem_mem ..) rfl
      [⟨3, [.left], "ausf_key_confirm"⟩]
      (by
        intro tag member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl
        change some (field [.left] (cls (pair (lit "ausf_key_confirm") (.app "hash" [(pair (σ1 ⟨"Kseaf", .msg⟩) (lit "AUSF"))])))) = some (cls (lit "ausf_key_confirm"))
        simp only [field,fstPair,sndPair])
    change ep ∈ [(sourceTheory.rules[32], sourceTheory.rules[32].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[32].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
    have eq0 : cls (σ1 ⟨"idSN", .msg⟩) = cls msg_SEAF := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (List.cons.inj (List.cons.inj args1).2).1
    have eq5 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls (σ1 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args2).2).1
    have eq6 : cls (σ2 ⟨"idSN", .msg⟩) = cls (σ1 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).1
    have eq10 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls (σ2 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args3).2).1
    have eq16 : cls (pair (lit "5G") (pair (lit "PLMNID") (σ3 ⟨"idSN", .msg⟩))) = cls (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).2).2).2).2).1
    have eq17 : cls (pair (lit "PLMNID") (σ3 ⟨"idSN", .msg⟩)) = cls (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩)) := (parts eq16).2
    have eq18 : cls (σ3 ⟨"idSN", .msg⟩) = cls (σ2 ⟨"idSN", .msg⟩) := (parts eq17).2
    have witness := fire3.action sourceTheory.rules[28].actions[2] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ3 ⟨"idAUSF", .msg⟩), cls (σ3 ⟨"idSN", .msg⟩), cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "Kseaf") (.app "KDF" [(pair (σ3 ⟨"Ksession", .msg⟩) (σ3 ⟨"idSN", .msg⟩))]))))]⟩ t3 at witness
    have arg0 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := ((eq10.trans eq5).trans eq1)
    have arg1 : cls (σ3 ⟨"idSN", .msg⟩) = cls msg_SEAF := ((eq18.trans eq6).trans eq0)
    have argsEq : [cls (σ3 ⟨"idAUSF", .msg⟩), cls (σ3 ⟨"idSN", .msg⟩), cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "Kseaf") (.app "KDF" [(pair (σ3 ⟨"Ksession", .msg⟩) (σ3 ⟨"idSN", .msg⟩))]))))] = [cls msg_AUSF, cls msg_SEAF, cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "Kseaf") (.app "KDF" [(pair (σ3 ⟨"Ksession", .msg⟩) (σ3 ⟨"idSN", .msg⟩))]))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "Kseaf") (.app "KDF" [(pair (σ3 ⟨"Ksession", .msg⟩) (σ3 ⟨"idSN", .msg⟩))])), sourceTheory.built_term (by intro h; contradiction) fire3.sorted (.app "pair" [(.pub "Kseaf"), (.app "KDF" [(.app "pair" [(.var ⟨"Ksession", .msg⟩), (.var ⟨"idSN", .msg⟩)])])]) (by decide +kernel), t3, witness⟩
  · obtain ⟨ep, member, σ2, t2, lt2, fire2, args2⟩ := transmission fire1 sourceTheory.rules[34].premises[1] (List.getElem_mem ..) rfl
      [⟨3, [.left], "ausf_key_confirm"⟩]
      (by
        intro tag member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl
        change some (field [.left] (cls (pair (lit "ausf_key_confirm") (.app "hash" [(pair (σ1 ⟨"Kseaf", .msg⟩) (lit "AUSF"))])))) = some (cls (lit "ausf_key_confirm"))
        simp only [field,fstPair,sndPair])
    change ep ∈ [(sourceTheory.rules[32], sourceTheory.rules[32].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[32].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
    have eq0 : cls (σ1 ⟨"idSN", .msg⟩) = cls msg_SEAF := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (List.cons.inj (List.cons.inj args1).2).1
    have eq5 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls (σ1 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args2).2).1
    have eq6 : cls (σ2 ⟨"idSN", .msg⟩) = cls (σ1 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).1
    have eq10 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls (σ2 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args3).2).1
    have eq16 : cls (pair (lit "5G") (pair (lit "PLMNID") (σ3 ⟨"idSN", .msg⟩))) = cls (pair (lit "5G") (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).2).2).2).2).1
    have eq17 : cls (pair (lit "PLMNID") (σ3 ⟨"idSN", .msg⟩)) = cls (pair (lit "PLMNID") (σ2 ⟨"idSN", .msg⟩)) := (parts eq16).2
    have eq18 : cls (σ3 ⟨"idSN", .msg⟩) = cls (σ2 ⟨"idSN", .msg⟩) := (parts eq17).2
    have witness := fire3.action sourceTheory.rules[28].actions[2] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ3 ⟨"idAUSF", .msg⟩), cls (σ3 ⟨"idSN", .msg⟩), cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "Kseaf") (.app "KDF" [(pair (σ3 ⟨"Ksession", .msg⟩) (σ3 ⟨"idSN", .msg⟩))]))))]⟩ t3 at witness
    have arg0 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := ((eq10.trans eq5).trans eq1)
    have arg1 : cls (σ3 ⟨"idSN", .msg⟩) = cls msg_SEAF := ((eq18.trans eq6).trans eq0)
    have argsEq : [cls (σ3 ⟨"idAUSF", .msg⟩), cls (σ3 ⟨"idSN", .msg⟩), cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "Kseaf") (.app "KDF" [(pair (σ3 ⟨"Ksession", .msg⟩) (σ3 ⟨"idSN", .msg⟩))]))))] = [cls msg_AUSF, cls msg_SEAF, cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "Kseaf") (.app "KDF" [(pair (σ3 ⟨"Ksession", .msg⟩) (σ3 ⟨"idSN", .msg⟩))]))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "Kseaf") (.app "KDF" [(pair (σ3 ⟨"Ksession", .msg⟩) (σ3 ⟨"idSN", .msg⟩))])), sourceTheory.built_term (by intro h; contradiction) fire3.sorted (.app "pair" [(.pub "Kseaf"), (.app "KDF" [(.app "pair" [(.var ⟨"Ksession", .msg⟩), (.var ⟨"idSN", .msg⟩)])])]) (by decide +kernel), t3, witness⟩

#tamarin_check_axioms proof
end «5G_EAP_TLS».Weak_agreement_SEAF_AUSF_noRev
