import External._5g_eap_tls.pk_ausf_source.ProtectedChannel
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace «5G_EAP_TLS».Weak_agreement_SEAF_AUSF_noRev_without_ac
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : «5G_EAP_TLS».Weak_agreement_SEAF_AUSF_noRev_without_ac := by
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
  change ep ∈ [(sourceTheory.rules[29], sourceTheory.rules[29].actions[2]), (sourceTheory.rules[29], sourceTheory.rules[29].actions[3])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨ep, member, σ2, t2, lt2, fire2, args2⟩ := transmission fire1 sourceTheory.rules[29].premises[1] (List.getElem_mem ..) rfl
      [⟨3, [.left], "authReq_succ"⟩]
      (by
        intro tag member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl
        change some (field [.left] (cls (pair (lit "authReq_succ") (pair (lit "Success") (pair (σ1 ⟨"idUE", .msg⟩) (pair (σ1 ⟨"supi", .msg⟩) (σ1 ⟨"Kseaf", .msg⟩))))))) = some (cls (lit "authReq_succ"))
        simp only [field,fstPair,sndPair])
    change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have eq0 : cls (σ1 ⟨"idSN", .msg⟩) = cls msg_SEAF := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (List.cons.inj (List.cons.inj args1).2).1
    have eq5 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls (σ1 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args2).2).1
    have eq6 : cls (σ2 ⟨"idSN", .msg⟩) = cls (σ1 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).1
    have witness := fire2.action sourceTheory.rules[28].actions[2] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ2 ⟨"idAUSF", .msg⟩), cls (σ2 ⟨"idSN", .msg⟩), cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "Kseaf") (.app "KDF" [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))]))))]⟩ t2 at witness
    have arg0 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (eq5.trans eq1)
    have arg1 : cls (σ2 ⟨"idSN", .msg⟩) = cls msg_SEAF := (eq6.trans eq0)
    have argsEq : [cls (σ2 ⟨"idAUSF", .msg⟩), cls (σ2 ⟨"idSN", .msg⟩), cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "Kseaf") (.app "KDF" [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))]))))] = [cls msg_AUSF, cls msg_SEAF, cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "Kseaf") (.app "KDF" [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))]))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "Kseaf") (.app "KDF" [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))])), sourceTheory.built_term (by intro h; contradiction) fire2.sorted (.app "pair" [(.pub "Kseaf"), (.app "KDF" [(.app "pair" [(.var ⟨"Ksession", .msg⟩), (.var ⟨"idSN", .msg⟩)])])]) (by decide +kernel), t2, witness⟩
  · obtain ⟨ep, member, σ2, t2, lt2, fire2, args2⟩ := transmission fire1 sourceTheory.rules[29].premises[1] (List.getElem_mem ..) rfl
      [⟨3, [.left], "authReq_succ"⟩]
      (by
        intro tag member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl
        change some (field [.left] (cls (pair (lit "authReq_succ") (pair (lit "Success") (pair (σ1 ⟨"idUE", .msg⟩) (pair (σ1 ⟨"supi", .msg⟩) (σ1 ⟨"Kseaf", .msg⟩))))))) = some (cls (lit "authReq_succ"))
        simp only [field,fstPair,sndPair])
    change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have eq0 : cls (σ1 ⟨"idSN", .msg⟩) = cls msg_SEAF := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (List.cons.inj (List.cons.inj args1).2).1
    have eq5 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls (σ1 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args2).2).1
    have eq6 : cls (σ2 ⟨"idSN", .msg⟩) = cls (σ1 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).1
    have witness := fire2.action sourceTheory.rules[28].actions[2] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ2 ⟨"idAUSF", .msg⟩), cls (σ2 ⟨"idSN", .msg⟩), cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "Kseaf") (.app "KDF" [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))]))))]⟩ t2 at witness
    have arg0 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (eq5.trans eq1)
    have arg1 : cls (σ2 ⟨"idSN", .msg⟩) = cls msg_SEAF := (eq6.trans eq0)
    have argsEq : [cls (σ2 ⟨"idAUSF", .msg⟩), cls (σ2 ⟨"idSN", .msg⟩), cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "Kseaf") (.app "KDF" [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))]))))] = [cls msg_AUSF, cls msg_SEAF, cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "Kseaf") (.app "KDF" [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))]))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "Kseaf") (.app "KDF" [(pair (σ2 ⟨"Ksession", .msg⟩) (σ2 ⟨"idSN", .msg⟩))])), sourceTheory.built_term (by intro h; contradiction) fire2.sorted (.app "pair" [(.pub "Kseaf"), (.app "KDF" [(.app "pair" [(.var ⟨"Ksession", .msg⟩), (.var ⟨"idSN", .msg⟩)])])]) (by decide +kernel), t2, witness⟩

#tamarin_check_axioms proof
end «5G_EAP_TLS».Weak_agreement_SEAF_AUSF_noRev_without_ac
