import External._5g_eap_tls.pk_ausf_source.ProtectedChannel
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace «5G_EAP_TLS».Non_inject_agreement_SEAF_AUSF_supi_noRev
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : «5G_EAP_TLS».Non_inject_agreement_SEAF_AUSF_supi_noRev := by
  intro tr adm θ _ msg_SEAF _ msg_AUSF _ msg_t _ time_i seen
  apply Or.inl
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission adm.1 seen
    [⟨2, [.left], "SEAF"⟩, ⟨2, [.right, .left], "AUSF"⟩, ⟨2, [.right, .right, .left], "supi"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl
      · change some (field [.left] (cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "supi") msg_t))))) = some (cls (lit "SEAF"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "supi") msg_t))))) = some (cls (lit "AUSF"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .right, .left] (cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "supi") msg_t))))) = some (cls (lit "supi"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[34], sourceTheory.rules[34].actions[2])] at he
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
  have eq0 : cls (σ1 ⟨"idSN", .msg⟩) = cls msg_SEAF := (List.cons.inj args1).1
  have eq1 : cls (σ1 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (List.cons.inj (List.cons.inj args1).2).1
  have eq2 : cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "supi") (σ1 ⟨"supi", .msg⟩)))) = cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "supi") msg_t))) := (List.cons.inj (List.cons.inj (List.cons.inj args1).2).2).1
  have eq3 : cls (pair (lit "AUSF") (pair (lit "supi") (σ1 ⟨"supi", .msg⟩))) = cls (pair (lit "AUSF") (pair (lit "supi") msg_t)) := (parts eq2).2
  have eq4 : cls (pair (lit "supi") (σ1 ⟨"supi", .msg⟩)) = cls (pair (lit "supi") msg_t) := (parts eq3).2
  have eq5 : cls (σ1 ⟨"supi", .msg⟩) = cls msg_t := (parts eq4).2
  have eq7 : cls (σ2 ⟨"idSN", .msg⟩) = cls (σ1 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj args2).2).1
  have eq10 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls (σ1 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).1
  have eq17 : cls (σ2 ⟨"supi", .msg⟩) = cls (σ1 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).2).2).2).2).2).2).2).1
  have eq20 : cls (σ3 ⟨"idSN", .msg⟩) = cls (σ2 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj args3).2).1
  have eq23 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls (σ2 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).2).1
  have eq30 : cls (σ3 ⟨"supi", .msg⟩) = cls (σ2 ⟨"supi", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).2).2).2).2).2).2).2).2).1
  have eq32 : cls (σ4 ⟨"idAUSF", .msg⟩) = cls (σ3 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj args4).2).1
  have eq33 : cls (σ4 ⟨"idSN", .msg⟩) = cls (σ3 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).1
  have eq34 : cls (pair (lit "authReq_succ") (pair (lit "Success") (pair (σ4 ⟨"idUE", .msg⟩) (pair (σ4 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ4 ⟨"Ksession", .msg⟩) (σ4 ⟨"idSN", .msg⟩))]))))) = cls (pair (lit "authReq_succ") (pair (lit "Success") (pair (σ3 ⟨"idUE", .msg⟩) (pair (σ3 ⟨"supi", .msg⟩) (σ3 ⟨"Kseaf", .msg⟩))))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).2).1
  have eq35 : cls (pair (lit "Success") (pair (σ4 ⟨"idUE", .msg⟩) (pair (σ4 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ4 ⟨"Ksession", .msg⟩) (σ4 ⟨"idSN", .msg⟩))])))) = cls (pair (lit "Success") (pair (σ3 ⟨"idUE", .msg⟩) (pair (σ3 ⟨"supi", .msg⟩) (σ3 ⟨"Kseaf", .msg⟩)))) := (parts eq34).2
  have eq36 : cls (pair (σ4 ⟨"idUE", .msg⟩) (pair (σ4 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ4 ⟨"Ksession", .msg⟩) (σ4 ⟨"idSN", .msg⟩))]))) = cls (pair (σ3 ⟨"idUE", .msg⟩) (pair (σ3 ⟨"supi", .msg⟩) (σ3 ⟨"Kseaf", .msg⟩))) := (parts eq35).2
  have eq38 : cls (pair (σ4 ⟨"supi", .msg⟩) (.app "KDF" [(pair (σ4 ⟨"Ksession", .msg⟩) (σ4 ⟨"idSN", .msg⟩))])) = cls (pair (σ3 ⟨"supi", .msg⟩) (σ3 ⟨"Kseaf", .msg⟩)) := (parts eq36).2
  have eq39 : cls (σ4 ⟨"supi", .msg⟩) = cls (σ3 ⟨"supi", .msg⟩) := (parts eq38).1
  have witness := fire4.action sourceTheory.rules[28].actions[3] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"Running",false,[cls (σ4 ⟨"idAUSF", .msg⟩), cls (σ4 ⟨"idSN", .msg⟩), cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "supi") (σ4 ⟨"supi", .msg⟩))))]⟩ t4 at witness
  have arg0 : cls (σ4 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (((eq32.trans eq23).trans eq10).trans eq1)
  have arg1 : cls (σ4 ⟨"idSN", .msg⟩) = cls msg_SEAF := (((eq33.trans eq20).trans eq7).trans eq0)
  have arg2 : cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "supi") (σ4 ⟨"supi", .msg⟩)))) = cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "supi") msg_t))) := (pairClassCong rfl (pairClassCong rfl (pairClassCong rfl (((eq39.trans eq30).trans eq17).trans eq5))))
  have argsEq : [cls (σ4 ⟨"idAUSF", .msg⟩), cls (σ4 ⟨"idSN", .msg⟩), cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "supi") (σ4 ⟨"supi", .msg⟩))))] = [cls msg_AUSF, cls msg_SEAF, cls (pair (lit "SEAF") (pair (lit "AUSF") (pair (lit "supi") msg_t)))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons arg2) rfl)))
  rw [argsEq] at witness
  exact ⟨t4, witness⟩

#tamarin_check_axioms proof
end «5G_EAP_TLS».Non_inject_agreement_SEAF_AUSF_supi_noRev
