import External._5g_eap_tls.pk_ausf_source.ProtectedChannel
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace «5G_EAP_TLS».Weak_agreement_AUSF_SEAF_noRev
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : «5G_EAP_TLS».Weak_agreement_AUSF_SEAF_noRev := by
  intro tr adm θ _ msg_AUSF _ msg_SEAF _ msg_t _ time_i seen
  apply Or.inl
  obtain ⟨ep, he, σ1, fire1, args1⟩ := emission adm.1 seen
    [⟨2, [.left], "AUSF"⟩, ⟨2, [.right, .left], "SEAF"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · change some (field [.left] (cls (pair (lit "AUSF") (pair (lit "SEAF") msg_t)))) = some (cls (lit "AUSF"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "AUSF") (pair (lit "SEAF") msg_t)))) = some (cls (lit "SEAF"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[32], sourceTheory.rules[32].actions[2]), (sourceTheory.rules[32], sourceTheory.rules[32].actions[3])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨ep, member, σ2, t2, lt2, fire2, args2⟩ := transmission fire1 sourceTheory.rules[32].premises[1] (List.getElem_mem ..) rfl
      [⟨3, [.left], "seaf_key_confirm"⟩]
      (by
        intro tag member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl
        change some (field [.left] (cls (pair (lit "seaf_key_confirm") (.app "hash" [(.app "hash" [(pair (σ1 ⟨"Kseaf", .msg⟩) (lit "SEAF"))])])))) = some (cls (lit "seaf_key_confirm"))
        simp only [field,fstPair,sndPair])
    change ep ∈ [(sourceTheory.rules[31], sourceTheory.rules[31].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[31].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[29], sourceTheory.rules[29].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
    have eq0 : cls (σ1 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"idSN", .msg⟩) = cls msg_SEAF := (List.cons.inj (List.cons.inj args1).2).1
    have eq5 : cls (σ2 ⟨"idSN", .msg⟩) = cls (σ1 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj args2).2).1
    have eq6 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls (σ1 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).1
    have eq10 : cls (σ3 ⟨"idSN", .msg⟩) = cls (σ2 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj args3).2).1
    have eq13 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls (σ2 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).2).1
    have witness := fire3.action sourceTheory.rules[29].actions[6] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ3 ⟨"idSN", .msg⟩), cls (σ3 ⟨"idAUSF", .msg⟩), cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") (σ3 ⟨"supi", .msg⟩))))]⟩ t3 at witness
    have arg0 : cls (σ3 ⟨"idSN", .msg⟩) = cls msg_SEAF := ((eq10.trans eq5).trans eq1)
    have arg1 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := ((eq13.trans eq6).trans eq0)
    have argsEq : [cls (σ3 ⟨"idSN", .msg⟩), cls (σ3 ⟨"idAUSF", .msg⟩), cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") (σ3 ⟨"supi", .msg⟩))))] = [cls msg_SEAF, cls msg_AUSF, cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") (σ3 ⟨"supi", .msg⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "supi") (σ3 ⟨"supi", .msg⟩)), sourceTheory.built_term (by intro h; contradiction) fire3.sorted (.app "pair" [(.pub "supi"), (.var ⟨"supi", .msg⟩)]) (by decide +kernel), t3, witness⟩
  · obtain ⟨ep, member, σ2, t2, lt2, fire2, args2⟩ := transmission fire1 sourceTheory.rules[32].premises[1] (List.getElem_mem ..) rfl
      [⟨3, [.left], "seaf_key_confirm"⟩]
      (by
        intro tag member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl
        change some (field [.left] (cls (pair (lit "seaf_key_confirm") (.app "hash" [(.app "hash" [(pair (σ1 ⟨"Kseaf", .msg⟩) (lit "SEAF"))])])))) = some (cls (lit "seaf_key_confirm"))
        simp only [field,fstPair,sndPair])
    change ep ∈ [(sourceTheory.rules[31], sourceTheory.rules[31].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[31].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[29], sourceTheory.rules[29].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
    have eq0 : cls (σ1 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"idSN", .msg⟩) = cls msg_SEAF := (List.cons.inj (List.cons.inj args1).2).1
    have eq5 : cls (σ2 ⟨"idSN", .msg⟩) = cls (σ1 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj args2).2).1
    have eq6 : cls (σ2 ⟨"idAUSF", .msg⟩) = cls (σ1 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).1
    have eq10 : cls (σ3 ⟨"idSN", .msg⟩) = cls (σ2 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj args3).2).1
    have eq13 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls (σ2 ⟨"idAUSF", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).2).1
    have witness := fire3.action sourceTheory.rules[29].actions[6] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ3 ⟨"idSN", .msg⟩), cls (σ3 ⟨"idAUSF", .msg⟩), cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") (σ3 ⟨"supi", .msg⟩))))]⟩ t3 at witness
    have arg0 : cls (σ3 ⟨"idSN", .msg⟩) = cls msg_SEAF := ((eq10.trans eq5).trans eq1)
    have arg1 : cls (σ3 ⟨"idAUSF", .msg⟩) = cls msg_AUSF := ((eq13.trans eq6).trans eq0)
    have argsEq : [cls (σ3 ⟨"idSN", .msg⟩), cls (σ3 ⟨"idAUSF", .msg⟩), cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") (σ3 ⟨"supi", .msg⟩))))] = [cls msg_SEAF, cls msg_AUSF, cls (pair (lit "AUSF") (pair (lit "SEAF") (pair (lit "supi") (σ3 ⟨"supi", .msg⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "supi") (σ3 ⟨"supi", .msg⟩)), sourceTheory.built_term (by intro h; contradiction) fire3.sorted (.app "pair" [(.pub "supi"), (.var ⟨"supi", .msg⟩)]) (by decide +kernel), t3, witness⟩

#tamarin_check_axioms proof
end «5G_EAP_TLS».Weak_agreement_AUSF_SEAF_noRev
