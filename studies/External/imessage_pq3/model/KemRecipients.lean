import External.imessage_pq3.model.KemPrivate
import External.imessage_pq3.model.PacketAgreement
import External.imessage_pq3.model.OwnKey

namespace iMessagePQ3.KemRecipients
open Tamarin.Semantics GroundExecution CausalPredecessor SessionIndex SignatureViews SignedPackets KemPrivate
open SessionEvents (T R Q row noneKey justKey)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def Made (ex : Exe) (who pk : Q) := ∃ a : Issued ex, a.who = who ∧ a.pk = pk

private theorem unwrap (x : M) : cls (.app "unjust" [.app "Just" [x]]) = cls x :=
  Msg.cls_eq_iff.mpr (EqE.inst (E := E) (e := ⟨.app "unjust" [.app "Just" [.var 0]],.var 0⟩) (by decide +kernel) (fun _ => x))

theorem sameJust {x y : M} (h : justKey x = justKey y) : cls x = cls y :=
  (unwrap x).symm.trans ((Msg.cls_eq_iff.mpr (EqE.cong "unjust" [] [] (Msg.cls_eq_iff.mp h))).trans (unwrap y))

private theorem choice {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ r}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "NewKemKey")
    {owner : Q} {pk : M} (who : (p.inst E σ).args[0]? = some owner)
    (key : (p.inst E σ).args[3]? = some (justKey pk)) : Made ex owner (cls pk) := by
  obtain ⟨ep,he,τ,j,_,gen,fields⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[16],R[16].conclusions[0]),(R[17],R[17].conclusions[0])] at he
  have own := (field fields 0).trans who
  have k := (field fields 3).trans key
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact ⟨⟨.ephemeral,j,τ,gen⟩,Option.some.inj own,sameJust (Option.some.inj k)⟩
  · exact (SessionEvents.none_ne_just pk (Option.some.inj k)).elim

private def offer : Send → TheoryTerm | .start | .symmetric => .app "None" [] | _ => .var ⟨"maybeMyNewKemPk",.msg⟩
private def accept : Receive → TheoryTerm | .start | .symmetric => .app "None" [] | _ => .var ⟨"maybeTheirNewKemPk",.msg⟩

private theorem advertised {ex} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (k : Receive) (fire : Execution.Fired T ex i k.rule σ) (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i)
    {pk : M} (key : cls ((accept k).inst σ) = justKey pk) : Made ex (cls (pub σ "Them")) (cls pk) := by
  obtain ⟨s,ρ,u,_,sent,body⟩ := AuthenticatedPacket.fromSend adm valid k fire quiet
  have sender := (PacketAgreement.matching adm valid s k sent fire body).sender
  have same := (PacketAgreement.corresponding (path 7) body (x := offer s) (y := accept k)
    (by cases s <;> rfl) (by cases k <;> rfl)).trans key
  rw [← sender]
  cases s with
  | start | symmetric => exact (SessionEvents.none_ne_just pk same).elim
  | withKem => exact choice valid sent R[18].premises[5] (List.getElem_mem ..) rfl rfl (congrArg some same)
  | withoutKem => exact choice valid sent R[19].premises[4] (List.getElem_mem ..) rfl rfl (congrArg some same)

theorem peer {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (h : KemProtection.Encapsulation) {i σ} (issue : Execution.Fired T ex i h.rule σ)
    (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i) : Made ex (cls (pub σ "Them")) (cls (msg σ "theirKemPk")) := by
  cases h with
  | start =>
    let fields : List TermProjection := [⟨"IDSQuery",false,[.arg 0,.arg 3]⟩,⟨"IDSClientData",true,[.arg 0,.arg 2]⟩]
    obtain ⟨ep,he,τ,j,_,reg,eq⟩ := StateProvenance.originIn fields [(R[2],R[2].conclusions[8])]
      (by decide +kernel) valid issue R[12].premises[3] (List.getElem_mem ..)
      (k := [cls (pub σ "Them"),cls (msg σ "theirKemPk")]) rfl
    obtain rfl := List.mem_singleton.mp he
    have data := Option.some.inj eq
    exact ⟨⟨.registration,j,τ,reg⟩,(List.cons.inj data).1,(List.cons.inj (List.cons.inj data).2).1⟩
  | ratchet =>
    let fields : List TermProjection := [⟨"Session",false,[.arg 6,.arg 10]⟩]
    obtain ⟨ep,he,τ,j,lt,src,eq⟩ := StateProvenance.originIn fields
      [(R[12],R[12].conclusions[1]),(R[14],R[14].conclusions[0]),(R[18],R[18].conclusions[1]),
       (R[19],R[19].conclusions[1]),(R[20],R[20].conclusions[0]),(R[21],R[21].conclusions[0])]
      (by decide +kernel) valid issue R[18].premises[4] (List.getElem_mem ..)
      (k := [cls (pub σ "Them"),justKey (msg σ "theirKemPk")]) rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have data := Option.some.inj eq
      have owner : cls (pub τ "Them") = cls (pub σ "Them") := (List.cons.inj data).1
      have k := (List.cons.inj (List.cons.inj data).2).1
      first | exact (SessionEvents.none_ne_just _ k).elim | skip
    all_goals
      rw [← owner] at quiet ⊢
      have earlier : IdentityKeys.Quiet ex.trace (cls (pub τ "Them")) j :=
        fun t before => quiet t (Std.lt_trans before (Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt)))
    · exact advertised adm valid .withoutKem src earlier k
    · exact advertised adm valid .withKem src earlier k

/-- Every KEM private key selected by a receiving ratchet was issued to the
receiving participant, including keys retained across symmetric steps. -/
theorem localKey {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {t id me them} (pk : M)
    (recorded : OwnKey.Recorded ex.trace t id me them (cls pk)) : Made ex me (cls pk) := by
  rcases recorded with ⟨u,seen,_⟩ | ⟨u,seen,_⟩
  · rw [OwnKey.justClass] at seen
    obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid seen
    change ep ∈ [(R[18],R[18].actions[9]),(R[19],R[19].actions[9])] at he
    have owner := congrArg (fun f : GFact FV PV E => f.args[1]?) eq
    have key := congrArg (fun f : GFact FV PV E => f.args[3]?) eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact choice valid fire R[18].premises[5] (List.getElem_mem ..) rfl owner key
    · exact choice valid fire R[19].premises[4] (List.getElem_mem ..) rfl owner key
  · obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid seen
    change ep ∈ [(R[2],R[2].actions[3])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨⟨.registration,i,σ,fire⟩,Option.some.inj (field eq 0),Option.some.inj (field eq 1)⟩

end iMessagePQ3.KemRecipients
