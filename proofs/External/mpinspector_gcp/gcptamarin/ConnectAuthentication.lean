import External.mpinspector_gcp.gcptamarin.Enrollment
import TamarinDyLean.ProtocolProofs.ExecutionAgreement

namespace GCPIOT.ConnectAuthentication
open Tamarin.Semantics Credentials Tokens SignatureOccurrence

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def Disclosed (tr : Trace FV PV E) (t : Rat) : Prop :=
  ∃ x : M, x.Built T.sig ∧ ∃ y : M, y.Built T.sig ∧ ∃ u,
    tr.actionOccursAt (row "Reveal" [cls x,cls y]) u ∧ tr.actionOccursAt (row "Honest" [cls x]) t

private theorem pkInjective {a b : M} (ha : a.Built T.sig) (hb : b.Built T.sig)
    (eq : cls (pubKey a) = cls (pubKey b)) : cls a = cls b := by
  have ok : TamarinDyLean.SigOK T.sig :=
    .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1
  exact TamarinDyLean.free_application_argument ok (f := "pk") (xs := [a]) (ys := [b])
    (by decide) (by decide : T.sig.hasSym "pk" 1 = true) (by decide : T.sig.hasSym "pk" 1 = true) eq 0 rfl rfl ha hb

private theorem secretBuilt {σ : GSubst FV PV} (sorted : σ.RespectsSorts T.sig) : (secret σ).Built T.sig :=
  T.built_term (by intro h; contradiction) sorted (.var ⟨"skDev",.fresh⟩) rfl

private theorem reveal {tr : Trace FV PV E} {t u σ ρ}
    (accepted : FiringAt T tr t R[7] σ) (leak : FiringAt T tr u R[0] ρ)
    (id : cls (device ρ) = cls (device σ)) : Disclosed tr t := by
  have here := accepted.action R[7].actions[1] (List.getElem_mem ..)
  have same : cls (pair (lit "dev") (device ρ)) = cls (pair (lit "dev") (device σ)) := pairClassCong rfl id
  change tr.actionOccursAt (row "Honest" [cls (pair (lit "dev") (device σ))]) t at here
  exact ⟨_,T.built_term (by intro h; contradiction) leak.sorted R[0].actions[0].args[0] (by decide),
    _,T.built_term (by intro h; contradiction) leak.sorted R[0].actions[0].args[1] (by decide),
    u,leak.action R[0].actions[0] (List.getElem_mem ..),same ▸ here⟩

private theorem signaturePublicKey {m k : Credentials.Q} {τ : GSubst FV PV} {v w : TheoryTerm}
    (hit : value (byPublicKey (exactPair m k)) τ (.signature v w) ≠ Exposure.clear) :
    cls (pubKey (w.inst τ)) = k := by
  classical
  by_cases eq : cls (pubKey (w.inst τ)) = k
  · exact eq
  · apply False.elim
    apply hit
    funext p
    change decide (_ ∧ MsgE.applySym "pk" [_] = k) = false
    exact decide_eq_false (fun h => eq ((Msg.cls_app (E := E) "pk" [w.inst τ]).trans h.2))

theorem authenticated {ex : Execution FV PV E} (adm : T.IsAdmissibleTrace ex.trace)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (accepted : Execution.Fired T ex i R[7] σ)
    (privateKey : ¬ Disclosed ex.trace ((i+1 : Nat) : Rat)) :
    ∃ τ j, j < i ∧ Execution.Fired T ex j R[6] τ ∧
      cls (device τ) = cls (device σ) ∧ cls (srv τ) = cls (srv σ) := by
  obtain ⟨ρ,k,enrollment,owner,host,pk⟩ := Enrollment.server valid accepted
  obtain ⟨n,fresh⟩ := enrollment.sorted ⟨"skDev",.fresh⟩
  change secret ρ = .fresh n at fresh
  have start := (enrollment.firingAt valid).action R[3].actions[1] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Src_NotKey" [cls (secret ρ),cls (device ρ),cls (format ρ)]) _ at start
  rw [fresh] at start
  have hidden {u r τ} (fire : FiringAt T ex.trace u r τ)
      (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "K")
      (field : (p.inst E τ).args[0]? = some (cls (τ ⟨"x2",.msg⟩))) :
      cls (pubKey (τ ⟨"x2",.msg⟩)) ≠ cls (verifier σ) := by
    intro same
    have key := pkInjective (fire.sorted ⟨"x2",.msg⟩) (secretBuilt enrollment.sorted) (same.trans pk.symm)
    rw [fresh] at key
    exact protectedPremise adm.1 start (fun u κ leaked dev _ =>
      privateKey (reveal (accepted.firingAt valid) leaked (dev.trans owner))) fire p mem name field key
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := origin adm valid accepted
  change ep ∈ [Tokens.candidates[0],Tokens.candidates[1],Tokens.candidates[2]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · have key := pkInjective (secretBuilt made.sorted) (secretBuilt enrollment.sorted) ((tokenMatches hit).2.trans pk.symm)
    obtain ⟨κ,l,enr,id,srvEq,secretEq⟩ := Enrollment.client valid made
    obtain ⟨sameId,sameServer⟩ := Enrollment.onKey valid enr enrollment (secretEq.trans key)
    exact ⟨τ,j,lt,made,id.symm.trans (sameId.trans owner),srvEq.symm.trans (sameServer.trans host)⟩
  · exact (hidden (made.firingAt valid) rules[33].premises[1] (List.getElem_mem ..) rfl rfl (signaturePublicKey hit)).elim
  · exact (hidden (made.firingAt valid) rules[42].premises[1] (List.getElem_mem ..) rfl rfl (tokenMatches hit).2).elim

abbrev deviceClaim (who : M) := pair (lit "serv") (pair (lit "dev") (pair (lit "devId") who))

theorem evidence {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr) (a b t : M) {i : Rat}
    (seen : tr.actionOccursAt (row "Commit" [cls a,cls b,cls (deviceClaim t)]) i) (undisclosed : ¬ Disclosed tr i) :
    ∃ j, tr.actionOccursAt (row "Create" [cls (lit "con"),cls (lit "dev"),cls b]) j ∧
      tr.actionOccursAt (row "Running" [cls b,cls a,cls (deviceClaim t)]) j := by
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,k,accepted,rfl,args⟩ := Execution.firedTagged valid tags seen [⟨2,[.left],"serv"⟩,⟨2,[.right,.right,.left],"devId"⟩] (by
    intro tag mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · change some (TupleTags.field [.left] (cls (deviceClaim t))) = some (cls (lit "serv"))
      simp only [deviceClaim,pair,TupleTags.field,TupleTags.left_pair tags.fstEq]
    · change some (TupleTags.field [.right,.right,.left] (cls (deviceClaim t))) = some (cls (lit "devId"))
      simp only [deviceClaim,pair,TupleTags.field,TupleTags.right_pair tags.sndEq,TupleTags.left_pair tags.fstEq])
  change ep ∈ [(R[7],R[7].actions[5])] at he
  obtain rfl := List.mem_singleton.mp he
  have server : cls (srv σ) = cls a := Option.some.inj (congrArg (fun xs => xs[0]?) args)
  have dev : cls (device σ) = cls b := Option.some.inj (congrArg (fun xs => xs[1]?) args)
  have body : cls (deviceClaim (device σ)) = cls (deviceClaim t) := Option.some.inj (congrArg (fun xs => xs[2]?) args)
  obtain ⟨τ,j,_,sent,who,host⟩ := authenticated adm valid accepted undisclosed
  have started := (sent.firingAt valid).action R[6].actions[4] (List.getElem_mem ..)
  have running := (sent.firingAt valid).action R[6].actions[5] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Create" [cls (lit "con"),cls (lit "dev"),cls (device τ)]) _ at started
  change ex.trace.actionOccursAt (row "Running" [cls (device τ),cls (srv τ),cls (deviceClaim (device τ))]) _ at running
  have payload : cls (deviceClaim (device τ)) = cls (deviceClaim (device σ)) :=
    pairClassCong rfl (pairClassCong rfl (pairClassCong rfl who))
  rw [payload,body,who,dev,host,server] at running
  rw [who,dev] at started
  exact ⟨_,started,running⟩

end GCPIOT.ConnectAuthentication
