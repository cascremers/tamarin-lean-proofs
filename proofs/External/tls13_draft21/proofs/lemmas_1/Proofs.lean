import External.tls13_draft21.Shared.ModelChecks.StandardChecks
import External.tls13_draft21.Shared.Secrecy.Forward
import External.tls13_draft21.Shared.Authentication.Witness
import External.tls13_draft21.Shared.Authentication.Conditions
import External.tls13_draft21.Shared.Authentication.Authentication
import External.tls13_draft21.Shared.KeySchedule.Session
import External.tls13_draft21.Shared.Handshake.Finished
import External.tls13_draft21.Shared.Resumption.Identity
import External.tls13_draft21.proofs.lemmas_1.Theory
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.Replay.Kernel

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace TLS_13_lemmas
open Tamarin.Semantics

open TLS13Draft21

theorem one_C2d_per_tid.proof : one_C2d_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2d_per_tid.proof

theorem one_C2d_PSK_per_tid.proof : one_C2d_PSK_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2d_PSK_per_tid.proof

theorem one_S2d_per_tid.proof : one_S2d_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2d_per_tid.proof

theorem one_S2d_PSK_per_tid.proof : one_S2d_PSK_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2d_PSK_per_tid.proof

theorem one_C3_per_tid.proof : one_C3_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C3_per_tid.proof

theorem one_C3_cert_per_tid.proof : one_C3_cert_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C3_cert_per_tid.proof

theorem one_S3_per_tid.proof : one_S3_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S3_per_tid.proof

theorem one_S3_cert_per_tid.proof : one_S3_cert_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S3_cert_per_tid.proof

theorem S3_vs_S3_cert.proof : S3_vs_S3_cert := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3", 0), ("S3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S3" "S3_cert" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S3_vs_S3_cert.proof

theorem C3_vs_C3_cert.proof : C3_vs_C3_cert := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3", 0), ("C3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C3" "C3_cert" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C3_vs_C3_cert.proof

theorem S2d_vs_S2d_PSK.proof : S2d_vs_S2d_PSK := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d", 0), ("S2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S2d" "S2d_PSK" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S2d_vs_S2d_PSK.proof

theorem C2d_vs_C2d_PSK.proof : C2d_vs_C2d_PSK := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d", 0), ("C2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C2d" "C2d_PSK" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C2d_vs_C2d_PSK.proof

theorem hsms_derive.proof : hsms_derive := by
  intro tr adm θ _ tid _ actor _ role _ hs _ ms _ i seen
  obtain ⟨prior, xs, _, ⟨occurred, same⟩, _⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_lemmas.deep
      (sourceHS true) (targetHS true) (keyStages "L" true) 4
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 seen (k := [cls tid, cls (pair hs ms)]) rfl
  have key : some [cls (xs 0), cls (pair (xs 3) (derive (xs 3)))] =
      some [cls tid, cls (pair hs ms)] := by
    conv => lhs; simp only [pair, derive, cls, Msg.cls_app, List.map_cons, List.map_nil]
    exact same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at key
  obtain ⟨hhs, hms⟩ := pairParts key.2
  exact Msg.cls_eq_iff.mp (hms.symm.trans (deriveCong hhs))

#tamarin_check_axioms hsms_derive.proof

theorem posths_rms.proof : posths_rms := by
  intro tr adm θ hθ tid _ actor _ role _ hs hhs rms _ peer _ auth _ m _ i seen
  have stable : PostCheck TLS_13_lemmas.deep "L" true := by constructor <;> decide +kernel
  obtain ⟨j,b,c,rrms,earlier,fields⟩ :=
    priorRow (T := TLS_13_lemmas.deep) adm.1 stable (tid := tid) (actor := actor) (role := role)
      (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := m) seen
  rw [(fields rfl).1,(fields rfl).2] at rrms
  obtain ⟨⟨a,p,ha,hp,pairEq⟩,keyEq⟩ :=
    TLS13Draft21.State.postFacts (T := TLS_13_lemmas.deep) adm.1 (by decide +kernel)
      (tid := tid) (actor := actor) (role := role)
      (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := m) seen
  have built : (derive hs).Built TLS13Draft21.sig := by
    refine .app _ _ rfl ?_
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact .pub _
    · exact hhs
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have previous := Identity.witness (T := TLS_13_lemmas.deep) adm.1 neq (by decide +kernel)
    (tid := tid) (actor := actor) (role := role)
    (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := m) seen ha pairEq
  refine ⟨a, ha, p, hp, derive hs, built, j,
    ⟨⟨⟨⟨rrms, Msg.cls_eq_iff.mp (Eq.refl (cls (derive hs)))⟩, Msg.cls_eq_iff.mp keyEq⟩,
      earlier⟩, Msg.cls_eq_iff.mp pairEq⟩, ?_⟩
  rcases previous with ⟨v,hv,k,act,lt⟩ | ⟨v,hv,k,act,server,authPeer,le⟩
  · rw [Identity.idRow] at act
    exact Or.inl ⟨v,hv,k,act,lt⟩
  · rw [Identity.idRow] at act
    exact Or.inr ⟨v,hv,k,⟨⟨act,Msg.cls_eq_iff.mp server⟩,Msg.cls_eq_iff.mp authPeer⟩,le⟩

#tamarin_check_axioms posths_rms.proof

theorem matching_transcripts_posths.proof : matching_transcripts_posths := by
  intro tr adm θ hθ tid _ tid2 _ actor _ peer _ actor2 _ peer2 _ role _ role2 _
    rms _ rms2 _ m _ i j h
  have checks : (TLS_13_lemmas.deep.protocolAndDeductionRules ++ [freshRule]).all Finished.check = true := by
    decide +kernel
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have first := Finished.binding (T := TLS_13_lemmas.deep) adm.1 accepted checks
    (tid := tid) (actor := actor) (who := role) (peer := peer2) (rms := rms) (m := m) h.1.1
  have second := Finished.binding (T := TLS_13_lemmas.deep) adm.1 accepted checks
    (tid := tid2) (actor := peer) (who := role2) (peer := actor2) (rms := rms2) (m := m) h.1.2
  exact Msg.cls_eq_iff.mp (Finished.agree first second)

#tamarin_check_axioms matching_transcripts_posths.proof

theorem matching_rms_posths.proof : matching_rms_posths := by
  intro tr adm θ _ tid _ tid2 _ actor _ peer _ actor2 _ peer2 _ role _ role2 _
    rms _ m hm m' hm' i j h
  have shape : (TLS_13_lemmas.deep.actionPatterns "RRMS").all rmsShape = true := by decide +kernel
  obtain ⟨a, ha, σ, _, left⟩ := TLS_13_lemmas.deep.action_origin adm.1 h.1.1
  obtain ⟨b, hb, τ, _, right⟩ := TLS_13_lemmas.deep.action_origin adm.1 h.1.2
  obtain ⟨ms, e⟩ := keyShape (σ := σ) (peer := peer2) (rms := rms) (m := m)
    (List.all_eq_true.mp shape a ha) (congrArg (fun f => f.args[3]?) left)
  obtain ⟨ms', e'⟩ := keyShape (σ := τ) (peer := actor2) (rms := rms) (m := m')
    (List.all_eq_true.mp shape b hb) (congrArg (fun f => f.args[3]?) right)
  exact Msg.cls_eq_iff.mp (sameTranscript hm hm' (e.trans e'.symm))

#tamarin_check_axioms matching_rms_posths.proof

theorem invariant_post_hs.proof : invariant_post_hs := by
  intro tr adm θ _ tid _ actor _ peer _ peer2 _ role _ hs _ hs2 _ rms _ rms2 _
    auth _ auth2 _ msgs _ msgs2 _ i j h
  have stable : PostCheck TLS_13_lemmas.deep "L" true := by constructor <;> decide +kernel
  have handshake : PostCheck TLS_13_lemmas.deep "L" false := by constructor <;> decide +kernel
  have e := postStable (T := TLS_13_lemmas.deep) adm.1 stable (tid := tid) (actor := actor) (role := role)
    (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := msgs)
    (hs' := hs2) (rms' := rms2) (peer' := peer2) (status' := auth2) (m' := msgs2) h.1 h.2
  have f := postStable (T := TLS_13_lemmas.deep) adm.1 handshake (tid := tid) (actor := actor) (role := role)
    (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := msgs)
    (hs' := hs2) (rms' := rms2) (peer' := peer2) (status' := auth2) (m' := msgs2) h.1 h.2
  obtain ⟨ep, rest⟩ := pairParts e
  obtain ⟨er, em⟩ := pairParts rest
  exact ⟨⟨⟨Msg.cls_eq_iff.mp ep, Msg.cls_eq_iff.mp er⟩, Msg.cls_eq_iff.mp em⟩, Msg.cls_eq_iff.mp f⟩

#tamarin_check_axioms invariant_post_hs.proof

theorem unique_session_keys.proof : unique_session_keys := by
  intro tr adm θ _ tid _ tid2 _ actor _ peer _ peer2 _ kr _ kw _ auth _ auth2 _ i j h
  exact Session.unique (T := TLS_13_lemmas.deep) (tid := tid) (tid' := tid2) (actor := actor)
    (peer := peer) (peer' := peer2) (status := auth) (status' := auth2) (kr := kr) (kw := kw)
    adm.1 (by decide +kernel) (by constructor <;> decide +kernel) (by decide +kernel) h.1 h.2

#tamarin_check_axioms unique_session_keys.proof

theorem consistent_nonces.proof : consistent_nonces := by
  intro tr adm θ _ tid _ actor _ role _ nonces _ i seen
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) TLS_13_lemmas.deep.sig.equations
  obtain ⟨prior, xs, _, ⟨occurred, same⟩, earlier⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_lemmas.deep
      ⟨"RNonces", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩
      ⟨"CNonces", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩
      [⟨"F_State_C2a", false, [.arg 0, .arg 1, .pub "client", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_C2b", false, [.arg 0, .arg 1, .pub "client", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_C2c", false, [.arg 0, .arg 1, .pub "client", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_C2d", false, [.arg 0, .arg 1, .pub "client", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_C3", false, [.arg 0, .arg 1, .pub "client", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_S2a", false, [.arg 0, .arg 1, .pub "server", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_S2b", false, [.arg 0, .arg 1, .pub "server", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_S2c", false, [.arg 0, .arg 1, .pub "server", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_S2d", false, [.arg 0, .arg 1, .pub "server", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_S3", false, [.arg 0, .arg 1, .pub "server", .app "pair" [.arg 5, .arg 6]]⟩] 4
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 seen (k := [cls tid, cls actor, cls role, cls nonces]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3)] = some [cls tid, cls actor, cls role, cls nonces] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  change tr.actionOccursAt ⟨"RNonces", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3)]⟩ prior at occurred
  rw [same.1, same.2.1, same.2.2.1, same.2.2.2] at occurred
  exact ⟨prior, occurred⟩

#tamarin_check_axioms consistent_nonces.proof

theorem auth_psk.proof : auth_psk := by
  intro tr adm θ hθ tid _ tid2 _ actor _ actor2 _ role _ role2 _ peer _ peer2 _ rms _ m _ aas _ i j k h
  have layout : Authentication.Layout TLS_13_lemmas.deep "L" := by
    constructor
    · constructor
      · constructor
        · constructor
          · constructor <;> first | rfl | decide +kernel
          all_goals first | rfl | decide +kernel
        all_goals first | decide +kernel | (constructor <;> decide +kernel)
      all_goals decide +kernel
    · constructor <;> decide +kernel
    all_goals decide +kernel
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have left : Lineage.Session tr (cls tid) (cls actor) (cls role) (cls rms) := by
    refine ⟨cls peer2,cls m,i,?_⟩
    rw [← Transcript.make,← Transcript.make]
    exact h.1.1.1
  have right : Lineage.Session tr (cls tid2) (cls peer) (cls role2) (cls rms) := by
    refine ⟨cls actor2,cls m,j,?_⟩
    rw [← Transcript.make,← Transcript.make]
    exact h.1.1.2
  have event : Peer.Event tr k (cls tid) (cls actor) (cls role) (cls peer2) := by
    refine ⟨"CIdentity",.inl rfl,cls aas,?_⟩
    rw [← Transcript.make aas (.pub "auth".toUTF8),← Transcript.make]
    exact h.1.2
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases leak : Credentials.Revealed ex (cls peer2) k
  · exact Or.inr leak
  exact Or.inl (Msg.cls_eq_iff.mp (Authentication.binding layout valid neq accepted left right
    (fun eq => h.2 (Msg.cls_eq_iff.mp eq)) event leak))

#tamarin_check_axioms auth_psk.proof

private theorem confidentialityLayout : Conditions.Layout TLS_13_lemmas.deep := by
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · constructor <;> first | rfl | decide +kernel
            · constructor
              · constructor <;> decide +kernel
              all_goals decide +kernel
            · constructor <;> rfl
            all_goals decide +kernel
          · constructor
            · constructor
              · constructor
                · constructor
                  · constructor
                    · constructor <;> first | rfl | decide +kernel
                    all_goals first | rfl | decide +kernel
                  all_goals first | decide +kernel | (constructor <;> decide +kernel)
                all_goals decide +kernel
              · constructor <;> decide +kernel
              all_goals decide +kernel
            · constructor <;> rfl
          · decide +kernel
        · decide +kernel
      all_goals decide +kernel
    · rfl
    all_goals decide +kernel
  all_goals decide +kernel

theorem secret_session_keys.proof : secret_session_keys := by
  intro tr adm θ hθ tid _ actor _ peer _ kw _ kr _ pas _ i h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have session : tr.actionOccursAt (row "SessionKey" [cls tid,cls actor,cls peer,
      Transcript.join (cls pas) (Marks.lit "auth"),Transcript.join (cls kw) (cls kr)]) i := by
    rw [← Transcript.make pas (.pub "auth".toUTF8),← Transcript.make kw kr]
    exact h.1.1.1.1.1
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨h.1.1.1.1.2,Conditions.protectedDH layout valid h.1.1.2,
      Conditions.protectedDH layout valid h.1.1.1.2⟩
  rintro ⟨j,known⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) j :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev _ => h.1.2 ⟨x,hx,u,ev⟩)
      (fun x hx u ev _ => h.2 ⟨x,hx,u,ev⟩)
  exact SessionAuthentication.hidden layout.traffic valid neq accepted
    (SessionAuthentication.recorded layout.traffic valid neq session) clean safe known

#tamarin_check_axioms secret_session_keys.proof

private theorem agreementLayout : Witness.Layout TLS_13_lemmas.deep := by
  constructor
  · constructor
    · constructor
      · exact confidentialityLayout
      all_goals first | rfl | decide +kernel
    all_goals decide +kernel
  all_goals decide +kernel

theorem entity_authentication.proof : entity_authentication := by
  intro tr adm θ hθ tid _ actor _ peer _ nonces _ status _ i h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have identity : tr.actionOccursAt (row "CIdentity" [cls tid,cls actor,(Marks.lit "client"),
      Transcript.join (cls peer) (Transcript.join (cls status) (Marks.lit "auth"))]) i := by
    rw [← Transcript.make status (.pub "auth".toUTF8),← Transcript.make]
    exact h.1.1.1.1.1.2
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨h.1.1.1.1.2,Conditions.protectedDH layout valid h.1.1.2,
      Conditions.protectedDH layout valid h.1.1.1.2⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) i :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev _ => h.1.2 ⟨x,hx,u,ev⟩)
      (fun x hx u ev _ => h.2 ⟨x,hx,u,ev⟩)
  have paired := Agreement.handshake agreementLayout.agreement valid neq accepted identity clean safe
  obtain ⟨c,sideEq,other,j,seen,lt⟩ :=
    Agreement.nonces agreementLayout.agreement valid paired (n := cls nonces) h.1.1.1.1.1.1
  obtain ⟨id,built,rfl⟩ := Witness.id agreementLayout valid (.inl rfl) seen
  have role := Witness.sideEq (c := true) sideEq
  subst c
  exact ⟨id,built,j,seen,lt⟩

#tamarin_check_axioms entity_authentication.proof

theorem transcript_agreement.proof : transcript_agreement := by
  intro tr adm θ hθ tid _ actor _ peer _ transcript _ status _ i h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have identity : tr.actionOccursAt (row "CIdentity" [cls tid,cls actor,(Marks.lit "client"),
      Transcript.join (cls peer) (Transcript.join (cls status) (Marks.lit "auth"))]) i := by
    rw [← Transcript.make status (.pub "auth".toUTF8),← Transcript.make]
    exact h.1.1.1.1.1.2
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨h.1.1.1.1.2,Conditions.protectedDH layout valid h.1.1.2,
      Conditions.protectedDH layout valid h.1.1.1.2⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) i :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev _ => h.1.2 ⟨x,hx,u,ev⟩)
      (fun x hx u ev _ => h.2 ⟨x,hx,u,ev⟩)
  have paired := Agreement.handshake agreementLayout.agreement valid neq accepted identity clean safe
  obtain ⟨c,sideEq,other,j,seen,lt⟩ :=
    Agreement.transcript agreementLayout.agreement valid paired (m := cls transcript) h.1.1.1.1.1.1
  obtain ⟨id,built,rfl⟩ := Witness.id agreementLayout valid (.inr rfl) seen
  have role := Witness.sideEq (c := true) sideEq
  subst c
  exact ⟨id,built,j,seen,lt⟩

#tamarin_check_axioms transcript_agreement.proof

theorem secret_session_keys_pfs.proof : secret_session_keys_pfs := by
  intro tr adm θ hθ tid _ actor _ peer _ role _ kw _ kr _ pas _ mode _ i h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have forward : Anchor.Layout TLS_13_lemmas.deep := by
    constructor
    · exact agreementLayout
    all_goals decide +kernel
  have session : tr.actionOccursAt (row "SessionKey" [cls tid,cls actor,cls peer,
      Transcript.join (cls pas) (Marks.lit "auth"),Transcript.join (cls kw) (cls kr)]) i := by
    rw [← Transcript.make pas (.pub "auth".toUTF8),← Transcript.make kw kr]
    exact h.1.1.1.1.1.1.1
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨h.1.1.1.1.1.2,Conditions.protectedDH layout valid h.1.1.1.2,
      Conditions.protectedDH layout valid h.1.1.1.1.2⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) i :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev lt => h.1.1.2 ⟨x,hx,u,ev,lt⟩)
      (fun x hx u ev lt => h.1.2 ⟨x,hx,u,ev,lt⟩)
  rintro ⟨j,known⟩
  exact Forward.hidden forward valid neq accepted session (mode := cls mode) (who := cls role)
    h.1.1.1.1.1.1.2 clean safe (fun eq => h.2 (Msg.cls_eq_iff.mp eq)) known

#tamarin_check_axioms secret_session_keys_pfs.proof

theorem mutual_entity_authentication.proof : mutual_entity_authentication := by
  intro tr adm θ hθ tid _ actor _ peer _ nonces _ i h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have identity : tr.actionOccursAt (row "CIdentity" [cls tid,cls actor,(Marks.lit "server"),
      Transcript.join (cls peer) (Transcript.join (cls (.pub "auth".toUTF8)) (Marks.lit "auth"))]) i := by
    rw [← Transcript.make (.pub "auth".toUTF8) (.pub "auth".toUTF8),← Transcript.make]
    exact h.1.1.1.1.1.2
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨h.1.1.1.1.2,Conditions.protectedDH layout valid h.1.1.2,
      Conditions.protectedDH layout valid h.1.1.1.2⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) i :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev _ => h.1.2 ⟨x,hx,u,ev⟩)
      (fun x hx u ev _ => h.2 ⟨x,hx,u,ev⟩)
  have paired := Agreement.handshake agreementLayout.agreement valid neq accepted identity clean safe
  obtain ⟨c,sideEq,other,j,seen,lt⟩ :=
    Agreement.nonces agreementLayout.agreement valid paired (n := cls nonces) h.1.1.1.1.1.1
  obtain ⟨id,built,rfl⟩ := Witness.id agreementLayout valid (.inl rfl) seen
  have role := Witness.sideEq (c := false) sideEq
  subst c
  exact ⟨id,built,j,seen,lt⟩

#tamarin_check_axioms mutual_entity_authentication.proof

theorem mutual_transcript_agreement.proof : mutual_transcript_agreement := by
  intro tr adm θ hθ tid _ actor _ transcript _ peer _ i h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have identity : tr.actionOccursAt (row "CIdentity" [cls tid,cls actor,(Marks.lit "server"),
      Transcript.join (cls peer) (Transcript.join (cls (.pub "auth".toUTF8)) (Marks.lit "auth"))]) i := by
    rw [← Transcript.make (.pub "auth".toUTF8) (.pub "auth".toUTF8),← Transcript.make]
    exact h.1.1.1.1.1.2
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨h.1.1.1.1.2,Conditions.protectedDH layout valid h.1.1.2,
      Conditions.protectedDH layout valid h.1.1.1.2⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) i :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev _ => h.1.2 ⟨x,hx,u,ev⟩)
      (fun x hx u ev _ => h.2 ⟨x,hx,u,ev⟩)
  have paired := Agreement.handshake agreementLayout.agreement valid neq accepted identity clean safe
  obtain ⟨c,sideEq,other,j,seen,lt⟩ :=
    Agreement.transcript agreementLayout.agreement valid paired (m := cls transcript) h.1.1.1.1.1.1
  obtain ⟨id,built,rfl⟩ := Witness.id agreementLayout valid (.inr rfl) seen
  have role := Witness.sideEq (c := false) sideEq
  subst c
  exact ⟨id,built,j,seen,lt⟩

#tamarin_check_axioms mutual_transcript_agreement.proof

theorem injective_mutual_entity_authentication.proof : injective_mutual_entity_authentication := by
  intro tr adm θ hθ tid _ actor _ peer _ role _ nonces _ status _ i h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have identity : tr.actionOccursAt (row "CIdentity" [cls tid,cls actor,(cls role),
      Transcript.join (cls peer) (Transcript.join (cls status) (Marks.lit "auth"))]) i := by
    rw [← Transcript.make status (.pub "auth".toUTF8),← Transcript.make]
    exact h.1.1.1.1.1.2
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨h.1.1.1.1.2,Conditions.protectedDH layout valid h.1.1.2,
      Conditions.protectedDH layout valid h.1.1.1.2⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) i :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev _ => h.1.2 ⟨x,hx,u,ev⟩)
      (fun x hx u ev _ => h.2 ⟨x,hx,u,ev⟩)
  have paired := Agreement.handshake agreementLayout.agreement valid neq accepted identity clean safe
  obtain ⟨c,sideEq,other,j,seen,lt⟩ :=
    Agreement.nonces agreementLayout.agreement valid paired (n := cls nonces) h.1.1.1.1.1.1
  obtain ⟨id,built,rfl⟩ := Witness.id agreementLayout valid (.inl rfl) seen
  refine ⟨.pub (side (!c)).toUTF8,.pub _,id,built,j,⟨⟨seen,lt⟩,?_⟩,?_⟩
  · intro eq
    exact Agreement.distinct c (sideEq.symm.trans (Msg.cls_eq_iff.mpr eq))
  · intro tid' _ peer' _ k observed
    exact Witness.unique agreementLayout valid observed seen

#tamarin_check_axioms injective_mutual_entity_authentication.proof

theorem session_key_agreement.refutation : ¬ session_key_agreement := by
  intro claim
  have adm : TLS_13_lemmas.deep.IsAdmissibleTrace (Itinerary.trace StandardSession.plan) :=
    StandardChecks.admissible
  have eq := claim _ adm Observations.initial Observations.initial_ok
    (.fresh 2) (.fresh _) (.fresh 4) (.fresh _) (.pub "alice".toUTF8) (.pub _)
    (.pub "bob".toUTF8) (.pub _) (.pub "alice".toUTF8) (.pub _)
    (.pub "bob".toUTF8) (.pub _) StandardSession.v87.val StandardSession.v87.property
    StandardSession.v85.val StandardSession.v85.property StandardSession.v86.val StandardSession.v86.property
    StandardSession.v68.val StandardSession.v68.property StandardSession.v78.val StandardSession.v78.property
    (Marks.tick 30) (Marks.tick 17) (Marks.tick 33) (Marks.tick 14)
  apply StandardChecks.directional
  apply Msg.cls_eq_iff.mpr
  apply eq
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply (Observations.atRow (name := "SessionKey")).mpr
    rw [StandardSession.rowsSessionKey]
    exact .head _
  · apply (Observations.atRow (name := "RNonces")).mpr
    rw [StandardSession.rowsRNonces]
    exact .tail _ (.head _)
  · apply (Observations.atRow (name := "SessionKey")).mpr
    rw [StandardSession.rowsSessionKey]
    exact .tail _ (.head _)
  · apply (Observations.atRow (name := "RNonces")).mpr
    rw [StandardSession.rowsRNonces]
    exact .head _
  · rintro ⟨_,⟨rev,_⟩,_⟩
    have mem := (Observations.atRow (name := "RevLtk")).mp rev
    rw [StandardSession.rowsRevLtk] at mem
    contradiction
  · rintro ⟨_,_,_,_,_,⟨rev,_⟩,_⟩
    have mem := (Observations.atRow (name := "RevDHExp")).mp rev
    rw [StandardSession.rowsRevDHExp] at mem
    contradiction
  · rintro ⟨_,_,_,_,_,⟨rev,_⟩,_⟩
    have mem := (Observations.atRow (name := "RevDHExp")).mp rev
    rw [StandardSession.rowsRevDHExp] at mem
    contradiction
  · rintro ⟨_,_,_,⟨rev,_⟩,_⟩
    have mem := (Observations.atRow (name := "RevealPSK")).mp rev
    rw [StandardSession.rowsRevealPSK] at mem
    contradiction
  · rintro ⟨_,_,_,⟨rev,_⟩,_⟩
    have mem := (Observations.atRow (name := "RevealPSK")).mp rev
    rw [StandardSession.rowsRevealPSK] at mem
    contradiction

#tamarin_check_axioms session_key_agreement.refutation

end TLS_13_lemmas
