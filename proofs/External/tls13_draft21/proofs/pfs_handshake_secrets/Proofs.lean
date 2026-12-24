import External.tls13_draft21.Shared.Authentication.Authentication
import External.tls13_draft21.Shared.Handshake.Finished
import External.tls13_draft21.Shared.Resumption.Identity
import External.tls13_draft21.Shared.ModelChecks.Order
import External.tls13_draft21.proofs.pfs_handshake_secrets.Theory
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.Replay.Kernel

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace TLS_13_secret_helpers
open Tamarin.Semantics

open TLS13Draft21

theorem one_C2d_per_tid.proof : one_C2d_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_secret_helpers.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2d_per_tid.proof

theorem one_C2d_PSK_per_tid.proof : one_C2d_PSK_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_secret_helpers.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2d_PSK_per_tid.proof

theorem one_S2d_per_tid.proof : one_S2d_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_secret_helpers.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2d_per_tid.proof

theorem one_S2d_PSK_per_tid.proof : one_S2d_PSK_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_secret_helpers.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2d_PSK_per_tid.proof

theorem one_C3_per_tid.proof : one_C3_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_secret_helpers.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C3_per_tid.proof

theorem one_C3_cert_per_tid.proof : one_C3_cert_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_secret_helpers.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C3_cert_per_tid.proof

theorem one_S3_per_tid.proof : one_S3_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_secret_helpers.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S3_per_tid.proof

theorem one_S3_cert_per_tid.proof : one_S3_cert_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_secret_helpers.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S3_cert_per_tid.proof

theorem S3_vs_S3_cert.proof : S3_vs_S3_cert := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_secret_helpers.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3", 0), ("S3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S3" "S3_cert" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S3_vs_S3_cert.proof

theorem C3_vs_C3_cert.proof : C3_vs_C3_cert := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_secret_helpers.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3", 0), ("C3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C3" "C3_cert" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C3_vs_C3_cert.proof

theorem S2d_vs_S2d_PSK.proof : S2d_vs_S2d_PSK := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_secret_helpers.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d", 0), ("S2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S2d" "S2d_PSK" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S2d_vs_S2d_PSK.proof

theorem C2d_vs_C2d_PSK.proof : C2d_vs_C2d_PSK := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_secret_helpers.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d", 0), ("C2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C2d" "C2d_PSK" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C2d_vs_C2d_PSK.proof

theorem tid_invariant.proof : tid_invariant := by
  intro tr adm θ _ tid _ actor _ role _ i seen
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) TLS_13_secret_helpers.deep.sig.equations
  obtain ⟨prior, xs, _, ⟨occurred, same⟩, earlier⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_secret_helpers.deep
      ⟨"Start", false, [.arg 0, .arg 1, .arg 2]⟩
      ⟨"Instance", false, [.arg 0, .arg 1, .arg 2]⟩
      [⟨"F_State_C1", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C2a", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C2b", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C2c", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C2d", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C3", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C4", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_S0", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S1", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S2a", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S2b", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S2c", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S2d", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S3", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S4", false, [.arg 0, .arg 1, .pub "server"]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 seen (k := [cls tid, cls actor, cls role]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2)] = some [cls tid, cls actor, cls role] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  change tr.actionOccursAt ⟨"Start", false, [cls (xs 0), cls (xs 1), cls (xs 2)]⟩ prior at occurred
  rw [same.1, same.2.1, same.2.2] at occurred
  exact ⟨prior, occurred, earlier⟩

#tamarin_check_axioms tid_invariant.proof

theorem one_start_per_tid.proof : one_start_per_tid := by
  intro tr adm θ _ tid _ actor _ actor2 _ role _ role2 _ i j h
  exact Theory.fresh_action_time adm.1 (by decide +kernel) 0 0
    (by simp only [Fact.inst]; decide +kernel)
    (by simp only [Fact.inst]; decide +kernel) rfl rfl h.1 h.2

#tamarin_check_axioms one_start_per_tid.proof

theorem dh_exp_invariant.proof : dh_exp_invariant := by
  intro tr adm θ _ tid _ actor _ x _ i seen
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) TLS_13_secret_helpers.deep.sig.equations
  obtain ⟨prior, xs, _, ⟨occurred, same⟩, earlier⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_secret_helpers.deep
      ⟨"DH", false, [.arg 0, .arg 1, .arg 2]⟩
      ⟨"RevDHExp", false, [.arg 0, .arg 1, .arg 2]⟩
      [⟨"DHExp", false, [.arg 1, .arg 2, .arg 0]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 seen (k := [cls tid, cls actor, cls x]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2)] = some [cls tid, cls actor, cls x] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  change tr.actionOccursAt ⟨"DH", false, [cls (xs 0), cls (xs 1), cls (xs 2)]⟩ prior at occurred
  rw [same.1, same.2.1, same.2.2] at occurred
  exact ⟨prior, occurred, earlier⟩

#tamarin_check_axioms dh_exp_invariant.proof

theorem hsms_derive.proof : hsms_derive := by
  intro tr adm θ _ tid _ actor _ role _ hs _ ms _ i seen
  obtain ⟨prior, xs, _, ⟨occurred, same⟩, _⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_secret_helpers.deep
      (sourceHS true) (targetHS true) (keyStages "F" true) 4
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
  have stable : PostCheck TLS_13_secret_helpers.deep "F" true := by constructor <;> decide +kernel
  obtain ⟨j,b,c,rrms,earlier,fields⟩ :=
    priorRow (T := TLS_13_secret_helpers.deep) adm.1 stable (tid := tid) (actor := actor) (role := role)
      (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := m) seen
  rw [(fields rfl).1,(fields rfl).2] at rrms
  obtain ⟨⟨a,p,ha,hp,pairEq⟩,keyEq⟩ :=
    TLS13Draft21.State.postFacts (T := TLS_13_secret_helpers.deep) adm.1 (by decide +kernel)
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
  have previous := Identity.witness (T := TLS_13_secret_helpers.deep) adm.1 neq (by decide +kernel)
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

theorem posths_rms_weak.proof : posths_rms_weak := by
  intro tr adm θ _ tid _ actor _ role _ hs hhs rms _ peer _ auth _ m _ i seen
  have stable : PostCheck TLS_13_secret_helpers.deep "F" true := by constructor <;> decide +kernel
  obtain ⟨j,b,c,rrms,earlier,fields⟩ :=
    priorRow (T := TLS_13_secret_helpers.deep) adm.1 stable (tid := tid) (actor := actor) (role := role)
      (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := m) seen
  rw [(fields rfl).1,(fields rfl).2] at rrms
  obtain ⟨⟨a,p,ha,hp,pairEq⟩,keyEq⟩ :=
    TLS13Draft21.State.postFacts (T := TLS_13_secret_helpers.deep) adm.1 (by decide +kernel)
      (tid := tid) (actor := actor) (role := role)
      (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := m) seen
  have built : (derive hs).Built TLS13Draft21.sig := by
    refine .app _ _ rfl ?_
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact .pub _
    · exact hhs
  exact ⟨a, ha, p, hp, derive hs, built, j,
    ⟨⟨⟨rrms, Msg.cls_eq_iff.mp (Eq.refl (cls (derive hs)))⟩, Msg.cls_eq_iff.mp keyEq⟩,
      earlier⟩, Msg.cls_eq_iff.mp pairEq⟩

#tamarin_check_axioms posths_rms_weak.proof

theorem matching_transcripts_posths.proof : matching_transcripts_posths := by
  intro tr adm θ hθ tid _ tid2 _ actor _ peer _ actor2 _ peer2 _ role _ role2 _
    rms _ rms2 _ m _ i j h
  have checks : (TLS_13_secret_helpers.deep.protocolAndDeductionRules ++ [freshRule]).all Finished.check = true := by
    decide +kernel
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have first := Finished.binding (T := TLS_13_secret_helpers.deep) adm.1 accepted checks
    (tid := tid) (actor := actor) (who := role) (peer := peer2) (rms := rms) (m := m) h.1.1
  have second := Finished.binding (T := TLS_13_secret_helpers.deep) adm.1 accepted checks
    (tid := tid2) (actor := peer) (who := role2) (peer := actor2) (rms := rms2) (m := m) h.1.2
  exact Msg.cls_eq_iff.mp (Finished.agree first second)

#tamarin_check_axioms matching_transcripts_posths.proof

theorem matching_rms_posths.proof : matching_rms_posths := by
  intro tr adm θ _ tid _ tid2 _ actor _ peer _ actor2 _ peer2 _ role _ role2 _
    rms _ m hm m' hm' i j h
  have shape : (TLS_13_secret_helpers.deep.actionPatterns "RRMS").all rmsShape = true := by decide +kernel
  obtain ⟨a, ha, σ, _, left⟩ := TLS_13_secret_helpers.deep.action_origin adm.1 h.1.1
  obtain ⟨b, hb, τ, _, right⟩ := TLS_13_secret_helpers.deep.action_origin adm.1 h.1.2
  obtain ⟨ms, e⟩ := keyShape (σ := σ) (peer := peer2) (rms := rms) (m := m)
    (List.all_eq_true.mp shape a ha) (congrArg (fun f => f.args[3]?) left)
  obtain ⟨ms', e'⟩ := keyShape (σ := τ) (peer := actor2) (rms := rms) (m := m')
    (List.all_eq_true.mp shape b hb) (congrArg (fun f => f.args[3]?) right)
  exact Msg.cls_eq_iff.mp (sameTranscript hm hm' (e.trans e'.symm))

#tamarin_check_axioms matching_rms_posths.proof

theorem matching_rms_actors.proof : matching_rms_actors := by
  intro tr adm θ _ tid _ tid2 _ actor _ peer _ actor2 _ peer2 _ role _
    rms _ m hm m' hm' i j h
  have shape : (TLS_13_secret_helpers.deep.actionPatterns "RRMS").all rmsShape = true := by decide +kernel
  obtain ⟨a, ha, σ, _, left⟩ := TLS_13_secret_helpers.deep.action_origin adm.1 h.1
  obtain ⟨b, hb, τ, _, right⟩ := TLS_13_secret_helpers.deep.action_origin adm.1 h.2
  obtain ⟨ms, e⟩ := keyShape (σ := σ) (peer := peer) (rms := rms) (m := m)
    (List.all_eq_true.mp shape a ha) (congrArg (fun f => f.args[3]?) left)
  obtain ⟨ms', e'⟩ := keyShape (σ := τ) (peer := peer2) (rms := rms) (m := m')
    (List.all_eq_true.mp shape b hb) (congrArg (fun f => f.args[3]?) right)
  have transcriptEq := sameTranscript hm hm' (e.trans e'.symm)
  have check : (TLS_13_secret_helpers.deep.protocolAndDeductionRules ++ [freshRule]).all Transcript.check = true := by
    decide +kernel
  obtain ⟨x,y,c,t,act⟩ := Transcript.recorded (T := TLS_13_secret_helpers.deep) adm.1 check
    (tid := tid) (actor := actor) (who := role) (peer := peer) (rms := rms) (m := m) h.1
  obtain ⟨x',y',c',t',act'⟩ := Transcript.recorded (T := TLS_13_secret_helpers.deep) adm.1 check
    (tid := tid2) (actor := actor2) (who := role) (peer := peer2) (rms := rms) (m := m') h.2
  obtain ⟨hx,hy⟩ := Transcript.same c c' transcriptEq
  rw [← hx,← hy,← Transcript.make] at act'
  rw [← Transcript.make] at act
  have unique : NonceCheck TLS_13_secret_helpers.deep := by constructor <;> decide +kernel
  obtain ⟨thread, who⟩ := sameNonces unique adm.1
    (tid := tid) (tid2 := tid2) (actor := actor) (actor2 := actor2)
    (role := role) (nonces := pair x y) act act'
  exact ⟨Msg.cls_eq_iff.mp who, Msg.cls_eq_iff.mp thread⟩

#tamarin_check_axioms matching_rms_actors.proof

theorem rev_dh_before_hs.proof : rev_dh_before_hs := by
  intro tr adm θ _ tid _ actor _ role _ hs _ x _ i j h
  exact TLS13Draft21.before adm.1 [("DHExp", 1), ("F_State_S0", 0), ("F_State_S1", 0)]
    "RHS" 0 "RevDHExp" 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl h.1 h.2

#tamarin_check_axioms rev_dh_before_hs.proof

theorem invariant_post_hs.proof : invariant_post_hs := by
  intro tr adm θ _ tid _ actor _ peer _ peer2 _ role _ hs _ hs2 _ rms _ rms2 _
    auth _ auth2 _ msgs _ msgs2 _ i j h
  have stable : PostCheck TLS_13_secret_helpers.deep "F" true := by constructor <;> decide +kernel
  have handshake : PostCheck TLS_13_secret_helpers.deep "F" false := by constructor <;> decide +kernel
  have e := postStable (T := TLS_13_secret_helpers.deep) adm.1 stable (tid := tid) (actor := actor) (role := role)
    (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := msgs)
    (hs' := hs2) (rms' := rms2) (peer' := peer2) (status' := auth2) (m' := msgs2) h.1 h.2
  have f := postStable (T := TLS_13_secret_helpers.deep) adm.1 handshake (tid := tid) (actor := actor) (role := role)
    (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := msgs)
    (hs' := hs2) (rms' := rms2) (peer' := peer2) (status' := auth2) (m' := msgs2) h.1 h.2
  obtain ⟨ep, rest⟩ := pairParts e
  obtain ⟨er, em⟩ := pairParts rest
  exact ⟨⟨⟨Msg.cls_eq_iff.mp ep, Msg.cls_eq_iff.mp er⟩, Msg.cls_eq_iff.mp em⟩, Msg.cls_eq_iff.mp f⟩

#tamarin_check_axioms invariant_post_hs.proof

theorem rev_dh_ordering.proof : rev_dh_ordering := by
  intro tr adm θ _ tid _ actor _ x _ i seen
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) TLS_13_secret_helpers.deep.sig.equations
  obtain ⟨prior, xs, _, ⟨occurred, same⟩, earlier⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_secret_helpers.deep
      ⟨"DH", false, [.arg 0, .arg 1, .arg 2]⟩
      ⟨"DeleteDH", false, [.arg 0, .arg 1, .arg 2]⟩
      [⟨"DHExp", false, [.arg 1, .arg 2, .arg 0]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 seen (k := [cls tid, cls actor, cls x]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2)] = some [cls tid, cls actor, cls x] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  change tr.actionOccursAt ⟨"DH", false, [cls (xs 0), cls (xs 1), cls (xs 2)]⟩ prior at occurred
  rw [same.1, same.2.1, same.2.2] at occurred
  refine ⟨⟨prior, occurred, earlier⟩, ?_⟩
  intro r reveal
  exact TLS13Draft21.before adm.1 [("DHExp", 0)] "DeleteDH" 2 "RevDHExp" 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl rfl rfl seen reveal

#tamarin_check_axioms rev_dh_ordering.proof

theorem matching_hsms.proof : matching_hsms := by
  intro tr adm θ _ tid _ actor _ role _ hs _ hs2 _ ms _ i j h
  obtain ⟨prior, xs, _, ⟨occurred, same⟩, _⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_secret_helpers.deep
      (sourceHS true) (targetHS true) (keyStages "F" true) 4
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 h.2 (k := [cls tid, cls (pair hs ms)]) rfl
  have key : some [cls (xs 0), cls (pair (xs 3) (derive (xs 3)))] =
      some [cls tid, cls (pair hs ms)] := by
    conv => lhs; simp only [pair, derive, cls, Msg.cls_app, List.map_cons, List.map_nil]
    exact same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at key
  obtain ⟨hhs, hms⟩ := pairParts key.2
  obtain ⟨prior2, ys, _, ⟨occurred2, same2⟩, _⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_secret_helpers.deep
      (sourceHS false) (targetHS false) (keyStages "F" false) 4
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 h.1 (k := [cls tid, cls hs2]) rfl
  change some [cls (ys 0), cls (ys 3)] = some [cls tid, cls hs2] at same2
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same2
  change tr.actionOccursAt (row "RHS" [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3)]) prior at occurred
  change tr.actionOccursAt (row "RHS" [cls (ys 0), cls (ys 1), cls (ys 2), cls (ys 3)]) prior2 at occurred2
  rw [key.1] at occurred
  rw [same2.1] at occurred2
  have eq := IndexedBudget.uniqueTime (T := TLS_13_secret_helpers.deep)
    [("F_State_C1",0), ("F_State_C2a",0), ("F_State_S0",0), ("F_State_S1",0), ("F_State_S2a",0)]
    [("RHS",0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl occurred occurred2
  subst prior2
  have agree := Theory.sameTimeAction adm.1 "RHS" (by decide +kernel) rfl rfl occurred occurred2
  have last : cls (xs 3) = cls (ys 3) := Option.some.inj (congrArg (fun f => f.args[3]?) agree)
  exact Msg.cls_eq_iff.mp (hhs.symm.trans (last.trans same2.2))

#tamarin_check_axioms matching_hsms.proof

theorem auth_psk.proof : auth_psk := by
  intro tr adm θ hθ tid _ tid2 _ actor _ actor2 _ role _ role2 _ peer _ peer2 _ rms _ m _ aas _ i j k h
  have layout : Authentication.Layout TLS_13_secret_helpers.deep "F" := by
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

end TLS_13_secret_helpers
