import External.tls13_draft21.Shared.Handshake.Transcript
import External.tls13_draft21.Shared.Handshake.Nonces
import External.tls13_draft21.Shared.Authentication.Signature
import External.tls13_draft21.proofs.auth_helpers.Theory
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.Replay.Kernel

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace TLS_13_auth_helpers
open Tamarin.Semantics

open TLS13Draft21

theorem one_C0_per_tid.proof : one_C0_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact Theory.fresh_action_time adm.1 (by decide +kernel) 0 0
    (by simp only [Fact.inst]; decide +kernel)
    (by simp only [Fact.inst]; decide +kernel) rfl rfl h.1 h.2

#tamarin_check_axioms one_C0_per_tid.proof

theorem one_C1_retry_per_tid.proof : one_C1_retry_per_tid := by
  intro tr adm θ _ tid _ i j h
  obtain ⟨ex, valid, rfl⟩ := adm.1
  let R := TLS_13_auth_helpers.deep.rules
  let cls := TLS13Draft21.cls
  let unused := fun xs : List (MsgE FV PV TLS_13_auth_helpers.deep.sig.equations) =>
    xs[0]? = some (cls tid) ∧ xs[9]? = some (cls (.pub "0".toUTF8))
  have single : LinearStages.Single (T := TLS_13_auth_helpers.deep) ex "F_State_C1" unused := by
    apply LinearStages.transfer valid (LinearStages.fresh valid (by decide +kernel) (cls tid))
    intro ep member k σ _ state
    change ep ∈ [(R[2], R[2].conclusions[0]), (R[3], R[3].conclusions[2]),
      (R[23], R[23].conclusions[0]), (R[24], R[24].conclusions[2])] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact ⟨by decide +kernel, R[2].premises[0], List.getElem_mem .., rfl, rfl,
        congrArg (fun x => [x]) (Option.some.inj state.1)⟩
    · exact False.elim (TLS13Draft21.different (by decide : "hrr" ≠ "0") (Option.some.inj state.2))
    · exact ⟨by decide +kernel, R[23].premises[0], List.getElem_mem .., rfl, rfl,
        congrArg (fun x => [x]) (Option.some.inj state.1)⟩
    · exact False.elim (TLS13Draft21.different (by decide : "hrr" ≠ "0") (Option.some.inj state.2))
  have use {t} (seen : ex.trace.actionOccursAt ⟨"C1_retry",false,[cls tid]⟩ t) :
      ∃ k σ, Execution.Fired TLS_13_auth_helpers.deep ex k R[3] σ ∧ t = ((k+1 : Nat) : Rat) ∧
        unused (R[3].premises[0].inst TLS_13_auth_helpers.deep.sig.equations σ).args := by
    obtain ⟨ep, member, σ, k, fired, time, eq⟩ := Execution.fired_of_action valid seen
    change ep ∈ [(R[3], R[3].actions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨k, σ, fired, time, congrArg (fun f => f.args[0]?) eq, rfl⟩
  obtain ⟨k, σ, first, ti, left⟩ := use h.1
  obtain ⟨l, τ, second, tj, right⟩ := use h.2
  have eq := LinearStages.unique single first second (List.getElem_mem ..) (List.getElem_mem ..)
    rfl rfl rfl rfl left right
  subst l
  exact ti.trans tj.symm

#tamarin_check_axioms one_C1_retry_per_tid.proof

theorem one_S1_per_tid.proof : one_S1_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_S0", 0), ("F_State_S1", 0)]
    [("S1", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S1_per_tid.proof

theorem one_C1_per_tid.proof : one_C1_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_C1", 0)]
    [("C1", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C1_per_tid.proof

theorem one_C2d_per_tid.proof : one_C2d_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2d_per_tid.proof

theorem one_C2d_PSK_per_tid.proof : one_C2d_PSK_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2d_PSK_per_tid.proof

theorem one_S2d_per_tid.proof : one_S2d_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2d_per_tid.proof

theorem one_S2d_PSK_per_tid.proof : one_S2d_PSK_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2d_PSK_per_tid.proof

theorem one_C3_per_tid.proof : one_C3_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C3_per_tid.proof

theorem one_C3_cert_per_tid.proof : one_C3_cert_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C3_cert_per_tid.proof

theorem one_S3_per_tid.proof : one_S3_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S3_per_tid.proof

theorem one_S3_cert_per_tid.proof : one_S3_cert_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S3_cert_per_tid.proof

theorem S3_vs_S3_cert.proof : S3_vs_S3_cert := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3", 0), ("S3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S3" "S3_cert" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S3_vs_S3_cert.proof

theorem C3_vs_C3_cert.proof : C3_vs_C3_cert := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3", 0), ("C3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C3" "C3_cert" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C3_vs_C3_cert.proof

theorem S2d_vs_S2d_PSK.proof : S2d_vs_S2d_PSK := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d", 0), ("S2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S2d" "S2d_PSK" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S2d_vs_S2d_PSK.proof

theorem C2d_vs_C2d_PSK.proof : C2d_vs_C2d_PSK := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d", 0), ("C2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C2d" "C2d_PSK" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C2d_vs_C2d_PSK.proof

theorem tid_invariant.proof : tid_invariant := by
  intro tr adm θ _ tid _ actor _ role _ i seen
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) TLS_13_auth_helpers.deep.sig.equations
  obtain ⟨prior, xs, _, ⟨occurred, same⟩, earlier⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_auth_helpers.deep
      ⟨"Start", false, [.arg 0, .arg 1, .arg 2]⟩
      ⟨"Instance", false, [.arg 0, .arg 1, .arg 2]⟩
      [⟨"F_State_C1", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C2a", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C2b", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C2c", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C2d", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C3", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"L_State_C4", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_S0", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S1", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S2a", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S2b", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S2c", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S2d", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S3", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"L_State_S4", false, [.arg 0, .arg 1, .pub "server"]⟩] 3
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

theorem matching_nonces.proof : matching_nonces := by
  intro tr adm θ _ tid _ tid2 _ actor _ actor2 _ role _ nonces _ i j h
  have check : TLS13Draft21.NonceCheck TLS_13_auth_helpers.deep := by constructor <;> decide +kernel
  obtain ⟨thread, who⟩ := TLS13Draft21.sameNonces check adm.1
    (tid := tid) (tid2 := tid2) (actor := actor) (actor2 := actor2)
    (role := role) (nonces := nonces) h.1 h.2
  exact ⟨Msg.cls_eq_iff.mp thread, Msg.cls_eq_iff.mp who⟩

#tamarin_check_axioms matching_nonces.proof

theorem consistent_nonces.proof : consistent_nonces := by
  intro tr adm θ _ tid _ actor _ role _ nonces _ i seen
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) TLS_13_auth_helpers.deep.sig.equations
  obtain ⟨prior, xs, _, ⟨occurred, same⟩, earlier⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_auth_helpers.deep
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

theorem invariant_nonces.proof : invariant_nonces := by
  intro tr adm θ _ tid _ actor _ actor2 _ role _ role2 _ nonces _ nonces2 _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
    [("F_State_C1", 0), ("F_State_S0", 0), ("F_State_S1", 0)]
    [("RNonces", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms invariant_nonces.proof

theorem matching_rms_nonces.proof : matching_rms_nonces := by
  intro tr adm θ hθ nonces hn tid ht tid2 ht2 actor ha actor2 ha2 peer _ peer2 _ rms _ m _ i j h
  have check : (TLS_13_auth_helpers.deep.protocolAndDeductionRules ++ [freshRule]).all Transcript.check = true := by
    decide +kernel
  obtain ⟨x,y,c,t,act⟩ := Transcript.recorded (T := TLS_13_auth_helpers.deep) adm.1 check
    (tid := tid) (actor := actor) (who := .pub "client".toUTF8) (peer := peer)
    (rms := rms) (m := m) h.1.1
  obtain ⟨x',y',c',t',act'⟩ := Transcript.recorded (T := TLS_13_auth_helpers.deep) adm.1 check
    (tid := tid2) (actor := actor2) (who := .pub "server".toUTF8) (peer := peer2)
    (rms := rms) (m := m) h.1.2
  obtain ⟨hx,hy⟩ := Transcript.same c c' rfl
  rw [← hx,← hy] at act'
  obtain ⟨b,observed⟩ := consistent_nonces.proof tr adm θ hθ tid2 ht2 actor2 ha2
    (.pub "server".toUTF8) (.pub _) nonces hn j h.2
  change tr.actionOccursAt (row "RNonces" [cls tid2,cls actor2,Transcript.lit "server",cls nonces]) b
    at observed
  have unique {id person side values other : Q} {u v : Rat}
      (l : tr.actionOccursAt (row "RNonces" [id,person,side,values]) u)
      (r : tr.actionOccursAt (row "RNonces" [id,person,side,other]) v) : values = other := by
    have eq := IndexedBudget.uniqueTime (T := TLS_13_auth_helpers.deep)
      [("F_State_C1",0),("F_State_S0",0),("F_State_S1",0)] [("RNonces",0)]
      (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl l r
    subst v
    have agree := Theory.sameTimeAction adm.1 "RNonces" (by decide +kernel) rfl rfl l r
    exact Option.some.inj (congrArg (fun f => f.args[3]?) agree)
  have server := unique act' observed
  let path : CausalPredecessor.ProjectedRoute CausalPredecessor.TermProjection :=
    ⟨[⟨"CNonces",false,[.arg 0,.arg 1,.arg 2]⟩],
      [⟨"F_State_C3",false,[.arg 0,.arg 1,.pub "client"]⟩],
      [⟨"RRMS",false,[.arg 0,.arg 1,.arg 2]⟩]⟩
  let skip := fun xs : List TheoryTerm => xs[2]? == some (.pub "server")
  have outside : ∀ raw (σ : GSubst FV PV), skip raw = true →
      [cls tid,cls actor,Transcript.lit "client"] ≠ raw.map (fun x => cls (x.inst σ)) := by
    intro raw σ ignored eq
    have third := congrArg (fun xs => xs[2]?) eq
    have at2 : raw[2]? = some (.pub "server") := beq_iff_eq.mp ignored
    rw [List.getElem?_map,at2] at third
    exact different (by decide : "client" ≠ "server") (Option.some.inj third)
  obtain ⟨u, f, seen, ⟨p,hp,fields⟩, earlier⟩ := CausalPredecessor.ProjectedRoute.soundExcept
    CausalPredecessor.TermProjection.raw (CausalPredecessor.TermProjection.ground _)
    (CausalPredecessor.TermProjection.natural _) path (rules := TLS_13_auth_helpers.deep.protocolAndDeductionRules)
    skip (by decide +kernel) _ outside adm.1 h.1.1 ⟨_, .head _, rfl⟩
  obtain rfl := List.mem_singleton.mp hp
  have name : f.name = "CNonces" := by
    unfold CausalPredecessor.TermProjection.ground CausalPredecessor.TermProjection.key at fields
    split at fields
    · exact ‹_ ∧ _›.1
    · contradiction
  obtain ⟨xs,built,rfl⟩ := TLS_13_auth_helpers.deep.action_arguments "CNonces" 4 ok.natsyms
    (by decide +kernel) adm.1 seen name
  change some [cls (xs 0),cls (xs 1),cls (xs 2)] = some [cls tid,cls actor,Transcript.lit "client"] at fields
  simp only [Option.some.injEq,List.cons.injEq,and_true] at fields
  change tr.actionOccursAt (row "CNonces" [cls (xs 0),cls (xs 1),cls (xs 2),cls (xs 3)]) u at seen
  rw [fields.1,fields.2.1,fields.2.2] at seen
  obtain ⟨v,event⟩ := consistent_nonces.proof tr adm θ hθ tid ht actor ha
    (.pub "client".toUTF8) (.pub _) (xs 3) (built 3) u seen
  change tr.actionOccursAt (row "RNonces" [cls tid, cls actor, Transcript.lit "client", cls (xs 3)]) v at event
  rw [unique event act, server] at seen
  exact ⟨u,seen,earlier⟩

#tamarin_check_axioms matching_rms_nonces.proof

end TLS_13_auth_helpers
