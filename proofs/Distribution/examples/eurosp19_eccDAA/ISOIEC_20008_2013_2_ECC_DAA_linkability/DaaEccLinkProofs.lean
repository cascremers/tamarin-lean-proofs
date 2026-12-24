/-
  Design document §14 item 37: the lemma `user_controlled_linkability` of
  `examples/eurosp19-eccDAA/ISOIEC_20008_2013_2_ECC_DAA.linkability.spthy`, proven without hypotheses
  from the origins of stored facts (`TamarinDyLean/Traces/Origin.lean`, the origin kit, D82).

  In this model `J = H1(bsn)` is fixed by the group's basename. `LINK` compares two signatures
  `Sigma(<'sigma', …, J, K, …>)`. Each was put together by `AS_SIGN_TWO` from the response
  `<~sid, <'PSSignResp', K, …>>` that arrived on the secure channel (`ChanOut_S`, `ChanIn_S`). Only
  `PS_SIGN_ONE` sends a `PSSignResp`, with `K = multp(tsk, H1(bsn))` for its key
  `!F_PSTsk($PS, tsk)` and the `bsn` of the request `<~sid, <'PSSign', …, bsn>>` it received; only
  `AS_SIGN_ONE` sends a `PSSign`, with the `bsn` of `!F_BSN($I, bsn)`. `tsk = PRF(~DAASeed, Ki, ~cnt)`
  comes from `PS_JOIN_ONE`, `Ki` and `bsn` from `ISSUER_SETUP`, and the lemma's premise
  (`UniqueExecJoin(x)` at most once for each `x`) makes each of these two steps unique: every
  signature has the same `K`.
-/
import Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA_linkability.Theory
import Distribution.examples.eurosp19_eccDAA.Shared.DaaKit

open DY Tamarin
open Tamarin.Notation Tamarin.DaaKit

namespace ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

-- origins of stored facts and their uniqueness (D82)
#tamarin_origin_kit

/-! The symbols of the messages below build plain nodes: no equation has them at its root. -/

theorem app_pair (a b : Bytes) : Tamarin.app sig "pair" [a, b] = node "pair" [a, b] :=
  app_noroot (by decide) (by decide)
theorem app_multp (a b : Bytes) : Tamarin.app sig "multp" [a, b] = node "multp" [a, b] :=
  app_noroot (by decide) (by decide)
theorem app_aenc (a b : Bytes) : Tamarin.app sig "aenc" [a, b] = node "aenc" [a, b] :=
  app_noroot (by decide) (by decide)

section Origins

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- An `In_S` fact was an `Out_S` fact with the same arguments (`ChanOut_S`, `ChanIn_S`). -/
theorem inS_outS {u : Nat} {a b x : Bytes} (hu : es[u]? = some (Entry.st (LFact.user (Fact.In_S a b x)))) :
    ∃ u' : Nat, es[u']? = some (Entry.st (LFact.user (Fact.Out_S a b x))) := by
  obtain ⟨p, σ, hs, h, -, ha, hb, hx⟩ := origin_In_S hes hu
  obtain ⟨u1, -, h1⟩ := ChanIn_S.premAt_0 h
  obtain ⟨p2, σ2, hs2, h2, -, ha2, hb2, hx2⟩ := origin_Sec hes h1
  obtain ⟨u3, -, h3⟩ := ChanOut_S.premAt_0 h2
  exact ⟨u3, by rw [h3, ha2, hb2, hx2, ha, hb, hx]⟩

/-- The response that `AS_SIGN_TWO` received was sent by `PS_SIGN_ONE` for the same session id:
    its `K` is that step's `multp(tsk, H1(bsn))`. -/
theorem as_sign_two_resp {p : List (Entry Fact Action)} {σ : AS_SIGN_TWO.Vars} {hs : List Nat}
    (h : StepAt rules es p AS_SIGN_TWO σ hs) :
    ∃ p3 σ3 hs3, StepAt rules es p3 PS_SIGN_ONE σ3 hs3 ∧
      σ.K = multp(PRF(σ3.DAASeed, σ3.Ki, σ3.cnt), H1(σ3.bsn)) := by
  obtain ⟨u0, -, h0⟩ := AS_SIGN_TWO.premAt_0 h
  obtain ⟨u1, h1⟩ := inS_outS hes h0
  rcases origin_Out_S hes h1 with ⟨p', σ', hs', h', -, -, -, he⟩ | ⟨p', σ', hs', h', -, -, -, he⟩ |
      ⟨p', σ', hs', h', -, -, -, he⟩ | ⟨p', σ', hs', h', -, -, -, he⟩ | ⟨p', σ', hs', h', -, -, -, he⟩ |
      ⟨p', σ', hs', h', -, -, -, he⟩ <;>
    simp only [AS_JOIN_ONE.msg, PS_JOIN_ONE.Q2, PS_JOIN_TWO.cre, PS_JOIN_TWO.D, AS_SIGN_ONE.PSSign,
      PS_SIGN_ONE.PSResp, AS_SIGN_TWO.PSResp, tuple, app_pair, app_multp, app_aenc, node_eq_node,
      List.cons.injEq, and_true, true_and, pub_eq_pub,
      node_eq_pub_iff bytes_disjoint] at he
  all_goals first
    | (simp at he; done)
    | skip
  exact ⟨p', σ', hs', h', by rw [← he.2.1]; exact (app_multp _ _).symm⟩

/-- The request that `PS_SIGN_ONE` received was sent by `AS_SIGN_ONE`, with the same basename. -/
theorem ps_sign_one_req {p : List (Entry Fact Action)} {σ : PS_SIGN_ONE.Vars} {hs : List Nat}
    (h : StepAt rules es p PS_SIGN_ONE σ hs) :
    ∃ p4 σ4 hs4, StepAt rules es p4 AS_SIGN_ONE σ4 hs4 ∧ σ4.bsn = σ.bsn := by
  obtain ⟨u0, -, h0⟩ := PS_SIGN_ONE.premAt_0 h
  obtain ⟨u1, h1⟩ := inS_outS hes h0
  rcases origin_Out_S hes h1 with ⟨p', σ', hs', h', -, -, -, he⟩ | ⟨p', σ', hs', h', -, -, -, he⟩ |
      ⟨p', σ', hs', h', -, -, -, he⟩ | ⟨p', σ', hs', h', -, -, -, he⟩ | ⟨p', σ', hs', h', -, -, -, he⟩ |
      ⟨p', σ', hs', h', -, -, -, he⟩ <;>
    simp only [AS_JOIN_ONE.msg, PS_JOIN_ONE.Q2, PS_JOIN_TWO.cre, PS_JOIN_TWO.D, AS_SIGN_ONE.PSSign,
      PS_SIGN_ONE.PSResp, PS_SIGN_ONE.PSSign, tuple, app_pair, app_multp, app_aenc, node_eq_node,
      List.cons.injEq, and_true, true_and, pub_eq_pub,
      node_eq_pub_iff bytes_disjoint] at he
  all_goals first
    | (simp at he; done)
    | skip
  exact ⟨p', σ', hs', h', he.2.2.2.2.2⟩

variable (hd : TraceDisjoint Fact Action)
  (hU : ∀ (i_t j_t : Nat) (x : Bytes), ActionAt (build es) i_t (LAction.user (Action.UniqueExecJoin x)) ∧
    ActionAt (build es) j_t (LAction.user (Action.UniqueExecJoin x)) → i_t = j_t)
include hd hU

omit hes in
/-- With `UniqueExecJoin` unique, `PS_JOIN_ONE` runs at most once. -/
theorem ps_join_one_once {p p' : List (Entry Fact Action)} {σ σ' : PS_JOIN_ONE.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p PS_JOIN_ONE σ hs) (h' : StepAt rules es p' PS_JOIN_ONE σ' hs') :
    p.length = p'.length := by
  have e1 : ActionAt (build es) (p.length + PS_JOIN_ONE.nFresh)
      (LAction.user (Action.UniqueExecJoin (pub "PS_JOIN_ONE"))) :=
    (actionAt_build hd es _ _).2 ⟨_, h.event, by simp [Rule.instAt, mkInstance, PS_JOIN_ONE]⟩
  have e2 : ActionAt (build es) (p'.length + PS_JOIN_ONE.nFresh)
      (LAction.user (Action.UniqueExecJoin (pub "PS_JOIN_ONE"))) :=
    (actionAt_build hd es _ _).2 ⟨_, h'.event, by simp [Rule.instAt, mkInstance, PS_JOIN_ONE]⟩
  have := hU _ _ _ ⟨e1, e2⟩
  omega

omit hes in
/-- With `UniqueExecJoin` unique, `ISSUER_SETUP` runs at most once. -/
theorem issuer_setup_once {p p' : List (Entry Fact Action)} {σ σ' : ISSUER_SETUP.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p ISSUER_SETUP σ hs) (h' : StepAt rules es p' ISSUER_SETUP σ' hs') :
    p.length = p'.length := by
  have e1 : ActionAt (build es) (p.length + ISSUER_SETUP.nFresh)
      (LAction.user (Action.UniqueExecJoin (pub "ISSUER_SETUP"))) :=
    (actionAt_build hd es _ _).2 ⟨_, h.event, by simp [Rule.instAt, mkInstance, ISSUER_SETUP]⟩
  have e2 : ActionAt (build es) (p'.length + ISSUER_SETUP.nFresh)
      (LAction.user (Action.UniqueExecJoin (pub "ISSUER_SETUP"))) :=
    (actionAt_build hd es _ _).2 ⟨_, h'.event, by simp [Rule.instAt, mkInstance, ISSUER_SETUP]⟩
  have := hU _ _ _ ⟨e1, e2⟩
  omega

/-- **Every signature's `K` is `multp(PRF(~DAASeed, ~Ki, ~cnt), H1(~bsn))`** for the values of the
    one `PS_JOIN_ONE` and the one `ISSUER_SETUP` step. -/
theorem sigma_K {u : Nat} {x : Bytes} (hu : es[u]? = some (Entry.st (LFact.user (Fact.Sigma x)))) :
    ∃ p σ hs, StepAt rules es p AS_SIGN_TWO σ hs ∧ 
      ⟪pub "sigma", σ.R, σ.S, σ.T, σ.W, H1(σ.bsn), σ.K, σ.h, s(σ.randS1, σ.tsk), σ.nv, σ.nt⟫ = x ∧
      ∃ p6 σ6 hs6 p7 σ7 hs7, StepAt rules es p6 PS_JOIN_ONE σ6 hs6 ∧ StepAt rules es p7 ISSUER_SETUP σ7 hs7 ∧
        σ.K = multp(PRF(PS_JOIN_ONE.DAASeed (freshVec p6.length PS_JOIN_ONE.nFresh),
          ISSUER_SETUP.Ki (freshVec p7.length ISSUER_SETUP.nFresh),
          PS_JOIN_ONE.cnt (freshVec p6.length PS_JOIN_ONE.nFresh)),
          H1(ISSUER_SETUP.bsn (freshVec p7.length ISSUER_SETUP.nFresh))) := by
  obtain ⟨p, σ, hs, h, -, hx⟩ := origin_Sigma hes hu
  refine ⟨p, σ, hs, h, hx, ?_⟩
  obtain ⟨p3, σ3, hs3, h3, hK⟩ := as_sign_two_resp hes h
  obtain ⟨p4, σ4, hs4, h4, hbsn4⟩ := ps_sign_one_req hes h3
  -- the key: `!F_PSTsk` from `PS_JOIN_ONE`, whose `Ki` is `ISSUER_SETUP`'s
  obtain ⟨u1, -, h1⟩ := PS_SIGN_ONE.premAt_1 h3
  obtain ⟨p6, σ6, hs6, h6, -, -, htsk⟩ := origin_F_PSTsk hes h1
  obtain ⟨u2, -, h2⟩ := PS_JOIN_ONE.premAt_1 h6
  obtain ⟨p7, σ7, hs7, h7, -, -, hKi⟩ := origin_F_IssuerKi hes h2
  -- the basename: `!F_BSN` from `ISSUER_SETUP`
  obtain ⟨u3, -, h3'⟩ := AS_SIGN_ONE.premAt_1 h4
  obtain ⟨p8, σ8, hs8, h8, -, -, hbsn8⟩ := origin_F_BSN hes h3'
  have hp : p8.length = p7.length := issuer_setup_once hd hU h8 h7
  refine ⟨p6, σ6, hs6, p7, σ7, hs7, h6, h7, ?_⟩
  have htsk' : PRF(PS_JOIN_ONE.DAASeed (freshVec p6.length PS_JOIN_ONE.nFresh), σ6.Ki,
      PS_JOIN_ONE.cnt (freshVec p6.length PS_JOIN_ONE.nFresh)) = PRF(σ3.DAASeed, σ3.Ki, σ3.cnt) := htsk
  rw [hK, ← htsk', ← hbsn4, ← hbsn8, hp, ← hKi]

end Origins

/-- **`user_controlled_linkability`**: with `UniqueExecJoin` unique, every signature has the same `K`
    (`sigma_K`), so in particular two signatures that `LINK` compares. -/
theorem user_controlled_linkability_proof : user_controlled_linkability := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ k kP j jP i hpre
  -- (Tamarin's printed copy brackets the premise as `(… ∧ …) ∧ j = jP`)
  try simp only [and_assoc] at hpre
  obtain ⟨hU, hi, _⟩ := hpre
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ChanOut_S, ChanIn_S, ISSUER_SETUP, ISSUER_KEY_REVEAL, PLATFORM_CORRUPT,
      REVEAL_TSK, PLATFORM_SETUP, ISSUER_JOIN_ONE, AS_JOIN_ONE, PS_JOIN_ONE, AS_JOIN_TWO, ISSUER_JOIN_TWO,
      AS_JOIN_THREE, PS_JOIN_TWO, AS_JOIN_FOUR, VERIFIER_SIGN_ONE, AS_SIGN_ONE, PS_SIGN_ONE, AS_SIGN_TWO,
      VERIFIER_VERIFY_ONE_WITH_STATE, VERIFIER_VERIFY_ONE_NO_STATE, LINK, DEANONYMISE] at hact
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hact
  obtain ⟨u1, -, h1⟩ := LINK.premAt_0 hstep
  obtain ⟨u2, -, h2⟩ := LINK.premAt_1 hstep
  obtain ⟨p1, σ1, hs1, -, hx1, p6, σ6, hs6, p7, σ7, hs7, h6, h7, hK1⟩ := sigma_K hes hd hU h1
  obtain ⟨p2, σ2, hs2, -, hx2, p6', σ6', hs6', p7', σ7', hs7', h6', h7', hK2⟩ := sigma_K hes hd hU h2
  simp only [LINK.sigma1, LINK.sigma2, tuple, app_pair, node_eq_node,
    List.cons.injEq, and_true, true_and] at hx1 hx2
  obtain ⟨-, -, -, -, -, hK1', -⟩ := hx1
  obtain ⟨-, -, -, -, -, hK2', -⟩ := hx2
  rw [← hK1', ← hK2', hK1, hK2, ps_join_one_once hd hU h6 h6', issuer_setup_once hd hU h7 h7']

end ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY
