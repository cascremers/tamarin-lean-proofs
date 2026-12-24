/-
  Design document §14 item 37: the lemma `user_controlled_independent_link_tokens` of
  `examples/eurosp19-eccDAA/ISOIEC_20008_2013_2_ECC_DAA.fixed.spthy` (the
  fixed model, whose sign operation is the original's), proven without hypotheses from the
  origins of stored facts (`TamarinDyLean/Traces/Origin.lean`, the origin kit, D82).

  `LINK` compares two signatures `Sigma(<'sigma', R, S, T, W, J, K, …>)`. Each was put together by
  `AS_SIGN_TWO` from its state `St_AS_SIGN_ONE(~sid, …, ~J, …)` and the response
  `<~sid, <'PSSignResp', K, …>>` that arrived on the secure channel (`ChanOut_S`, `ChanIn_S`). Only
  `PS_SIGN_ONE` sends a `PSSignResp`, with `K = multp(tsk, J')` for the `J'` of the request
  `<~sid, <'PSSign', c, J', …>>` it received; only `AS_SIGN_ONE` sends a `PSSign`, and the step that
  generated `~sid` is unique (`AS_SIGN_ONE.unique_sid`), so `J' = J`. Hence `K = multp(tsk, J)`, and
  `multp` is a free symbol (no equation has it at its root): `K = K'` gives `J = J'`.
-/
import Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA_fixed.DaaEccFixed
import Distribution.examples.eurosp19_eccDAA.Shared.DaaKit

open DY Tamarin
open Tamarin.Notation Tamarin.DaaKit

namespace ISOIEC_20008_2013_2_ECC_DAA_FIXED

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
    its `K` is `multp(tsk, J')` for the `J'` of that step. -/
theorem as_sign_two_resp {p : List (Entry Fact Action)} {σ : AS_SIGN_TWO.Vars} {hs : List Nat}
    (h : StepAt rules es p AS_SIGN_TWO σ hs) :
    ∃ p3 σ3 hs3, StepAt rules es p3 PS_SIGN_ONE σ3 hs3 ∧ σ3.sid = σ.sid ∧
      σ.K = multp(PRF(σ3.DAASeed, σ3.Ki, σ3.cnt), σ3.J) := by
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
  exact ⟨p', σ', hs', h', he.1, by rw [← he.2.1]; exact (app_multp _ _).symm⟩

/-- The request that `PS_SIGN_ONE` received was sent by `AS_SIGN_ONE`, with the same session id and
    the `J` that this step generated. -/
theorem ps_sign_one_req {p : List (Entry Fact Action)} {σ : PS_SIGN_ONE.Vars} {hs : List Nat}
    (h : StepAt rules es p PS_SIGN_ONE σ hs) :
    ∃ p4 σ4 hs4, StepAt rules es p4 AS_SIGN_ONE σ4 hs4 ∧
      AS_SIGN_ONE.sid (freshVec p4.length AS_SIGN_ONE.nFresh) = σ.sid ∧
      AS_SIGN_ONE.J (freshVec p4.length AS_SIGN_ONE.nFresh) = σ.J := by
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
  exact ⟨p', σ', hs', h', he.1, he.2.2.1⟩

/-- **Every signature's `K` is `multp(tsk, J)` for its own `J`.** -/
theorem sigma_K {u : Nat} {x : Bytes} (hl : LinearE es)
    (hu : es[u]? = some (Entry.st (LFact.user (Fact.Sigma x)))) :
    ∃ p σ hs, StepAt rules es p AS_SIGN_TWO σ hs ∧ 
      ⟪pub "sigma", σ.R, σ.S, σ.T, σ.W, σ.J, σ.K, σ.h, s(σ.randS1, σ.tsk), σ.nv, σ.nt⟫ = x ∧
      ∃ t, σ.K = multp(t, σ.J) := by
  obtain ⟨p, σ, hs, h, -, hx⟩ := origin_Sigma hes hu
  refine ⟨p, σ, hs, h, hx, ?_⟩
  obtain ⟨p3, σ3, hs3, h3, hsid3, hK⟩ := as_sign_two_resp hes h
  obtain ⟨p4, σ4, hs4, h4, hsid4, hJ4⟩ := ps_sign_one_req hes h3
  obtain ⟨u1, -, h1⟩ := AS_SIGN_TWO.premAt_1 h
  obtain ⟨p5, σ5, hs5, h5, -, hsid5, -, -, -, -, -, hJ5, -, -⟩ := origin_St_AS_SIGN_ONE hes h1
  have hp : p4.length = p5.length :=
    AS_SIGN_ONE.unique_sid hes hl h4 h5 (by rw [hsid4, hsid5, hsid3])
  refine ⟨PRF(σ3.DAASeed, σ3.Ki, σ3.cnt), ?_⟩
  have hJ : σ3.J = σ.J := by rw [← hJ4, ← hJ5, hp]
  exact hK.trans (by rw [← hJ])

end Origins

/-- **`user_controlled_independent_link_tokens`**: the `K` of a signature is `multp(tsk, J)` for
    its own `J` (`sigma_K`), and `multp` is a free symbol, so different `J`s give different `K`s. -/
theorem user_controlled_independent_link_tokens_proof : user_controlled_independent_link_tokens := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr hlin _ k kP j jP i ⟨hi, hne⟩ hk
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl : LinearE es := (linear_build hd es).1 hlin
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
  obtain ⟨p1, σ1, hs1, -, hx1, t1, hK1⟩ := sigma_K hes hl h1
  obtain ⟨p2, σ2, hs2, -, hx2, t2, hK2⟩ := sigma_K hes hl h2
  simp only [LINK.sigma1, LINK.sigma2, tuple, app_pair, node_eq_node,
    List.cons.injEq, and_true, true_and] at hx1 hx2
  obtain ⟨-, -, -, -, hJ1, hK1', -⟩ := hx1
  obtain ⟨-, -, -, -, hJ2, hK2', -⟩ := hx2
  apply hne
  rw [← hK1', ← hK2', hK1, hK2, app_multp, app_multp, node_eq_node] at hk
  simp only [List.cons.injEq, and_true, true_and] at hk
  rw [← hJ1, ← hJ2, hk.2]

end ISOIEC_20008_2013_2_ECC_DAA_FIXED
