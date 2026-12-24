/-
  Design document §16 (D70): the lemma `injective_correspondance` of
  `examples/related_work/YubiSecure_KS_STM12/Yubikey.spthy`, proven with Bob DyLean's
  methodology (and `no_replay`, `YubikeyProofs`), without hypotheses, as `Yubikey_multiset`'s
  (`YubikeyMultisetDYProofs`); the counters are values with `Succ` and `Smaller` facts.

  A Yubikey's key `k` is secret; its usage names the Yubikey's public identifier `pid`, the next
  fresh value of `BuyANewYubikey` (a usage that depends on the fresh value, `RuleInvU`: the
  timestamp of `k` names `pid`'s). The encryption predicate of such a key: an encrypted
  `<sid, tc, pr>` was made after `YubiPress(pid, tc)`. The server decrypts the OTP under the key
  of `pid`, so the Yubikey pressed its button with that counter before; `no_replay` gives the
  uniqueness.
-/
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.Theory
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.YubikeyProofs
import TamarinDyLean.ProtocolProofs.TraceInvU

open DY Tamarin
open Tamarin.Notation

namespace Yubikey

#tamarin_proof_traces

/-! ## Labels, usages and predicates -/

/-- The usage of the key of the Yubikey `pid`. -/
def yubiUsage (pid : Bytes) : Usage := { type := "YubikeyKey", tag := "", data := some pid }

theorem yubiUsage_inj {p q : Bytes} (h : yubiUsage p = yubiUsage q) : p = q := by
  simp only [yubiUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- The timestamp of a fresh value. -/
def stamp (v : Bytes) : Nat := ((v.view? Random.BytesPart.Functor).map (·.timestamp)).getD 0

theorem stamp_freshAt (t : Nat) : stamp (freshAt t) = t := by
  simp [stamp, freshAt, BytesView.view?_pack]

instance preds : AppPreds where
  encPred u m tr := ∀ pid, u = yubiUsage pid → ∀ sid tc pr, m = ⟪sid, tc, pr⟫ →
    ∃ j, ActionAt tr.erase j (LAction.user (Action.YubiPress pid tc))
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h pid hu sid tc pr hm
    obtain ⟨j, hj⟩ := h pid hu sid tc pr hm
    exact ⟨j, actionAt_later (Trace.erase.mono tr1 tr2 hle) hj⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Succ x y => x.Publishable tr ∧ y.Publishable tr
    | .Smaller x y => x.Publishable tr ∧ y.Publishable tr
    | .Y pid sid => pid.Publishable tr ∧ sid.Invariant tr
    | .Y_counter _ tc => tc.Publishable tr
    | .Server _ _ _ => True
    | .SharedKey pid k => k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage (yubiUsage pid) tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Succ x y => exact ⟨Bytes.Publishable.mono_fast _ tr1 tr2 hle h.1, Bytes.Publishable.mono_fast _ tr1 tr2 hle h.2⟩
    | Smaller x y => exact ⟨Bytes.Publishable.mono_fast _ tr1 tr2 hle h.1, Bytes.Publishable.mono_fast _ tr1 tr2 hle h.2⟩
    | Y pid sid => exact ⟨Bytes.Publishable.mono_fast _ tr1 tr2 hle h.1, Bytes.Invariant.mono_fast _ tr1 tr2 hle h.2⟩
    | Y_counter _ tc => exact Bytes.Publishable.mono_fast _ tr1 tr2 hle h
    | Server _ _ _ => trivial
    | SharedKey pid k => exact lift3 hle h

/-- `Login(pid, sid, tc, otp)`: the Yubikey `pid` pressed its button with the counter `tc`. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Login pid _ tc _ => ∃ j, ActionAt tr.erase j (LAction.user (Action.YubiPress pid tc))
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

/-! ## The rules keep the invariant -/

theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)
theorem ezero : myzero() = node "myzero" [] := app_free sig_known rfl (by decide)
theorem eS (xs : List Bytes) : app sig "S" xs = node "S" xs := app_free sig_known rfl (by decide)

theorem zero_pub {tr : ProofTrace} : myzero().Publishable tr := by
  rw [ezero]; exact node_publishable (by simp)

theorem init_succ_ok : RuleInv InitSucc (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h2 := hprems (Prem.linear (LFact.In S(myzero()))) (by simp [InitSucc])
  simp only [Prem.fact, stateInv_In] at h2
  refine ⟨by simp [eventInv_mkInstance, InitSucc, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [InitSucc]⟩
  intro c hc
  simp only [InitSucc, List.mem_singleton] at hc
  subst hc
  exact ⟨zero_pub, Bytes.Publishable.mono_fast _ tr tr' hle h2⟩⟩

theorem step_succ_ok : RuleInv StepSucc (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.In σ.y)) (by simp [StepSucc])
  have h2 := hprems (Prem.linear (LFact.In S(σ.y))) (by simp [StepSucc])
  simp only [Prem.fact, stateInv_In] at h1 h2
  refine ⟨by simp [eventInv_mkInstance, StepSucc, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [StepSucc]⟩
  intro c hc
  simp only [StepSucc, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle h1, Bytes.Publishable.mono_fast _ tr tr' hle h2⟩⟩

theorem simple_smaller_ok : RuleInv SimpleSmaller (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Succ σ.x σ.y))) (by simp [SimpleSmaller])
  simp only [Prem.fact, stateInv_user] at h1
  refine ⟨by simp [eventInv_mkInstance, SimpleSmaller, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [SimpleSmaller]⟩
  intro c hc
  simp only [SimpleSmaller, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle h1.1, Bytes.Publishable.mono_fast _ tr tr' hle h1.2⟩⟩

theorem zext_smaller_ok : RuleInv ZExtendedSmaller (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Smaller σ.x σ.y))) (by simp [ZExtendedSmaller])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Succ σ.y σ.z))) (by simp [ZExtendedSmaller])
  simp only [Prem.fact, stateInv_user] at h1 h2
  refine ⟨by simp [eventInv_mkInstance, ZExtendedSmaller, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [ZExtendedSmaller]⟩
  intro c hc
  simp only [ZExtendedSmaller, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle h1.1, Bytes.Publishable.mono_fast _ tr tr' hle h2.2⟩⟩

theorem buy_ok : RuleInvU BuyANewYubikey (fun _ i =>
    if i = 0 then (fun _ => Label.secret, fun v => yubiUsage (freshAt (stamp v + 1)))
    else if i = 1 then (fun _ => Label.pub, fun _ => Usage.nothing)
    else (fun _ => Label.secret, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, BuyANewYubikey, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1 := lift3 hle (hfr 1 (by decide))
  have h2 := lift3 hle (hfr 2 (by decide))
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide,
    show (2 : Nat) ≠ 1 from by decide] at h0 h1 h2
  have hk : fr[0] = freshAt (tr.length - 3 + 0) := (hfresh 0 (by decide)).2
  have hp : fr[1] = freshAt (tr.length - 3 + 1) := (hfresh 1 (by decide)).2
  have hpid : freshAt (stamp fr[0] + 1) = fr[1] := by rw [hk, stamp_freshAt, hp]
  have hpp : fr[1].Publishable tr' := ⟨h1.1, by rw [h1.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [BuyANewYubikey, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨hpp, h2.1⟩
    · exact zero_pub
    · trivial
    · dsimp only [BuyANewYubikey.k, BuyANewYubikey.pid]; exact ⟨h0.1, h0.2.1, hpid ▸ h0.2.2⟩
  · intro o ho
    simp only [BuyANewYubikey, List.mem_singleton] at ho
    subst ho
    exact hpp⟩

theorem plugin_ok : RuleInv Yubikey_Plugin (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Smaller σ.sc σ.Ssc))) (by simp [Yubikey_Plugin])
  simp only [Prem.fact, stateInv_user] at h2
  refine ⟨by simp [eventInv_mkInstance, Yubikey_Plugin, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [Yubikey_Plugin]⟩
  intro c hc
  simp only [Yubikey_Plugin, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ tr tr' hle h2.2⟩

theorem press_ok : RuleInv Yubikey_PressButton (fun _ i =>
    if i = 0 then (fun _ => Label.secret, Usage.nothing) else (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Y σ.pid σ.sid))) (by simp [Yubikey_PressButton])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.SharedKey σ.pid σ.k))) (by simp [Yubikey_PressButton])
  have h4 := hprems (Prem.persistent (LFact.user (Fact.Succ σ.tc σ.Stc))) (by simp [Yubikey_PressButton])
  simp only [Prem.fact, stateInv_user] at h1 h3 h4
  refine ⟨by simp [eventInv_mkInstance, Yubikey_PressButton, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  obtain ⟨hki, hkl, hku⟩ := lift3 hle h3
  have hpid := Bytes.Publishable.mono_fast _ tr tr' hle h1.1
  have hsid := Bytes.Invariant.mono_fast _ tr tr' hle h1.2
  have htc := Bytes.Publishable.mono_fast _ tr tr' hle h4.1
  have h0 := lift3 hle (hfr 0 (by decide))
  have hn := lift3 hle (hfr 1 (by decide))
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 from by decide] at h0 hn
  have hnp : fr[1].Publishable tr' := ⟨hn.1, by rw [hn.2.1]; exact Label.canFlow_refl _ _⟩
  have hu : σ.k.usage tr' = yubiUsage σ.pid := by
    rcases hku with h | h
    · exact h
    · rw [hkl] at h; exact (secret_not_pub h).elim
  have hrun := actionAt_of_logged hlog (a := Action.YubiPress σ.pid σ.tc) (by simp [Yubikey_PressButton])
  have hm : ⟪σ.sid, σ.tc, fr[0]⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hsid, htc.1, h0.1⟩)
  have hotp : (node "senc" [⟪σ.sid, σ.tc, fr[0]⟫, σ.k]).Publishable tr' := by
    refine senc_publishable hm hki (.inl ⟨?_, ?_⟩)
    · rw [hkl]
      intro trL _ h
      exact (Label.not_isCorrupt_secret trL h).elim
    · intro pid hpid sid tc pr he
      rw [hu] at hpid
      obtain rfl := yubiUsage_inj hpid
      have := tuple_inj sig_known rfl (by simp) he
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, rfl, -⟩ := this
      exact hrun
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Yubikey_PressButton, List.mem_singleton] at hc
    subst hc
    exact Bytes.Publishable.mono_fast _ tr tr' hle h4.2
  · intro o ho
    simp only [Yubikey_PressButton, List.mem_singleton] at ho
    subst ho
    rw [esenc]
    exact tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hpid, hnp, hotp⟩)⟩

theorem server_ok : RuleInv Server_ReceiveOTP_NewSession (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.pid, σ.nonce,
    senc(⟪σ.sid, σ.tc, σ.pr⟫, σ.k)⟫)) (by simp [Server_ReceiveOTP_NewSession])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.SharedKey σ.pid σ.k))) (by simp [Server_ReceiveOTP_NewSession])
  simp only [Prem.fact, stateInv_user, stateInv_In, esenc] at h2 h3
  obtain ⟨-, hkl, hku⟩ := h3
  have hotp := tuple_args_publishable sig_known rfl h2 (by simp)
    (node "senc" [⟪σ.sid, σ.tc, σ.pr⟫, σ.k]) (by simp)
  have key : ∃ j, ActionAt tr.erase j (LAction.user (Action.YubiPress σ.pid σ.tc)) := by
    rcases (senc_inv hotp).2 with ⟨-, hp⟩ | ⟨-, hkp⟩
    · rcases hku with hu | hu
      · exact hp σ.pid hu σ.sid σ.tc σ.pr rfl
      · rw [hkl] at hu; exact (secret_not_pub hu).elim
    · have hf := hkp.2
      rw [hkl] at hf
      exact (secret_not_pub hf).elim
  refine ⟨?_, fun _ _ _ _ => ⟨fun c hc => by
    simp only [Server_ReceiveOTP_NewSession, List.mem_singleton] at hc
    subst hc
    trivial, by simp [Server_ReceiveOTP_NewSession]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [Server_ReceiveOTP_NewSession, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact key
  · trivial⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, init_succ_ok.toU⟩
  · exact ⟨_, step_succ_ok.toU⟩
  · exact ⟨_, simple_smaller_ok.toU⟩
  · exact ⟨_, zext_smaller_ok.toU⟩
  · exact ⟨_, buy_ok⟩
  · exact ⟨_, plugin_ok.toU⟩
  · exact ⟨_, press_ok.toU⟩
  · exact ⟨_, server_ok.toU⟩

/-! ## The lemma -/

/-- **`injective_correspondance`**, proven with Bob DyLean's methodology and `no_replay`: the
    server's login with counter `x` came after the Yubikey `pid` pressed its button with `x`, and
    no other login of `pid`, `sid` and `x` exists. -/
theorem injective_correspondance_proof : injective_correspondance := by
  intro tr h hlin hres pid sid x otp t2 ht2
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := ht2
  have hev := Trace.eventInv_of_eventLoggedAt ri t2 trP hinv hri _ hmem
  change ∃ j, _ at hev
  obtain ⟨j, hj⟩ := hev
  rw [Trace.erase_prefix] at hj
  obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
  refine ⟨j, hj', hlt, fun otp2 t3 ht3 => ?_⟩
  by_cases hne : t3 = t2
  · exact hne
  · exact (no_replay_proof trP.erase h hlin hres ⟨t3, t2, pid, sid, x, otp2, otp, ht3, ⟨ri, hri, hmem⟩, hne⟩).elim

end Yubikey
