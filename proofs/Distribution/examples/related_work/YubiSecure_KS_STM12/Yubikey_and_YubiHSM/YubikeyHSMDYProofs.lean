/-
  Design document §16 (D70, D96): the lemmas `otp_decode_does_not_help_adv_use_induction` and
  `one_count_foreach_login` of `examples/related_work/YubiSecure_KS_STM12/Yubikey_and_YubiHSM.spthy`,
  proven with Bob DyLean's methodology, without hypotheses.

  The theory's equations give `keystream` the role `proj` (`keystream_kh(keystream(kh, n)) = kh`), and
  `xorc` and `mac` the role `xenc` (`dexor1(xorc(a, b), a) = b`, `demac(mac(m, k), k) = m`): an AEAD
  `<xorc(senc(keystream(kh, pid), k), <k2, sid>), mac(<k2, sid>, k)>` is public, and its parts' labels are
  equivalent. The key stream block `senc(keystream(kh, pid), k)` is no ciphertext: it has the meet of the
  labels of its message and key (`sencMeet`), so it is as secret as the HSM's key `k`.

  The HSM's key `k` is secret. A Yubikey's key `k2` is secret; its usage names the Yubikey's public
  identifier `pid`, the next fresh value of `BuyANewYubikey` (a usage that depends on the fresh value,
  `RuleInvU`, as in `YubikeyDYProofs`). The encryption predicate of such a key: an encrypted
  `<sid, tc, pr>` was made after `YubiPress(pid, tc)`, with a public counter `tc`. The protocol's
  predicate of `xorc`: a pad `senc(keystream(kh, n), k)` hides `<k2, sid>` for the key `k2` of the Yubikey
  `n`. So an AEAD that the HSM or the server accepts under the HSM's key `k` names the key of the Yubikey
  in its key stream (or the attacker knew the pad, and with it `k`), and an OTP under that key was made
  by that Yubikey's button press.
-/
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM.Theory
import TamarinDyLean.ProtocolProofs.TraceInvU

open DY Tamarin
open Tamarin.Notation

namespace YubikeyHSM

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

/-- A key stream `keystream(kh, n)`, the message of the HSM's key stream blocks. -/
def isKeystream (m : Bytes) : Bool :=
  match m.view? AppF with
  | some v => v.sym == "keystream"
  | none => false

theorem isKeystream_node (f : String) (args : List Bytes) : isKeystream (node f args) = (f == "keystream") := by
  simp [isKeystream, node_view]

instance preds : AppPreds where
  encPred u m tr := ∀ pid, u = yubiUsage pid → ∀ sid tc pr, m = ⟪sid, tc, pr⟫ →
    (∃ j, ActionAt tr.erase j (LAction.user (Action.YubiPress pid tc))) ∧
      Bytes.WellFormed tc tr ∧ (Bytes.label tc tr).CanFlow Label.pub tr.erase
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  xencPred c a b tr := c = "xorc" → ∀ kh n k, a = node "senc" [node "keystream" [kh, n], k] →
    ∃ k2 sid, b = ⟪k2, sid⟫ ∧ Bytes.WellFormed k2 tr ∧ Bytes.label k2 tr = Label.secret ∧
      Bytes.usage k2 tr = yubiUsage n
  sencMeet m _ := isKeystream m

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h pid hu sid tc pr hm
    obtain ⟨⟨j, hj⟩, hwf, hl⟩ := h pid hu sid tc pr hm
    refine ⟨⟨j, actionAt_later (Trace.erase.mono tr1 tr2 hle) hj⟩, Bytes.WellFormed.mono tc tr1 tr2 hle hwf, ?_⟩
    rw [← Bytes.label.mono tc tr1 tr2 hle hwf]
    exact Label.CanFlow.mono _ _ _ _ (Trace.erase.mono tr1 tr2 hle) hl
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  xencPred_later := by
    intro _ _ _ c a b tr1 tr2 _ _ hle h hc kh n k ha
    obtain ⟨k2, sid, hb, hwf, hl, hu⟩ := h hc kh n k ha
    refine ⟨k2, sid, hb, Bytes.WellFormed.mono k2 tr1 tr2 hle hwf, ?_, ?_⟩
    · rw [← Bytes.label.mono k2 tr1 tr2 hle hwf]; exact hl
    · rw [← Bytes.usage.mono k2 tr1 tr2 hle hwf]; exact hu

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Succ x y => x.Publishable tr ∧ y.Publishable tr
    | .Smaller x y => x.Publishable tr ∧ y.Publishable tr
    | .InHSM x => x.Publishable tr
    | .OutHSM x => x.Publishable tr
    | .S_AEAD _ aead => aead.Publishable tr
    | .HSM kh k => kh.Invariant tr ∧ (k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage Usage.nothing tr)
    | .YSM_AEAD_YUBIKEY_OTP_DECODE _ => True
    | .YSM_AEAD_RANDOM_GENERATE _ => False
    | .YSM_AEAD_GENERATE _ => False
    | .YSM_AES_ESC_BLOCK_ENCRYPT _ => False
    | .Y_counter _ tc => tc.Publishable tr
    | .Y_Key pid k2 => k2.Invariant tr ∧ k2.label tr = Label.secret ∧ k2.HasUsage (yubiUsage pid) tr
    | .Y_sid pid sid => pid.Publishable tr ∧ sid.Invariant tr
    | .S_Counter _ _ => True
    | .S_sid _ _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Succ x y => exact ⟨Bytes.Publishable.mono_fast _ tr1 tr2 hle h.1, Bytes.Publishable.mono_fast _ tr1 tr2 hle h.2⟩
    | Smaller x y => exact ⟨Bytes.Publishable.mono_fast _ tr1 tr2 hle h.1, Bytes.Publishable.mono_fast _ tr1 tr2 hle h.2⟩
    | InHSM x => exact Bytes.Publishable.mono_fast _ tr1 tr2 hle h
    | OutHSM x => exact Bytes.Publishable.mono_fast _ tr1 tr2 hle h
    | S_AEAD _ aead => exact Bytes.Publishable.mono_fast _ tr1 tr2 hle h
    | HSM kh k => exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1, lift3 hle h.2⟩
    | YSM_AEAD_YUBIKEY_OTP_DECODE _ => trivial
    | YSM_AEAD_RANDOM_GENERATE _ => exact h
    | YSM_AEAD_GENERATE _ => exact h
    | YSM_AES_ESC_BLOCK_ENCRYPT _ => exact h
    | Y_counter _ tc => exact Bytes.Publishable.mono_fast _ tr1 tr2 hle h
    | Y_Key pid k2 => exact lift3 hle h
    | Y_sid pid sid => exact ⟨Bytes.Publishable.mono_fast _ tr1 tr2 hle h.1, Bytes.Invariant.mono_fast _ tr1 tr2 hle h.2⟩
    | S_Counter _ _ => trivial
    | S_sid _ _ => trivial

/-- `OtpDecode(k2, k, m, sc, …)`: some Yubikey pressed its button with the counter `sc`;
    `Login(pid, sid, tc, otp)`: the Yubikey `pid` pressed its button with the counter `tc`. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .OtpDecode _ _ _ sc _ _ => ∃ j pid, ActionAt tr.erase j (LAction.user (Action.YubiPress pid sc))
    | .Login pid _ tc _ => ∃ j, ActionAt tr.erase j (LAction.user (Action.YubiPress pid tc))
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

/-! ## Values -/

theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)
theorem exorc (xs : List Bytes) : app sig "xorc" xs = node "xorc" xs := app_free sig_known rfl (by decide)
theorem emac (xs : List Bytes) : app sig "mac" xs = node "mac" xs := app_free sig_known rfl (by decide)
theorem eks (xs : List Bytes) : app sig "keystream" xs = node "keystream" xs := app_free sig_known rfl (by decide)
theorem ezero : myzero() = node "myzero" [] := app_free sig_known rfl (by decide)

theorem zero_pub {tr : ProofTrace} : myzero().Publishable tr := by
  rw [ezero]; exact node_publishable (by simp)

theorem shape_xorc (a b : Bytes) : shape "xorc" [a, b] = .xenc "xorc" a b := by
  rw [shape_role (by rfl : AppRoles.role "xorc" = some .xenc) (by decide)]; rfl

theorem shape_mac' (a b : Bytes) : shape "mac" [a, b] = .xenc "mac" a b := by
  rw [shape_role (by rfl : AppRoles.role "mac" = some .xenc) (by decide)]; rfl

theorem shape_ks (a b : Bytes) : shape "keystream" [a, b] = .other := by
  rw [shape_role (by rfl : AppRoles.role "keystream" = some .proj) (by decide)]; rfl

theorem xorc_label (a b : Bytes) (tr : ProofTrace) : (node "xorc" [a, b]).label tr = Label.pub := by
  rw [node_label]; unfold labelRule
  simp only [show ¬ ("xorc" ∈ destructors ∨ "xorc" = "pk") from by decide, ↓reduceIte, shape_xorc]

theorem mac_label (a b : Bytes) (tr : ProofTrace) : (node "mac" [a, b]).label tr = Label.pub := by
  rw [node_label]; unfold labelRule
  simp only [show ¬ ("mac" ∈ destructors ∨ "mac" = "pk") from by decide, ↓reduceIte, shape_mac']

/-- A key stream block has the meet of the labels of its key stream and key. -/
theorem pad_label (kh n k : Bytes) (tr : ProofTrace) :
    (node "senc" [node "keystream" [kh, n], k]).label tr = ((node "keystream" [kh, n]).label tr).meet (k.label tr) := by
  rw [node_label, labelRule_senc]
  have : AppPreds.sencMeet (node "keystream" [kh, n]) k = true := isKeystream_node _ _
  simp only [this, ↓reduceIte]

/-- A key stream block under a secret key is not publishable. -/
theorem pad_not_pub {kh n k : Bytes} {tr : ProofTrace} (hk : k.label tr = Label.secret)
    (h : (node "senc" [node "keystream" [kh, n], k]).Publishable tr) : False := by
  have hl := h.2
  rw [pad_label, Label.meet_canFlow, hk] at hl
  exact secret_not_pub hl.2

/-- **An AEAD under a secret HSM key names the key of the Yubikey of its key stream.** -/
theorem aead_key {kh n k k2 sid : Bytes} {tr : ProofTrace} (hk : k.label tr = Label.secret)
    (h : (node "xorc" [node "senc" [node "keystream" [kh, n], k], ⟪k2, sid⟫]).Publishable tr) :
    k2.label tr = Label.secret ∧ k2.usage tr = yubiUsage n := by
  have hi := h.1
  rw [node_Invariant, shape_xorc] at hi
  rcases hi.2 with ⟨-, -, hp⟩ | ⟨hp, -⟩
  · obtain ⟨k2', sid', he, -, hl, hu⟩ := hp rfl kh n k rfl
    have := tuple_inj sig_known rfl (by simp) he
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, -⟩ := this
    exact ⟨hl, hu⟩
  · exact (pad_not_pub hk hp).elim

/-- **An OTP under the key of the Yubikey `n`** was made by `n`'s button press, with a public counter. -/
theorem otp_press {n k2 did sc rand : Bytes} {tr : ProofTrace} (hkl : k2.label tr = Label.secret)
    (hku : k2.usage tr = yubiUsage n) (h : (node "senc" [⟪did, sc, rand⟫, k2]).Publishable tr) :
    (∃ j, ActionAt tr.erase j (LAction.user (Action.YubiPress n sc))) ∧ sc.Publishable tr := by
  obtain ⟨hmi, hok⟩ := senc_inv h
  have hsc : sc.Invariant tr := tuple_args_Invariant sig_known rfl hmi sc (by simp)
  rcases hok with ⟨-, hp⟩ | ⟨-, hkp⟩
  · obtain ⟨hj, -, hl⟩ := hp n hku did sc rand rfl
    exact ⟨hj, hsc, hl⟩
  · have hf := hkp.2
    rw [hkl] at hf
    exact (secret_not_pub hf).elim

/-! ## The rules keep the invariant -/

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

theorem isend_ok : RuleInv isendHSM (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.In σ.x)) (by simp [isendHSM])
  simp only [Prem.fact, stateInv_In] at h1
  refine ⟨by simp [eventInv_mkInstance, isendHSM, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [isendHSM]⟩
  intro c hc
  simp only [isendHSM, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ tr tr' hle h1⟩

theorem irecv_ok : RuleInv irecvHSM (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.OutHSM σ.x))) (by simp [irecvHSM])
  simp only [Prem.fact, stateInv_user] at h1
  refine ⟨by simp [eventInv_mkInstance, irecvHSM, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨by simp [irecvHSM], ?_⟩
  intro o ho
  simp only [irecvHSM, List.mem_singleton] at ho
  subst ho
  exact Bytes.Publishable.mono_fast _ tr tr' hle h1⟩

theorem read_ok : RuleInv read_AEAD (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.S_AEAD σ.pid σ.aead))) (by simp [read_AEAD])
  simp only [Prem.fact, stateInv_user] at h1
  refine ⟨by simp [eventInv_mkInstance, read_AEAD, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨by simp [read_AEAD], ?_⟩
  intro o ho
  simp only [read_AEAD, List.mem_singleton] at ho
  subst ho
  exact Bytes.Publishable.mono_fast _ tr tr' hle h1⟩

theorem write_ok : RuleInv write_AEAD (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.In σ.aead)) (by simp [write_AEAD])
  simp only [Prem.fact, stateInv_In] at h1
  refine ⟨by simp [eventInv_mkInstance, write_AEAD, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [write_AEAD]⟩
  intro c hc
  simp only [write_AEAD, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ tr tr' hle h1⟩

theorem hsm_init_ok : RuleInv HSMInit (fun _ i =>
    if i = 0 then (fun _ => Label.secret, Usage.nothing) else (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, HSMInit, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1 := lift3 hle (hfr 1 (by decide))
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 from by decide] at h0 h1
  have hp : fr[1].Publishable tr' := ⟨h1.1, by rw [h1.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [HSMInit, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hp.1, h0⟩
    · trivial
  · intro o ho
    simp only [HSMInit, List.mem_singleton] at ho
    subst ho
    exact hp⟩

theorem random_generate_ok : RuleInv YSM_AEAD_RANDOM_GENERATE (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.YSM_AEAD_RANDOM_GENERATE σ.kh))) (by simp [YSM_AEAD_RANDOM_GENERATE])
  exact h.elim⟩

theorem generate_ok : RuleInv YSM_AEAD_GENERATE (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.YSM_AEAD_GENERATE σ.kh))) (by simp [YSM_AEAD_GENERATE])
  exact h.elim⟩

theorem block_encrypt_ok : RuleInv YSM_AES_ESC_BLOCK_ENCRYPT (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.YSM_AES_ESC_BLOCK_ENCRYPT σ.kh))) (by simp [YSM_AES_ESC_BLOCK_ENCRYPT])
  exact h.elim⟩

theorem otp_decode_ok : RuleInv YSM_AEAD_YUBIKEY_OTP_DECODE (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.InHSM ⟪σ.did, σ.kh, YSM_AEAD_YUBIKEY_OTP_DECODE.aead σ fr,
    YSM_AEAD_YUBIKEY_OTP_DECODE.otp σ fr⟫))) (by simp [YSM_AEAD_YUBIKEY_OTP_DECODE])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.HSM σ.kh σ.k))) (by simp [YSM_AEAD_YUBIKEY_OTP_DECODE])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨-, -, hkl, -⟩ := h2
  have hargs := tuple_args_publishable sig_known rfl h1 (by simp)
  have haead := hargs (YSM_AEAD_YUBIKEY_OTP_DECODE.aead σ fr) (by simp)
  have hotp := hargs (YSM_AEAD_YUBIKEY_OTP_DECODE.otp σ fr) (by simp)
  simp only [YSM_AEAD_YUBIKEY_OTP_DECODE.aead, YSM_AEAD_YUBIKEY_OTP_DECODE.otp, YSM_AEAD_YUBIKEY_OTP_DECODE.ks,
    esenc, exorc, emac, eks] at haead hotp
  have hx := tuple_args_publishable sig_known rfl haead (by simp)
    (node "xorc" [node "senc" [node "keystream" [σ.kh, σ.N], σ.k], ⟪σ.k2, σ.did⟫]) (by simp)
  obtain ⟨hk2l, hk2u⟩ := aead_key hkl hx
  obtain ⟨hpress, hsc⟩ := otp_press hk2l hk2u hotp
  refine ⟨?_, fun tr' hle _ _ => ⟨fun c hc => ?_, by simp [YSM_AEAD_YUBIKEY_OTP_DECODE]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [YSM_AEAD_YUBIKEY_OTP_DECODE, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · obtain ⟨j, hj⟩ := hpress; exact ⟨j, σ.N, hj⟩
    · trivial
  · simp only [YSM_AEAD_YUBIKEY_OTP_DECODE, List.mem_singleton] at hc
    subst hc
    exact Bytes.Publishable.mono_fast _ tr tr' hle hsc⟩

theorem buy_ok : RuleInvU BuyANewYubikey (fun _ i =>
    if i = 0 then (fun _ => Label.secret, fun v => yubiUsage (freshAt (stamp v + 1)))
    else if i = 1 then (fun _ => Label.pub, fun _ => Usage.nothing)
    else (fun _ => Label.secret, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h3 := hprems (Prem.persistent (LFact.user (Fact.HSM σ.kh σ.k))) (by simp [BuyANewYubikey])
  have h4 := hprems (Prem.persistent (LFact.user (Fact.Succ myzero() σ.one))) (by simp [BuyANewYubikey])
  simp only [Prem.fact, stateInv_user] at h3 h4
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
  have hkh := Bytes.Invariant.mono_fast _ tr tr' hle h3.1
  obtain ⟨hki, hkl, -⟩ := lift3 hle h3.2
  have hone := Bytes.Publishable.mono_fast _ tr tr' hle h4.2
  obtain ⟨hk2i, hk2l, hk2u⟩ := h0
  have hk2u' : fr[0].usage tr' = yubiUsage fr[1] := by
    rcases hk2u with h | h
    · rw [h, hpid]
    · rw [hk2l] at h; exact (secret_not_pub h).elim
  -- the values of the AEAD
  have hks : (node "keystream" [σ.kh, fr[1]]).Invariant tr' := node_Invariant_other (shape_ks _ _) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hkh, hpp.1⟩)
  have hpad : (node "senc" [node "keystream" [σ.kh, fr[1]], σ.k]).Invariant tr' := by
    refine (node_Invariant _ _ _).2 ⟨by simp [hks, hki], ?_⟩
    rw [shape_senc_eq]
    refine .inl ⟨?_, ?_⟩
    · rw [hkl]; intro trL _ h; exact (Label.not_isCorrupt_secret trL h).elim
    · intro pid _ sid tc pr he
      rw [tuple_cons sig_known rfl] at he
      exact absurd (node_inj he).1 (by decide)
  have hkv : (⟪fr[0], fr[2]⟫ : Bytes).Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hk2i, h2.1⟩)
  -- the labels of the pair `<k2, sid>`, of the pad and of the HSM's key are never corrupt
  have hkvc : ∀ trL, ¬ ((⟪fr[0], fr[2]⟫ : Bytes).label tr').IsCorrupt trL := by
    intro trL hc
    have := tuple_corrupt sig_known rfl hc fr[0] (by simp)
    rw [hk2l] at this
    exact Label.not_isCorrupt_secret trL this
  have hpadc : ∀ trL, ¬ ((node "senc" [node "keystream" [σ.kh, fr[1]], σ.k]).label tr').IsCorrupt trL := by
    intro trL hc
    rw [pad_label, Label.isCorrupt_meet, hkl] at hc
    exact Label.not_isCorrupt_secret trL hc.2
  have hkc : ∀ trL, ¬ (σ.k.label tr').IsCorrupt trL := by
    intro trL hc; rw [hkl] at hc; exact Label.not_isCorrupt_secret trL hc
  have hx : (node "xorc" [node "senc" [node "keystream" [σ.kh, fr[1]], σ.k], ⟪fr[0], fr[2]⟫]).Publishable tr' := by
    refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hpad, hkv], ?_⟩, by rw [xorc_label]; exact Label.canFlow_refl _ _⟩
    rw [shape_xorc]
    refine .inl ⟨fun trL _ h => (hkvc trL h).elim, fun trL _ h => (hpadc trL h).elim, ?_⟩
    intro _ kh n k he
    obtain ⟨-, he⟩ := node_inj he
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨he1, -⟩ := he
    obtain ⟨-, he1⟩ := node_inj he1
    simp only [List.cons.injEq, and_true] at he1
    obtain ⟨-, rfl⟩ := he1
    exact ⟨fr[0], fr[2], rfl, Bytes.wellFormed_of_invariant _ _ hk2i, hk2l, hk2u'⟩
  have hm : (node "mac" [⟪fr[0], fr[2]⟫, σ.k]).Publishable tr' := by
    refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hkv, hki], ?_⟩, by rw [mac_label]; exact Label.canFlow_refl _ _⟩
    rw [shape_mac']
    exact .inl ⟨fun trL _ h => (hkc trL h).elim, fun trL _ h => (hkvc trL h).elim, fun h => absurd h (by decide)⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [BuyANewYubikey, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hone
    · dsimp only [BuyANewYubikey.k2, BuyANewYubikey.pid]
      exact ⟨hk2i, hk2l, .inl hk2u'⟩
    · exact ⟨hpp, h2.1⟩
    · trivial
    · dsimp only [BuyANewYubikey.aead, BuyANewYubikey.ks, BuyANewYubikey.k2, BuyANewYubikey.pid,
        BuyANewYubikey.sid]
      rw [esenc, exorc, emac, eks]
      exact tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hx, hm⟩)
    · trivial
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
  have h1 := hprems (Prem.linear (LFact.user (Fact.Y_counter σ.pid σ.tc))) (by simp [Yubikey_PressButton])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Y_Key σ.pid σ.k2))) (by simp [Yubikey_PressButton])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Y_sid σ.pid σ.sid))) (by simp [Yubikey_PressButton])
  have h4 := hprems (Prem.persistent (LFact.user (Fact.Succ σ.tc σ.Stc))) (by simp [Yubikey_PressButton])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3 h4
  refine ⟨by simp [eventInv_mkInstance, Yubikey_PressButton, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  obtain ⟨hki, hkl, hku⟩ := lift3 hle h2
  have hpid := Bytes.Publishable.mono_fast _ tr tr' hle h3.1
  have hsid := Bytes.Invariant.mono_fast _ tr tr' hle h3.2
  have htc := Bytes.Publishable.mono_fast _ tr tr' hle h1
  have h0 := lift3 hle (hfr 0 (by decide))
  have hn := lift3 hle (hfr 1 (by decide))
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 from by decide] at h0 hn
  have hnp : fr[1].Publishable tr' := ⟨hn.1, by rw [hn.2.1]; exact Label.canFlow_refl _ _⟩
  have hu : σ.k2.usage tr' = yubiUsage σ.pid := by
    rcases hku with h | h
    · exact h
    · rw [hkl] at h; exact (secret_not_pub h).elim
  have hrun := actionAt_of_logged hlog (a := Action.YubiPress σ.pid σ.tc) (by simp [Yubikey_PressButton])
  have hm : ⟪σ.sid, σ.tc, fr[0]⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hsid, htc.1, h0.1⟩)
  have hotp : (node "senc" [⟪σ.sid, σ.tc, fr[0]⟫, σ.k2]).Publishable tr' := by
    refine senc_publishable hm hki (.inl ⟨?_, ?_⟩) (by
      show isKeystream _ = false
      rw [tuple_cons sig_known rfl, isKeystream_node]; rfl)
    · rw [hkl]
      intro trL _ h
      exact (Label.not_isCorrupt_secret trL h).elim
    · intro pid hpid sid tc pr he
      rw [hu] at hpid
      obtain rfl := yubiUsage_inj hpid
      have := tuple_inj sig_known rfl (by simp) he
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, rfl, -⟩ := this
      exact ⟨hrun, Bytes.wellFormed_of_invariant _ _ htc.1, htc.2⟩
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
  have h1 := hprems (Prem.linear (LFact.In ⟪σ.pid, σ.nonce,
    senc(⟪σ.sid, σ.tc, σ.pr⟫, σ.k2)⟫)) (by simp [Server_ReceiveOTP_NewSession])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.HSM σ.kh σ.k))) (by simp [Server_ReceiveOTP_NewSession])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.S_AEAD σ.pid (Server_ReceiveOTP_NewSession.aead σ fr))))
    (by simp [Server_ReceiveOTP_NewSession])
  simp only [Prem.fact, stateInv_user, stateInv_In, esenc] at h1 h2 h3
  obtain ⟨-, -, hkl, -⟩ := h2
  have hotp := tuple_args_publishable sig_known rfl h1 (by simp)
    (node "senc" [⟪σ.sid, σ.tc, σ.pr⟫, σ.k2]) (by simp)
  simp only [Server_ReceiveOTP_NewSession.aead, Server_ReceiveOTP_NewSession.ks, esenc, exorc, emac, eks] at h3
  have hx := tuple_args_publishable sig_known rfl h3 (by simp)
    (node "xorc" [node "senc" [node "keystream" [σ.kh, σ.pid], σ.k], ⟪σ.k2, σ.sid⟫]) (by simp)
  obtain ⟨hk2l, hk2u⟩ := aead_key hkl hx
  obtain ⟨hpress, -⟩ := otp_press hk2l hk2u hotp
  refine ⟨?_, fun _ _ _ _ => ⟨fun c hc => by
    simp only [Server_ReceiveOTP_NewSession, List.mem_singleton] at hc
    subst hc
    trivial, by simp [Server_ReceiveOTP_NewSession]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [Server_ReceiveOTP_NewSession, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact hpress
  · trivial⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact ⟨_, init_succ_ok.toU⟩
  · exact ⟨_, step_succ_ok.toU⟩
  · exact ⟨_, simple_smaller_ok.toU⟩
  · exact ⟨_, zext_smaller_ok.toU⟩
  · exact ⟨_, isend_ok.toU⟩
  · exact ⟨_, irecv_ok.toU⟩
  · exact ⟨_, read_ok.toU⟩
  · exact ⟨_, write_ok.toU⟩
  · exact ⟨_, hsm_init_ok.toU⟩
  · exact ⟨_, random_generate_ok.toU⟩
  · exact ⟨_, generate_ok.toU⟩
  · exact ⟨_, block_encrypt_ok.toU⟩
  · exact ⟨_, otp_decode_ok.toU⟩
  · exact ⟨_, buy_ok⟩
  · exact ⟨_, plugin_ok.toU⟩
  · exact ⟨_, press_ok.toU⟩
  · exact ⟨_, server_ok.toU⟩

/-! ## The lemmas -/

/-- **`otp_decode_does_not_help_adv_use_induction`**, proven with Bob DyLean's methodology: the HSM
    decodes an OTP with the counter `sc` only after some Yubikey pressed its button with `sc`. -/
theorem otp_decode_does_not_help_adv_use_induction_proof : otp_decode_does_not_help_adv_use_induction := by
  intro tr h hlin hres t3 k2 k m sc enc mac ht3
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := ht3
  have hev := Trace.eventInv_of_eventLoggedAt ri t3 trP hinv hri _ hmem
  change ∃ j pid, _ at hev
  obtain ⟨j, pid, hj⟩ := hev
  rw [Trace.erase_prefix] at hj
  obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
  exact ⟨j, pid, hj', hlt⟩

/-- **`one_count_foreach_login`**, proven with Bob DyLean's methodology: the server's login of the
    Yubikey `pid` with the counter `x` came after `pid` pressed its button with `x`. -/
theorem one_count_foreach_login_proof : one_count_foreach_login := by
  intro tr h hlin hres pid sid x otp t2 ht2
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := ht2
  have hev := Trace.eventInv_of_eventLoggedAt ri t2 trP hinv hri _ hmem
  change ∃ j, _ at hev
  obtain ⟨j, hj⟩ := hev
  rw [Trace.erase_prefix] at hj
  obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
  exact ⟨j, hj', hlt⟩

end YubikeyHSM
