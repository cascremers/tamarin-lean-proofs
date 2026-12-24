/-
  Proof: the secrecy lemma `nonce_secrecy` of `examples/classic/NSLPK3.spthy`, the
  Needham-Schroeder-Lowe public-key protocol:

    1. I -> R: {'1', ni, I}pk(R)
    2. R -> I: {'2', ni, nr, R}pk(I)
    3. I -> R: {'3', nr}pk(R)

  Unless a long-term key of `I` or `R` is revealed, the attacker never knows `ni` or `nr`.
  (Without Lowe's `R` in message 2, this is the Needham-Schroeder protocol, where the lemma
  is false: `examples/classic/NSPK3.spthy`.)

  The responder decrypts a received `ni` and re-encrypts it for the peer named in the
  message, so "secrets only under secret keys" is not enough. The invariants also fix which
  encryptions of a secret the attacker may hold (`Safe`'s `Prot`):

  * for an initiator's `ni` (`ni_inv`): `{'1', ni, I}pk(R)`, and `{'2', ni, n, R}pk(I)` from
    a responder `R` that stored `St_R_1(R, I, ni, n)`;
  * for a responder's `nr` (`nr_inv`): `{'2', ni, nr, R}pk(I)`, and `{'3', nr}pk(R)` once `I`
    stored `St_I_1(I, R, ni)`.

  Both hold by induction along the trace (`safe_sent`): a party that decrypts a message the
  attacker knows gets safe values, or one of these encryptions. The lemma then combines
  them: a `Secret(A, B, s)` claim comes from `I_2` or `R_2`, and the message that the claimant
  received ties `s` to an initiator's `ni` or a responder's `nr`.

  The proof assumes that DyLean's trace entries and values are disjoint (`TraceDisjoint`,
  `BytesDisjoint`) and that the attacker is the one the DSL builds (`AttackerExact`).

  Superseded under D70 (design document §10): this proof assumes `AttackerExact` (§17, item 3);
  `NSLPK3DyLeanProofs.lean` proves the lemma with Bob DyLean's methodology, without hypotheses. Kept as
  an example of the safety invariant (§14).
-/
import Distribution.examples.classic.NSLPK3.Theory
import TamarinDyLean.ProtocolProofs.Secrecy

open DY Tamarin
open Tamarin.Notation

namespace NSLPK3.Proofs

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

open NSLPK3

/-- The signature has only the equations of pairs and asymmetric encryption. -/
theorem sig_builtin : BuiltinOnly sig := .merge (.merge .pairing .asymmetricEncryption) (.of_nil rfl)

/-! ## Messages -/

theorem app_pair (xs : List Bytes) : Tamarin.app sig "pair" xs = node "pair" xs :=
  app_node sig_builtin rfl (by decide)

theorem app_aenc (xs : List Bytes) : Tamarin.app sig "aenc" xs = node "aenc" xs :=
  app_node sig_builtin rfl (by decide)

theorem app_pk (xs : List Bytes) : Tamarin.app sig "pk" xs = node "pk" xs :=
  app_node sig_builtin rfl (by decide)

/-- The plaintexts of the three messages. -/
def msg1 (ni I : Bytes) : Bytes := node "pair" [pub "1", node "pair" [ni, I]]
def msg2 (ni nr R : Bytes) : Bytes := node "pair" [pub "2", node "pair" [ni, node "pair" [nr, R]]]
def msg3 (nr : Bytes) : Bytes := node "pair" [pub "3", nr]

theorem tuple1 (ni I : Bytes) : ⟪pub "1", ni, I⟫ = msg1 ni I := by
  simp only [tuple, app_pair, msg1]

theorem tuple2 (ni nr R : Bytes) : ⟪pub "2", ni, nr, R⟫ = msg2 ni nr R := by
  simp only [tuple, app_pair, msg2]

theorem tuple3 (nr : Bytes) : ⟪pub "3", nr⟫ = msg3 nr := by
  simp only [tuple, app_pair, msg3]

/-! ## Where facts come from -/

/-- `l` is a long-term key of `A`. -/
def Key (es : List (Entry Fact Action)) (A l : Bytes) : Prop :=
  ∃ h : Nat, es[h]? = some (.st (.user (Fact.Ltk A l)))

section Facts

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- `Ltk(A, l)` is stored by a step of `Register_pk` for `A`; `l` is its fresh value. -/
theorem ltk_from {h : Nat} {x l : Bytes} (hh : es[h]? = some (.st (.user (Fact.Ltk x l)))) :
    ∃ pre σ hs, StepAt rules es pre Register_pk σ hs ∧ σ.A = x ∧
      l = freshValue (pre.length + 0) 32 ∧ h = pre.length + 2 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
  have hm : Fact.Ltk x l ∈ r.concs σ (freshVec pre.length r.nFresh) := by rw [← hf]; exact List.getElem_mem hc
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Register_pk, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Ltk.injEq] at hf
      exact ⟨pre, σ, hs, hstep, hf.1, by (rw [← hf.2]; try dsimp only [Register_pk.ltkA]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩
    | 1, _ => simp at hf
  all_goals simp [Reveal_ltk, I_1, R_1, I_2, R_2, Secrecy_claim] at hm

/-- A long-term key belongs to one name. -/
theorem ltk_unique {h h' : Nat} {x x' l : Bytes} (hh : es[h]? = some (.st (.user (Fact.Ltk x l))))
    (hh' : es[h']? = some (.st (.user (Fact.Ltk x' l)))) : x = x' := by
  obtain ⟨pre, σ, hs, hR, rfl, hl, rfl⟩ := ltk_from hes hh
  obtain ⟨pre', σ', hs', hR', rfl, hl', rfl⟩ := ltk_from hes hh'
  have hp := (hR.fresh_unique rule_names_nodup hR' (by decide) (by decide) (hl.symm.trans hl')).1
  rw [hp, hh'] at hh
  simpa using hh.symm

/-- `Pk(A, p)` is stored by a step of `Register_pk` for `A`: `p = pk(l)` for a key `l` of `A`. -/
theorem pk_from {h : Nat} {x p : Bytes} (hh : es[h]? = some (.st (.user (Fact.Pk x p)))) :
    ∃ l, p = node "pk" [l] ∧ Key es x l := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
  have hm : Fact.Pk x p ∈ r.concs σ (freshVec pre.length r.nFresh) := by rw [← hf]; exact List.getElem_mem hc
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Register_pk, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Pk.injEq] at hf
      refine ⟨_, by rw [← hf.2, app_pk], pre.length + Register_pk.nFresh + 1 + 0, ?_⟩
      have := hstep.conc 0 (by simp [Register_pk])
      simpa [Register_pk, hf.1] using this
  all_goals simp [Reveal_ltk, I_1, R_1, I_2, R_2, Secrecy_claim] at hm

/-- `St_I_1(I, R, ni)` is stored by a step of `I_1`; `ni` is its fresh value. -/
theorem stI_from {h : Nat} {i r ni : Bytes} (hh : es[h]? = some (.st (.user (Fact.St_I_1 i r ni)))) :
    ∃ pre σ hs, StepAt rules es pre I_1 σ hs ∧ σ.I = i ∧ σ.R = r ∧ ni = freshValue (pre.length + 0) 32 := by
  obtain ⟨pre, r', σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
  have hm : Fact.St_I_1 i r ni ∈ r'.concs σ (freshVec pre.length r'.nFresh) := by
    rw [← hf]; exact List.getElem_mem hc
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Register_pk] at hm
  · simp [Reveal_ltk] at hm
  · simp only [I_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I_1.injEq] at hf
      exact ⟨pre, σ, hs, hstep, hf.1, hf.2.1, by (rw [← hf.2.2]; try dsimp only [I_1.m1, I_1.ni]; rw [freshVec_get _ _ 0 (by decide)])⟩
  all_goals simp [R_1, I_2, R_2, Secrecy_claim] at hm

/-- `St_R_1(R, I, ni, nr)` is stored by a step of `R_1`; `nr` is its fresh value. -/
theorem stR_from {h : Nat} {r i ni nr : Bytes} (hh : es[h]? = some (.st (.user (Fact.St_R_1 r i ni nr)))) :
    ∃ pre σ hs, StepAt rules es pre R_1 σ hs ∧ σ.R = r ∧ σ.I = i ∧ σ.ni = ni ∧
      nr = freshValue (pre.length + 0) 32 := by
  obtain ⟨pre, r', σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
  have hm : Fact.St_R_1 r i ni nr ∈ r'.concs σ (freshVec pre.length r'.nFresh) := by
    rw [← hf]; exact List.getElem_mem hc
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Register_pk] at hm
  · simp [Reveal_ltk] at hm
  · simp [I_1] at hm
  · simp only [R_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R_1.injEq] at hf
      exact ⟨pre, σ, hs, hstep, hf.1, hf.2.1, hf.2.2.1, by (rw [← hf.2.2.2]; try dsimp only [R_1.m1, R_1.m2, R_1.nr]; rw [freshVec_get _ _ 0 (by decide)])⟩
  all_goals simp [I_2, R_2, Secrecy_claim] at hm

/-- `Secret(A, B, s)` is stored by `I_2` (for `A = I`, `B = R`) or `R_2` (for `A = R`,
    `B = I`), and `s` is the step's `nr` or `ni`. -/
theorem secret_from {h : Nat} {a b s : Bytes} (hh : es[h]? = some (.st (.user (Fact.Secret a b s)))) :
    (∃ pre σ hs, StepAt rules es pre I_2 σ hs ∧ σ.I = a ∧ σ.R = b ∧ (σ.nr = s ∨ σ.ni = s)) ∨
    (∃ pre σ hs, StepAt rules es pre R_2 σ hs ∧ σ.R = a ∧ σ.I = b ∧ (σ.nr = s ∨ σ.ni = s)) := by
  obtain ⟨pre, r', σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
  have hm : Fact.Secret a b s ∈ r'.concs σ (freshVec pre.length r'.nFresh) := by
    rw [← hf]; exact List.getElem_mem hc
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Register_pk] at hm
  · simp [Reveal_ltk] at hm
  · simp [I_1] at hm
  · simp [R_1] at hm
  · simp only [I_2, List.mem_cons, Fact.Secret.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨pre, σ, hs, hstep, h1.symm, h2.symm, .inl h3.symm⟩
    · exact .inl ⟨pre, σ, hs, hstep, h1.symm, h2.symm, .inr h3.symm⟩
  · simp only [R_2, List.mem_cons, Fact.Secret.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact .inr ⟨pre, σ, hs, hstep, h1.symm, h2.symm, .inl h3.symm⟩
    · exact .inr ⟨pre, σ, hs, hstep, h1.symm, h2.symm, .inr h3.symm⟩
  · simp [Secrecy_claim] at hm

end Facts

/-! ## The secrets of a session, and the encryptions of them the attacker may hold -/

/-- A nonce `n` of a session between `I` and `R`, and their long-term keys. -/
def SecN (es : List (Entry Fact Action)) (I R n : Bytes) (b : Bytes) : Prop :=
  b = n ∨ Key es I b ∨ Key es R b

/-- For an initiator's `ni`: message 1 for `R`, and message 2 from `R` for `I`. -/
def ProtNi (es : List (Entry Fact Action)) (I R ni : Bytes) (b : Bytes) : Prop :=
  (∃ l, Key es R l ∧ b = node "aenc" [msg1 ni I, node "pk" [l]]) ∨
  (∃ l nr, Key es I l ∧ (∃ h : Nat, es[h]? = some (.st (.user (Fact.St_R_1 R I ni nr)))) ∧
    b = node "aenc" [msg2 ni nr R, node "pk" [l]])

/-- For a responder's `nr`: message 2 for `I`, and message 3 from `I` for `R`. -/
def ProtNr (es : List (Entry Fact Action)) (I R ni nr : Bytes) (b : Bytes) : Prop :=
  (∃ l, Key es I l ∧ b = node "aenc" [msg2 ni nr R, node "pk" [l]]) ∨
  (∃ l, Key es R l ∧ (∃ h : Nat, es[h]? = some (.st (.user (Fact.St_I_1 I R ni)))) ∧
    b = node "aenc" [msg3 nr, node "pk" [l]])

section Common

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

theorem secN_fresh {I R n : Bytes} (hn : FreshAt rules es n) : ∀ b, SecN es I R n b → FreshAt rules es b := by
  rintro b (rfl | ⟨h, hh⟩ | ⟨h, hh⟩)
  · exact hn
  all_goals
    obtain ⟨pre, σ, hs, hR, -, rfl, -⟩ := ltk_from hes hh
    exact hR.freshAt (by decide)

/-- A fresh value of a step that is not the session's nonce is safe. -/
theorem fresh_safe (hb : BytesDisjoint) {Prot : Bytes → Prop} {I R n : Bytes} {pre : List (Entry Fact Action)}
    {r : Tamarin.Rule Fact Action} {σ : r.Vars} {hs : List Nat} (hstep : StepAt rules es pre r σ hs) {i : Nat}
    (hi : i < r.nFresh) (hreg : r.name ≠ Register_pk.name) (hn : freshValue (pre.length + i) 32 ≠ n) :
    Safe (SecN es I R n) Prot (freshValue (pre.length + i) 32) := by
  refine .atom _ (hb.app_rnd _ _) ?_
  rintro (he | ⟨h, hh⟩ | ⟨h, hh⟩)
  · exact hn he
  all_goals
    obtain ⟨pre', σ', hs', hR, -, hl', -⟩ := ltk_from hes hh
    exact hstep.fresh_ne rule_names_nodup hR hi (by decide) hreg hl'

/-- `Reveal_ltk` sends a long-term key of another name than `I` and `R`. -/
theorem reveal_safe (hd : TraceDisjoint Fact Action) (hb : BytesDisjoint) {Prot : Bytes → Prop}
    {I R n : Bytes} (hnI : ¬∃ r, ActionAt (build es) r (.user (Action.RevLtk I)))
    (hnR : ¬∃ r, ActionAt (build es) r (.user (Action.RevLtk R)))
    (hn : ∀ (pre : List (Entry Fact Action)) (σ : Register_pk.Vars) (hs : List Nat),
      StepAt rules es pre Register_pk σ hs → freshValue (pre.length + 0) 32 ≠ n)
    {pre : List (Entry Fact Action)} {σ : Reveal_ltk.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Reveal_ltk σ hs) : Safe (SecN es I R n) Prot σ.ltkA := by
  have hl : hs.length = 1 := by have := hstep.checks.1; simpa [Reveal_ltk] using this
  match hs, hl with
  | [h1], _ =>
    obtain ⟨-, hlt⟩ := hstep.prem (Prem.persistent (.user (Fact.Ltk σ.A σ.ltkA)), h1) (by simp [Reveal_ltk])
    obtain ⟨pre', σ', hs', hR, -, hl', -⟩ := ltk_from hes hlt
    have rev : ∀ X, Key es X σ.ltkA → ¬ (∃ r, ActionAt (build es) r (.user (Action.RevLtk X))) → False := by
      rintro X ⟨h, hh⟩ hno
      have hx := ltk_unique hes hlt hh
      exact hno ⟨_, (actionAt_build hd es _ _).2 ⟨_, hstep.event, by simp [Rule.instAt, mkInstance, Reveal_ltk, hx]⟩⟩
    refine .atom _ (by rw [hl']; exact hb.app_rnd _ _) ?_
    rintro (he | hk | hk)
    · exact hn _ _ _ hR (hl'.symm.trans he)
    · exact rev _ hk hnI
    · exact rev _ hk hnR

end Common

/-! ## The invariants -/

set_option hygiene false in
/-- The prelude of a rule's output case: the rule has one output. -/
macro "one_out" r:ident : tactic => `(tactic| (
  simp only [$r:ident, List.length_cons, List.length_nil] at ho ho'
  obtain rfl : o = 0 := by omega
  simp only [List.getElem_cons_zero] at ho'
  subst ho'))

/-- **An initiator's `ni` stays secret**: everything sent is safe for `ni` and the long-term
    keys of `I` and `R`, with messages 1 and 2 of the session as the only encryptions of
    `ni` that the attacker holds. -/
theorem ni_inv (hd : TraceDisjoint Fact Action) (ha : AttackerExact sig) (hb : BytesDisjoint)
    {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    {preI : List (Entry Fact Action)} {σI : I_1.Vars} {hsI : List Nat} (hT : StepAt rules es preI I_1 σI hsI)
    {I R ni : Bytes} (hI : σI.I = I) (hR : σI.R = R) (hni : freshValue (preI.length + 0) 32 = ni)
    (hnI : ¬∃ r, ActionAt (build es) r (.user (Action.RevLtk I)))
    (hnR : ¬∃ r, ActionAt (build es) r (.user (Action.RevLtk R))) :
    ∀ (n : Nat) (m : Bytes), es[n]? = some (.net m) → Safe (SecN es I R ni) (ProtNi es I R ni) m := by
  have hSec : ∀ b, SecN es I R ni b → FreshAt rules es b := secN_fresh hes (hni ▸ hT.freshAt (by decide))
  have hSec' : ∀ b, SecN es I R ni b → ∃ t s, b = freshValue t s := fun b h => (hSec b h).exists
  have pub' : ∀ s, Safe (SecN es I R ni) (ProtNi es I R ni) (pub s) := fun s => Safe.pub hb hSec' (isPub_pub s)
  have pk' : ∀ l, Safe (SecN es I R ni) (ProtNi es I R ni) (node "pk" [l]) := fun l => .hidden _ _ (.inr (.inl rfl))
  apply safe_sent
  intro n m hn ih
  rcases net_origin hes hn with ⟨pre, s, hpfx, rfl, rfl⟩ | ⟨pre, r, σ, hs, o, ho, hstep, ho', rfl⟩
  · exact Safe.rand hb hSec hpfx
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `Register_pk` sends a public key
    one_out Register_pk
    exact Safe.app_hidden sig_builtin rfl (.inr (.inl rfl)) _
  · -- `Reveal_ltk` sends the keys of other names
    one_out Reveal_ltk
    refine reveal_safe hes hd hb hnI hnR (fun pre' σ' hs' hR' he => ?_) hstep
    exact hR'.fresh_ne rule_names_nodup hT (by decide) (by decide) (by decide) (he.trans hni.symm)
  · -- `I_1` sends message 1
    one_out I_1
    have hl : hs.length = 1 := by have := hstep.checks.1; simpa [I_1] using this
    match hs, hl with
    | [h1], _ =>
      obtain ⟨-, hpk⟩ := hstep.prem (Prem.persistent (.user (Fact.Pk σ.R σ.pkR)), h1) (by simp [I_1])
      obtain ⟨l, hpkR, hkey⟩ := pk_from hes hpk
      (try dsimp only [I_1.m1, I_1.ni]; rw [app_aenc, tuple1, hpkR, freshVec_get _ _ 0 (by decide)])
      by_cases hp : pre.length = preI.length
      · -- the session itself: for `R`
        have := hstep.conc_eq hT hp 0 (by simp [I_1]) (by simp [I_1])
        simp only [I_1, List.getElem_cons_zero, Fact.St_I_1.injEq] at this
        rw [this.2.1, hR] at hkey
        rw [this.1, hI, hp, hni]
        exact .aenc _ _ (.inr (.inr hkey)) (.inl ⟨l, hkey, rfl⟩)
      · -- another session: its nonce is not secret
        refine .node2 _ (.node2 _ (pub' _) (.node2 _ ?_ (Safe.pub hb hSec' hstep.wf.2.2))) (pk' _)
        refine fresh_safe hes hb hstep (by decide) (by decide) (fun he => hp ?_)
        exact (hstep.fresh_unique rule_names_nodup hT (by decide) (by decide) (he.trans hni.symm)).1
  · -- `R_1` answers message 1 with message 2
    one_out R_1
    have hl : hs.length = 3 := by have := hstep.checks.1; simpa [R_1] using this
    match hs, hl with
    | [h1, h2, h3], _ =>
      obtain ⟨-, hltk⟩ := hstep.prem (Prem.persistent (.user (Fact.Ltk σ.R σ.ltkR)), h1) (by simp [R_1])
      obtain ⟨hlt2, hin⟩ := hstep.prem (Prem.linear (.In (Tamarin.app sig "aenc"
        [⟪pub "1", σ.ni, σ.I⟫, pk(σ.ltkR)])), h2) (by simp [R_1])
      obtain ⟨-, hpk⟩ := hstep.prem (Prem.persistent (.user (Fact.Pk σ.I σ.pkI)), h3) (by simp [R_1])
      obtain ⟨l, hpkI, hkey⟩ := pk_from hes hpk
      have hm := Safe.of_in hd ha hb sig_builtin rfl hes hSec hin (fun n' m' hlt h' => ih n' m' (by omega) h')
      rw [app_aenc, app_pk, tuple1] at hm
      (try dsimp only [R_1.m1, R_1.m2, R_1.nr]; rw [app_aenc, tuple2, hpkI, freshVec_get _ _ 0 (by decide)])
      have hnr : Safe (SecN es I R ni) (ProtNi es I R ni) (freshValue (pre.length + 0) 32) :=
        fresh_safe hes hb hstep (by decide) (by decide)
          (fun he => hstep.fresh_ne rule_names_nodup hT (by decide) (by decide) (by decide) (he.trans hni.symm))
      rcases hm.aenc_inv with hm | ⟨-, hp⟩
      · -- message 1 built by the attacker: `ni'` is safe
        have hx := hm.pair.2.pair.1
        exact .node2 _ (.node2 _ (pub' _) (.node2 _ hx (.node2 _ hnr (Safe.pub hb hSec' hstep.wf.1)))) (pk' _)
      · rcases hp with ⟨l', hk', he⟩ | ⟨l', n', -, -, he⟩
        · -- the initiator's message 1: the session's `ni`, for `I`, sent to `R`
          simp only [msg1, node_eq_node, List.cons.injEq, and_true, true_and] at he
          obtain ⟨⟨hx, hI'⟩, hk⟩ := he
          obtain ⟨h, hh⟩ := hk'
          have hR' : σ.R = R := ltk_unique hes hltk (hk ▸ hh)
          rw [hI'] at hkey
          have hst := hstep.conc 0 (by simp [R_1])
          simp only [R_1, List.getElem_cons_zero, hx, hI', hR'] at hst
          refine .aenc _ _ (.inr (.inl hkey)) (.inr ⟨l, _, hkey, ⟨_, hst⟩, ?_⟩)
          (rw [hx, hR']; try dsimp only [R_1.m1, R_1.m2, R_1.nr]; rw [freshVec_get _ _ 0 (by decide)])
        · simp [msg1, msg2, node_eq_node, pub_eq_pub] at he
  · -- `I_2` answers message 2 with message 3
    one_out I_2
    have hl : hs.length = 4 := by have := hstep.checks.1; simpa [I_2] using this
    match hs, hl with
    | [h1, h2, h3, h4], _ =>
      obtain ⟨hlt3, hin⟩ := hstep.prem (Prem.linear (.In (Tamarin.app sig "aenc"
        [⟪pub "2", σ.ni, σ.nr, σ.R⟫, pk(σ.ltkI)])), h3) (by simp [I_2])
      obtain ⟨-, hpk⟩ := hstep.prem (Prem.persistent (.user (Fact.Pk σ.R σ.pkR)), h4) (by simp [I_2])
      obtain ⟨l, hpkR, -⟩ := pk_from hes hpk
      have hm := Safe.of_in hd ha hb sig_builtin rfl hes hSec hin (fun n' m' hlt h' => ih n' m' (by omega) h')
      rw [app_aenc, app_pk, tuple2] at hm
      (try dsimp only [I_2.m2, I_2.m3]; rw [app_aenc, tuple3, hpkR])
      refine .node2 _ (.node2 _ (pub' _) ?_) (pk' _)
      rcases hm.aenc_inv with hm | ⟨-, hp⟩
      · exact hm.pair.2.pair.2.pair.1
      · rcases hp with ⟨l', -, he⟩ | ⟨l', n', -, ⟨h, hst⟩, he⟩
        · simp [msg1, msg2, node_eq_node, pub_eq_pub] at he
        · -- message 2 of a responder: `nr` is the responder's nonce
          simp only [msg2, node_eq_node, List.cons.injEq, and_true, true_and] at he
          rw [he.1.2.1]
          obtain ⟨preR, σR, hsR, hRs, -, -, -, rfl⟩ := stR_from hes hst
          exact fresh_safe hes hb hRs (by decide) (by decide)
            (fun he' => hRs.fresh_ne rule_names_nodup hT (by decide) (by decide) (by decide) (he'.trans hni.symm))
  · simp [R_2] at ho
  · simp [Secrecy_claim] at ho

/-- **A responder's `nr` stays secret**: everything sent is safe for `nr` and the long-term
    keys of `I` and `R`, with messages 2 and 3 of the session as the only encryptions of
    `nr` that the attacker holds; message 3 only once `I` started the session with `ni`. -/
theorem nr_inv (hd : TraceDisjoint Fact Action) (ha : AttackerExact sig) (hb : BytesDisjoint)
    {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    {preR : List (Entry Fact Action)} {σR : R_1.Vars} {hsR : List Nat} (hT : StepAt rules es preR R_1 σR hsR)
    {I R ni nr : Bytes} (hI : σR.I = I) (hR : σR.R = R) (hni : σR.ni = ni)
    (hnr : freshValue (preR.length + 0) 32 = nr)
    (hnI : ¬∃ r, ActionAt (build es) r (.user (Action.RevLtk I)))
    (hnR : ¬∃ r, ActionAt (build es) r (.user (Action.RevLtk R))) :
    ∀ (n : Nat) (m : Bytes), es[n]? = some (.net m) → Safe (SecN es I R nr) (ProtNr es I R ni nr) m := by
  have hSec : ∀ b, SecN es I R nr b → FreshAt rules es b := secN_fresh hes (hnr ▸ hT.freshAt (by decide))
  have hSec' : ∀ b, SecN es I R nr b → ∃ t s, b = freshValue t s := fun b h => (hSec b h).exists
  have pub' : ∀ s, Safe (SecN es I R nr) (ProtNr es I R ni nr) (pub s) := fun s => Safe.pub hb hSec' (isPub_pub s)
  have pk' : ∀ l, Safe (SecN es I R nr) (ProtNr es I R ni nr) (node "pk" [l]) :=
    fun l => .hidden _ _ (.inr (.inl rfl))
  apply safe_sent
  intro n m hn ih
  rcases net_origin hes hn with ⟨pre, s, hpfx, rfl, rfl⟩ | ⟨pre, r, σ, hs, o, ho, hstep, ho', rfl⟩
  · exact Safe.rand hb hSec hpfx
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `Register_pk` sends a public key
    one_out Register_pk
    exact Safe.app_hidden sig_builtin rfl (.inr (.inl rfl)) _
  · -- `Reveal_ltk` sends the keys of other names
    one_out Reveal_ltk
    refine reveal_safe hes hd hb hnI hnR (fun pre' σ' hs' hR' he => ?_) hstep
    exact hR'.fresh_ne rule_names_nodup hT (by decide) (by decide) (by decide) (he.trans hnr.symm)
  · -- `I_1` sends message 1, with its own nonce
    one_out I_1
    have hl : hs.length = 1 := by have := hstep.checks.1; simpa [I_1] using this
    match hs, hl with
    | [h1], _ =>
      obtain ⟨-, hpk⟩ := hstep.prem (Prem.persistent (.user (Fact.Pk σ.R σ.pkR)), h1) (by simp [I_1])
      obtain ⟨l, hpkR, -⟩ := pk_from hes hpk
      (try dsimp only [I_1.m1, I_1.ni]; rw [app_aenc, tuple1, hpkR, freshVec_get _ _ 0 (by decide)])
      refine .node2 _ (.node2 _ (pub' _) (.node2 _ ?_ (Safe.pub hb hSec' hstep.wf.2.2))) (pk' _)
      exact fresh_safe hes hb hstep (by decide) (by decide)
        (fun he => hstep.fresh_ne rule_names_nodup hT (by decide) (by decide) (by decide) (he.trans hnr.symm))
  · -- `R_1` answers message 1 with message 2
    one_out R_1
    have hl : hs.length = 3 := by have := hstep.checks.1; simpa [R_1] using this
    match hs, hl with
    | [h1, h2, h3], _ =>
      obtain ⟨hlt2, hin⟩ := hstep.prem (Prem.linear (.In (Tamarin.app sig "aenc"
        [⟪pub "1", σ.ni, σ.I⟫, pk(σ.ltkR)])), h2) (by simp [R_1])
      obtain ⟨-, hpk⟩ := hstep.prem (Prem.persistent (.user (Fact.Pk σ.I σ.pkI)), h3) (by simp [R_1])
      obtain ⟨l, hpkI, hkey⟩ := pk_from hes hpk
      (try dsimp only [R_1.m1, R_1.m2, R_1.nr]; rw [app_aenc, tuple2, hpkI, freshVec_get _ _ 0 (by decide)])
      by_cases hp : pre.length = preR.length
      · -- the session itself: for `I`
        have := hstep.conc_eq hT hp 0 (by simp [R_1]) (by simp [R_1])
        simp only [R_1, List.getElem_cons_zero, Fact.St_R_1.injEq] at this
        rw [this.2.1, hI] at hkey
        rw [this.1, hR, this.2.2.1, hni, hp, hnr]
        exact .aenc _ _ (.inr (.inl hkey)) (.inl ⟨l, hkey, rfl⟩)
      · -- another session: `ni'` is safe, and its nonce is not secret
        have hm := Safe.of_in hd ha hb sig_builtin rfl hes hSec hin (fun n' m' hlt h' => ih n' m' (by omega) h')
        rw [app_aenc, app_pk, tuple1] at hm
        have hx : Safe (SecN es I R nr) (ProtNr es I R ni nr) σ.ni := by
          rcases hm.aenc_inv with hm | ⟨-, hp⟩
          · exact hm.pair.2.pair.1
          · rcases hp with ⟨l', -, he⟩ | ⟨l', -, -, he⟩ <;> simp [msg1, msg2, msg3, node_eq_node, pub_eq_pub] at he
        refine .node2 _ (.node2 _ (pub' _) (.node2 _ hx (.node2 _ ?_ (Safe.pub hb hSec' hstep.wf.1)))) (pk' _)
        refine fresh_safe hes hb hstep (by decide) (by decide) (fun he => hp ?_)
        exact (hstep.fresh_unique rule_names_nodup hT (by decide) (by decide) (he.trans hnr.symm)).1
  · -- `I_2` answers message 2 with message 3
    one_out I_2
    have hl : hs.length = 4 := by have := hstep.checks.1; simpa [I_2] using this
    match hs, hl with
    | [h1, h2, h3, h4], _ =>
      obtain ⟨-, hstI⟩ := hstep.prem (Prem.linear (.user (Fact.St_I_1 σ.I σ.R σ.ni)), h1) (by simp [I_2])
      obtain ⟨-, hltk⟩ := hstep.prem (Prem.persistent (.user (Fact.Ltk σ.I σ.ltkI)), h2) (by simp [I_2])
      obtain ⟨hlt3, hin⟩ := hstep.prem (Prem.linear (.In (Tamarin.app sig "aenc"
        [⟪pub "2", σ.ni, σ.nr, σ.R⟫, pk(σ.ltkI)])), h3) (by simp [I_2])
      obtain ⟨-, hpk⟩ := hstep.prem (Prem.persistent (.user (Fact.Pk σ.R σ.pkR)), h4) (by simp [I_2])
      obtain ⟨l, hpkR, hkey⟩ := pk_from hes hpk
      have hm := Safe.of_in hd ha hb sig_builtin rfl hes hSec hin (fun n' m' hlt h' => ih n' m' (by omega) h')
      rw [app_aenc, app_pk, tuple2] at hm
      (try dsimp only [I_2.m2, I_2.m3]; rw [app_aenc, tuple3, hpkR])
      rcases hm.aenc_inv with hm | ⟨-, hp⟩
      · -- message 2 built by the attacker: `nr'` is safe
        exact .node2 _ (.node2 _ (pub' _) hm.pair.2.pair.2.pair.1) (pk' _)
      · rcases hp with ⟨l', hk', he⟩ | ⟨l', -, -, he⟩
        · -- the responder's message 2: the session's `nr`, for `I`, about `R`
          simp only [msg2, node_eq_node, List.cons.injEq, and_true, true_and] at he
          obtain ⟨⟨hx, hy, hR'⟩, hk⟩ := he
          obtain ⟨h, hh⟩ := hk'
          have hI' : σ.I = I := ltk_unique hes hltk (hk ▸ hh)
          rw [hR'] at hkey
          rw [hI', hR', hx] at hstI
          rw [hy]
          exact .aenc _ _ (.inr (.inr hkey)) (.inr ⟨l, hkey, ⟨_, hstI⟩, rfl⟩)
        · simp [msg2, msg3, node_eq_node, pub_eq_pub] at he
  · simp [R_2] at ho
  · simp [Secrecy_claim] at ho

/-! ## The lemma -/

/-- A claimed secret is never known, unless a long-term key of the claimant or its peer is
    revealed. -/
theorem secret_not_known (hd : TraceDisjoint Fact Action) (ha : AttackerExact sig) (hb : BytesDisjoint)
    {es : List (Entry Fact Action)} (hes : ReachableE rules es) {h : Nat} {a b s : Bytes}
    (hh : es[h]? = some (.st (.user (Fact.Secret a b s))))
    (hnA : ¬∃ r, ActionAt (build es) r (.user (Action.RevLtk a)))
    (hnB : ¬∃ r, ActionAt (build es) r (.user (Action.RevLtk b)))
    {j : Nat} (hj : ActionAt (build es) j (LAction.K s : LAction Action)) : False := by
  -- the invariants, for an initiator's and a responder's session
  have know_ni : ∀ {preI σI hsI} (hT : StepAt rules es preI I_1 σI hsI),
      ¬ (∃ r, ActionAt (build es) r (.user (Action.RevLtk σI.I))) →
      ¬ (∃ r, ActionAt (build es) r (.user (Action.RevLtk σI.R))) →
      ¬ ActionAt (build es) j (LAction.K (freshValue (preI.length + 0) 32) : LAction Action) := by
    intro preI σI hsI hT hnI hnR hK
    have inv := ni_inv hd ha hb hes hT rfl rfl rfl hnI hnR
    exact not_K_of_safe hd ha hb sig_builtin rfl hes (secN_fresh hes (hT.freshAt (by decide)))
      (fun n m _ hn => inv n m hn) hK (.inl rfl)
  have know_nr : ∀ {preR σR hsR} (hT : StepAt rules es preR R_1 σR hsR),
      ¬ (∃ r, ActionAt (build es) r (.user (Action.RevLtk σR.I))) →
      ¬ (∃ r, ActionAt (build es) r (.user (Action.RevLtk σR.R))) →
      ¬ ActionAt (build es) j (LAction.K (freshValue (preR.length + 0) 32) : LAction Action) := by
    intro preR σR hsR hT hnI hnR hK
    have inv := nr_inv hd ha hb hes hT rfl rfl rfl rfl hnI hnR
    exact not_K_of_safe hd ha hb sig_builtin rfl hes (secN_fresh hes (hT.freshAt (by decide)))
      (fun n m _ hn => inv n m hn) hK (.inl rfl)
  have hview : ∀ {I R n : Bytes}, FreshAt rules es n → ∀ b, SecN es I R n b → b.view? AppF = none := by
    intro I R n hn b hs'
    obtain ⟨t, s, rfl⟩ := (secN_fresh hes hn b hs').exists
    exact hb.app_rnd t s
  rcases secret_from hes hh with ⟨pre, σ, hs, hstep, rfl, rfl, hs'⟩ | ⟨pre, σ, hs, hstep, rfl, rfl, hs'⟩
  · -- `I_2` of an initiator `I` with `R`: its `ni`, or the `nr` it received
    have hl : hs.length = 4 := by have := hstep.checks.1; simpa [I_2] using this
    match hs, hl with
    | [h1, h2, h3, h4], _ =>
      obtain ⟨-, hstI⟩ := hstep.prem (Prem.linear (.user (Fact.St_I_1 σ.I σ.R σ.ni)), h1) (by simp [I_2])
      obtain ⟨-, hin⟩ := hstep.prem (Prem.linear (.In (Tamarin.app sig "aenc"
        [⟪pub "2", σ.ni, σ.nr, σ.R⟫, pk(σ.ltkI)])), h3) (by simp [I_2])
      obtain ⟨preI, σI, hsI, hTI, hI, hR, hni⟩ := stI_from hes hstI
      rcases hs' with rfl | rfl
      · -- the `nr` of message 2: by `ni_inv`, message 2 comes from a responder
        have inv := ni_inv hd ha hb hes hTI hI hR hni.symm hnA hnB
        have hm := Safe.of_in hd ha hb sig_builtin rfl hes
          (secN_fresh hes (hni ▸ hTI.freshAt (by decide))) hin (fun n m _ hn => inv n m hn)
        rw [app_aenc, app_pk, tuple2] at hm
        rcases hm.aenc_inv with hm | ⟨-, hp⟩
        · -- `ni` would be safe
          exact hm.pair.2.pair.1.not_sec (hview (hni ▸ hTI.freshAt (by decide))) (.inl rfl)
        · rcases hp with ⟨l, -, he⟩ | ⟨l, n', -, ⟨h5, hst⟩, he⟩
          · simp [msg1, msg2, node_eq_node, pub_eq_pub] at he
          · simp only [msg2, node_eq_node, List.cons.injEq, and_true, true_and] at he
            obtain ⟨preR, σR, hsR, hTR, hR', hI', -, hnr⟩ := stR_from hes hst
            rw [he.1, hnr] at hj
            exact know_nr hTR (hI' ▸ hnA) (hR' ▸ hnB) hj
      · -- its own `ni`
        rw [hni] at hj
        exact know_ni hTI (hI ▸ hnA) (hR ▸ hnB) hj
  · -- `R_2` of a responder `R` with `I`: its `nr`, or the `ni` it received
    have hl : hs.length = 3 := by have := hstep.checks.1; simpa [R_2] using this
    match hs, hl with
    | [h1, h2, h3], _ =>
      obtain ⟨-, hstR⟩ := hstep.prem (Prem.linear (.user (Fact.St_R_1 σ.R σ.I σ.ni σ.nr)), h1) (by simp [R_2])
      obtain ⟨-, hin⟩ := hstep.prem (Prem.linear (.In (Tamarin.app sig "aenc"
        [⟪pub "3", σ.nr⟫, pk(σ.ltkR)])), h3) (by simp [R_2])
      obtain ⟨preR, σR, hsR, hTR, hR, hI, hni, hnr⟩ := stR_from hes hstR
      rcases hs' with rfl | rfl
      · -- its own `nr`
        rw [hnr] at hj
        exact know_nr hTR (hI ▸ hnB) (hR ▸ hnA) hj
      · -- the `ni` of message 1: by `nr_inv`, message 3 comes from the initiator of `ni`
        have inv := nr_inv hd ha hb hes hTR hI hR hni hnr.symm hnB hnA
        have hm := Safe.of_in hd ha hb sig_builtin rfl hes
          (secN_fresh hes (hnr ▸ hTR.freshAt (by decide))) hin (fun n m _ hn => inv n m hn)
        rw [app_aenc, app_pk, tuple3] at hm
        rcases hm.aenc_inv with hm | ⟨-, hp⟩
        · -- `nr` would be safe
          exact hm.pair.2.not_sec (hview (hnr ▸ hTR.freshAt (by decide))) (.inl rfl)
        · rcases hp with ⟨l, -, he⟩ | ⟨l, -, ⟨h5, hst⟩, -⟩
          · simp [msg2, msg3, node_eq_node, pub_eq_pub] at he
          · obtain ⟨preI, σI, hsI, hTI, hI', hR', hni'⟩ := stI_from hes hst
            rw [hni'] at hj
            exact know_ni hTI (hI' ▸ hnB) (hR' ▸ hnA) hj

/-- `nonce_secrecy`, proven: `Secret(A, B, s)` is claimed from a stored `Secret(A, B, s)`
    (`secret_not_known`). -/
theorem nonce_secrecy_holds (ha : AttackerExact sig) :
    nonce_secrecy := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  have hb : BytesDisjoint := bytes_disjoint
  intro tr hr _ _ ⟨A, B, s, i, hi, ⟨j, hj⟩, hnA, hnB⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Register_pk] at hact
  · simp [Reveal_ltk] at hact
  · simp [I_1] at hact
  · simp [R_1] at hact
  · simp [I_2] at hact
  · simp [R_2] at hact
  · simp only [Secrecy_claim, List.mem_singleton, Action.Secret.injEq] at hact
    obtain ⟨rfl, rfl, rfl⟩ := hact
    have hl : hs.length = 1 := by have := hstep.checks.1; simpa [Secrecy_claim] using this
    match hs, hl with
    | [h1], _ =>
      obtain ⟨-, hsec⟩ := hstep.prem (Prem.linear (.user (Fact.Secret σ.A σ.B σ.m)), h1) (by simp [Secrecy_claim])
      exact secret_not_known hd ha hb hes hsec hnA hnB hj

end NSLPK3.Proofs
