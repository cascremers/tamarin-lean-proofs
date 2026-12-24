/- Proofs about `Cronto_MA.spthy` read with `-D=ruleBased`
(`examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Cronto_MA+ruleBased.spthy`).

Tamarin's proofs of the lemmas below hold of this configuration only: the file's proofs do not
give them (design decision D415). Each is proved in the DyLean model that `#tamarin_dylean`
derives from the configuration's theory, with Bob DyLean's method: `<lemma>_model` follows a
trace back through the rule instances that logged its actions and concluded their premises, and
uses the restrictions; `<lemma>_proof` carries it to Tamarin's semantics with the model's
`semantics_iff`, which `#tamarin_model_correspondence` proves for this theory. -/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_MA.Variants.ruleBased.Theory
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.Secrecy

#tamarin_dylean Cronto_MA_ruleBased.deep as Cronto_MA_ruleBased.DyLean

namespace Cronto_MA_ruleBased.DyLean
#tamarin_model_correspondence
end Cronto_MA_ruleBased.DyLean

namespace Cronto_MA_ruleBased
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- The rules' data, unfolded: premises, actions and conclusions of an instance as `DFact`s. -/
syntax "unfold_rules" (Lean.Parser.Tactic.location)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| unfold_rules $[$loc]?) => `(tactic| simp (config := {decide := true}) [Rule.model,
      H_fresh.deep, H_send.deep, H_receive.deep, H_send_S.deep, H_receive_S.deep, H_send_S2.deep,
      H_send_S3.deep, H_send_S4.deep, H_receive_S2.deep, H_receive_S4.deep, ChanOut_S.deep,
      ChanIn_S.deep, ChanOut_C.deep, ChanIn_C.deep, ChanIn_CAdv.deep, ChanOut_A.deep,
      ChanIn_A.deep, sharedsecretkey.deep, Setup.deep, D_4.deep, S_2.deep, S_7.deep, H_1.deep,
      H_5.deep, Rule.premE, Rule.factE, Prem.fact, Term.ev, Term.evs, Rule.env, Rule.frVars,
      List.idxOf?, List.findIdx?, List.findIdx?.go] $[$loc]?)

/-- The rule of a step: one of the theory's rules. -/
syntax "rule_cases" ident : tactic

set_option hygiene false in
macro_rules
  | `(tactic| rule_cases $h) => `(tactic| (simp only [deep, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at $h:ident; rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))

/-- `pair` is a free symbol of the theory: equal pairs have equal components. -/
theorem pair_inj {a b c d : Bytes} (h : appN sig "pair" [a, b] = appN sig "pair" [c, d]) : a = c ∧ b = d := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "pair") (by decide)] at h
  simpa using (node_inj h).2

/-- Public constants are equal only if their names are. -/
@[simp] theorem pub_eq_iff {s t : String} : pub s = pub t ↔ s = t := ⟨pub_inj, fun h => h ▸ rfl⟩

/-- Applications of free symbols are equal only if the symbols and the arguments are. -/
@[simp] theorem free_eq_iff {f g : String} {xs ys : List Bytes} (hf : freeSymN sig f = true)
    (hg : freeSymN sig g = true) : appN sig f xs = appN sig g ys ↔ f = g ∧ xs = ys := by
  rw [appN_of_freeSymN sig hf, appN_of_freeSymN sig hg]
  exact ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- An application of a free symbol is not a public constant. -/
@[simp] theorem free_ne_pub {f s : String} {xs : List Bytes} (hf : freeSymN sig f = true) :
    appN sig f xs = pub s ↔ False := by
  rw [appN_of_freeSymN sig hf, iff_false]
  intro h
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
  simp only [pub, Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_node] at this
  cases this

/-- A public constant is not an application of a free symbol. -/
@[simp] theorem pub_ne_free {f s : String} {xs : List Bytes} (hf : freeSymN sig f = true) :
    pub s = appN sig f xs ↔ False :=
  ⟨fun h => (free_ne_pub hf).1 h.symm, False.elim⟩

theorem rule_names_nodup : ((List.map (Rule.model deep.sig) deep.rules).map Tamarin.Rule.name).Nodup := by
  decide +kernel

/-- The signature has only the builtins' equations. -/
theorem sig_builtin : BuiltinOnly sig :=
  .merge (.merge (.merge (.merge (.merge .pairing .signing) .asymmetricEncryption) .hashing)
    .symmetricEncryption) (.of_nil rfl)

/-- The attacker of the model is the attacker of the signature. -/
theorem attacker_exact : Tamarin.AttackerExact sig := ⟨DyLean.attacker_iff, DyLean.base_iff⟩

/-- A fresh value is not an application. -/
theorem view_none_of_isFresh {b : Bytes} (h : isFresh b = true) : b.view? AppF = none := by
  cases hv : b.view? AppF with
  | none => rfl
  | some x => rw [eq_node_of_view hv] at h; simp [isFresh, DyLean.bytes_disjoint.rnd_node] at h

/-- The secrets: the nonce of the `S_2` step at `t`, and the key of the `sharedsecretkey` step at `tk`. -/
def Sec (t tk : Nat) (b : Bytes) : Prop := b = freshValue t 32 ∨ b = freshValue tk 32

/-- The encryptions under the key that the server sends (`S_2`): `senc(<r, m(m')>, k)` for random values
    `r` and `m'`, where `r` is not the key, `m'` is no secret, and `m'` is `mS` if `r` is the nonce. -/
def Prot (t tk : Nat) (mS b : Bytes) : Prop :=
  ∃ r m', b = node "senc" [node "pair" [r, node "m" [m']], freshValue tk 32] ∧
    r.view? AppF = none ∧ r ≠ freshValue tk 32 ∧ m'.view? AppF = none ∧ ¬ Sec t tk m' ∧
    (r = freshValue t 32 → m' = mS)

/-- Values that reveal neither secret. -/
abbrev SafeS (t tk : Nat) (mS : Bytes) : Bytes → Prop := Safe (Sec t tk) (Prot t tk mS)

theorem sec_atom {t tk : Nat} : ∀ b, Sec t tk b → b.view? AppF = none := by
  rintro b (rfl | rfl) <;> exact DyLean.bytes_disjoint.app_rnd _ _

theorem sec_fresh_value {t tk : Nat} : ∀ b, Sec t tk b → ∃ t s, b = freshValue t s := by
  rintro b (rfl | rfl) <;> exact ⟨_, _, rfl⟩

theorem safeS_pub (t tk : Nat) (mS : Bytes) (a : String) : SafeS t tk mS (pub a) := by
  refine .atom _ (DyLean.bytes_disjoint.app_lit _) (fun h => ?_)
  rcases h with h | h <;>
  · have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
    simp [pub, Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_rnd] at this

theorem not_safeS {t tk : Nat} {mS : Bytes} : ¬ SafeS t tk mS (freshValue t 32) := fun h =>
  h.not_sec sec_atom (.inl rfl)

theorem safeS_pair {t tk : Nat} {mS a b : Bytes} :
    SafeS t tk mS (appN sig "pair" [a, b]) ↔ SafeS t tk mS a ∧ SafeS t tk mS b := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide)]
  exact ⟨Safe.pair, fun ⟨ha, hb⟩ => Safe.node2 _ ha hb⟩

theorem safeS_m {t tk : Nat} {mS a : Bytes} : SafeS t tk mS (appN sig "m" [a]) ↔ SafeS t tk mS a := by
  rw [appN_of_freeSymN sig (f := "m") (by decide)]
  refine ⟨fun h => ?_, fun h => .app _ _ (by simpa using h)⟩
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact hargs _ (by simp)
  all_goals simp at hf

theorem safeS_otpw {t tk : Nat} {mS a : Bytes} : SafeS t tk mS (appN sig "otpw" [a]) ↔ SafeS t tk mS a := by
  rw [appN_of_freeSymN sig (f := "otpw") (by decide)]
  refine ⟨fun h => ?_, fun h => .app _ _ (by simpa using h)⟩
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact hargs _ (by simp)
  all_goals simp at hf

/-- A fresh value of a step other than the `S_2` step at `pre2` and the `sharedsecretkey` step at
    `preK` is no secret. -/
theorem fresh_not_sec {es pre2 preK : List (Entry DFact DFact)}
    {σ2 : (Rule.model sig S_2.deep).Vars} {hs2 : List Nat}
    (hstep2 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre2 (Rule.model sig S_2.deep) σ2 hs2)
    {σK : (Rule.model sig sharedsecretkey.deep).Vars} {hsK : List Nat}
    (hstepK : StepAt (List.map (Rule.model deep.sig) deep.rules) es preK
      (Rule.model sig sharedsecretkey.deep) σK hsK)
    {pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs)
    (h2 : r.name ≠ "S_2" ∨ pre.length ≠ pre2.length)
    (hK : r.name ≠ "sharedsecretkey" ∨ pre.length ≠ preK.length) {i : Nat} (hi : i < r.nFresh) :
    ¬ Sec pre2.length preK.length ((freshVec pre.length r.nFresh)[i]) := by
  rw [hstep.fresh i hi]
  rintro (he | he)
  · obtain ⟨hl, rfl, -⟩ := hstep.fresh_unique rule_names_nodup hstep2 (j := 0) hi (by decide) he
    rcases h2 with h | h
    · exact h rfl
    · exact h hl
  · obtain ⟨hl, rfl, -⟩ := hstep.fresh_unique rule_names_nodup hstepK (j := 0) hi (by decide) he
    rcases hK with h | h
    · exact h rfl
    · exact h hl

/-- Such a fresh value is safe. -/
theorem fresh_safe {es pre2 preK : List (Entry DFact DFact)}
    {σ2 : (Rule.model sig S_2.deep).Vars} {hs2 : List Nat}
    (hstep2 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre2 (Rule.model sig S_2.deep) σ2 hs2)
    {σK : (Rule.model sig sharedsecretkey.deep).Vars} {hsK : List Nat}
    (hstepK : StepAt (List.map (Rule.model deep.sig) deep.rules) es preK
      (Rule.model sig sharedsecretkey.deep) σK hsK)
    {pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs)
    (h2 : r.name ≠ "S_2" ∨ pre.length ≠ pre2.length)
    (hK : r.name ≠ "sharedsecretkey" ∨ pre.length ≠ preK.length) {i : Nat} (hi : i < r.nFresh)
    (mS : Bytes) : SafeS pre2.length preK.length mS ((freshVec pre.length r.nFresh)[i]) :=
  .atom _ (by rw [hstep.fresh i hi]; exact DyLean.bytes_disjoint.app_rnd _ _)
    (fresh_not_sec hstep2 hstepK hstep h2 hK hi)

/-- The secrets are fresh values of steps. -/
theorem sec_fresh {es pre2 preK : List (Entry DFact DFact)}
    {σ2 : (Rule.model sig S_2.deep).Vars} {hs2 : List Nat}
    (hstep2 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre2 (Rule.model sig S_2.deep) σ2 hs2)
    {σK : (Rule.model sig sharedsecretkey.deep).Vars} {hsK : List Nat}
    (hstepK : StepAt (List.map (Rule.model deep.sig) deep.rules) es preK
      (Rule.model sig sharedsecretkey.deep) σK hsK) :
    ∀ b, Sec pre2.length preK.length b → FreshAt (List.map (Rule.model deep.sig) deep.rules) es b := by
  rintro b (rfl | rfl)
  · exact hstep2.freshAt (i := 0) (by decide)
  · exact hstepK.freshAt (i := 0) (by decide)

/-- The value of a public variable of a step is a public name. -/
theorem pub_of_step {es pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hpub : v.sort = .pub) : isPub (σ v) = true := by
  have hwf : ru.wf sig σ := hstep.wf
  have h := hwf.2 v hv
  rw [hpub] at h
  exact h

/-- The value of a public variable of a step is safe. -/
theorem pub_safe {es pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hpub : v.sort = .pub) (t tk : Nat) (mS : Bytes) :
    SafeS t tk mS (σ v) :=
  Safe.pub DyLean.bytes_disjoint sec_fresh_value (pub_of_step hstep hv hpub)

/-- The value of a fresh variable of a step is not an application. -/
theorem fresh_view {es pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hfr : v.sort = .fresh) : (σ v).view? AppF = none := by
  have hwf : ru.wf sig σ := hstep.wf
  have h := hwf.2 v hv
  rw [hfr] at h
  exact view_none_of_isFresh h

/-- An action of a step is logged at the step's event. -/
theorem act_of_step {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs)
    {a : DFact} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build DyLean.trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

/-- The key of a `Setup` step is the fresh value of a `sharedsecretkey` step for its device. -/
theorem setup_key {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {pre0 : List (Entry DFact DFact)} {σ0 : (Rule.model sig Setup.deep).Vars} {hs0 : List Nat}
    (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0 (Rule.model sig Setup.deep) σ0 hs0) :
    ∃ (preK : List (Entry DFact DFact)) (σK : (Rule.model sig sharedsecretkey.deep).Vars) (hsK : List Nat),
      StepAt (List.map (Rule.model deep.sig) deep.rules) es preK
        (Rule.model sig sharedsecretkey.deep) σK hsK ∧
      σ0 ⟨"kDS", .fresh⟩ = freshValue preK.length 32 ∧ σ0 ⟨"D", .pub⟩ = σK ⟨"X", .pub⟩ := by
  have hlen := hstep0.checks.1
  unfold_rules at hlen
  obtain ⟨g0, rfl⟩ : ∃ g0, hs0 = [g0] := by
    match hs0, hlen with | [g0], _ => exact ⟨g0, rfl⟩
  have hp := hstep0.prem
  unfold_rules at hp
  obtain ⟨-, hK⟩ := hp
  obtain ⟨preK, rK, σK, hsK, cK, hcK, hstepK, hfK, -⟩ := fact_origin hes hK
  have hmK := hstepK.mem
  rule_cases hmK
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hcK; rw [hfK] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨hD, -, hk⟩ := hmem
  exact ⟨preK, σK, hsK, hstepK, hk.trans (hstepK.fresh 0 (by decide)), hD⟩

/-- Two `sharedsecretkey` steps with the same key are for the same device. -/
theorem key_unique {es preK preK' : List (Entry DFact DFact)}
    {σK : (Rule.model sig sharedsecretkey.deep).Vars} {hsK : List Nat}
    (hstepK : StepAt (List.map (Rule.model deep.sig) deep.rules) es preK
      (Rule.model sig sharedsecretkey.deep) σK hsK)
    {σK' : (Rule.model sig sharedsecretkey.deep).Vars} {hsK' : List Nat}
    (hstepK' : StepAt (List.map (Rule.model deep.sig) deep.rules) es preK'
      (Rule.model sig sharedsecretkey.deep) σK' hsK')
    (he : freshValue preK'.length 32 = freshValue preK.length 32) : σK' ⟨"X", .pub⟩ = σK ⟨"X", .pub⟩ := by
  obtain ⟨hl, -, -⟩ := hstepK'.fresh_unique rule_names_nodup hstepK (i := 0) (j := 0) (by decide)
      (by decide) he
  have hc := hstepK'.conc_eq hstepK hl 0 (by unfold_rules) (by unfold_rules)
  unfold_rules at hc
  exact hc.1

/-- A pair is not a public name. -/
theorem pair_not_pub {a b : Bytes} : isPub (appN sig "pair" [a, b]) = false := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide)]
  simp [isPub, DyLean.bytes_disjoint.lit_node]

/-- Values that do not reveal the fresh value at `t0`, of a `Setup` of `'Human'`; no encryption
    under it. -/
abbrev SafeA (t0 : Nat) : Bytes → Prop := Safe (· = freshValue t0 32) (fun _ => False)

theorem safeA_pub (t0 : Nat) (a : String) : SafeA t0 (pub a) := by
  refine .atom _ (DyLean.bytes_disjoint.app_lit _) (fun h => ?_)
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
  simp [pub, Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_rnd] at this

theorem not_safeA (t0 : Nat) : ¬ SafeA t0 (freshValue t0 32) := fun h =>
  h.not_sec (fun b hb => by rw [hb]; exact DyLean.bytes_disjoint.app_rnd _ _) rfl

theorem safeA_pair {t0 : Nat} {a b : Bytes} : SafeA t0 (appN sig "pair" [a,
    b]) ↔ SafeA t0 a ∧ SafeA t0 b := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide)]
  exact ⟨Safe.pair, fun ⟨ha, hb⟩ => Safe.node2 _ ha hb⟩

theorem safeA_m {t0 : Nat} {a : Bytes} : SafeA t0 (appN sig "m" [a]) ↔ SafeA t0 a := by
  rw [appN_of_freeSymN sig (f := "m") (by decide)]
  refine ⟨fun h => ?_, fun h => .app _ _ (by simpa using h)⟩
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact hargs _ (by simp)
  all_goals simp at hf

theorem safeA_otpw {t0 : Nat} {a : Bytes} : SafeA t0 (appN sig "otpw" [a]) ↔ SafeA t0 a := by
  rw [appN_of_freeSymN sig (f := "otpw") (by decide)]
  refine ⟨fun h => ?_, fun h => .app _ _ (by simpa using h)⟩
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact hargs _ (by simp)
  all_goals simp at hf

/-- A fresh value of a step other than the `Setup` step at `pre0` is not its fresh value. -/
theorem fresh_safeA {es pre0 : List (Entry DFact DFact)}
    {σ0 : (Rule.model sig Setup.deep).Vars} {hs0 : List Nat}
    (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0 (Rule.model sig Setup.deep) σ0 hs0)
    {pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs)
    (hr : r.name ≠ "Setup" ∨ pre.length ≠ pre0.length) {i : Nat}
    (hi : i < r.nFresh) : SafeA pre0.length ((freshVec pre.length r.nFresh)[i]) := by
  rw [hstep.fresh i hi]
  refine .atom _ (DyLean.bytes_disjoint.app_rnd _ _) (fun he => ?_)
  obtain ⟨hl, rfl, -⟩ := hstep.fresh_unique rule_names_nodup hstep0 (j := 0) hi (by decide) he
  rcases hr with hr | hr
  · exact hr rfl
  · exact hr hl

/-- The fresh value of a `Setup` step is a fresh value of a step. -/
theorem secA_fresh {es pre0 : List (Entry DFact DFact)}
    {σ0 : (Rule.model sig Setup.deep).Vars} {hs0 : List Nat}
    (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0 (Rule.model sig Setup.deep) σ0 hs0) :
    ∀ b, b = freshValue pre0.length 32 → FreshAt (List.map (Rule.model deep.sig) deep.rules) es b := by
  intro b hb
  subst hb
  exact hstep0.freshAt (i := 0) (by decide)

/-- The value of a public variable of a step is safe. -/
theorem pub_safeA {es pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hpub : v.sort = .pub) (t0 : Nat) : SafeA t0 (σ v) :=
  Safe.pub DyLean.bytes_disjoint (fun _ hb => ⟨t0, 32, hb⟩) (pub_of_step hstep hv hpub)

/-- What the facts may carry of the secrets: the password of the nonce travels only to `'Human'`,
    labelled `<'m', 'otpw'>` and together with the message `mS`. -/
def FInvB (t tk : Nat) (mS : Bytes) (f : DFact) : Prop :=
  (f.name = "HK" → SafeS t tk mS (f.args.getD 2 (pub ""))) ∧
  (f.name = "Out_S" ∨ f.name = "Sec" ∨ f.name = "In_S" →
    SafeS t tk mS (f.args.getD 3 (pub "")) ∨
      (f.args.getD 1 (pub "") = pub "Human" ∧ f.args.getD 2 (pub "") = appN sig "pair" [pub "m", pub "otpw"] ∧
        f.args.getD 3 (pub "") = appN sig "pair" [appN sig "m" [mS],
          appN sig "otpw" [appN sig "pair" [freshValue t 32, appN sig "m" [mS]]]]))

/-- **The facts' invariant for the nonce of `S_2`**, while the messages sent are safe and
    `'Human'` has not received the message of the nonce. -/
theorem fact_invB {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hDev : ∀ (b b_1 b_2 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n (LAction.user (⟨"Device", false, [b, b_2]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"Device", false, [b_1, b_2]⟩ : DFact)) → b = b_1)
    {pre2 : List (Entry DFact DFact)} {σ2 : (Rule.model sig S_2.deep).Vars} {hs2 : List Nat}
    (hstep2 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre2 (Rule.model sig S_2.deep) σ2 hs2)
    {preK : List (Entry DFact DFact)} {σK : (Rule.model sig sharedsecretkey.deep).Vars} {hsK : List Nat}
    (hstepK : StepAt (List.map (Rule.model deep.sig) deep.rules) es preK
      (Rule.model sig sharedsecretkey.deep) σK hsK)
    (hDevK : ∃ i, ActionAt (build es) i
      (LAction.user (⟨"Device", false, [pub "Human", σK ⟨"X", .pub⟩]⟩ : DFact)))
    {N : Nat} (hnoR : ∀ r, r < N → ¬ ActionAt (build es) r
      (LAction.user (⟨"Receive", false, [pub "Human", pub "m", appN sig "m" [σ2 ⟨"m", .fresh⟩]]⟩ : DFact)))
    (hmsg : ∀ n m, n < N → es[n]? = some (.net m) →
      SafeS pre2.length preK.length (σ2 ⟨"m", .fresh⟩) m) :
    ∀ g, g < N → ∀ f, es[g]? = some (.st (.user f)) →
      FInvB pre2.length preK.length (σ2 ⟨"m", .fresh⟩) f := by
  intro g
  induction g using Nat.strongRecOn with
  | _ g ih => ?_
  intro hg f hf
  obtain ⟨pre, r, σ, hs, c, hc, hstep, rfl, hk⟩ := fact_origin hes hf
  suffices hall : ∀ f ∈ r.concs σ (freshVec pre.length r.nFresh),
      FInvB pre2.length preK.length (σ2 ⟨"m", .fresh⟩) f from
    hall _ (List.getElem_mem hc)
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) →
      SafeS pre2.length preK.length (σ2 ⟨"m", .fresh⟩) x :=
    fun q x hq hx => Safe.of_in DyLean.trace_disjoint attacker_exact DyLean.bytes_disjoint sig_builtin rfl hes
      (sec_fresh hstep2 hstepK) hx (fun n m hn h' => hmsg n m (by omega) h')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) →
      FInvB pre2.length preK.length (σ2 ⟨"m", .fresh⟩) f :=
    fun q f hq hf => ih q (by omega) (by omega) f hf
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; simp (config := {decide := true}) [FInvB]; done)
  all_goals unfold_rules
  all_goals simp (config := {decide := true}) [FInvB, safeS_pair, safeS_m, safeS_otpw, safeS_pub]
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, hs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals have hp := hstep.prem
  all_goals unfold_rules at hp
  -- H_fresh: its own fresh value
  · exact fresh_safe hstep2 hstepK hstep (.inl (by decide)) (.inl (by decide)) (i := 0) (by decide) _
  -- H_receive: a received message
  · obtain ⟨hlt, hIn⟩ := hp
    exact (safeS_pair.1 (hin _ _ hlt hIn)).2
  -- H_send_S: a known value
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvB] at i0
    exact .inl i0
  -- H_receive_S: the label of the password is a pair, not a public name
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvB] at i0
    rcases i0 with h | ⟨-, hx1, -⟩
    · exact h
    · have hp1 := pub_of_step hstep (v := ⟨"x.1", .pub⟩) (by decide) rfl
      rw [hx1, pair_not_pub] at hp1
      cases hp1
  -- H_send_S2
  · obtain ⟨⟨hlt0, h0⟩, hlt1, h1⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvB] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvB] at i1
    exact .inl ⟨i0, i1⟩
  -- H_send_S3
  · obtain ⟨⟨hlt0, h0⟩, ⟨hlt1, h1⟩, hlt2, h2⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvB] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvB] at i1
    have i2 := hinv _ _ hlt2 h2
    simp (config := {decide := true}) [FInvB] at i2
    exact ⟨i0, i1, i2⟩
  -- H_send_S4
  · obtain ⟨⟨hlt0, h0⟩, ⟨hlt1, h1⟩, ⟨hlt2, h2⟩, hlt3, h3⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvB] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvB] at i1
    have i2 := hinv _ _ hlt2 h2
    simp (config := {decide := true}) [FInvB] at i2
    have i3 := hinv _ _ hlt3 h3
    simp (config := {decide := true}) [FInvB] at i3
    exact ⟨i0, i1, i2, i3⟩
  -- H_receive_S2: `'Human'` would receive the message of the nonce
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvB, safeS_pair] at i0
    rcases i0 with h | ⟨hH, ⟨hx1, -⟩, hx2, -⟩
    · exact h
    · have hr := act_of_step hstep
        (a := ⟨"Receive", false, [σ ⟨"H", .pub⟩, σ ⟨"x.1", .pub⟩, σ ⟨"x.2", .msg⟩]⟩) (by unfold_rules)
      rw [hH, hx1, hx2] at hr
      exact absurd hr (hnoR _ (by omega))
  -- H_receive_S4: a four-tuple is not the password's pair
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvB, safeS_pair] at i0
    exact i0
  -- ChanOut_S, ChanIn_S: the premise's invariant
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvB] at i0
    exact i0
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvB] at i0
    exact i0
  -- Setup: public names, and its own fresh value
  · exact ⟨pub_safe hstep (by decide) rfl _ _ _, pub_safe hstep (by decide) rfl _ _ _,
      pub_safe hstep (by decide) rfl _ _ _,
      fresh_safe hstep2 hstepK hstep (.inl (by decide)) (.inl (by decide)) (i := 0) (by decide) _,
      pub_safe hstep (by decide) rfl _ _ _⟩
  -- D_4: an encryption under the key is the server's (`Prot`); with the nonce, the device's human is
  -- `'Human'` (Device)
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, h1⟩ := hp
    have hx := hin _ _ hlt1 h1
    rw [appN_of_freeSymN sig (f := "senc") (by decide), appN_of_freeSymN sig (f := "pair") (by decide),
      appN_of_freeSymN sig (f := "m") (by decide)] at hx
    rcases hx.node_inv rfl with hargs | hf | ⟨-, m0, k0, he, hk, r', m', hb, hra, hrk, hma, hms, hrm⟩ |
        ⟨hf, -⟩ | ⟨hf, -⟩
    · have hpr : SafeS pre2.length preK.length (σ2 ⟨"m", .fresh⟩)
          (appN sig "pair" [σ ⟨"r", .fresh⟩, appN sig "m" [σ ⟨"m", .fresh⟩]]) := by
        rw [appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "m") (by decide)]
        exact hargs _ (by simp)
      rw [safeS_pair, safeS_m] at hpr
      exact .inl ⟨hpr.2, hpr.1, hpr.2⟩
    · simp at hf
    · simp only [List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [node_eq_node, List.cons.injEq, and_true, true_and] at hb
      obtain ⟨⟨rfl, rfl⟩, hkk⟩ := hb
      by_cases hrs : σ ⟨"r", .fresh⟩ = freshValue pre2.length 32
      · have hmS := hrm hrs
        refine .inr ⟨?_, hmS, hrs, hmS⟩
        obtain ⟨pre0, r0, σ0, hs0, c0, hc0, hstep0, hf0, -⟩ := fact_origin hes hAg
        have hm0 := hstep0.mem
        rule_cases hm0
        all_goals (have hmem : _ ∈ _ := List.getElem_mem hc0; rw [hf0] at hmem)
        all_goals try (unfold_rules at hmem; done)
        all_goals unfold_rules at hmem
        obtain ⟨hD0, hH0, hk0⟩ := hmem
        obtain ⟨preK', σK', hsK', hstepK', hkK', hDK'⟩ := setup_key hes hstep0
        have hX := key_unique hstepK hstepK' (hkK'.symm.trans (hk0.symm.trans hkk))
        have hdev := act_of_step hstep0 (a := ⟨"Device", false, [σ0 ⟨"H", .pub⟩, σ0 ⟨"D", .pub⟩]⟩)
          (by unfold_rules)
        rw [hDK', hX] at hdev
        obtain ⟨i, hi⟩ := hDevK
        rw [hH0]
        exact hDev _ _ _ _ _ hdev hi
      · have hmv : SafeS pre2.length preK.length (σ2 ⟨"m", .fresh⟩) (σ ⟨"m", .fresh⟩) := .atom _ hma hms
        exact .inl ⟨hmv, .atom _ hra (fun h => h.elim hrs hrk), hmv⟩
    all_goals simp at hf

/-- **Messages sent before `B` are safe for the secrets of `S_2`**, if `'Human'` does not receive
    the message of the nonce before `B`. -/
theorem msg_safeB {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hRB : ∀ (x x_1 : Bytes) (x_2 : Nat),
      ¬ActionAt (build es) x_2 (LAction.user (⟨"H_role", false, [x, x_1]⟩ : DFact)))
    (hDev : ∀ (b b_1 b_2 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n (LAction.user (⟨"Device", false, [b, b_2]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"Device", false, [b_1, b_2]⟩ : DFact)) → b = b_1)
    {pre2 : List (Entry DFact DFact)} {σ2 : (Rule.model sig S_2.deep).Vars} {hs2 : List Nat}
    (hstep2 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre2 (Rule.model sig S_2.deep) σ2 hs2)
    {preK : List (Entry DFact DFact)} {σK : (Rule.model sig sharedsecretkey.deep).Vars} {hsK : List Nat}
    (hstepK : StepAt (List.map (Rule.model deep.sig) deep.rules) es preK
      (Rule.model sig sharedsecretkey.deep) σK hsK)
    (hDevK : ∃ i, ActionAt (build es) i
      (LAction.user (⟨"Device", false, [pub "Human", σK ⟨"X", .pub⟩]⟩ : DFact)))
    (hkey2 : σ2 ⟨"kDS", .fresh⟩ = freshValue preK.length 32)
    {B : Nat} (hnoR : ∀ r, r < B → ¬ ActionAt (build es) r
      (LAction.user (⟨"Receive", false, [pub "Human", pub "m", appN sig "m" [σ2 ⟨"m", .fresh⟩]]⟩ : DFact))) :
    ∀ n m, n < B → es[n]? = some (.net m) → SafeS pre2.length preK.length (σ2 ⟨"m", .fresh⟩) m := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih => ?_
  intro m hn hm
  have hmsg : ∀ n' m', n' < n → es[n']? = some (.net m') → SafeS pre2.length preK.length (σ2 ⟨"m",
      .fresh⟩) m' :=
    fun n' m' h1 h2 => ih n' h1 m' (by omega) h2
  have hfi := fact_invB hes hDev hstep2 hstepK hDevK (fun r hr => hnoR r (by omega)) hmsg
  rcases net_origin hes hm with ⟨pre, s, hpfx, rfl, rfl⟩ | ⟨pre, r, σ, hs, o, ho, hstep, rfl, hpos⟩
  · exact Safe.rand DyLean.bytes_disjoint (sec_fresh hstep2 hstepK) hpfx
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) →
      SafeS pre2.length preK.length (σ2 ⟨"m", .fresh⟩) x :=
    fun q x hq hx => Safe.of_in DyLean.trace_disjoint attacker_exact DyLean.bytes_disjoint sig_builtin rfl hes
      (sec_fresh hstep2 hstepK) hx (fun n' m' h' h'' => hmsg n' m' (by omega) h'')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) →
      FInvB pre2.length preK.length (σ2 ⟨"m", .fresh⟩) f :=
    fun q f hq hf => hfi q (by omega) f hf
  suffices hall : ∀ m ∈ r.outs σ (freshVec pre.length r.nFresh), SafeS pre2.length preK.length (σ2 ⟨"m",
      .fresh⟩) m from
    hall _ (List.getElem_mem ho)
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; done)
  all_goals unfold_rules
  all_goals try simp (config := {decide := true}) [safeS_pair, safeS_m, safeS_pub]
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, hs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals have hp := hstep.prem
  all_goals unfold_rules at hp
  -- H_send: a known value
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvB] at i0
    exact ⟨pub_safe hstep (by decide) rfl _ _ _, i0⟩
  -- ChanOut_A: no rule concludes `Out_A`
  · obtain ⟨hlt, h0⟩ := hp
    obtain ⟨pre0, r0, σ0, hs0, c0, hc0, hstep0, hf0, -⟩ := fact_origin hes h0
    have hm0 := hstep0.mem
    rule_cases hm0
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc0; rw [hf0] at hmem)
    all_goals try (unfold_rules at hmem; done)
    all_goals unfold_rules at hmem
  -- S_2: the nonce under the key, or another fresh value under a key
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, hIn⟩ := hp
    change SafeS pre2.length preK.length (σ2 ⟨"m", .fresh⟩) (appN sig "senc"
      [appN sig "pair" [freshValue pre.length 32, appN sig "m" [σ ⟨"m", .fresh⟩]], σ ⟨"kDS", .fresh⟩])
    have hmS := hin _ _ hlt1 hIn
    rw [safeS_pair, safeS_m] at hmS
    have hmv := fresh_view hstep (v := ⟨"m", .fresh⟩) (by decide) rfl
    have hmn : ¬ Sec pre2.length preK.length (σ ⟨"m", .fresh⟩) := fun h => hmS.2.not_sec sec_atom h
    have hrk : freshValue pre.length 32 ≠ freshValue preK.length 32 :=
      hstep.fresh_ne rule_names_nodup hstepK (i := 0) (j := 0) (by decide) (by decide) (by decide)
    rw [appN_of_freeSymN sig (f := "senc") (by decide), appN_of_freeSymN sig (f := "pair") (by decide),
      appN_of_freeSymN sig (f := "m") (by decide)]
    by_cases hl : pre.length = pre2.length
    · -- the step of the nonce, under the key of its `Setup`
      have he := hstep.conc_eq hstep2 hl 0 (by unfold_rules) (by unfold_rules)
      unfold_rules at he
      obtain ⟨-, -, -, -, hk, -, hm⟩ := he
      rw [hk, hkey2]
      exact .senc _ _ (.inr rfl) ⟨_, _, rfl, DyLean.bytes_disjoint.app_rnd _ _, hrk, hmv, hmn, fun _ => hm⟩
    · have hrs : ¬ Sec pre2.length preK.length (freshValue pre.length 32) := by
        rintro (h | h)
        · exact hl (hstep.fresh_unique rule_names_nodup hstep2 (i := 0) (j := 0) (by decide) (by decide) h).1
        · exact hrk h
      by_cases hk : σ ⟨"kDS", .fresh⟩ = freshValue preK.length 32
      · rw [hk]
        exact .senc _ _ (.inr rfl) ⟨_, _, rfl, DyLean.bytes_disjoint.app_rnd _ _, hrk, hmv, hmn,
          fun h => (hrs (.inl h)).elim⟩
      · -- another key: the fresh value of another `sharedsecretkey` step
        obtain ⟨pre0, r0, σ0, hs0, c0, hc0, hstep0, hf0, -⟩ := fact_origin hes hAg
        have hm0 := hstep0.mem
        rule_cases hm0
        all_goals (have hmem : _ ∈ _ := List.getElem_mem hc0; rw [hf0] at hmem)
        all_goals try (unfold_rules at hmem; done)
        all_goals unfold_rules at hmem
        obtain ⟨-, -, -, -, hk0⟩ := hmem
        obtain ⟨preK', σK', hsK', hstepK', hkK', -⟩ := setup_key hes hstep0
        have hkS : ¬ Sec pre2.length preK.length (σ ⟨"kDS", .fresh⟩) := by
          rintro (h | h)
          · rw [hk0, hkK'] at h
            exact hstepK'.fresh_ne rule_names_nodup hstep2 (i := 0) (j := 0) (by decide) (by decide)
              (by decide) h
          · exact hk h
        refine .app _ _ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨.app _ _ ?_, .atom _ (fresh_view hstep (by decide) rfl) hkS⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨.atom _ (DyLean.bytes_disjoint.app_rnd _ _) hrs, .app _ _ (by simpa using hmS.2)⟩
  -- H_1, H_5: no human role (ruleBased)
  · exact absurd (act_of_step hstep (a := ⟨"H_role", false, [σ ⟨"H", .pub⟩, pub "1"]⟩) (by unfold_rules))
      (hRB _ _ _)
  · exact absurd (act_of_step hstep (a := ⟨"H_role", false, [σ ⟨"H", .pub⟩, pub "5"]⟩) (by unfold_rules))
      (hRB _ _ _)

/-- What the facts may carry of the fresh value at `t0` of a `Setup` of `'Human'`: only the
    human knows `m(~m)`, and a human's secure channel cannot deliver it (to another human). -/
def FInvA (es : List (Entry DFact DFact)) (t0 : Nat) (f : DFact) : Prop :=
  (f.name = "HK" → SafeA t0 (f.args.getD 2 (pub "")) ∨
      (f.args.getD 0 (pub "") = pub "Human" ∧ f.args.getD 2 (pub "") = appN sig "m" [freshValue t0 32])) ∧
  (f.name = "Out_S" → SafeA t0 (f.args.getD 3 (pub "")) ∨
      ∃ j, ActionAt (build es) j (LAction.user (⟨"H", false, [f.args.getD 0 (pub "")]⟩ : DFact))) ∧
  (f.name = "Sec" ∨ f.name = "In_S" → SafeA t0 (f.args.getD 3 (pub "")) ∨
      ((∃ j, ActionAt (build es) j (LAction.user (⟨"H", false, [f.args.getD 0 (pub "")]⟩ : DFact))) ∧
        ∃ j, ActionAt (build es) j (LAction.user (⟨"ChanOut_S", false, f.args⟩ : DFact))))

/-- **The facts' invariant for the fresh value of a `Setup` of `'Human'`**, while the
    messages sent are safe. -/
theorem fact_invA {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hChan : ∀ (b b_1 b_2 b_3 : Bytes) (n n_1 n_2 : Nat),
      ActionAt (build es) n (LAction.user (⟨"ChanOut_S", false, [b, b_1, b_2, b_3]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"H", false, [b]⟩ : DFact)) →
      ¬ActionAt (build es) n_2 (LAction.user (⟨"H", false, [b_1]⟩ : DFact)))
    {pre0 : List (Entry DFact DFact)} {σ0 : (Rule.model sig Setup.deep).Vars} {hs0 : List Nat}
    (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0 (Rule.model sig Setup.deep) σ0 hs0)
    (hH0 : σ0 ⟨"H", .pub⟩ = pub "Human")
    {N : Nat} (hmsg : ∀ n m, n < N → es[n]? = some (.net m) → SafeA pre0.length m) :
    ∀ g, g < N → ∀ f, es[g]? = some (.st (.user f)) → FInvA es pre0.length f := by
  intro g
  induction g using Nat.strongRecOn with
  | _ g ih => ?_
  intro hg f hf
  obtain ⟨pre, r, σ, hs, c, hc, hstep, rfl, hk⟩ := fact_origin hes hf
  suffices hall : ∀ f ∈ r.concs σ (freshVec pre.length r.nFresh), FInvA es pre0.length f from
    hall _ (List.getElem_mem hc)
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeA pre0.length x :=
    fun q x hq hx => Safe.of_in DyLean.trace_disjoint attacker_exact DyLean.bytes_disjoint sig_builtin rfl hes
      (secA_fresh hstep0) hx (fun n m hn h' => hmsg n m (by omega) h')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) → FInvA es pre0.length f :=
    fun q f hq hf => ih q (by omega) (by omega) f hf
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; simp (config := {decide := true}) [FInvA]; done)
  all_goals unfold_rules
  all_goals simp (config := {decide := true}) [FInvA, safeA_pair, safeA_m, safeA_otpw, safeA_pub]
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, hs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals have hp := hstep.prem
  all_goals unfold_rules at hp
  -- H_fresh: its own fresh value
  · exact .inl (fresh_safeA hstep0 hstep (.inl (by decide)) (i := 0) (by decide))
  -- H_receive: a received message
  · obtain ⟨hlt, hIn⟩ := hp
    exact .inl (safeA_pair.1 (hin _ _ hlt hIn)).2
  -- H_send_S, …, H_send_S4: sent by a human
  · exact .inr ⟨_, act_of_step hstep (a := ⟨"H", false, [σ ⟨"H", .pub⟩]⟩) (by unfold_rules)⟩
  -- H_receive_S: not from a human (not_Chan_S_human_to_human)
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvA] at i0
    rcases i0 with h | ⟨⟨j1, hA⟩, j2, hco⟩
    · exact .inl h
    · exact absurd (act_of_step hstep (a := ⟨"H", false, [σ ⟨"H", .pub⟩]⟩) (by unfold_rules))
        (hChan _ _ _ _ _ _ _ hco hA)
  · exact .inr ⟨_, act_of_step hstep (a := ⟨"H", false, [σ ⟨"H", .pub⟩]⟩) (by unfold_rules)⟩
  · exact .inr ⟨_, act_of_step hstep (a := ⟨"H", false, [σ ⟨"H", .pub⟩]⟩) (by unfold_rules)⟩
  · exact .inr ⟨_, act_of_step hstep (a := ⟨"H", false, [σ ⟨"H", .pub⟩]⟩) (by unfold_rules)⟩
  -- H_receive_S2, H_receive_S4
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvA, safeA_pair] at i0
    rcases i0 with h | ⟨⟨j1, hA⟩, j2, hco⟩
    · exact ⟨.inl h.1, .inl h.2⟩
    · exact absurd (act_of_step hstep (a := ⟨"H", false, [σ ⟨"H", .pub⟩]⟩) (by unfold_rules))
        (hChan _ _ _ _ _ _ _ hco hA)
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvA, safeA_pair] at i0
    rcases i0 with h | ⟨⟨j1, hA⟩, j2, hco⟩
    · exact ⟨.inl h.1, .inl h.2.1, .inl h.2.2.1, .inl h.2.2.2⟩
    · exact absurd (act_of_step hstep (a := ⟨"H", false, [σ ⟨"H", .pub⟩]⟩) (by unfold_rules))
        (hChan _ _ _ _ _ _ _ hco hA)
  -- ChanOut_S: logs the channel output
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvA] at i0
    rcases i0 with h | hA
    · exact .inl h
    · exact .inr ⟨hA, _, act_of_step hstep (a := ⟨"ChanOut_S", false,
        [σ ⟨"A", .pub⟩, σ ⟨"B", .pub⟩, σ ⟨"xn", .msg⟩, σ ⟨"x", .msg⟩]⟩) (by unfold_rules)⟩
  -- ChanIn_S: the premise's invariant
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvA] at i0
    exact i0
  -- Setup: public names, and `m(~m)` of this `Setup` (of `'Human'`) or another fresh value
  · refine ⟨.inl (pub_safeA hstep (by decide) rfl _), .inl (pub_safeA hstep (by decide) rfl _),
      .inl (pub_safeA hstep (by decide) rfl _), ?_, .inl (pub_safeA hstep (by decide) rfl _)⟩
    by_cases hl : pre.length = pre0.length
    · right
      have he := hstep.conc_eq hstep0 hl 5 (by unfold_rules) (by unfold_rules)
      unfold_rules at he
      exact ⟨he.1.trans hH0, (hstep.fresh 0 (by decide)).trans (by rw [hl, Nat.add_zero])⟩
    · exact .inl (fresh_safeA hstep0 hstep (.inr hl) (i := 0) (by decide))
  -- D_4: a channel message, from a received encryption (none under the secret)
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, h1⟩ := hp
    have hx := hin _ _ hlt1 h1
    rw [appN_of_freeSymN sig (f := "senc") (by decide)] at hx
    rcases hx.node_inv rfl with hargs | hf | ⟨-, -, -, -, -, hP⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
    · have hpr : SafeA pre0.length (appN sig "pair" [σ ⟨"r", .fresh⟩, appN sig "m" [σ ⟨"m", .fresh⟩]]) :=
        hargs _ (by simp)
      rw [safeA_pair, safeA_m] at hpr
      exact .inl ⟨hpr.2, hpr.1, hpr.2⟩
    · simp at hf
    · exact hP.elim
    all_goals simp at hf

/-- **Messages sent before `B` are safe for the fresh value of a `Setup` of `'Human'`**, if
    `'Human'` does not send its `m(~m)` before `B`. -/
theorem msg_safeA {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hRB : ∀ (x x_1 : Bytes) (x_2 : Nat),
      ¬ActionAt (build es) x_2 (LAction.user (⟨"H_role", false, [x, x_1]⟩ : DFact)))
    (hChan : ∀ (b b_1 b_2 b_3 : Bytes) (n n_1 n_2 : Nat),
      ActionAt (build es) n (LAction.user (⟨"ChanOut_S", false, [b, b_1, b_2, b_3]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"H", false, [b]⟩ : DFact)) →
      ¬ActionAt (build es) n_2 (LAction.user (⟨"H", false, [b_1]⟩ : DFact)))
    {pre0 : List (Entry DFact DFact)} {σ0 : (Rule.model sig Setup.deep).Vars} {hs0 : List Nat}
    (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0 (Rule.model sig Setup.deep) σ0 hs0)
    (hH0 : σ0 ⟨"H", .pub⟩ = pub "Human")
    {B : Nat} (hno : ∀ b n, n < B → ¬ ActionAt (build es) n
      (LAction.user (⟨"Send", false, [pub "Human", b, appN sig "m" [freshValue pre0.length 32]]⟩ : DFact))) :
    ∀ n m, n < B → es[n]? = some (.net m) → SafeA pre0.length m := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih => ?_
  intro m hn hm
  have hmsg : ∀ n' m', n' < n → es[n']? = some (.net m') → SafeA pre0.length m' :=
    fun n' m' h1 h2 => ih n' h1 m' (by omega) h2
  have hfi := fact_invA hes hChan hstep0 hH0 hmsg
  rcases net_origin hes hm with ⟨pre, s, hpfx, rfl, rfl⟩ | ⟨pre, r, σ, hs, o, ho, hstep, rfl, hpos⟩
  · exact Safe.rand DyLean.bytes_disjoint (secA_fresh hstep0) hpfx
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeA pre0.length x :=
    fun q x hq hx => Safe.of_in DyLean.trace_disjoint attacker_exact DyLean.bytes_disjoint sig_builtin rfl hes
      (secA_fresh hstep0) hx (fun n' m' h' h'' => hmsg n' m' (by omega) h'')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) → FInvA es pre0.length f :=
    fun q f hq hf => hfi q (by omega) f hf
  suffices hall : ∀ m ∈ r.outs σ (freshVec pre.length r.nFresh), SafeA pre0.length m from
    hall _ (List.getElem_mem ho)
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; done)
  all_goals unfold_rules
  all_goals try simp (config := {decide := true}) [safeA_pair, safeA_m, safeA_pub]
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, hs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals have hp := hstep.prem
  all_goals unfold_rules at hp
  -- H_send: a known value, or `'Human'` sends its `m(~m)`
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvA, safeA_pub] at i0
    rcases i0 with h | ⟨hH, hx⟩
    · exact ⟨pub_safeA hstep (by decide) rfl _, h⟩
    · have hs := act_of_step hstep
        (a := ⟨"Send", false, [σ ⟨"H", .pub⟩, σ ⟨"x.1", .pub⟩, σ ⟨"x.2", .msg⟩]⟩) (by unfold_rules)
      rw [hH, hx] at hs
      exact absurd hs (hno _ _ (by omega))
  -- ChanOut_A: no rule concludes `Out_A`
  · obtain ⟨hlt, hAg⟩ := hp
    obtain ⟨pre1, r1, σ1, hs1, c1, hc1, hstep1, hf1, -⟩ := fact_origin hes hAg
    have hm1 := hstep1.mem
    rule_cases hm1
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc1; rw [hf1] at hmem)
    all_goals try (unfold_rules at hmem; done)
    all_goals unfold_rules at hmem
  -- S_2: its own fresh value and a received message, under the key of a `sharedsecretkey` step
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, hIn⟩ := hp
    change SafeA pre0.length (appN sig "senc"
      [appN sig "pair" [freshValue pre.length 32, appN sig "m" [σ ⟨"m", .fresh⟩]], σ ⟨"kDS", .fresh⟩])
    have hmS := hin _ _ hlt1 hIn
    rw [safeA_pair, safeA_m] at hmS
    obtain ⟨pre1, r1, σ1, hs1, c1, hc1, hstep1, hf1, -⟩ := fact_origin hes hAg
    have hm1 := hstep1.mem
    rule_cases hm1
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc1; rw [hf1] at hmem)
    all_goals try (unfold_rules at hmem; done)
    all_goals unfold_rules at hmem
    obtain ⟨-, -, -, -, hk1⟩ := hmem
    obtain ⟨preK', σK', hsK', hstepK', hkK', -⟩ := setup_key hes hstep1
    rw [appN_of_freeSymN sig (f := "senc") (by decide), appN_of_freeSymN sig (f := "pair") (by decide)]
    refine Safe.node2 _ (Safe.node2 _ ?_ (safeA_m.2 hmS.2)) ?_
    · exact .atom _ (DyLean.bytes_disjoint.app_rnd _ _)
        (hstep.fresh_ne rule_names_nodup hstep0 (i := 0) (j := 0) (by decide) (by decide) (by decide))
    · exact .atom _ (fresh_view hstep (by decide) rfl) (fun h => hstepK'.fresh_ne rule_names_nodup hstep0
        (i := 0) (j := 0) (by decide) (by decide) (by decide) (hkK'.symm.trans (hk1.symm.trans h)))
  -- H_1, H_5: no human role (ruleBased)
  · exact absurd (act_of_step hstep (a := ⟨"H_role", false, [σ ⟨"H", .pub⟩, pub "1"]⟩) (by unfold_rules))
      (hRB _ _ _)
  · exact absurd (act_of_step hstep (a := ⟨"H_role", false, [σ ⟨"H", .pub⟩, pub "5"]⟩) (by unfold_rules))
      (hRB _ _ _)

/-- **`message_authentication`** of the derived DyLean model. -/
theorem message_authentication_model : DyLean.Holds message_authentication.deep := by
  simp only [DyLean.Holds, DSL.Holds, message_authentication.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hRB, -, -, -, -, hIC, -, hChan, -, hDev⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, only_fallible_humansRB.deep, ICompare.deep,
    not_Chan_S_human_to_human.deep, Device.deep, updTime, updEnv, Term.ev] at hRB hIC hChan hDev
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, DyLean.theoryData]
  intro S m k hact
  -- `Commit(S, 'Human', m)` is logged by `S_7`
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  obtain ⟨pre6, r6, σ6, hs6, hstep6, hpos6, rfl, hact6⟩ := user_action_origin hes hri ha
  have hm6 := hstep6.mem
  rule_cases hm6
  all_goals try (unfold_rules at hact6; done)
  unfold_rules at hact6
  have hlen6 := hstep6.checks.1
  unfold_rules at hlen6
  obtain ⟨g6_0, g6_1, rfl⟩ : ∃ g6_0 g6_1, hs6 = [g6_0, g6_1] := by
    match hs6, hlen6 with | [g6_0, g6_1], _ => exact ⟨g6_0, g6_1, rfl⟩
  have hp6 := hstep6.prem
  unfold_rules at hp6
  obtain ⟨⟨hlt6_0, hAg6⟩, hlt6, hIn6⟩ := hp6
  -- `AgSt_S3` comes from `S_2`, whose fresh `~r` is the nonce
  obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, hk2⟩ := fact_origin hes hAg6
  have hm2 := hstep2.mem
  rule_cases hm2
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc2; rw [hf2] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, hH2, -, -, -, hr2, hmm2⟩ := hmem
  have hsec := hr2.trans (hstep2.fresh 0 (by decide))
  -- `S_2`'s `AgSt_S0` comes from a `Setup` of `'Human'`, whose key comes from `sharedsecretkey`
  have hlen2 := hstep2.checks.1
  unfold_rules at hlen2
  obtain ⟨g2_0, g2_1, rfl⟩ : ∃ g2_0 g2_1, hs2 = [g2_0, g2_1] := by
    match hs2, hlen2 with | [g2_0, g2_1], _ => exact ⟨g2_0, g2_1, rfl⟩
  have hp2 := hstep2.prem
  unfold_rules at hp2
  obtain ⟨⟨-, hAgS0⟩, hlt2, hIn2⟩ := hp2
  obtain ⟨pre0, r0, σ0, hs0, c0, hc0, hstep0, hf0, -⟩ := fact_origin hes hAgS0
  have hm0 := hstep0.mem
  rule_cases hm0
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc0; rw [hf0] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, hH0, -, -, hk0⟩ := hmem
  have hHum0 : σ0 ⟨"H", .pub⟩ = pub "Human" := hH0.symm.trans (hH2.symm.trans hact6.2.1.symm)
  obtain ⟨preK, σK, hsK, hstepK, hkK, hDK⟩ := setup_key hes hstep0
  have hDevK : ∃ i, ActionAt (build es) i
      (LAction.user (⟨"Device", false, [pub "Human", σK ⟨"X", .pub⟩]⟩ : DFact)) := by
    have h := act_of_step hstep0 (a := ⟨"Device", false, [σ0 ⟨"H", .pub⟩, σ0 ⟨"D", .pub⟩]⟩) (by unfold_rules)
    rw [hHum0, hDK] at h
    exact ⟨_, h⟩
  have hRule3 := act_of_step hstep0 (a := ⟨"Rule3", false, [σ0 ⟨"H", .pub⟩, pub "ICompare", pub "m"]⟩)
    (by unfold_rules)
  rw [hHum0] at hRule3
  -- 1. the nonce reached the attacker: `'Human'` received the message of the nonce before
  have hR : ∃ r, r < g6_1 ∧ ActionAt (build es) r
      (LAction.user (⟨"Receive", false, [pub "Human", pub "m", appN sig "m" [σ2 ⟨"m",
          .fresh⟩]]⟩ : DFact)) := by
    refine Classical.byContradiction fun hno => ?_
    have hsafe : SafeS pre2.length preK.length (σ2 ⟨"m", .fresh⟩)
        (appN sig "otpw" [appN sig "pair" [σ6 ⟨"r", .fresh⟩, appN sig "m" [σ6 ⟨"m", .fresh⟩]]]) :=
      Safe.of_in DyLean.trace_disjoint attacker_exact DyLean.bytes_disjoint sig_builtin rfl hes
        (sec_fresh hstep2 hstepK) hIn6
        (fun n m hn h => msg_safeB hes hRB hDev hstep2 hstepK hDevK (hk0.trans hkK)
          (fun r hr ha => hno ⟨r, hr, ha⟩) n m hn h)
    rw [safeS_otpw, safeS_pair, hsec] at hsafe
    exact not_safeS hsafe.1
  obtain ⟨r, hr, hRecv⟩ := hR
  -- 2. so `InitK('Human', 'm', m)` (ICompare): `m` is the message `m(~m)` of a `Setup` of `'Human'`
  obtain ⟨n1, hInit⟩ := hIC _ _ _ _ hRule3 hRecv
  rw [actionAt_build hd] at hInit
  obtain ⟨ri1, hri1, ha1⟩ := hInit
  obtain ⟨pre1, r1, σ1, hs1, hstep1, -, rfl, hact1⟩ := user_action_origin hes hri1 ha1
  have hm1 := hstep1.mem
  rule_cases hm1
  all_goals try (unfold_rules at hact1; done)
  unfold_rules at hact1
  obtain ⟨hH1, hm1'⟩ := hact1
  have hfv : σ2 ⟨"m", .fresh⟩ = freshValue pre1.length 32 := hm1'.trans (hstep1.fresh 0 (by decide))
  -- 3. the attacker knew that `m(~m)` at the `In` of `S_2`: `'Human'` sent it before
  refine Classical.byContradiction fun hno => ?_
  have hnoS : ∀ b n, n < g2_1 → ¬ ActionAt (build es) n
      (LAction.user (⟨"Send", false, [pub "Human", b,
          appN sig "m" [freshValue pre1.length 32]]⟩ : DFact)) := by
    intro b n hn ha
    refine hno ⟨b, n, ?_, ?_⟩
    · rw [hact6.2.2, hmm2, hfv]; exact ha
    · have : (Rule.model sig S_7.deep).nFresh = 0 := by decide
      omega
  have hsafe : SafeA pre1.length (appN sig "pair" [σ2 ⟨"idH", .pub⟩, appN sig "m" [σ2 ⟨"m", .fresh⟩]]) :=
    Safe.of_in DyLean.trace_disjoint attacker_exact DyLean.bytes_disjoint sig_builtin rfl hes
      (secA_fresh hstep1) hIn2 (fun n m hn h => msg_safeA hes hRB hChan hstep1 hH1.symm hnoS n m hn h)
  rw [safeA_pair, safeA_m, hfv] at hsafe
  exact not_safeA _ hsafe.2

/-- **`message_authentication`**: the model's proof, carried over by `semantics_iff`. -/
theorem message_authentication_proof : message_authentication :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 message_authentication_model

end Cronto_MA_ruleBased
