/- Proofs about `MPAuth_EA.spthy` read with `-D=ruleBased`
(`examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_EA+ruleBased.spthy`,
design decision D414).

The flag `ruleBased` adds only restrictions: the configuration has the rules and the signature of
the file, and it admits only traces that the file admits. So an all-traces lemma that holds of the
file holds here too (`Tamarin.Semantics.Holds.of_restrictions_sublist`). Each proof takes the file's
theorem in Tamarin's semantics (`Generated.SemanticResults`), and Lean checks that the rules and the
signature are the file's (`rfl`), that the file's restrictions are among the configuration's, in
their order (`restrictions_sublist`), and that the lemma is an all-traces lemma (`rfl`).

Tamarin's proofs of the lemmas below hold of this configuration only: the file's proofs do not
give them (design decision D415). Each is proved in the DyLean model that `#tamarin_dylean`
derives from the configuration's theory, with Bob DyLean's method: `<lemma>_model` follows a
trace back through the rule instances that logged its actions and concluded their premises, and
uses the restrictions; `<lemma>_proof` carries it to Tamarin's semantics with the model's
`semantics_iff`, which `#tamarin_model_correspondence` proves for this theory. -/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.Variants.ruleBased.Theory
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.Proofs
import Tamarin.Proofs.Restrictions
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.Secrecy

namespace MPAuth_EA_ruleBased

/-- **`weak_data_agreement_D_claims_wrt_known_S`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_EA/Proofs.lean`). -/
theorem weak_data_agreement_D_claims_wrt_known_S_of_file : weak_data_agreement_D_claims_wrt_known_S :=
  MPAuth_EA.weak_data_agreement_D_claims_wrt_known_S.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end MPAuth_EA_ruleBased

#tamarin_dylean MPAuth_EA_ruleBased.deep as MPAuth_EA_ruleBased.DyLean

namespace MPAuth_EA_ruleBased.DyLean
#tamarin_model_correspondence
end MPAuth_EA_ruleBased.DyLean

namespace MPAuth_EA_ruleBased
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- The rules' data, unfolded: premises, actions and conclusions of an instance as `DFact`s. -/
syntax "unfold_rules" (Lean.Parser.Tactic.location)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| unfold_rules $[$loc]?) => `(tactic| simp (config := {decide := true}) [Rule.model,
      H_fresh.deep, H_send.deep, H_receive.deep, H_send_S.deep, H_receive_S.deep, H_send_S2.deep,
      H_send_S3.deep, H_send_S4.deep, H_receive_S2.deep, H_receive_S4.deep, ChanOut_S.deep,
      ChanIn_S.deep, ChanOut_C.deep, ChanIn_C.deep, ChanIn_CAdv.deep, ChanOut_A.deep,
      ChanIn_A.deep, passworddistribution.deep, publickeyinfrastructure.deep, Setup.deep, D_4.deep,
      D_6.deep, D_10.deep, S_2.deep, S_8.deep, H_1.deep, H_5.deep, H_11.deep, Rule.premE,
      Rule.factE, Prem.fact, Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?,
      List.findIdx?.go] $[$loc]?)

/-- The rule of a step: one of the theory's rules. -/
syntax "rule_cases" ident : tactic

set_option hygiene false in
macro_rules
  | `(tactic| rule_cases $h) => `(tactic| (simp only [deep, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at $h:ident; rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))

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

/-- The value of a public variable of a step is a public name. -/
theorem pub_of_step {es pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hpub : v.sort = .pub) : isPub (σ v) = true := by
  have hwf : ru.wf sig σ := hstep.wf
  have h := hwf.2 v hv
  rw [hpub] at h
  exact h

/-- An action of a step is logged at the step's event. -/
theorem act_of_step {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs)
    {a : DFact} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build DyLean.trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

/-! ### A secrecy kit for a compound key

  The library's `Safe.app_sig`, `knows_safe` and `Safe.of_in` ask the secrets to be random values.
  Some secrets of this protocol are compound, such as `pw(~pw)` and the keys `f(<r(~rS), r(~rD)>)`;
  the same arguments go through if no secret is safe and no literal is a secret. -/

/-- A secret that is not an application is not safe. -/
theorem not_safe_atom {Sec Prot : Bytes → Prop} {b : Bytes} (hv : b.view? AppF = none) (hs : Sec b) :
    ¬ Safe Sec Prot b := by
  intro h
  cases h with
  | atom _ _ hn => exact hn hs
  | app f args _ => rw [node_view] at hv; cases hv
  | hidden f args _ => rw [node_view] at hv; cases hv
  | senc m k _ _ => rw [node_view] at hv; cases hv
  | aenc m k _ _ => rw [node_view] at hv; cases hv
  | revealSign m k _ => rw [node_view] at hv; cases hv

/-- **Applying a function symbol to safe values gives a safe value**, if no secret is safe
    (`Safe.app_sig`, for secrets that need not be random values). -/
theorem app_sigK {Sec Prot : Bytes → Prop} {sg : Signature} (hrules : BuiltinOnly sg)
    (hms : sg.multiset = false) (hSecK : ∀ b, Sec b → ¬ Safe Sec Prot b)
    (f : String) (args : List Bytes) (h : ∀ a ∈ args, Safe Sec Prot a) :
    Safe Sec Prot (Tamarin.app sg f args) := by
  unfold Tamarin.app
  simp only [hms, hrules.noDH, hrules.noXor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sg.rules.findSome? (fun r => r.rewrite? f args) with
  | none => simp only [Signature.acSym?, hrules.noAC, List.find?_nil]; exact .app f args h
  | some b =>
    simp only
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rcases mem_builtinRules (hrules.rules r hr) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- `fst(pair(x, y)) = x`
      obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inl rfl) hrw
      rcases (h (node "pair" [x, y]) (by simp)).node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
      · rcases hb with rfl | rfl <;> exact hargs _ (by simp)
      all_goals simp at hf
    · -- `snd(pair(x, y)) = y`
      obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inr rfl) hrw
      rcases (h (node "pair" [x, y]) (by simp)).node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
      · rcases hb with rfl | rfl <;> exact hargs _ (by simp)
      all_goals simp at hf
    · -- `sdec(senc(m, k), k) = m`: a protected encryption needs its secret key
      obtain ⟨m, k, rfl, hb⟩ := rewrite_sdec hrw
      rw [hb]
      rcases (h (node "senc" [m, k]) (by simp)).node_inv rfl with
        hargs | hf | ⟨-, m', k', he, hk, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
      · exact hargs _ (by simp)
      · simp at hf
      · simp only [List.cons.injEq, and_true] at he
        rw [← he.2] at hk
        exact (hSecK k hk (h k (by simp))).elim
      all_goals simp at hf
    · -- `adec(aenc(m, pk(k)), k) = m`: likewise
      obtain ⟨m, k, rfl, hb⟩ := rewrite_adec hrw
      rw [hb]
      rcases (h (node "aenc" [m, node "pk" [k]]) (by simp)).node_inv rfl with
        hargs | hf | ⟨hf, -⟩ | ⟨-, m', k', he, hk, -⟩ | ⟨hf, -⟩
      · exact hargs _ (by simp)
      · simp at hf
      · simp at hf
      · simp only [List.cons.injEq, and_true] at he
        have hk' := (node_inj he.2).2
        simp only [List.cons.injEq, and_true] at hk'
        rw [← hk'] at hk
        exact (hSecK k hk (h k (by simp))).elim
      · simp at hf
    · -- `verify(…) = true`
      rw [rewrite_true hrw]; exact .app _ _ (by simp)
    · -- `revealVerify(…) = true`
      rw [rewrite_true hrw]; exact .app _ _ (by simp)
    · -- `getMessage(revealSign(m, k)) = m`
      obtain ⟨m, k, rfl, hb⟩ := rewrite_getMessage hrw
      rw [hb]
      rcases (h (node "revealSign" [m, k]) (by simp)).node_inv rfl with
        hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨-, m', k', he, hm⟩
      · exact hargs _ (by simp)
      · simp at hf
      · simp at hf
      · simp at hf
      · simp only [List.cons.injEq, and_true] at he
        rw [he.1]; exact hm

/-- **The attacker knows only safe values**, if everything sent is safe, no secret is safe and no
    literal is a secret (`knows_safe`). -/
theorem knows_safeK {Sec Prot : Bytes → Prop} (hSecK : ∀ b, Sec b → ¬ Safe Sec Prot b)
    (hlit : ∀ l, ¬ Sec (Literal.literalToBytes l)) {es : List (Entry DFact DFact)}
    (hsent : ∀ (i : Nat) (m : Bytes), es[i]? = some (.net m) → Safe Sec Prot m) :
    ∀ b, KnowsE sig es b → Safe Sec Prot b := by
  intro b hk
  induction hk with
  | sent hi => exact hsent _ _ hi
  | lit l => exact .atom _ (DyLean.bytes_disjoint.app_lit l) (hlit l)
  | app f args _ _ ih => exact app_sigK sig_builtin rfl hSecK f args ih
  | elem hm => rw [show sig.multiset = false from rfl] at hm; cases hm
  | acElem hs => rw [sig_builtin.noAC] at hs; cases hs

/-- **What an honest party received is safe**, if everything sent before is safe, no secret is
    safe and no literal is a secret (`Safe.of_in`). -/
theorem of_inK {Sec Prot : Bytes → Prop} (hSecK : ∀ b, Sec b → ¬ Safe Sec Prot b)
    (hlit : ∀ l, ¬ Sec (Literal.literalToBytes l)) {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {h : Nat} {x : Bytes}
    (hh : es[h]? = some (.st (.In x)))
    (hsent : ∀ (n : Nat) (m : Bytes), n < h → es[n]? = some (.net m) → Safe Sec Prot m) :
    Safe Sec Prot x := by
  obtain ⟨pre, hpfx, rfl, hk, -⟩ := in_origin hes hh
  have hK := (attackerKnows_buildE DyLean.trace_disjoint attacker_exact pre _).1 hk
  exact knows_safeK hSecK hlit (es := pre) (fun n m hn => by
    have hnl := (List.getElem?_eq_some_iff.1 hn).1
    refine hsent n m (by omega) ?_
    rw [getElem?_of_prefix hpfx (by simp; omega), List.getElem?_append_left hnl]; exact hn) _ hK

/-- A secure-channel input was a secure-channel output before. -/
theorem in_s_out_s {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {g : Nat} {a b xn x : Bytes}
    (hg : es[g]? = some (.st (.user (⟨"In_S", false, [a, b, xn, x]⟩ : DFact)))) :
    ∃ g', g' < g ∧ es[g']? = some (.st (.user (⟨"Out_S", false, [a, b, xn, x]⟩ : DFact))) := by
  obtain ⟨pre1, r1, σ1, hs1, c1, hc1, hstep1, hf1, hk1⟩ := fact_origin hes hg
  have hm1 := hstep1.mem
  rule_cases hm1
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc1; rw [hf1] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hmem
  have hlen := hstep1.checks.1
  unfold_rules at hlen
  obtain ⟨g1, rfl⟩ : ∃ g1, hs1 = [g1] := by
    match hs1, hlen with | [g1], _ => exact ⟨g1, rfl⟩
  have hp := hstep1.prem
  unfold_rules at hp
  obtain ⟨hlt, hSec⟩ := hp
  obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, hk2⟩ := fact_origin hes hSec
  have hm2 := hstep2.mem
  rule_cases hm2
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc2; rw [hf2] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨ha2, hb2, hxn2, hx2⟩ := hmem
  have hlen2 := hstep2.checks.1
  unfold_rules at hlen2
  obtain ⟨g2, rfl⟩ : ∃ g2, hs2 = [g2] := by
    match hs2, hlen2 with | [g2], _ => exact ⟨g2, rfl⟩
  have hp2 := hstep2.prem
  unfold_rules at hp2
  obtain ⟨hlt2, hOut⟩ := hp2
  refine ⟨g2, by omega, ?_⟩
  rw [ha2, hb2, hxn2, hx2]
  exact hOut

/-! ### Where the states come from -/

/-- A `Setup` step's password is the fresh value of a `passworddistribution` step for its human. -/
theorem setup_pwd {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig Setup.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig Setup.deep) σ hs) :
    ∃ (preq : List (Entry DFact DFact)) (σq : (Rule.model sig passworddistribution.deep).Vars)
        (hsq : List Nat),
      StepAt (List.map (Rule.model deep.sig) deep.rules) es preq
          (Rule.model sig passworddistribution.deep) σq hsq ∧
      σq ⟨"X", .pub⟩ = σ ⟨"H", .pub⟩ ∧ σ ⟨"pw", .fresh⟩ = freshValue preq.length 32 := by
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g0, g1, rfl⟩ : ∃ g0 g1, hs = [g0, g1] := by
    match hs, hlen with | [g0, g1], _ => exact ⟨g0, g1, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨⟨-, hPw⟩, -⟩ := hp
  obtain ⟨preq, rq, σq, hsq, cq, hcq, hstepq, hfq, -⟩ := fact_origin hes hPw
  have hmq := hstepq.mem
  rule_cases hmq
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hcq; rw [hfq] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨hH, -, hpw⟩ := hmem
  exact ⟨preq, σq, hsq, hstepq, hH.symm, hpw.trans (hstepq.fresh 0 (by decide))⟩

/-- The state of a `D_6` step comes from an earlier `D_4` step of the device, which received
    `<idS, r(~rS)>` before and read a long-term key of `publickeyinfrastructure`; the state of the
    `D_4` step comes from a `Setup` step for the same human and device. -/
theorem d6_chain {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig D_6.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig D_6.deep) σ hs) :
    ∃ (pre4 : List (Entry DFact DFact)) (σ4 : (Rule.model sig D_4.deep).Vars) (hs4 : List Nat) (q4 : Nat)
      (pres : List (Entry DFact DFact)) (σs : (Rule.model sig Setup.deep).Vars) (hss : List Nat)
      (prek : List (Entry DFact DFact)) (σk : (Rule.model sig publickeyinfrastructure.deep).Vars)
          (hsk : List Nat),
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pre4 (Rule.model sig D_4.deep) σ4 hs4 ∧
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pres (Rule.model sig Setup.deep) σs hss ∧
      StepAt (List.map (Rule.model deep.sig) deep.rules) es prek
          (Rule.model sig publickeyinfrastructure.deep) σk hsk ∧
      σ4 ⟨"D", .pub⟩ = σ ⟨"D", .pub⟩ ∧ σs ⟨"H", .pub⟩ = σ ⟨"H", .pub⟩ ∧ σs ⟨"D", .pub⟩ = σ ⟨"D", .pub⟩ ∧
      σ ⟨"skS", .fresh⟩ = freshValue prek.length 32 ∧ q4 < pre4.length ∧ pre4.length < pre.length ∧
      es[q4]? = some (.st (.In (appN sig "pair" [σ4 ⟨"idS", .pub⟩, appN sig "r" [σ ⟨"rS", .fresh⟩]]))) := by
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g0, g1, rfl⟩ : ∃ g0 g1, hs = [g0, g1] := by
    match hs, hlen with | [g0, g1], _ => exact ⟨g0, g1, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨⟨hlt0, hAg⟩, -⟩ := hp
  obtain ⟨pre4, r4, σ4, hs4, c4, hc4, hstep4, hf4, hk4⟩ := fact_origin hes hAg
  have hm4 := hstep4.mem
  rule_cases hm4
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc4; rw [hf4] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨hD, hH, -, hsk, -, -, hrS⟩ := hmem
  have hlen4 := hstep4.checks.1
  unfold_rules at hlen4
  obtain ⟨g4_0, g4_1, g4_2, g4_3, rfl⟩ : ∃ g4_0 g4_1 g4_2 g4_3, hs4 = [g4_0, g4_1, g4_2, g4_3] := by
    match hs4, hlen4 with | [g4_0, g4_1, g4_2, g4_3], _ => exact ⟨g4_0, g4_1, g4_2, g4_3, rfl⟩
  have hp4 := hstep4.prem
  unfold_rules at hp4
  obtain ⟨⟨-, hAg4⟩, ⟨hlt4, hIn4⟩, -, -, hLtk⟩ := hp4
  -- the setup
  obtain ⟨pres, rs, σs, hss, cs, hcs, hsteps, hfs, -⟩ := fact_origin hes hAg4
  have hms := hsteps.mem
  rule_cases hms
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hcs; rw [hfs] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨hDs, hHs, -, -⟩ := hmem
  -- the long-term key
  obtain ⟨prek, rk, σk, hsk', ck, hck, hstepk, hfk, -⟩ := fact_origin hes hLtk
  have hmk := hstepk.mem
  rule_cases hmk
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hck; rw [hfk] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, hskk⟩ := hmem
  have h0 : (Rule.model sig D_4.deep).nFresh = 0 := by decide
  refine ⟨pre4, σ4, [g4_0, g4_1, g4_2, g4_3], g4_1, pres, σs, hss, prek, σk, hsk', hstep4, hsteps, hstepk,
      hD.symm,
    hHs.symm.trans hH.symm, hDs.symm.trans hD.symm, hsk.trans (hskk.trans (hstepk.fresh 0 (by decide))), hlt4,
    by omega, ?_⟩
  rw [hrS]
  exact hIn4

/-- The state of an `S_8` step comes from an earlier `S_2` step of the server, whose `~rS` it is;
    the state of the `S_2` step comes from a `Setup` step for the same human and password. -/
theorem s8_chain {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig S_8.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig S_8.deep) σ hs) :
    ∃ (pre2 : List (Entry DFact DFact)) (σ2 : (Rule.model sig S_2.deep).Vars) (hs2 : List Nat)
      (pres : List (Entry DFact DFact)) (σs : (Rule.model sig Setup.deep).Vars) (hss : List Nat),
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pre2 (Rule.model sig S_2.deep) σ2 hs2 ∧
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pres (Rule.model sig Setup.deep) σs hss ∧
      σ2 ⟨"S", .pub⟩ = σ ⟨"S", .pub⟩ ∧ σ ⟨"rS", .fresh⟩ = freshValue pre2.length 32 ∧
      pre2.length < pre.length ∧ σs ⟨"H", .pub⟩ = σ ⟨"H", .pub⟩ ∧ σs ⟨"pw", .fresh⟩ = σ ⟨"pw", .fresh⟩ := by
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g0, g1, rfl⟩ : ∃ g0 g1, hs = [g0, g1] := by
    match hs, hlen with | [g0, g1], _ => exact ⟨g0, g1, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨⟨hlt0, hAg⟩, -⟩ := hp
  obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, hk2⟩ := fact_origin hes hAg
  have hm2 := hstep2.mem
  rule_cases hm2
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc2; rw [hf2] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨hS, -, hH, -, hpw, -, hrS⟩ := hmem
  have hlen2 := hstep2.checks.1
  unfold_rules at hlen2
  obtain ⟨g2_0, g2_1, rfl⟩ : ∃ g2_0 g2_1, hs2 = [g2_0, g2_1] := by
    match hs2, hlen2 with | [g2_0, g2_1], _ => exact ⟨g2_0, g2_1, rfl⟩
  have hp2 := hstep2.prem
  unfold_rules at hp2
  obtain ⟨⟨-, hAg2⟩, -⟩ := hp2
  obtain ⟨pres, rs, σs, hss, cs, hcs, hsteps, hfs, -⟩ := fact_origin hes hAg2
  have hms := hsteps.mem
  rule_cases hms
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hcs; rw [hfs] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, hHs, -, hpws, -⟩ := hmem
  have h1 : (Rule.model sig S_2.deep).nFresh = 1 := by decide
  exact ⟨pre2, σ2, [g2_0, g2_1], pres, σs, hss, hstep2, hsteps, hS.symm,
      hrS.trans (hstep2.fresh 0 (by decide)),
    by omega, hHs.symm.trans hH.symm, hpws.symm.trans hpw.symm⟩

/-- The state of an `H_5` step comes from a `Setup` step (through `H_1`) for the same human,
    device and password. -/
theorem h5_setup {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig H_5.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig H_5.deep) σ hs) :
    ∃ (pres : List (Entry DFact DFact)) (σs : (Rule.model sig Setup.deep).Vars) (hss : List Nat),
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pres (Rule.model sig Setup.deep) σs hss ∧
      σs ⟨"H", .pub⟩ = σ ⟨"H", .pub⟩ ∧
      σs ⟨"D", .pub⟩ = σ ⟨"D", .pub⟩ ∧ σs ⟨"pw", .fresh⟩ = σ ⟨"pw", .fresh⟩ := by
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g0, g1, rfl⟩ : ∃ g0 g1, hs = [g0, g1] := by
    match hs, hlen with | [g0, g1], _ => exact ⟨g0, g1, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨⟨-, hAg⟩, -⟩ := hp
  obtain ⟨pre1, r1, σ1, hs1, c1, hc1, hstep1, hf1, -⟩ := fact_origin hes hAg
  have hm1 := hstep1.mem
  rule_cases hm1
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc1; rw [hf1] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨hH, hD, -, -, hpw, -, -⟩ := hmem
  have hlen1 := hstep1.checks.1
  unfold_rules at hlen1
  obtain ⟨g1_0, rfl⟩ : ∃ g1_0, hs1 = [g1_0] := by
    match hs1, hlen1 with | [g1_0], _ => exact ⟨g1_0, rfl⟩
  have hp1 := hstep1.prem
  unfold_rules at hp1
  obtain ⟨-, hAg1⟩ := hp1
  obtain ⟨pres, rs, σs, hss, cs, hcs, hsteps, hfs, -⟩ := fact_origin hes hAg1
  have hms := hsteps.mem
  rule_cases hms
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hcs; rw [hfs] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨hHs, hDs, -, -, hpws, -, -⟩ := hmem
  exact ⟨pres, σs, hss, hsteps, hHs.symm.trans hH.symm, hDs.symm.trans hD.symm, hpws.symm.trans hpw.symm⟩

/-! ### The secrets

  The long-term keys of `publickeyinfrastructure` are never sent. A device's `~rD` is sent only
  encrypted with a long-term key's public key, so `r(~rD)` and the keys `f(<r(~rS), r(~rD)>)` stay
  secret. A password of `'Human'` goes only to a device of `'Human'`, on the secure channel: `'Human'`
  knows it under the label `'pw'`, which it tells only its device (`noTellEx`), and no device acts as
  a human (`setup_for_IK`, `notSameRole`). A device sends it only encrypted with such a key. -/

/-- The secrets: the long-term keys; a device's `~rD`, `r(~rD)` and the keys `f(<_, r(~rD)>)`;
    the passwords `~pw` of `'Human'` and `pw(~pw)`. -/
def SecE (es : List (Entry DFact DFact)) (b : Bytes) : Prop :=
  (∃ (pre : List (Entry DFact DFact)) (σ : (Rule.model sig publickeyinfrastructure.deep).Vars)
      (hs : List Nat),
    StepAt (List.map (Rule.model deep.sig) deep.rules) es pre
        (Rule.model sig publickeyinfrastructure.deep) σ hs ∧ b = freshValue pre.length 32) ∨
  (∃ (pre : List (Entry DFact DFact)) (σ : (Rule.model sig D_6.deep).Vars) (hs : List Nat),
    StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig D_6.deep) σ hs ∧
    (b = freshValue pre.length 32 ∨ b = node "r" [freshValue pre.length 32] ∨
      ∃ a, b = node "f" [node "pair" [a, node "r" [freshValue pre.length 32]]])) ∨
  (∃ (pre : List (Entry DFact DFact)) (σ : (Rule.model sig passworddistribution.deep).Vars) (hs : List Nat),
    StepAt (List.map (Rule.model deep.sig) deep.rules) es pre
        (Rule.model sig passworddistribution.deep) σ hs ∧ σ ⟨"X", .pub⟩ = pub "Human" ∧
    (b = freshValue pre.length 32 ∨ b = node "pw" [freshValue pre.length 32]))

/-- The encryptions under secret keys: those of a `D_6` step before `B`, and the server's
    `senc(f(r(x)), k)`. -/
def ProtE (es : List (Entry DFact DFact)) (B : Nat) (b : Bytes) : Prop :=
  (∃ (pre : List (Entry DFact DFact)) (σ : (Rule.model sig D_6.deep).Vars) (hs : List Nat),
    StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig D_6.deep) σ hs ∧
    pre.length < B ∧
    (b = node "aenc" [node "r" [freshValue pre.length 32], node "pk" [σ ⟨"skS", .fresh⟩]] ∨
      b = node "senc" [node "pair" [node "f" [node "r" [σ ⟨"rS", .fresh⟩]],
          node "pair" [σ ⟨"idH", .pub⟩, node "pw" [σ ⟨"pw", .fresh⟩]]],
        node "f" [node "pair" [node "r" [σ ⟨"rS", .fresh⟩], node "r" [freshValue pre.length 32]]]])) ∨
  (∃ x k, b = node "senc" [node "f" [node "r" [x]], k])

/-- Values that reveal no secret. -/
abbrev SafeE (es : List (Entry DFact DFact)) (B : Nat) : Bytes → Prop := Safe (SecE es) (ProtE es B)

theorem fresh_ne_node {t s : Nat} {f : String} {args : List Bytes} : freshValue t s ≠ node f args := by
  intro h
  have := DyLean.bytes_disjoint.app_rnd t s
  rw [h, node_view] at this
  cases this

theorem lit_ne_fresh (l : ByteArray) (t s : Nat) : Literal.literalToBytes l ≠ freshValue t s := by
  intro h
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
  simp [Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_rnd] at this

theorem lit_ne_node (l : ByteArray) (f : String)
    (args : List Bytes) : Literal.literalToBytes l ≠ node f args := by
  intro h
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
  simp [Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_node] at this

theorem safeE_node {es : List (Entry DFact DFact)} {B : Nat} {f : String} {args : List Bytes}
    (hf : f ≠ "h" ∧ f ≠ "pk" ∧ f ≠ "sign" ∧ f ≠ "senc" ∧ f ≠ "aenc" ∧ f ≠ "revealSign") :
    SafeE es B (node f args) ↔ ∀ a ∈ args, SafeE es B a := by
  refine ⟨fun h => ?_, fun h => .app _ _ h⟩
  rcases h.node_inv rfl with hargs | hh | ⟨hs, -⟩ | ⟨ha, -⟩ | ⟨hr, -⟩
  · exact hargs
  · rcases hh with rfl | rfl | rfl <;> simp at hf
  · subst hs; simp at hf
  · subst ha; simp at hf
  · subst hr; simp at hf

theorem safeE_pair {es : List (Entry DFact DFact)} {B : Nat} {a b : Bytes} :
    SafeE es B (appN sig "pair" [a, b]) ↔ SafeE es B a ∧ SafeE es B b := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide), safeE_node (by decide)]; simp

theorem safeE_f {es : List (Entry DFact DFact)} {B : Nat} {a : Bytes} :
    SafeE es B (appN sig "f" [a]) ↔ SafeE es B a := by
  rw [appN_of_freeSymN sig (f := "f") (by decide), safeE_node (by decide)]; simp

theorem safeE_r {es : List (Entry DFact DFact)} {B : Nat} {a : Bytes} :
    SafeE es B (appN sig "r" [a]) ↔ SafeE es B a := by
  rw [appN_of_freeSymN sig (f := "r") (by decide), safeE_node (by decide)]; simp

theorem safeE_pw {es : List (Entry DFact DFact)} {B : Nat} {a : Bytes} :
    SafeE es B (appN sig "pw" [a]) ↔ SafeE es B a := by
  rw [appN_of_freeSymN sig (f := "pw") (by decide), safeE_node (by decide)]; simp

theorem safeE_pk {es : List (Entry DFact DFact)} {B : Nat}
    {a : Bytes} : SafeE es B (appN sig "pk" [a]) ↔ True := by
  rw [appN_of_freeSymN sig (f := "pk") (by decide)]
  exact ⟨fun _ => trivial, fun _ => .hidden _ _ (by simp)⟩

theorem secE_lit {es : List (Entry DFact DFact)} (l : ByteArray) : ¬ SecE es (Literal.literalToBytes l) := by
  rintro (⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h | h | ⟨_, h⟩⟩ | ⟨_, _, _, _, _, h | h⟩)
  all_goals first | exact lit_ne_fresh _ _ _ h | exact lit_ne_node _ _ _ h

theorem safeE_pub {es : List (Entry DFact DFact)} {B : Nat} (s : String) : SafeE es B (pub s) :=
  .atom _ (DyLean.bytes_disjoint.app_lit _) (secE_lit _)

/-- **No secret is safe.** -/
theorem secE_not_safe {es : List (Entry DFact DFact)} {B : Nat} : ∀ b, SecE es b → ¬ SafeE es B b := by
  intro b hb
  rcases hb with ⟨pre, σ, hs, hstep, rfl⟩ | ⟨pre, σ, hs, hstep, rfl | rfl | ⟨a, rfl⟩⟩ |
      ⟨pre, σ, hs, hstep, hX, rfl | rfl⟩
  · exact not_safe_atom (DyLean.bytes_disjoint.app_rnd _ _) (.inl ⟨pre, σ, hs, hstep, rfl⟩)
  · exact not_safe_atom (DyLean.bytes_disjoint.app_rnd _ _) (.inr (.inl ⟨pre, σ, hs, hstep, .inl rfl⟩))
  · rw [safeE_node (by decide)]
    intro h
    exact not_safe_atom (DyLean.bytes_disjoint.app_rnd _ _) (.inr (.inl ⟨pre, σ, hs, hstep, .inl rfl⟩))
      (h _ (by simp))
  · rw [safeE_node (by decide)]
    intro h
    have h1 := h (node "pair" [a, node "r" [freshValue pre.length 32]]) (by simp)
    rw [safeE_node (by decide)] at h1
    have h2 := h1 (node "r" [freshValue pre.length 32]) (by simp)
    rw [safeE_node (by decide)] at h2
    exact not_safe_atom (DyLean.bytes_disjoint.app_rnd _ _) (.inr (.inl ⟨pre, σ, hs, hstep, .inl rfl⟩))
      (h2 _ (by simp))
  · exact not_safe_atom (DyLean.bytes_disjoint.app_rnd _ _) (.inr (.inr ⟨pre, σ, hs, hstep, hX, .inl rfl⟩))
  · rw [safeE_node (by decide)]
    intro h
    exact not_safe_atom (DyLean.bytes_disjoint.app_rnd _ _) (.inr (.inr ⟨pre, σ, hs, hstep, hX, .inl rfl⟩))
      (h _ (by simp))

/-- A fresh value of a step of a rule other than `publickeyinfrastructure`, `D_6` and
    `passworddistribution` is no secret. -/
theorem fresh_not_secE {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {i : Nat}
    (hi : i < r.nFresh)
    (h1 : r.name ≠ (Rule.model sig publickeyinfrastructure.deep).name)
    (h2 : r.name ≠ (Rule.model sig D_6.deep).name)
    (h3 : r.name ≠ (Rule.model sig passworddistribution.deep).name) :
    ¬ SecE es (freshValue (pre.length + i) 32) := by
  rintro (⟨pre', σ', hs', h', he⟩ | ⟨pre', σ', hs', h', he | he | ⟨a, he⟩⟩ | ⟨pre', σ', hs', h', -, he | he⟩)
  · exact hstep.fresh_ne rule_names_nodup h' hi (j := 0) (by decide) h1 he
  · exact hstep.fresh_ne rule_names_nodup h' hi (j := 0) (by decide) h2 he
  · exact fresh_ne_node he
  · exact fresh_ne_node he
  · exact hstep.fresh_ne rule_names_nodup h' hi (j := 0) (by decide) h3 he
  · exact fresh_ne_node he

theorem fresh_safeE {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {i : Nat}
    (hi : i < r.nFresh)
    (h1 : r.name ≠ (Rule.model sig publickeyinfrastructure.deep).name)
    (h2 : r.name ≠ (Rule.model sig D_6.deep).name)
    (h3 : r.name ≠ (Rule.model sig passworddistribution.deep).name) (B : Nat) :
    SafeE es B ((freshVec pre.length r.nFresh)[i]) := by
  rw [hstep.fresh i hi]
  exact .atom _ (DyLean.bytes_disjoint.app_rnd _ _) (fresh_not_secE hstep hi h1 h2 h3)

/-- The value of a public variable of a step is safe. -/
theorem pub_safeE {es es' pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hpub : v.sort = .pub) (B : Nat) :
    SafeE es' B (σ v) := by
  have h := pub_of_step hstep hv hpub
  refine .atom _ ?_ ?_
  · cases hv' : (σ v).view? AppF with
    | none => rfl
    | some x => rw [eq_node_of_view hv'] at h; simp [isPub, DyLean.bytes_disjoint.lit_node] at h
  · rintro (⟨_, _, _, _, he⟩ | ⟨_, _, _, _, he | he | ⟨_, he⟩⟩ | ⟨_, _, _, _, _,
      he | he⟩) <;> rw [he] at h <;>
      simp [isPub, DyLean.bytes_disjoint.lit_rnd, DyLean.bytes_disjoint.lit_node] at h

/-- The password of a `Setup` step is safe, unless the step is for `'Human'`. -/
theorem setup_pw {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig Setup.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig Setup.deep) σ hs)
    (B : Nat) :
    SafeE es B (appN sig "pw" [σ ⟨"pw", .fresh⟩]) ∨ σ ⟨"H", .pub⟩ = pub "Human" := by
  obtain ⟨preq, σq, hsq, hstepq, hX, hpw⟩ := setup_pwd hes hstep
  by_cases hH : σ ⟨"H", .pub⟩ = pub "Human"
  · exact .inr hH
  refine .inl (safeE_pw.2 ?_)
  rw [hpw]
  refine .atom _ (DyLean.bytes_disjoint.app_rnd _ _) ?_
  rintro (⟨pre', σ', hs', h', he⟩ | ⟨pre', σ', hs', h', he | he | ⟨a, he⟩⟩ | ⟨pre', σ', hs', h', hX',
      he | he⟩)
  · exact hstepq.fresh_ne rule_names_nodup h' (i := 0) (j := 0) (by decide) (by decide) (by decide) he
  · exact hstepq.fresh_ne rule_names_nodup h' (i := 0) (j := 0) (by decide) (by decide) (by decide) he
  · exact fresh_ne_node he
  · exact fresh_ne_node he
  · obtain ⟨hl, -, -⟩ := hstepq.fresh_unique rule_names_nodup h' (i := 0) (j := 0) (by decide) (by decide) he
    have hc := hstepq.conc_eq h' hl 0 (by unfold_rules) (by unfold_rules)
    unfold_rules at hc
    exact hH (hX.symm.trans (hc.1.trans hX'))
  · exact fresh_ne_node he

/-- The password of a `Setup` step for `'Human'` is a secret. -/
theorem setup_pw_sec {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig Setup.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig Setup.deep) σ hs)
    (hH : σ ⟨"H", .pub⟩ = pub "Human") :
    SecE es (appN sig "pw" [σ ⟨"pw", .fresh⟩]) := by
  obtain ⟨preq, σq, hsq, hstepq, hX, hpw⟩ := setup_pwd hes hstep
  rw [appN_of_freeSymN sig (f := "pw") (by decide), hpw]
  exact .inr (.inr ⟨preq, σq, hsq, hstepq, hX.trans hH, .inr rfl⟩)

/-- **No device acts as a human**: a value with an action `H(X)` had a `Setup`, whose roles clash
    with those of a `Setup` for `'Human'` with the device `X`. -/
theorem not_H_dev {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hSIK : ∀ (b : Bytes) (n : Nat), ActionAt (build es) n (LAction.user (⟨"H", false, [b]⟩ : DFact)) →
      ∃ n_1, ActionAt (build es) n_1 (LAction.user (⟨"Setup", false, [b]⟩ : DFact)) ∧ n_1 < n)
    (hNSR : ∀ (b b_1 b_2 b_3 b_4 b_5 b_6 b_7 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n (LAction.user (⟨"Roles", false, [b, b_2, b_4, b_6]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"Roles", false, [b_1, b_3, b_5, b_7]⟩ : DFact)) →
        ¬b = b_2 ∧ ¬b = b_3 ∧ ¬b = b_4 ∧ ¬b = b_5 ∧ ¬b = b_6 ∧ ¬b = b_7 ∧ ¬b_2 = b_4 ∧ ¬b_2 = b_5 ∧
          ¬b_2 = b_6 ∧ ¬b_2 = b_7 ∧ ¬b_4 = b_6 ∧ ¬b_4 = b_7)
    {X P S : Bytes} {n m : Nat} (hH : ActionAt (build es) n (LAction.user (⟨"H", false, [X]⟩ : DFact)))
    (hR : ActionAt (build es) m (LAction.user (⟨"Roles", false, [pub "Human", X, P,
    S]⟩ : DFact))) : False := by
  obtain ⟨n1, hset, -⟩ := hSIK _ _ hH
  rw [actionAt_build DyLean.trace_disjoint] at hset
  obtain ⟨ri1, hri1, ha1⟩ := hset
  obtain ⟨pre1, r1, σ1, hs1, hstep1, -, rfl, hact1⟩ := user_action_origin hes hri1 ha1
  have hm1 := hstep1.mem
  rule_cases hm1
  all_goals try (unfold_rules at hact1; done)
  unfold_rules at hact1
  have hR1 := act_of_step hstep1 (a := ⟨"Roles", false, [σ1 ⟨"H", .pub⟩, σ1 ⟨"D", .pub⟩, σ1 ⟨"P", .pub⟩,
    σ1 ⟨"S", .pub⟩]⟩) (by unfold_rules)
  exact (hNSR _ _ _ _ _ _ _ _ _ _ hR1 hR).2.1 (by first | exact hact1 | exact hact1.symm)

/-! ### The facts and messages keep the secrets -/

/-- What the facts may carry of the secrets: a human's knowledge `!HK(H, l, v)` is safe, or it is
    `'Human'`'s under the label `'pw'`, with a `Setup` of `'Human'` that logs
    `Rule4('Human', 'noTellEx', 'pw', D)` for its device `D`, or it is with a device of `'Human'`; a
    value `x` on the secure channel to `B` is safe, or `B` is a device of `'Human'`. -/
def FInvE (es : List (Entry DFact DFact)) (B : Nat) (f : DFact) : Prop :=
  (f.name = "HK" → SafeE es B (f.args.getD 2 (pub "")) ∨
    (f.args.getD 0 (pub "") = pub "Human" ∧ f.args.getD 1 (pub "") = pub "pw" ∧
      ∃ n D, ActionAt (build es) n
        (LAction.user (⟨"Rule4", false, [pub "Human", pub "noTellEx", pub "pw", D]⟩ : DFact)) ∧
      ∃ P S, ActionAt (build es) n (LAction.user (⟨"Roles", false, [pub "Human", D, P, S]⟩ : DFact))) ∨
    ∃ n P S, ActionAt (build es) n
      (LAction.user (⟨"Roles", false, [pub "Human", f.args.getD 0 (pub ""), P, S]⟩ : DFact))) ∧
  (f.name = "Out_S" ∨ f.name = "Sec" ∨ f.name = "In_S" → SafeE es B (f.args.getD 3 (pub "")) ∨
    ∃ n P S, ActionAt (build es) n
      (LAction.user (⟨"Roles", false, [pub "Human", f.args.getD 1 (pub ""), P, S]⟩ : DFact)))

/-- An action logged at a step's event is an action of the step. -/
theorem act_at_step {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {a : DFact}
    (h : ActionAt (build es) (pre.length + r.nFresh) (LAction.user a)) :
    a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, ha⟩ := (actionAt_build DyLean.trace_disjoint es _ _).1 h
  rw [hstep.event, Option.some.injEq, Entry.ev.injEq] at hri
  subst hri
  simpa only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq, exists_eq_right] using ha

/-- **What a human sends of its knowledge is safe, or goes to a device of `'Human'`**: only
    `'Human'` knows a secret, under the label `'pw'`, and `noTellEx` makes the step that sends it log
    `To(D)` for the device `D` of a `Setup` of `'Human'`; no device acts as a human. -/
theorem hk_out {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hNTE : ∀ (b b_1 b_2 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n_1 (LAction.user (⟨"Rule4", false, [pub "Human", pub "noTellEx", b_1,
          b]⟩ : DFact)) →
      ActionAt (build es) n (LAction.user (⟨"Send", false, [pub "Human", b_1, b_2]⟩ : DFact)) →
        ActionAt (build es) n (LAction.user (⟨"To", false, [b]⟩ : DFact)))
    (hSIK : ∀ (b : Bytes) (n : Nat), ActionAt (build es) n (LAction.user (⟨"H", false, [b]⟩ : DFact)) →
      ∃ n_1, ActionAt (build es) n_1 (LAction.user (⟨"Setup", false, [b]⟩ : DFact)) ∧ n_1 < n)
    (hNSR : ∀ (b b_1 b_2 b_3 b_4 b_5 b_6 b_7 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n (LAction.user (⟨"Roles", false, [b, b_2, b_4, b_6]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"Roles", false, [b_1, b_3, b_5, b_7]⟩ : DFact)) →
        ¬b = b_2 ∧ ¬b = b_3 ∧ ¬b = b_4 ∧ ¬b = b_5 ∧ ¬b = b_6 ∧ ¬b = b_7 ∧ ¬b_2 = b_4 ∧ ¬b_2 = b_5 ∧
          ¬b_2 = b_6 ∧ ¬b_2 = b_7 ∧ ¬b_4 = b_6 ∧ ¬b_4 = b_7)
    {pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {B : Nat} {X l v : Bytes}
    {Q : Bytes → Prop}
    (hS : (⟨"Send", false, [X, l, v]⟩ : DFact) ∈ r.actions σ (freshVec pre.length r.nFresh))
    (hH : (⟨"H", false, [X]⟩ : DFact) ∈ r.actions σ (freshVec pre.length r.nFresh))
    (hTo : ∀ D, (⟨"To", false, [D]⟩ : DFact) ∈ r.actions σ (freshVec pre.length r.nFresh) → Q D)
    (h : SafeE es B v ∨ (X = pub "Human" ∧ l = pub "pw" ∧ ∃ n D, ActionAt (build es) n
        (LAction.user (⟨"Rule4", false, [pub "Human", pub "noTellEx", pub "pw", D]⟩ : DFact)) ∧
      ∃ P S, ActionAt (build es) n (LAction.user (⟨"Roles", false, [pub "Human", D, P, S]⟩ : DFact))) ∨
      ∃ n P S, ActionAt (build es) n (LAction.user (⟨"Roles", false, [pub "Human", X, P, S]⟩ : DFact))) :
    SafeE es B v ∨ ∃ D n P S, Q D ∧
      ActionAt (build es) n (LAction.user (⟨"Roles", false, [pub "Human", D, P, S]⟩ : DFact)) := by
  rcases h with h | ⟨rfl, rfl, n, D, h4, P, S, hR⟩ | ⟨n, P, S, hR⟩
  · exact .inl h
  · exact .inr ⟨D, n, P, S, hTo _ (act_at_step hstep (hNTE _ _ _ _ _ h4 (act_of_step hstep hS))), hR⟩
  · exact (not_H_dev hes hSIK hNSR (act_of_step hstep hH) hR).elim

theorem to_out {es : List (Entry DFact DFact)} {B : Nat} {v A : Bytes}
    (h : SafeE es B v ∨ ∃ D n P S, D = A ∧
      ActionAt (build es) n (LAction.user (⟨"Roles", false, [pub "Human", D, P, S]⟩ : DFact))) :
    SafeE es B v ∨ ∃ n P S, ActionAt (build es) n
      (LAction.user (⟨"Roles", false, [pub "Human", A, P, S]⟩ : DFact)) := by
  rcases h with h | ⟨D, n, P, S, rfl, hR⟩
  · exact .inl h
  · exact .inr ⟨n, P, S, hR⟩

theorem or_and_out {a b P : Prop} (ha : a ∨ P) (hb : b ∨ P) : (a ∧ b) ∨ P := by
  rcases ha with ha | hp
  · rcases hb with hb | hp
    · exact .inl ⟨ha, hb⟩
    · exact .inr hp
  · exact .inr hp

/-- **The facts' invariant**, while the messages sent are safe. -/
theorem fact_invE {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hNTE : ∀ (b b_1 b_2 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n_1 (LAction.user (⟨"Rule4", false, [pub "Human", pub "noTellEx", b_1,
          b]⟩ : DFact)) →
      ActionAt (build es) n (LAction.user (⟨"Send", false, [pub "Human", b_1, b_2]⟩ : DFact)) →
        ActionAt (build es) n (LAction.user (⟨"To", false, [b]⟩ : DFact)))
    (hSIK : ∀ (b : Bytes) (n : Nat), ActionAt (build es) n (LAction.user (⟨"H", false, [b]⟩ : DFact)) →
      ∃ n_1, ActionAt (build es) n_1 (LAction.user (⟨"Setup", false, [b]⟩ : DFact)) ∧ n_1 < n)
    (hNSR : ∀ (b b_1 b_2 b_3 b_4 b_5 b_6 b_7 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n (LAction.user (⟨"Roles", false, [b, b_2, b_4, b_6]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"Roles", false, [b_1, b_3, b_5, b_7]⟩ : DFact)) →
        ¬b = b_2 ∧ ¬b = b_3 ∧ ¬b = b_4 ∧ ¬b = b_5 ∧ ¬b = b_6 ∧ ¬b = b_7 ∧ ¬b_2 = b_4 ∧ ¬b_2 = b_5 ∧
          ¬b_2 = b_6 ∧ ¬b_2 = b_7 ∧ ¬b_4 = b_6 ∧ ¬b_4 = b_7)
    {B N : Nat} (hmsg : ∀ n m, n < N → es[n]? = some (.net m) → SafeE es B m) :
    ∀ g, g < N → ∀ f, es[g]? = some (.st (.user f)) → FInvE es B f := by
  intro g
  induction g using Nat.strongRecOn with
  | _ g ih => ?_
  intro hg f hf
  obtain ⟨pre, r, σ, hs, c, hc, hstep, rfl, hk⟩ := fact_origin hes hf
  suffices hall : ∀ f ∈ r.concs σ (freshVec pre.length r.nFresh), FInvE es B f from
    hall _ (List.getElem_mem hc)
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeE es B x :=
    fun q x hq hx => of_inK secE_not_safe secE_lit hes hx (fun n m hn h' => hmsg n m (by omega) h')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) → FInvE es B f :=
    fun q f hq hf => ih q (by omega) (by omega) f hf
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; simp (config := {decide := true}) [FInvE]; done)
  all_goals unfold_rules
  all_goals simp (config := {decide := true}) [FInvE, safeE_pair, safeE_pub]
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, hs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals have hp := hstep.prem
  all_goals unfold_rules at hp
  -- H_fresh: its own fresh value
  · exact .inl (fresh_safeE hstep (i := 0) (by decide) (by decide) (by decide) (by decide) B)
  -- H_receive: a received value
  · obtain ⟨hlt, hIn⟩ := hp
    exact .inl (safeE_pair.1 (hin _ _ hlt hIn)).2
  -- H_send_S: what the human knows, to `A`
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvE] at i0
    exact (to_out (hk_out hes hNTE hSIK hNSR hstep (by unfold_rules) (by unfold_rules)
      (fun D hD => by unfold_rules at hD; exact hD) i0))
  -- H_receive_S: from the secure channel
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvE] at i0
    rcases i0 with h | h
    · exact .inl h
    · exact .inr (.inr h)
  -- H_send_S2, H_send_S3, H_send_S4
  · obtain ⟨⟨hlt0, h0⟩, hlt1, h1⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvE] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvE] at i1
    exact or_and_out
      (to_out (hk_out hes hNTE hSIK hNSR hstep (by unfold_rules) (by unfold_rules)
        (fun D hD => by unfold_rules at hD; exact hD) i0))
      (to_out (hk_out hes hNTE hSIK hNSR hstep (by unfold_rules) (by unfold_rules)
        (fun D hD => by unfold_rules at hD; exact hD) i1))
  · obtain ⟨⟨hlt0, h0⟩, ⟨hlt1, h1⟩, hlt2, h2⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvE] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvE] at i1
    have i2 := hinv _ _ hlt2 h2
    simp (config := {decide := true}) [FInvE] at i2
    exact or_and_out
      (to_out (hk_out hes hNTE hSIK hNSR hstep (by unfold_rules) (by unfold_rules)
        (fun D hD => by unfold_rules at hD; exact hD) i0))
      (or_and_out
        (to_out (hk_out hes hNTE hSIK hNSR hstep (by unfold_rules) (by unfold_rules)
          (fun D hD => by unfold_rules at hD; exact hD) i1))
        (to_out (hk_out hes hNTE hSIK hNSR hstep (by unfold_rules) (by unfold_rules)
          (fun D hD => by unfold_rules at hD; exact hD) i2)))
  · obtain ⟨⟨hlt0, h0⟩, ⟨hlt1, h1⟩, ⟨hlt2, h2⟩, hlt3, h3⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvE] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvE] at i1
    have i2 := hinv _ _ hlt2 h2
    simp (config := {decide := true}) [FInvE] at i2
    have i3 := hinv _ _ hlt3 h3
    simp (config := {decide := true}) [FInvE] at i3
    exact or_and_out
      (to_out (hk_out hes hNTE hSIK hNSR hstep (by unfold_rules) (by unfold_rules)
        (fun D hD => by unfold_rules at hD; exact hD) i0))
      (or_and_out
        (to_out (hk_out hes hNTE hSIK hNSR hstep (by unfold_rules) (by unfold_rules)
          (fun D hD => by unfold_rules at hD; exact hD) i1))
        (or_and_out
          (to_out (hk_out hes hNTE hSIK hNSR hstep (by unfold_rules) (by unfold_rules)
            (fun D hD => by unfold_rules at hD; exact hD) i2))
          (to_out (hk_out hes hNTE hSIK hNSR hstep (by unfold_rules) (by unfold_rules)
            (fun D hD => by unfold_rules at hD; exact hD) i3))))
  -- H_receive_S2, H_receive_S4
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvE, safeE_pair] at i0
    rcases i0 with ⟨h1, h2⟩ | h
    · exact ⟨.inl h1, .inl h2⟩
    · exact ⟨.inr (.inr h), .inr (.inr h)⟩
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvE, safeE_pair] at i0
    rcases i0 with ⟨h1, h2, h3, h4⟩ | h
    · exact ⟨.inl h1, .inl h2, .inl h3, .inl h4⟩
    · exact ⟨.inr (.inr h), .inr (.inr h), .inr (.inr h), .inr (.inr h)⟩
  -- ChanOut_S, ChanIn_S: the premise's invariant
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvE] at i0
    exact i0
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvE] at i0
    exact i0
  -- Setup: public names, and the password of the human
  · and_intros
    all_goals first
      | exact .inl (pub_safeE hstep (by decide) rfl B)
      | exact (setup_pw hes hstep B).elim .inl (fun h => .inr (.inl ⟨h, _, σ ⟨"D", .pub⟩,
          by rw [← h]; exact act_of_step hstep (by unfold_rules), σ ⟨"P", .pub⟩, σ ⟨"S", .pub⟩,
          by rw [← h]; exact act_of_step hstep (by unfold_rules)⟩))
  -- D_4: a public name
  · exact .inl (pub_safeE hstep (by decide) rfl B)
  -- H_5: the password of a setup of the human, for the setup's device
  · obtain ⟨pres, σs, hss, hsteps, hHs, hDs, hpws⟩ := h5_setup hes hstep
    rcases setup_pw hes hsteps B with h | h
    · rw [hpws] at h
      exact .inl ⟨h, pub_safeE hstep (by decide) rfl B⟩
    · have hR := act_of_step hsteps (a := ⟨"Roles", false, [σs ⟨"H", .pub⟩, σs ⟨"D", .pub⟩, σs ⟨"P", .pub⟩,
        σs ⟨"S", .pub⟩]⟩) (by unfold_rules)
      rw [h, hDs] at hR
      exact .inr ⟨_, _, _, hR⟩

/-- **Messages sent before `B` are safe.** -/
theorem msg_safeE {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hNTE : ∀ (b b_1 b_2 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n_1 (LAction.user (⟨"Rule4", false, [pub "Human", pub "noTellEx", b_1,
          b]⟩ : DFact)) →
      ActionAt (build es) n (LAction.user (⟨"Send", false, [pub "Human", b_1, b_2]⟩ : DFact)) →
        ActionAt (build es) n (LAction.user (⟨"To", false, [b]⟩ : DFact)))
    (hSIK : ∀ (b : Bytes) (n : Nat), ActionAt (build es) n (LAction.user (⟨"H", false, [b]⟩ : DFact)) →
      ∃ n_1, ActionAt (build es) n_1 (LAction.user (⟨"Setup", false, [b]⟩ : DFact)) ∧ n_1 < n)
    (hNSR : ∀ (b b_1 b_2 b_3 b_4 b_5 b_6 b_7 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n (LAction.user (⟨"Roles", false, [b, b_2, b_4, b_6]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"Roles", false, [b_1, b_3, b_5, b_7]⟩ : DFact)) →
        ¬b = b_2 ∧ ¬b = b_3 ∧ ¬b = b_4 ∧ ¬b = b_5 ∧ ¬b = b_6 ∧ ¬b = b_7 ∧ ¬b_2 = b_4 ∧ ¬b_2 = b_5 ∧
          ¬b_2 = b_6 ∧ ¬b_2 = b_7 ∧ ¬b_4 = b_6 ∧ ¬b_4 = b_7)
    {B : Nat} : ∀ (n : Nat) (m : Bytes), n < B → es[n]? = some (.net m) → SafeE es B m := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih => ?_
  intro m hn hm
  have hmsg : ∀ n' m', n' < n → es[n']? = some (.net m') → SafeE es B m' :=
    fun n' m' h1 h2 => ih n' h1 m' (by omega) h2
  have hfi := fact_invE hes hNTE hSIK hNSR hmsg
  rcases net_origin hes hm with ⟨pre, s, hpfx, rfl, rfl⟩ | ⟨pre, r, σ, hs, o, ho, hstep, rfl, hpos⟩
  · refine .atom _ (DyLean.bytes_disjoint.app_rnd _ _) ?_
    rintro (⟨pre', σ', hs', h', he⟩ | ⟨pre', σ', hs', h', he | he | ⟨a, he⟩⟩ | ⟨pre', σ', hs', h', -,
        he | he⟩)
    · exact h'.fresh_ne_rand (i := 0) (by decide) hpfx he.symm
    · exact h'.fresh_ne_rand (i := 0) (by decide) hpfx he.symm
    · exact fresh_ne_node he
    · exact fresh_ne_node he
    · exact h'.fresh_ne_rand (i := 0) (by decide) hpfx he.symm
    · exact fresh_ne_node he
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeE es B x :=
    fun q x hq hx => of_inK secE_not_safe secE_lit hes hx (fun n' m' h' h'' => hmsg n' m' (by omega) h'')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) → FInvE es B f :=
    fun q f hq hf => hfi q (by omega) f hf
  suffices hall : ∀ m ∈ r.outs σ (freshVec pre.length r.nFresh), SafeE es B m from
    hall _ (List.getElem_mem ho)
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; done)
  all_goals unfold_rules
  all_goals try simp (config := {decide := true}) [safeE_pair, safeE_pub, safeE_pk]
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, hs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals have hp := hstep.prem
  all_goals unfold_rules at hp
  -- H_send: what the human knows, which is no secret (it logs no `To`)
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvE] at i0
    rcases hk_out hes hNTE hSIK hNSR hstep (Q := fun _ => False) (by unfold_rules) (by unfold_rules)
      (fun D hD => by unfold_rules at hD) i0 with h | ⟨-, -, -, -, hF, -⟩
    · exact ⟨pub_safeE hstep (by decide) rfl B, h⟩
    · exact hF.elim
  -- ChanOut_A: no rule concludes `Out_A`
  · obtain ⟨hlt, h0⟩ := hp
    obtain ⟨pre1, r1, σ1, hs1, c1, hc1, hstep1, hf1, -⟩ := fact_origin hes h0
    have hm1 := hstep1.mem
    rule_cases hm1
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc1; rw [hf1] at hmem)
    all_goals try (unfold_rules at hmem; done)
    all_goals unfold_rules at hmem
  -- D_6: `~rD` under a long-term key, the password under the key `f(<r(~rS), r(~rD)>)`
  · obtain ⟨-, -, -, -, -, -, -, prek, σk, hsk, -, -, hstepk, -, -, -, hsk', -, -, -⟩ := d6_chain hes hstep
    have hfr : (freshVec pre.length (Rule.model sig D_6.deep).nFresh)[0] = freshValue pre.length 32 :=
      hstep.fresh 0 (by decide)
    simp only [appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "aenc") (by decide),
      appN_of_freeSymN sig (f := "senc") (by decide), appN_of_freeSymN sig (f := "r") (by decide),
      appN_of_freeSymN sig (f := "pk") (by decide), appN_of_freeSymN sig (f := "f") (by decide),
      appN_of_freeSymN sig (f := "pw") (by decide)]
    refine ⟨.aenc _ _ ?_ ?_, .senc _ _ ?_ ?_⟩
    · rw [hsk']; exact .inl ⟨prek, σk, hsk, hstepk, rfl⟩
    · exact .inl ⟨pre, σ, _, hstep, by omega, .inl
        (congrArg (fun x => node "aenc" [node "r" [x], node "pk" [σ ⟨"skS", .fresh⟩]]) hfr)⟩
    · exact .inr (.inl ⟨pre, σ, _, hstep, .inr (.inr ⟨_,
        congrArg (fun x => node "f" [node "pair" [node "r" [σ ⟨"rS", .fresh⟩], node "r" [x]]]) hfr⟩)⟩)
    · exact .inl ⟨pre, σ, _, hstep, by omega, .inr
        (congrArg (fun x => node "senc" [node "pair" [node "f" [node "r" [σ ⟨"rS", .fresh⟩]],
          node "pair" [σ ⟨"idH", .pub⟩, node "pw" [σ ⟨"pw", .fresh⟩]]],
          node "f" [node "pair" [node "r" [σ ⟨"rS", .fresh⟩], node "r" [x]]]]) hfr)⟩
  -- S_2: a public name and `r` of its fresh value
  · exact ⟨pub_safeE hstep (by decide) rfl B,
      safeE_r.2 (fresh_safeE hstep (i := 0) (by decide) (by decide) (by decide) (by decide) B)⟩
  -- S_8: under a key that is safe or secret
  · obtain ⟨-, hlt1, hIn⟩ := hp
    have hx := hin _ _ hlt1 hIn
    simp only [appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "aenc") (by decide),
      appN_of_freeSymN sig (f := "senc") (by decide), appN_of_freeSymN sig (f := "r") (by decide),
      appN_of_freeSymN sig (f := "pk") (by decide), appN_of_freeSymN sig (f := "f") (by decide),
      appN_of_freeSymN sig (f := "pw") (by decide)] at hx ⊢
    obtain ⟨ha, hs⟩ := Safe.pair hx
    rcases hs.node_inv rfl with hargs | hf | ⟨-, m', k', he, hk, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
    · have hK := hargs (node "f" [node "pair" [node "r" [σ ⟨"rS", .fresh⟩], node "r" [σ ⟨"rD", .fresh⟩]]])
        (by simp)
      rcases ha.node_inv rfl with hargs' | hf | ⟨hf, -⟩ | ⟨-, m'', k'', he', -, hP⟩ | ⟨hf, -⟩
      · exact Safe.node2 _ (.app _ _ (by simpa using hargs' (node "r" [σ ⟨"rD", .fresh⟩]) (by simp))) hK
      · simp at hf
      · simp at hf
      · simp only [List.cons.injEq, and_true] at he'
        obtain ⟨rfl, -⟩ := he'
        rcases hP with ⟨pre6, σ6, hs6, hstep6, -, hb | hb⟩ | ⟨x, k, hb⟩
        · simp only [node_eq_node, List.cons.injEq, and_true, true_and] at hb
          refine absurd hK (secE_not_safe _ (.inr (.inl ⟨pre6, σ6, hs6, hstep6,
            .inr (.inr ⟨node "r" [σ ⟨"rS", .fresh⟩], ?_⟩)⟩)))
          rw [hb.1]
        · simp [node_eq_node] at hb
        · simp [node_eq_node] at hb
      · simp at hf
    · simp at hf
    · simp only [List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .senc _ _ hk (.inr ⟨_, _, rfl⟩)
    all_goals simp at hf
  -- H_1: a public name
  · exact pub_safeE hstep (by decide) rfl B

/-! ### The password in a device's encryption came from `'Human'` -/

/-- **A `D_6` step that received a password of `'Human'` received it from an earlier `H_send_S2`
    step of `'Human'` for the device**: `'Human'` logged `H('Human')`, `Send('Human', 'pw', pw)` and
    `To(D)` there. Only `H_send_S2` and `H_5` send a pair of labels on the secure channel, and
    `H_5` logs `H_role` (`only_fallible_humansRB`). -/
theorem d6_hs {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hRB : ∀ (x x_1 : Bytes) (x_2 : Nat), ¬ActionAt (build es) x_2 (LAction.user (⟨"H_role", false, [x,
    x_1]⟩ : DFact)))
    (hNTE : ∀ (b b_1 b_2 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n_1 (LAction.user (⟨"Rule4", false, [pub "Human", pub "noTellEx", b_1,
          b]⟩ : DFact)) →
      ActionAt (build es) n (LAction.user (⟨"Send", false, [pub "Human", b_1, b_2]⟩ : DFact)) →
        ActionAt (build es) n (LAction.user (⟨"To", false, [b]⟩ : DFact)))
    (hSIK : ∀ (b : Bytes) (n : Nat), ActionAt (build es) n (LAction.user (⟨"H", false, [b]⟩ : DFact)) →
      ∃ n_1, ActionAt (build es) n_1 (LAction.user (⟨"Setup", false, [b]⟩ : DFact)) ∧ n_1 < n)
    (hNSR : ∀ (b b_1 b_2 b_3 b_4 b_5 b_6 b_7 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n (LAction.user (⟨"Roles", false, [b, b_2, b_4, b_6]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"Roles", false, [b_1, b_3, b_5, b_7]⟩ : DFact)) →
        ¬b = b_2 ∧ ¬b = b_3 ∧ ¬b = b_4 ∧ ¬b = b_5 ∧ ¬b = b_6 ∧ ¬b = b_7 ∧ ¬b_2 = b_4 ∧ ¬b_2 = b_5 ∧
          ¬b_2 = b_6 ∧ ¬b_2 = b_7 ∧ ¬b_4 = b_6 ∧ ¬b_4 = b_7)
    {pre : List (Entry DFact DFact)} {σ : (Rule.model sig D_6.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig D_6.deep) σ hs)
    (hsec : SecE es (appN sig "pw" [σ ⟨"pw", .fresh⟩])) :
    ∃ j, j < pre.length ∧ σ ⟨"H", .pub⟩ = pub "Human" ∧
      ActionAt (build es) j (LAction.user (⟨"H", false, [pub "Human"]⟩ : DFact)) ∧
      ActionAt (build es) j
        (LAction.user (⟨"Send", false, [pub "Human", pub "pw", appN sig "pw" [σ ⟨"pw", .fresh⟩]]⟩ : DFact)) ∧
      ActionAt (build es) j (LAction.user (⟨"To", false, [σ ⟨"D", .pub⟩]⟩ : DFact)) := by
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g0, g1, rfl⟩ : ∃ g0 g1, hs = [g0, g1] := by
    match hs, hlen with | [g0, g1], _ => exact ⟨g0, g1, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨-, hlt1, hInS⟩ := hp
  obtain ⟨gA, hgA, hOutS⟩ := in_s_out_s hes hInS
  obtain ⟨preC, rC, σC, hsC, cC, hcC, hstepC, hfC, hkC⟩ := fact_origin hes hOutS
  have hmC := hstepC.mem
  rule_cases hmC
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hcC; rw [hfC] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  · -- H_send_S: its label is a public name, no pair
    obtain ⟨-, -, hx1, -⟩ := hmem
    have h := pub_of_step hstepC (v := ⟨"x.1", .pub⟩) (by decide) rfl
    rw [← hx1, appN_of_freeSymN sig (f := "pair") (by decide)] at h
    simp [isPub, DyLean.bytes_disjoint.lit_node] at h
  · -- H_send_S2: by `'Human'`, as the password is a secret
    obtain ⟨hHC, hAC, ⟨hx1, -⟩, hx2, -⟩ := hmem
    have hlenC := hstepC.checks.1
    unfold_rules at hlenC
    obtain ⟨gC0, gC1, rfl⟩ : ∃ gC0 gC1, hsC = [gC0, gC1] := by
      match hsC, hlenC with | [gC0, gC1], _ => exact ⟨gC0, gC1, rfl⟩
    have hpC := hstepC.prem
    unfold_rules at hpC
    obtain ⟨⟨hltC0, hHK⟩, -⟩ := hpC
    have hfi := fact_invE hes hNTE hSIK hNSR (B := pre.length) (N := pre.length)
      (fun n m hn h => msg_safeE hes hNTE hSIK hNSR n m hn h)
    have i0 := hfi _ (by omega) _ hHK
    simp (config := {decide := true}) [FInvE] at i0
    have hHa := act_of_step hstepC (a := ⟨"H", false, [σC ⟨"H", .pub⟩]⟩) (by unfold_rules)
    rcases i0 with hs | ⟨hHum, -, -⟩ | ⟨n, P, S, hR⟩
    · rw [← hx2] at hs
      exact absurd hs (secE_not_safe _ hsec)
    · have hS := act_of_step hstepC
        (a := ⟨"Send", false, [σC ⟨"H", .pub⟩, σC ⟨"x.1", .pub⟩, σC ⟨"x.2", .msg⟩]⟩) (by unfold_rules)
      have hT := act_of_step hstepC (a := ⟨"To", false, [σC ⟨"A", .pub⟩]⟩) (by unfold_rules)
      rw [hHum, ← hx1, ← hx2] at hS
      rw [hHum] at hHa
      rw [← hAC] at hT
      have h0 : (Rule.model sig H_send_S2.deep).nFresh = 0 := by decide
      exact ⟨_, by omega, hHC.trans hHum, hHa, hS, hT⟩
    · exact (not_H_dev hes hSIK hNSR hHa hR).elim
  -- H_5: excluded
  exact (hRB _ _ _ (act_of_step hstepC (a := ⟨"H_role", false, [σC ⟨"H", .pub⟩, pub "5"]⟩)
    (by unfold_rules))).elim

/-! ### The server's commitment comes from the device's encryption -/

/-- **The server's input in an `S_8` step for `'Human'` is a `D_6` step's encryption**, sent
    before the input, of a device of `'Human'` that received the password from `'Human'`. The
    encryption is sent after the `D_6` step's event. -/
theorem s8_d6 {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hRB : ∀ (x x_1 : Bytes) (x_2 : Nat), ¬ActionAt (build es) x_2 (LAction.user (⟨"H_role", false, [x,
    x_1]⟩ : DFact)))
    (hNTE : ∀ (b b_1 b_2 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n_1 (LAction.user (⟨"Rule4", false, [pub "Human", pub "noTellEx", b_1,
          b]⟩ : DFact)) →
      ActionAt (build es) n (LAction.user (⟨"Send", false, [pub "Human", b_1, b_2]⟩ : DFact)) →
        ActionAt (build es) n (LAction.user (⟨"To", false, [b]⟩ : DFact)))
    (hSIK : ∀ (b : Bytes) (n : Nat), ActionAt (build es) n (LAction.user (⟨"H", false, [b]⟩ : DFact)) →
      ∃ n_1, ActionAt (build es) n_1 (LAction.user (⟨"Setup", false, [b]⟩ : DFact)) ∧ n_1 < n)
    (hNSR : ∀ (b b_1 b_2 b_3 b_4 b_5 b_6 b_7 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n (LAction.user (⟨"Roles", false, [b, b_2, b_4, b_6]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"Roles", false, [b_1, b_3, b_5, b_7]⟩ : DFact)) →
        ¬b = b_2 ∧ ¬b = b_3 ∧ ¬b = b_4 ∧ ¬b = b_5 ∧ ¬b = b_6 ∧ ¬b = b_7 ∧ ¬b_2 = b_4 ∧ ¬b_2 = b_5 ∧
          ¬b_2 = b_6 ∧ ¬b_2 = b_7 ∧ ¬b_4 = b_6 ∧ ¬b_4 = b_7)
    {pre8 : List (Entry DFact DFact)} {σ8 : (Rule.model sig S_8.deep).Vars} {hs8 : List Nat}
    (hstep8 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre8 (Rule.model sig S_8.deep) σ8 hs8)
    (hHum : σ8 ⟨"H", .pub⟩ = pub "Human") :
    ∃ (pre6 : List (Entry DFact DFact)) (σ6 : (Rule.model sig D_6.deep).Vars) (hs6 : List Nat),
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pre6 (Rule.model sig D_6.deep) σ6 hs6 ∧
      pre6.length + 1 < pre8.length ∧
      σ6 ⟨"rS", .fresh⟩ = σ8 ⟨"rS", .fresh⟩ ∧ freshValue pre6.length 32 = σ8 ⟨"rD", .fresh⟩ ∧
      σ6 ⟨"H", .pub⟩ = pub "Human" ∧ σ6 ⟨"pw", .fresh⟩ = σ8 ⟨"pw", .fresh⟩ := by
  have hlen8 := hstep8.checks.1
  unfold_rules at hlen8
  obtain ⟨g8_0, g8_1, rfl⟩ : ∃ g8_0 g8_1, hs8 = [g8_0, g8_1] := by
    match hs8, hlen8 with | [g8_0, g8_1], _ => exact ⟨g8_0, g8_1, rfl⟩
  have hp8 := hstep8.prem
  unfold_rules at hp8
  obtain ⟨-, hlt8, hIn8⟩ := hp8
  obtain ⟨-, -, -, pres, σs, hss, -, hsteps, -, -, -, hHs, hpws⟩ := s8_chain hes hstep8
  have hsec : SecE es (appN sig "pw" [σ8 ⟨"pw", .fresh⟩]) := by
    rw [← hpws]; exact setup_pw_sec hes hsteps (hHs.trans hHum)
  have hx := of_inK (Sec := SecE es) (Prot := ProtE es g8_1) secE_not_safe secE_lit hes hIn8
    (fun n m hn h => msg_safeE hes hNTE hSIK hNSR n m hn h)
  simp only [appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "aenc") (by decide),
    appN_of_freeSymN sig (f := "senc") (by decide), appN_of_freeSymN sig (f := "r") (by decide),
    appN_of_freeSymN sig (f := "pk") (by decide), appN_of_freeSymN sig (f := "f") (by decide),
    appN_of_freeSymN sig (f := "pw") (by decide)] at hx hsec
  obtain ⟨-, hs⟩ := Safe.pair hx
  rcases hs.node_inv rfl with hargs | hf | ⟨-, m', k', he, -, hP⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · -- the password would be safe
    have h1 := hargs (node "pair" [node "f" [node "r" [σ8 ⟨"rS", .fresh⟩]],
      node "pair" [σ8 ⟨"idH", .pub⟩, node "pw" [σ8 ⟨"pw", .fresh⟩]]]) (by simp)
    exact absurd (Safe.pair (Safe.pair h1).2).2 (secE_not_safe _ hsec)
  · simp at hf
  · simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases hP with ⟨pre6, σ6, hs6, hstep6, hlt6, hb | hb⟩ | ⟨x, k, hb⟩
    · simp [node_eq_node] at hb
    · simp only [node_eq_node, List.cons.injEq, and_true, true_and] at hb
      obtain ⟨⟨hrS, -, hpw⟩, -, hrD⟩ := hb
      have hsec6 : SecE es (appN sig "pw" [σ6 ⟨"pw", .fresh⟩]) := by
        rw [appN_of_freeSymN sig (f := "pw") (by decide), ← hpw]; exact hsec
      obtain ⟨-, -, hH6, -⟩ := d6_hs hes hRB hNTE hSIK hNSR hstep6 hsec6
      exact ⟨pre6, σ6, hs6, hstep6, by omega, hrS.symm, hrD.symm, hH6, hpw.symm⟩
    · simp [node_eq_node] at hb
  all_goals simp at hf

/-- **`weak_data_agreement_S_claims_wrt_D`** of the derived DyLean model. -/
theorem weak_data_agreement_S_claims_wrt_D_model : DyLean.Holds weak_data_agreement_S_claims_wrt_D.deep := by
  simp only [DyLean.Holds, DSL.Holds, weak_data_agreement_S_claims_wrt_D.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hRB, -, hNTE, -, -, -, hSIK, -, hNSR, -, -, -⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, only_fallible_humansRB.deep, noTellEx.deep,
    setup_for_IK.deep, notSameRole.deep, updTime, updEnv, Term.ev] at hRB hNTE hSIK hNSR
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, Term.evs, DyLean.theoryData]
  intro S D k i hact
  -- `CommitS(S, D, <'Human', k>)` is logged by `S_8`
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  obtain ⟨pre8, r8, σ8, hs8, hstep8, -, rfl, hact8⟩ := user_action_origin hes hri ha
  have hm8 := hstep8.mem
  rule_cases hm8
  all_goals try (unfold_rules at hact8; done)
  unfold_rules at hact8
  obtain ⟨-, -, hpair⟩ := hact8
  obtain ⟨hH8, hk8⟩ := pair_inj hpair
  -- the device's encryption, of a device of `'Human'`, logs `RunningD` for the key
  obtain ⟨pre6, σ6, hs6, hstep6, -, hrS6, hrD6, hH6, -⟩ := s8_d6 hes hRB hNTE hSIK hNSR hstep8 hH8.symm
  have hR := act_of_step hstep6 (a := ⟨"RunningD", false, [σ6 ⟨"D", .pub⟩, σ6 ⟨"S", .pub⟩,
    appN sig "pair" [σ6 ⟨"H", .pub⟩, appN sig "f" [appN sig "pair" [appN sig "r" [σ6 ⟨"rS", .fresh⟩],
      appN sig "r" [(freshVec pre6.length (Rule.model sig D_6.deep).nFresh)[0]'(by decide)]]]]]⟩)
    (by unfold_rules <;> rfl)
  rw [hstep6.fresh 0 (by decide), hH6, hrS6] at hR
  rw [hk8, ← hrD6]
  exact ⟨_, _, _, hR⟩

/-- **`weak_data_agreement_S_claims_wrt_D`**: the model's proof, carried over by `semantics_iff`. -/
theorem weak_data_agreement_S_claims_wrt_D_proof : weak_data_agreement_S_claims_wrt_D :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 weak_data_agreement_S_claims_wrt_D_model

/-! ### A fresh value is not known before its step

  Tamarin creates a fresh value before any rule uses it. In the model: no fact stored and no
  message sent before the index `p` of a fresh value carries it. A value "carries" the fresh value
  at `p` if it is not safe for the secret `freshValue p 32`, with no protected encryptions. -/

/-- Values that do not carry the fresh value at `p`. -/
abbrev SafeY (p : Nat) : Bytes → Prop := Safe (fun b => b = freshValue p 32) (fun _ => False)

theorem secY_not_safe {p : Nat} : ∀ b, b = freshValue p 32 → ¬ SafeY p b := by
  rintro b rfl
  exact not_safe_atom (DyLean.bytes_disjoint.app_rnd _ _) rfl

theorem secY_lit {p : Nat} (l : ByteArray) : ¬ Literal.literalToBytes l = freshValue p 32 := by
  intro h
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
  simp [Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_rnd] at this

theorem safeY_free {p : Nat} {f : String} {args : List Bytes} (hfree : freeSymN sig f = true)
    (hf : f ≠ "h" ∧ f ≠ "pk" ∧ f ≠ "sign" ∧ f ≠ "revealSign") :
    SafeY p (appN sig f args) ↔ ∀ a ∈ args, SafeY p a := by
  rw [appN_of_freeSymN sig hfree]
  refine ⟨fun h => ?_, fun h => .app _ _ h⟩
  rcases h.node_inv rfl with hargs | hh | ⟨-, -, -, -, -, h⟩ | ⟨-, -, -, -, -, h⟩ | ⟨hr, -⟩
  · exact hargs
  · rcases hh with rfl | rfl | rfl <;> simp at hf
  · exact h.elim
  · exact h.elim
  · subst hr; simp at hf

@[simp] theorem safeY_pair {p : Nat} {a b : Bytes} : SafeY p (appN sig "pair" [a,
    b]) ↔ SafeY p a ∧ SafeY p b := by
  rw [safeY_free (by decide) (by decide)]; simp

@[simp] theorem safeY_senc {p : Nat} {a b : Bytes} : SafeY p (appN sig "senc" [a,
    b]) ↔ SafeY p a ∧ SafeY p b := by
  rw [safeY_free (by decide) (by decide)]; simp

@[simp] theorem safeY_aenc {p : Nat} {a b : Bytes} : SafeY p (appN sig "aenc" [a,
    b]) ↔ SafeY p a ∧ SafeY p b := by
  rw [safeY_free (by decide) (by decide)]; simp

@[simp] theorem safeY_f {p : Nat} {a : Bytes} : SafeY p (appN sig "f" [a]) ↔ SafeY p a := by
  rw [safeY_free (by decide) (by decide)]; simp

@[simp] theorem safeY_r {p : Nat} {a : Bytes} : SafeY p (appN sig "r" [a]) ↔ SafeY p a := by
  rw [safeY_free (by decide) (by decide)]; simp

@[simp] theorem safeY_pw {p : Nat} {a : Bytes} : SafeY p (appN sig "pw" [a]) ↔ SafeY p a := by
  rw [safeY_free (by decide) (by decide)]; simp

@[simp] theorem safeY_pk {p : Nat} {a : Bytes} : SafeY p (appN sig "pk" [a]) ↔ True := by
  rw [appN_of_freeSymN sig (f := "pk") (by decide)]
  exact ⟨fun _ => trivial, fun _ => .hidden _ _ (by simp)⟩

@[simp] theorem safeY_pub {p : Nat} (s : String) : SafeY p (pub s) ↔ True :=
  ⟨fun _ => trivial, fun _ => .atom _ (DyLean.bytes_disjoint.app_lit _) (secY_lit _)⟩

/-- The value of a public variable of a step does not carry a fresh value. -/
theorem pub_safeY {es pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hpub : v.sort = .pub) (p : Nat) : SafeY p (σ v) := by
  have h := pub_of_step hstep hv hpub
  refine .atom _ ?_ ?_
  · cases hv' : (σ v).view? AppF with
    | none => rfl
    | some x => rw [eq_node_of_view hv'] at h; simp [isPub, DyLean.bytes_disjoint.lit_node] at h
  · intro he; rw [he] at h; simp [isPub, DyLean.bytes_disjoint.lit_rnd] at h

/-- A fresh value of a step does not carry another fresh value. -/
theorem fresh_safeY {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {i : Nat}
    (hi : i < r.nFresh) {p : Nat}
    (hp : pre.length + i ≠ p) : SafeY p ((freshVec pre.length r.nFresh)[i]) := by
  rw [hstep.fresh i hi]
  exact .atom _ (DyLean.bytes_disjoint.app_rnd _ _) (fun he => hp (freshValue_inj₂ he).1)

/-- A stored fact that does not carry the fresh value at `p`. -/
def StY (p : Nat) : LFact DFact → Prop
  | .In x => SafeY p x
  | .user f => ∀ a ∈ f.args, SafeY p a

/-- The premises of a step carry no fresh value that the facts before it do not carry. -/
theorem prem_Y {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {p : Nat}
    (hst : ∀ q sf, q < pre.length → es[q]? = some (.st sf) → StY p sf) :
    ∀ q ∈ (r.prems σ (freshVec pre.length r.nFresh)).zip hs, StY p q.1.fact :=
  fun q hq => let ⟨hlt, he⟩ := hstep.prem q hq; hst _ _ hlt he

/-- The facts before `N` carry no fresh value at `p ≥ N`, while the messages before `N` do not. -/
theorem fact_invY {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {p N : Nat} (hN : N ≤ p)
    (hmsg : ∀ n m, n < N → es[n]? = some (.net m) → SafeY p m) :
    ∀ g, g < N → ∀ sf, es[g]? = some (.st sf) → StY p sf := by
  intro g
  induction g using Nat.strongRecOn with
  | _ g ih => ?_
  intro hg sf hf
  cases sf with
  | In x => exact of_inK secY_not_safe secY_lit hes hf (fun n m hn h => hmsg n m (by omega) h)
  | user f =>
  obtain ⟨pre, r, σ, hs, c, hc, hstep, rfl, hk⟩ := fact_origin hes hf
  have hpy := prem_Y hstep (p := p) (fun q sf hq he => ih q (by omega) (by omega) sf he)
  suffices hall : ∀ f ∈ r.concs σ (freshVec pre.length r.nFresh), ∀ a ∈ f.args, SafeY p a from
    hall _ (List.getElem_mem hc)
  have hm := hstep.mem
  rule_cases hm
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, hs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals unfold_rules at hpy ⊢
  all_goals try simp only [StY, safeY_pair, safeY_senc, safeY_f, safeY_r, safeY_pw, safeY_pk, safeY_pub,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and] at hpy ⊢
  all_goals repeat (cases ‹_ ∧ _›)
  all_goals and_intros
  all_goals first
    | assumption
    | exact pub_safeY hstep (by decide) rfl p
    | exact fresh_safeY hstep (i := 0) (by decide) (by omega)

/-- **No message before the index `p` of a fresh value carries it.** -/
theorem msg_safeY {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {p : Nat} :
    ∀ n m, n < p → es[n]? = some (.net m) → SafeY p m := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih => ?_
  intro m hn hm
  have hmsg : ∀ n' m', n' < n → es[n']? = some (.net m') → SafeY p m' :=
    fun n' m' h1 h2 => ih n' h1 m' (by omega) h2
  have hfi := fact_invY hes (N := n) (by omega) hmsg
  rcases net_origin hes hm with ⟨pre, s, hpfx, rfl, rfl⟩ | ⟨pre, r, σ, hs, o, ho, hstep, rfl, hpos⟩
  · refine .atom _ (DyLean.bytes_disjoint.app_rnd _ _) (fun he => ?_)
    have := (freshValue_inj₂ he).1
    omega
  have hpy := prem_Y hstep (p := p) (fun q sf hq he => hfi q (by omega) sf he)
  suffices hall : ∀ m ∈ r.outs σ (freshVec pre.length r.nFresh), SafeY p m from hall _ (List.getElem_mem ho)
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; done)
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, hs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals unfold_rules at hpy ⊢
  all_goals try simp only [StY, safeY_pair, safeY_senc, safeY_aenc, safeY_f, safeY_r, safeY_pw, safeY_pk,
      safeY_pub,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and] at hpy ⊢
  all_goals repeat (cases ‹_ ∧ _›)
  all_goals and_intros
  all_goals first
    | assumption
    | exact pub_safeY hstep (by decide) rfl p
    | exact fresh_safeY hstep (i := 0) (by decide) (by omega)

/-- **A fresh value is received only after its step**: an input that carries the fresh value at
    `p` is after `p`. -/
theorem in_after_fresh {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {p q : Nat} {x : Bytes}
    (hq : es[q]? = some (.st (.In x))) (hx : ¬ SafeY p x) : p < q := by
  rcases Nat.lt_or_ge p q with h | h
  · exact h
  · exact (hx (of_inK secY_not_safe secY_lit hes hq (fun n m hn h' => msg_safeY hes n m (by omega) h'))).elim

/-! ### The order of the steps -/

/-- **The device received the server's `r(~rS)` after the server's `S_2` step**: the `D_4` step
    behind a `D_6` step is after the `S_2` step behind an `S_8` step, if the `D_6` step's `~rS` is
    the `S_8` step's. -/
theorem s2_before_d4 {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {pre8 : List (Entry DFact DFact)} {σ8 : (Rule.model sig S_8.deep).Vars} {hs8 : List Nat}
    (hstep8 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre8 (Rule.model sig S_8.deep) σ8 hs8)
    {pre6 : List (Entry DFact DFact)} {σ6 : (Rule.model sig D_6.deep).Vars} {hs6 : List Nat}
    (hstep6 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre6 (Rule.model sig D_6.deep) σ6 hs6)
    (hrS : σ6 ⟨"rS", .fresh⟩ = σ8 ⟨"rS", .fresh⟩) :
    ∃ (pre2 : List (Entry DFact DFact)) (σ2 : (Rule.model sig S_2.deep).Vars) (hs2 : List Nat)
      (pre4 : List (Entry DFact DFact)) (σ4 : (Rule.model sig D_4.deep).Vars) (hs4 : List Nat)
      (pres : List (Entry DFact DFact)) (σs : (Rule.model sig Setup.deep).Vars) (hss : List Nat),
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pre2 (Rule.model sig S_2.deep) σ2 hs2 ∧
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pre4 (Rule.model sig D_4.deep) σ4 hs4 ∧
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pres (Rule.model sig Setup.deep) σs hss ∧
      σ2 ⟨"S", .pub⟩ = σ8 ⟨"S", .pub⟩ ∧ σ4 ⟨"D", .pub⟩ = σ6 ⟨"D", .pub⟩ ∧
      σs ⟨"H", .pub⟩ = σ6 ⟨"H", .pub⟩ ∧ σs ⟨"D", .pub⟩ = σ6 ⟨"D", .pub⟩ ∧
      pre2.length + 1 < pre4.length ∧ pre4.length < pre6.length := by
  obtain ⟨pre2, σ2, hs2, -, -, -, hstep2, -, hS2, hrS2, -, -, -⟩ := s8_chain hes hstep8
  obtain ⟨pre4, σ4, hs4, q4, pres, σs, hss, -, -, -, hstep4, hsteps, -, hD4, hHs, hDs, -, hq4, hlt4, hIn4⟩ :=
    d6_chain hes hstep6
  have hord : pre2.length < q4 := in_after_fresh hes hIn4 (by
    rw [safeY_pair, safeY_r, hrS, hrS2]
    exact fun h => secY_not_safe _ rfl h.2)
  -- the `D_4` step reads its input at `q4`, which is no entry of the `S_2` step
  have hne : q4 ≠ pre2.length + 1 := by
    intro he
    have hev := hstep2.event
    have h1 : (Rule.model sig S_2.deep).nFresh = 1 := by decide
    rw [h1, ← he, hIn4] at hev
    cases hev
  exact ⟨pre2, σ2, hs2, pre4, σ4, hs4, pres, σs, hss, hstep2, hstep4, hsteps, hS2, hD4, hHs, hDs, by omega,
      hlt4⟩

/-- **`device_authentication`** of the derived DyLean model. -/
theorem device_authentication_model : DyLean.Holds device_authentication.deep := by
  simp only [DyLean.Holds, DSL.Holds, device_authentication.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hRB, -, hNTE, -, -, -, hSIK, -, hNSR, -, -, -⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, only_fallible_humansRB.deep, noTellEx.deep,
    setup_for_IK.deep, notSameRole.deep, updTime, updEnv, Term.ev] at hRB hNTE hSIK hNSR
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, DyLean.theoryData]
  intro S n hact
  -- `CommitCA(S, 'Human')` is logged by `S_8`
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  obtain ⟨pre8, r8, σ8, hs8, hstep8, hpos8, rfl, hact8⟩ := user_action_origin hes hri ha
  have hm8 := hstep8.mem
  rule_cases hm8
  all_goals try (unfold_rules at hact8; done)
  unfold_rules at hact8
  obtain ⟨hS8, hH8⟩ := hact8
  -- the device's encryption, of a device of `'Human'`, after the server's `S_2` step
  obtain ⟨pre6, σ6, hs6, hstep6, hlt6, hrS6, -, hH6, -⟩ := s8_d6 hes hRB hNTE hSIK hNSR hstep8 hH8.symm
  obtain ⟨pre2, σ2, hs2, pre4, -, -, pres, σs, hss, hstep2, -, hsteps, hS2, -, hHs, hDs, hlt2, hlt4⟩ :=
    s2_before_d4 hes hstep8 hstep6 hrS6
  have hSs := act_of_step hstep2 (a := ⟨"Sstart", false, [σ2 ⟨"S", .pub⟩]⟩) (by unfold_rules)
  have hD := act_of_step hstep6 (a := ⟨"D", false, [σ6 ⟨"D", .pub⟩]⟩) (by unfold_rules)
  have hDev := act_of_step hsteps (a := ⟨"Device", false, [σs ⟨"H", .pub⟩, σs ⟨"D", .pub⟩]⟩) (by unfold_rules)
  rw [hS2, ← hS8] at hSs
  rw [hHs, hH6, hDs] at hDev
  have h2 : (Rule.model sig S_2.deep).nFresh = 1 := by decide
  have h6 : (Rule.model sig D_6.deep).nFresh = 1 := by decide
  have h8 : (Rule.model sig S_8.deep).nFresh = 0 := by decide
  exact ⟨σ6 ⟨"D", .pub⟩, pre2.length + (Rule.model sig S_2.deep).nFresh, hSs,
    pre6.length + (Rule.model sig D_6.deep).nFresh, hD, by omega, by omega,
    pres.length + (Rule.model sig Setup.deep).nFresh, hDev⟩

/-- **`device_authentication`**: the model's proof, carried over by `semantics_iff`. -/
theorem device_authentication_proof : device_authentication :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 device_authentication_model

/-- **`entity_authentication`** of the derived DyLean model: the `H_send_S2` step of `'Human'` that
    sent the password, with `H('Human')`, is between the server's `S_2` and `S_8` steps. The device
    processes the password right away (`DeviceImmediateProcessing`), so its `D_4` step, after the
    `S_2` step, is before the `H_send_S2` step. -/
theorem entity_authentication_model : DyLean.Holds entity_authentication.deep := by
  simp only [DyLean.Holds, DSL.Holds, entity_authentication.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hRB, -, hNTE, -, -, -, hSIK, -, hNSR, -, hDIP, -⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, only_fallible_humansRB.deep, noTellEx.deep,
    setup_for_IK.deep, notSameRole.deep, DeviceImmediateProcessing.deep, updTime, updEnv, Term.ev]
    at hRB hNTE hSIK hNSR hDIP
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, DyLean.theoryData]
  intro S m n hact
  -- `Commit(S, 'Human', m)` is logged by `S_8`
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  obtain ⟨pre8, r8, σ8, hs8, hstep8, hpos8, rfl, hact8⟩ := user_action_origin hes hri ha
  have hm8 := hstep8.mem
  rule_cases hm8
  all_goals try (unfold_rules at hact8; done)
  unfold_rules at hact8
  obtain ⟨hS8, hH8, -⟩ := hact8
  -- the device's encryption, of a device of `'Human'` that received the password from `'Human'`
  obtain ⟨pre6, σ6, hs6, hstep6, hlt6, hrS6, -, hH6, hpw6⟩ := s8_d6 hes hRB hNTE hSIK hNSR hstep8 hH8.symm
  obtain ⟨-, -, -, pres8, σs8, hss8, -, hsteps8, -, -, -, hHs8, hpws8⟩ := s8_chain hes hstep8
  have hsec6 : SecE es (appN sig "pw" [σ6 ⟨"pw", .fresh⟩]) := by
    rw [hpw6, ← hpws8]; exact setup_pw_sec hes hsteps8 (hHs8.trans hH8.symm)
  obtain ⟨j, hj, -, hHj, hSend, hTo⟩ := d6_hs hes hRB hNTE hSIK hNSR hstep6 hsec6
  obtain ⟨pre2, σ2, hs2, pre4, σ4, hs4, pres, σs, hss, hstep2, hstep4, -, hS2, hD4, -, -, hlt2, hlt4⟩ :=
    s2_before_d4 hes hstep8 hstep6 hrS6
  -- the `D_4` step of the device is not between the `H_send_S2` and `D_6` steps
  have hDfrom := act_of_step hstep6 (a := ⟨"DfromHx", false, [σ6 ⟨"D", .pub⟩, σ6 ⟨"H", .pub⟩, pub "pw",
    appN sig "pw" [σ6 ⟨"pw", .fresh⟩]]⟩) (by unfold_rules)
  have hD := act_of_step hstep4 (a := ⟨"D", false, [σ4 ⟨"D", .pub⟩]⟩) (by unfold_rules)
  rw [hH6] at hDfrom
  rw [hD4] at hD
  have h2 : (Rule.model sig S_2.deep).nFresh = 1 := by decide
  have h4 : (Rule.model sig D_4.deep).nFresh = 0 := by decide
  have h6 : (Rule.model sig D_6.deep).nFresh = 1 := by decide
  have h8 : (Rule.model sig S_8.deep).nFresh = 0 := by decide
  have hle : pre4.length ≤ j := by
    rcases Nat.lt_or_ge j pre4.length with h | h
    · have := hDIP _ _ _ _ _ _ hSend hTo hDfrom _ hD (by omega)
      omega
    · exact h
  have hSs := act_of_step hstep2 (a := ⟨"Sstart", false, [σ2 ⟨"S", .pub⟩]⟩) (by unfold_rules)
  rw [hS2, ← hS8] at hSs
  exact .inl ⟨pre2.length + (Rule.model sig S_2.deep).nFresh, hSs, j, hHj, by omega, by omega⟩

/-- **`entity_authentication`**: the model's proof, carried over by `semantics_iff`. -/
theorem entity_authentication_proof : entity_authentication :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 entity_authentication_model

end MPAuth_EA_ruleBased
