/- Proofs about `aletheaD_vot_HE_ShHh.spthy` read with `-D=infallible`
(`examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh+infallible.spthy`,
design decision D414).

The flag `infallible` adds only restrictions: the configuration has the rules and the signature of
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
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Variants.infallible.Theory
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.ThAletheaDVotHEShHhBallotProofs
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.ThAletheaDVotHEShHhTallProofs
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.ThAletheaDVotHEShHhProofs
import Tamarin.Proofs.Restrictions
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.Secrecy

namespace aletheaD_vot_HE_ShHh_infallible

/-- **`EligVerif`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhBallotProofs.lean`). -/
theorem EligVerif_of_file : EligVerif :=
  aletheaD_vot_HE_ShHh.EligVerif.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`Tall_As_Rec_D`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhTallProofs.lean`). -/
theorem Tall_As_Rec_D_of_file : Tall_As_Rec_D :=
  aletheaD_vot_HE_ShHh.Tall_As_Rec_D.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`ballotsFromVoters_HE`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhBallotProofs.lean`). -/
theorem ballotsFromVoters_HE_of_file : ballotsFromVoters_HE :=
  aletheaD_vot_HE_ShHh.ballotsFromVoters_HE.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce1`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhProofs.lean`). -/
theorem onlyonce1_of_file : onlyonce1 :=
  aletheaD_vot_HE_ShHh.onlyonce1.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce2`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhProofs.lean`). -/
theorem onlyonce2_of_file : onlyonce2 :=
  aletheaD_vot_HE_ShHh.onlyonce2.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce3`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhProofs.lean`). -/
theorem onlyonce3_of_file : onlyonce3 :=
  aletheaD_vot_HE_ShHh.onlyonce3.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce4`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhProofs.lean`). -/
theorem onlyonce4_of_file : onlyonce4 :=
  aletheaD_vot_HE_ShHh.onlyonce4.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce5`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhProofs.lean`). -/
theorem onlyonce5_of_file : onlyonce5 :=
  aletheaD_vot_HE_ShHh.onlyonce5.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce6`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhProofs.lean`). -/
theorem onlyonce6_of_file : onlyonce6 :=
  aletheaD_vot_HE_ShHh.onlyonce6.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce7`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhProofs.lean`). -/
theorem onlyonce7_of_file : onlyonce7 :=
  aletheaD_vot_HE_ShHh.onlyonce7.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`secretSskD`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhBallotProofs.lean`). -/
theorem secretSskD_of_file : secretSskD :=
  aletheaD_vot_HE_ShHh.secretSskD.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end aletheaD_vot_HE_ShHh_infallible

#tamarin_dylean aletheaD_vot_HE_ShHh_infallible.deep as aletheaD_vot_HE_ShHh_infallible.DyLean

namespace aletheaD_vot_HE_ShHh_infallible.DyLean
#tamarin_model_correspondence
end aletheaD_vot_HE_ShHh_infallible.DyLean

namespace aletheaD_vot_HE_ShHh_infallible
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- The rules' data, unfolded: premises, actions and conclusions of an instance as `DFact`s. -/
syntax "unfold_rules" (Lean.Parser.Tactic.location)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| unfold_rules $[$loc]?) => `(tactic| simp (config := {decide := true}) [Rule.model,
      H_Fresh.deep, H_Send_I.deep, H_Receive_I.deep, H_Send_S.deep, H_Receive_S.deep,
      H_Receive_A.deep, H_Claim.deep, ChanOut_S.deep, ChanIn_S.deep, ChanOut_A.deep, ChanIn_A.deep,
      publickeyinfrastructure.deep, Setup.deep, H_1.deep, D_1.deep, H_2.deep, S_1a.deep, BB.deep,
      A_1.deep, H_3.deep, Rule.premE, Rule.factE, Prem.fact, Term.ev, Term.evs, Rule.env,
      Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] $[$loc]?)

/-- The rule of a step: one of the theory's rules. -/
syntax "rule_cases" ident : tactic

set_option hygiene false in
macro_rules
  | `(tactic| rule_cases $h) => `(tactic| (simp only [deep, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at $h:ident; rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl | rfl | rfl))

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

/-- An action of a step is logged at the step's event. -/
theorem act_of_step {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs)
    {a : DFact} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build DyLean.trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

/-- An action logged at a step's event is an action of the step. -/
theorem act_at_step {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {a : DFact}
    (h : ActionAt (build es) (pre.length + r.nFresh) (LAction.user a)) :
    a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, ha⟩ := (actionAt_build DyLean.trace_disjoint es _ _).1 h
  rw [hstep.event, Option.some.injEq, Entry.ev.injEq] at hri
  subst hri
  simpa only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq, exists_eq_right] using ha

theorem rule_names_nodup : ((List.map (Rule.model deep.sig) deep.rules).map Tamarin.Rule.name).Nodup := by
  decide +kernel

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

/-! ### A kit for the device's signatures

  Besides pairing and asymmetric encryption, the signature has the user equations
  `decp(encp(x, r, pk(sk)), sk) = x` and `ver(sg(m, sk), pk(sk)) = m`, so the library's secrecy kit
  (`BuiltinOnly`) does not apply. `SafeA Sec Prot` are the values that contain no secret, except
  under `h` and `pk`, from which no equation extracts an argument, and in a signature `sg(m, k)` of
  `Prot` whose message `m` is safe (`ver` extracts `m`). The attacker learns only such values from
  such messages; so a signature that it knows under a secret key is one of `Prot`. -/

/-- Values without a secret, except under `h` and `pk` and in the signatures of `Prot`. -/
inductive SafeA (Sec Prot : Bytes → Prop) : Bytes → Prop
  | atom (b : Bytes) : b.view? AppF = none → ¬ Sec b → SafeA Sec Prot b
  | app (f : String) (args : List Bytes) : (∀ a ∈ args, SafeA Sec Prot a) → SafeA Sec Prot (node f args)
  | hidden (f : String) (args : List Bytes) : f = "h" ∨ f = "pk" → SafeA Sec Prot (node f args)
  | sg (m k : Bytes) : SafeA Sec Prot m → Prot (node "sg" [m, k]) → SafeA Sec Prot (node "sg" [m, k])

theorem SafeA.node_inv {Sec Prot : Bytes → Prop} {b : Bytes} (h : SafeA Sec Prot b) {f : String}
    {args : List Bytes} (hb : b = node f args) :
    (∀ a ∈ args, SafeA Sec Prot a) ∨ (f = "h" ∨ f = "pk") ∨
      (∃ m k, f = "sg" ∧ args = [m, k] ∧ SafeA Sec Prot m ∧ Prot (node "sg" [m, k])) := by
  cases h with
  | atom b hv _ => rw [hb, node_view] at hv; cases hv
  | app g xs hxs => obtain ⟨rfl, rfl⟩ := node_inj hb; exact .inl hxs
  | hidden g xs hg => obtain ⟨rfl, rfl⟩ := node_inj hb; exact .inr (.inl hg)
  | sg m k hm hp => obtain ⟨rfl, rfl⟩ := node_inj hb; exact .inr (.inr ⟨m, k, rfl, rfl, hm, hp⟩)

/-- A secret that is not an application is not safe. -/
theorem not_safeA_atom {Sec Prot : Bytes → Prop} {b : Bytes} (hv : b.view? AppF = none) (hs : Sec b) :
    ¬ SafeA Sec Prot b := by
  intro h
  cases h with
  | atom _ _ hn => exact hn hs
  | app f args _ => rw [node_view] at hv; cases hv
  | hidden f args _ => rw [node_view] at hv; cases hv
  | sg m k _ _ => rw [node_view] at hv; cases hv

/-- The equations of the signature. -/
theorem sig_rules_eq : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
    ⟨.app "adec" [.app "aenc" [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩,
    ⟨.app "decp" [.app "encp" [.var 0, .var 1, .app "pk" [.var 2]], .var 2], .var 0⟩,
    ⟨.app "ver" [.app "sg" [.var 0, .var 1], .app "pk" [.var 1]], .var 0⟩] := rfl

/-- `decp(encp(x, r, pk(k)), k) = x`. -/
theorem rewrite_decp {f : String} {args : List Bytes} {b : Bytes}
    (h : RRule.rewrite? ⟨.app "decp" [.app "encp" [.var 0, .var 1, .app "pk" [.var 2]], .var 2],
    .var 0⟩ f args =
      some b) :
    ∃ x r k, args = [node "encp" [x, r, node "pk" [k]], k] ∧ b = x := by
  simp only [RRule.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [c, key], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [x, r, d], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain ⟨t3, g5, g6⟩ := matchEquationTerms_cons g4
        obtain rfl := matchEquationTerms_nil g6
        rcases matchEquationTerm_var g1 with ⟨hl4, -⟩ | ⟨-, rfl⟩
        · simp at hl4
        rcases matchEquationTerm_var g3 with ⟨hl5, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl5
        obtain ⟨ys, rfl, hys⟩ := matchEquationTerm_app g5
        have hl2 := matchEquationTerms_length hys
        match ys, hl2, hys with
        | [k], _, hys =>
          obtain ⟨t4, g7, g8⟩ := matchEquationTerms_cons hys
          obtain rfl := matchEquationTerms_nil g8
          rcases matchEquationTerm_var g7 with ⟨hl6, -⟩ | ⟨-, rfl⟩
          · simp [List.lookup] at hl6
          rcases matchEquationTerm_var h3 with ⟨hl3, rfl⟩ | ⟨hl3, -⟩
          · simp [List.lookup] at hl3
            subst hl3
            exact ⟨x, r, k, rfl, by simp [instEquationTerm, List.lookup]⟩
          · simp [List.lookup] at hl3
  · simp at h

/-- `ver(sg(m, k), pk(k)) = m`. -/
theorem rewrite_ver {f : String} {args : List Bytes} {b : Bytes}
    (h : RRule.rewrite? ⟨.app "ver" [.app "sg" [.var 0, .var 1], .app "pk" [.var 1]],
    .var 0⟩ f args = some b) :
    ∃ m k, args = [node "sg" [m, k], node "pk" [k]] ∧ b = m := by
  simp only [RRule.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [c, key], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      obtain ⟨m, k, rfl, rfl⟩ := match_two h1
      obtain ⟨ys, rfl, hys⟩ := matchEquationTerm_app h3
      have hl2 := matchEquationTerms_length hys
      match ys, hl2, hys with
      | [k'], _, hys =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hys
        obtain rfl := matchEquationTerms_nil g2
        rcases matchEquationTerm_var g1 with ⟨hl3, rfl⟩ | ⟨hl3, -⟩
        · simp [List.lookup] at hl3
          subst hl3
          exact ⟨m, k, rfl, by simp [instEquationTerm, List.lookup]⟩
        · simp [List.lookup] at hl3
  · simp at h

/-- **Applying a function symbol to safe values gives a safe value.** -/
theorem app_sigA {Sec Prot : Bytes → Prop} (f : String) (args : List Bytes)
    (h : ∀ a ∈ args, SafeA Sec Prot a) : SafeA Sec Prot (Tamarin.app sig f args) := by
  unfold Tamarin.app
  simp only [show sig.multiset = false from rfl, show sig.dh = false from rfl, show sig.xor = false from rfl,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none =>
    simp only [Signature.acSym?, show sig.ac = [] from rfl, List.find?_nil]
    exact .app f args h
  | some b =>
    simp only
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rw [sig_rules_eq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · -- `fst(pair(x, y)) = x`
      obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inl rfl) hrw
      rcases (h (node "pair" [x, y]) (by simp)).node_inv rfl with hargs | hf | ⟨-, -, hf, -⟩
      · rcases hb with rfl | rfl <;> exact hargs _ (by simp)
      · rcases hf with hf | hf <;> simp at hf
      · simp at hf
    · -- `snd(pair(x, y)) = y`
      obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inr rfl) hrw
      rcases (h (node "pair" [x, y]) (by simp)).node_inv rfl with hargs | hf | ⟨-, -, hf, -⟩
      · rcases hb with rfl | rfl <;> exact hargs _ (by simp)
      · rcases hf with hf | hf <;> simp at hf
      · simp at hf
    · -- `adec(aenc(m, pk(k)), k) = m`
      obtain ⟨m, k, rfl, rfl⟩ := rewrite_adec hrw
      rcases (h (node "aenc" [b, node "pk" [k]]) (by simp)).node_inv rfl with hargs | hf | ⟨-, -, hf, -⟩
      · exact hargs _ (by simp)
      · rcases hf with hf | hf <;> simp at hf
      · simp at hf
    · -- `decp(encp(x, r, pk(k)), k) = x`
      obtain ⟨x, r, k, rfl, rfl⟩ := rewrite_decp hrw
      rcases (h (node "encp" [b, r, node "pk" [k]]) (by simp)).node_inv rfl with hargs | hf | ⟨-, -, hf, -⟩
      · exact hargs _ (by simp)
      · rcases hf with hf | hf <;> simp at hf
      · simp at hf
    · -- `ver(sg(m, k), pk(k)) = m`: the message of a signature is safe
      obtain ⟨m, k, rfl, rfl⟩ := rewrite_ver hrw
      rcases (h (node "sg" [b, k]) (by simp)).node_inv rfl with hargs | hf | ⟨m', k', -, he, hm, -⟩
      · exact hargs _ (by simp)
      · rcases hf with hf | hf <;> simp at hf
      · simp only [List.cons.injEq, and_true] at he
        rw [he.1]; exact hm

/-- **The attacker knows only safe values**, if everything sent is safe and no literal is a
    secret. -/
theorem knows_safeA {Sec Prot : Bytes → Prop} (hlit : ∀ l, ¬ Sec (Literal.literalToBytes l))
    {es : List (Entry DFact DFact)}
    (hsent : ∀ (i : Nat) (m : Bytes), es[i]? = some (.net m) → SafeA Sec Prot m) :
    ∀ b, KnowsE sig es b → SafeA Sec Prot b := by
  intro b hk
  induction hk with
  | sent hi => exact hsent _ _ hi
  | lit l => exact .atom _ (DyLean.bytes_disjoint.app_lit l) (hlit l)
  | app f args _ _ ih => exact app_sigA f args ih
  | elem hm => rw [show sig.multiset = false from rfl] at hm; cases hm
  | acElem hs => rw [show sig.ac = [] from rfl] at hs; cases hs

/-- **What an honest party received is safe**, if everything sent before is safe and no literal is
    a secret. -/
theorem of_inA {Sec Prot : Bytes → Prop} (hlit : ∀ l, ¬ Sec (Literal.literalToBytes l))
    {es : List (Entry DFact DFact)} (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {h : Nat} {x : Bytes}
    (hh : es[h]? = some (.st (.In x)))
    (hsent : ∀ (n : Nat) (m : Bytes), n < h → es[n]? = some (.net m) → SafeA Sec Prot m) :
    SafeA Sec Prot x := by
  obtain ⟨pre, hpfx, rfl, hk, -⟩ := in_origin hes hh
  have hK := (attackerKnows_buildE DyLean.trace_disjoint attacker_exact pre _).1 hk
  exact knows_safeA hlit (es := pre) (fun n m hn => by
    have hnl := (List.getElem?_eq_some_iff.1 hn).1
    refine hsent n m (by omega) ?_
    rw [getElem?_of_prefix hpfx (by simp; omega), List.getElem?_append_left hnl]; exact hn) _ hK

/-! ### The device keys stay secret -/

/-- The device keys: the fresh value of a `publickeyinfrastructure` step for `'D1'`. -/
def SecA (es : List (Entry DFact DFact)) (b : Bytes) : Prop :=
  ∃ pre σ hs, StepAt (List.map (Rule.model deep.sig) deep.rules) es pre
      (Rule.model sig publickeyinfrastructure.deep) σ hs ∧
    σ ⟨"X", .pub⟩ = pub "D1" ∧ b = freshValue (pre.length + 0) 32

/-- The device's signatures: `sg(encp(v, ~r, pkS), ~sskD)` of a `D_1` step. -/
def ProtA (es : List (Entry DFact DFact)) (b : Bytes) : Prop :=
  ∃ pre σ hs, StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig D_1.deep) σ hs ∧
    b = node "sg" [node "encp" [σ ⟨"v", .msg⟩, freshValue (pre.length + 0) 32, σ ⟨"pkS", .msg⟩],
      σ ⟨"sskD", .fresh⟩]

/-- Values that reveal no device key. -/
abbrev SafeE (es : List (Entry DFact DFact)) : Bytes → Prop := SafeA (SecA es) (ProtA es)

theorem secA_lit {es : List (Entry DFact DFact)} (l : ByteArray) : ¬ SecA es (Literal.literalToBytes l) := by
  rintro ⟨pre, σ, hs, -, -, h⟩
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
  simp [Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_rnd] at this

@[simp] theorem safeE_pub {es : List (Entry DFact DFact)} (s : String) : SafeE es (pub s) :=
  .atom _ (DyLean.bytes_disjoint.app_lit _) (secA_lit _)

theorem safeE_of_isPub {es : List (Entry DFact DFact)} {b : Bytes} (h : isPub b = true) : SafeE es b := by
  refine .atom _ ?_ ?_
  · cases hv' : b.view? AppF with
    | none => rfl
    | some x => rw [eq_node_of_view hv'] at h; simp [isPub, DyLean.bytes_disjoint.lit_node] at h
  · rintro ⟨pre, σ, hs, -, -, rfl⟩
    simp [isPub, DyLean.bytes_disjoint.lit_rnd] at h

/-- The value of a public variable of a step is safe. -/
theorem pub_safeE {es es' pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hpub : v.sort = .pub) : SafeE es' (σ v) :=
  safeE_of_isPub (pub_of_step hstep hv hpub)

@[simp] theorem safeE_pair {es : List (Entry DFact DFact)} {a b : Bytes} :
    SafeE es (appN sig "pair" [a, b]) ↔ SafeE es a ∧ SafeE es b := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide)]
  refine ⟨fun h => ?_, fun ⟨ha, hb⟩ => .app _ _ (by simp [ha, hb])⟩
  rcases h.node_inv rfl with hargs | hf | ⟨-, -, hf, -⟩
  · exact ⟨hargs _ (by simp), hargs _ (by simp)⟩
  · rcases hf with hf | hf <;> simp at hf
  · simp at hf

@[simp] theorem safeE_pk {es : List (Entry DFact DFact)} {a : Bytes} : SafeE es (appN sig "pk" [a]) := by
  rw [appN_of_freeSymN sig (f := "pk") (by decide)]
  exact .hidden _ _ (.inr rfl)

/-- The message of a safe signature is safe. -/
theorem safeE_sg_msg {es : List (Entry DFact DFact)} {m k : Bytes} (h : SafeE es (appN sig "sg" [m, k])) :
    SafeE es m := by
  rw [appN_of_freeSymN sig (f := "sg") (by decide)] at h
  rcases h.node_inv rfl with hargs | hf | ⟨m', k', -, he, hm, -⟩
  · exact hargs _ (by simp)
  · rcases hf with hf | hf <;> simp at hf
  · simp only [List.cons.injEq, and_true] at he
    rw [he.1]; exact hm

/-- The arguments of a safe `encp` are safe. -/
theorem safeE_encp {es : List (Entry DFact DFact)} {x r p : Bytes} :
    SafeE es (appN sig "encp" [x, r, p]) ↔ SafeE es x ∧ SafeE es r ∧ SafeE es p := by
  rw [appN_of_freeSymN sig (f := "encp") (by decide)]
  refine ⟨fun h => ?_, fun ⟨hx, hr, hp⟩ => .app _ _ (by simp [hx, hr, hp])⟩
  rcases h.node_inv rfl with hargs | hf | ⟨-, -, hf, -⟩
  · exact ⟨hargs _ (by simp), hargs _ (by simp), hargs _ (by simp)⟩
  · rcases hf with hf | hf <;> simp at hf
  · simp at hf

/-- A fresh value of a step of another rule than `publickeyinfrastructure` is safe. -/
theorem fresh_safeE {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {i : Nat}
    (hi : i < r.nFresh)
    (hr : r.name ≠ "publickeyinfrastructure") : SafeE es ((freshVec pre.length r.nFresh)[i]) := by
  rw [hstep.fresh i hi]
  refine .atom _ (DyLean.bytes_disjoint.app_rnd _ _) ?_
  rintro ⟨pre', σ', hs', hstep', -, he⟩
  exact hstep.fresh_ne rule_names_nodup hstep' hi (by decide) (fun h => hr (h.trans rfl)) he

/-- `!Ltk(X, k)` stores the fresh value of a `publickeyinfrastructure` step for `X`. -/
theorem ltk_origin {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {q : Nat} {X k : Bytes}
    (hq : es[q]? = some (.st (.user ⟨"Ltk", true, [X, k]⟩))) :
    ∃ pre σ hs, StepAt (List.map (Rule.model deep.sig) deep.rules) es pre
        (Rule.model sig publickeyinfrastructure.deep) σ hs ∧
      σ ⟨"X", .pub⟩ = X ∧ k = freshValue (pre.length + 0) 32 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, -⟩ := fact_origin hes hq
  have hm := hstep.mem
  rule_cases hm
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc; rw [hf] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  obtain ⟨hX, hk⟩ := hmem
  exact ⟨pre, σ, hs, hstep, hX.symm, by rw [hk]; exact hstep.fresh 0 (by decide)⟩

/-- The key of `!Ltk(X, k)` for `X ≠ 'D1'` is safe. -/
theorem ltk_safeE {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {q : Nat} {X k : Bytes}
    (hq : es[q]? = some (.st (.user ⟨"Ltk", true, [X, k]⟩))) (hX : X ≠ pub "D1") : SafeE es k := by
  obtain ⟨pre, σ, hs, hstep, rfl, rfl⟩ := ltk_origin hes hq
  refine .atom _ (DyLean.bytes_disjoint.app_rnd _ _) ?_
  rintro ⟨pre', σ', hs', hstep', hX', he⟩
  obtain ⟨hl, -, -⟩ := hstep.fresh_unique rule_names_nodup hstep' (by decide) (by decide) he
  have := hstep.conc_eq hstep' hl 0 (by unfold_rules) (by unfold_rules)
  unfold_rules at this
  exact hX (this.1.trans hX')

/-- The key of `!Ltk('D1', k)` is a device key. -/
theorem ltk_secA {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {q : Nat} {k : Bytes}
    (hq : es[q]? = some (.st (.user ⟨"Ltk", true, [pub "D1", k]⟩))) : SecA es k ∧ k.view? AppF = none := by
  obtain ⟨pre, σ, hs, hstep, hX, rfl⟩ := ltk_origin hes hq
  exact ⟨⟨pre, σ, hs, hstep, hX, rfl⟩, DyLean.bytes_disjoint.app_rnd _ _⟩

/-- `AgSt_D0` is the state that `Setup` gives the device `'D1'`. -/
theorem agst_d0_origin {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {q : Nat}
    {D H S' pkS k : Bytes}
    (hq : es[q]? = some (.st (.user ⟨"AgSt_D0", false,
      [D, appN sig "pair" [H, appN sig "pair" [S', appN sig "pair" [pkS, k]]]]⟩))) :
    ∃ pre σ hs, StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig Setup.deep) σ hs ∧
    D = pub "D1" ∧ H = pub "H1" ∧
      S' = pub "S" ∧ pkS = appN sig "pk" [σ ⟨"skS", .fresh⟩] ∧ k = σ ⟨"sskD1", .fresh⟩ := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, -⟩ := fact_origin hes hq
  have hm := hstep.mem
  rule_cases hm
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc; rw [hf] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  exact ⟨pre, σ, hs, hstep, hmem⟩

/-- What the facts may carry: no device key, except in `!Ltk` and in the device's state. -/
def FInvA (es : List (Entry DFact DFact)) (f : DFact) : Prop :=
  f.name ≠ "Ltk" → f.name ≠ "AgSt_D0" → ∀ a ∈ f.args, SafeE es a

/-- **The facts' invariant**, while the messages sent are safe. -/
theorem fact_invA {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {N : Nat} (hmsg : ∀ n m, n < N → es[n]? = some (.net m) → SafeE es m) :
    ∀ g, g < N → ∀ f, es[g]? = some (.st (.user f)) → FInvA es f := by
  intro g
  induction g using Nat.strongRecOn with
  | _ g ih => ?_
  intro hg f hf
  obtain ⟨pre, r, σ, hs, c, hc, hstep, rfl, hk⟩ := fact_origin hes hf
  suffices hall : ∀ f ∈ r.concs σ (freshVec pre.length r.nFresh), FInvA es f from
    hall _ (List.getElem_mem hc)
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeE es x :=
    fun q x hq hx => of_inA secA_lit hes hx (fun n m hn h' => hmsg n m (by omega) h')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) → FInvA es f :=
    fun q f hq hf => ih q (by omega) (by omega) f hf
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; simp (config := {decide := true}) [FInvA]; done)
  all_goals unfold_rules
  all_goals simp (config := {decide := true}) [FInvA]
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, _ | ⟨g_5, hs⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals have hp := hstep.prem
  all_goals unfold_rules at hp
  -- H_Fresh: its own fresh value
  · repeat' (first | exact pub_safeE hstep (by decide) rfl | apply And.intro)
    exact fresh_safeE hstep (i := 0) (by decide) (by decide)
  -- H_Receive_I: a received value
  · repeat' (first | exact pub_safeE hstep (by decide) rfl | apply And.intro)
    exact (safeE_pair.1 (hin _ _ hp.1 hp.2)).2
  -- H_Send_S, H_Receive_S, H_Receive_A, the channel rules: the premise's invariant
  all_goals try (
    have i0 := hinv _ _ hp.1 hp.2
    simp (config := {decide := true}) [FInvA] at i0
    repeat' (first | exact pub_safeE hstep (by decide) rfl | exact i0.2 | exact i0.2.2 | exact i0.2.2.2 |
      apply And.intro)
    done)
  -- publickeyinfrastructure, H_1: public names
  all_goals try (repeat' (first | exact pub_safeE hstep (by decide) rfl | apply And.intro); done)
  -- Setup: the server's key is not a device key
  · repeat' (first | exact pub_safeE hstep (by decide) rfl | apply And.intro)
    exact ltk_safeE hes hp.1.2 (fun h => absurd (pub_inj h) (by decide))
  -- D_1: its signature
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, hIn⟩ := hp
    obtain ⟨preS, σS, hsS, hstepS, -, -, -, hpk, -⟩ := agst_d0_origin hes hAg
    have i1 := hinv _ _ hlt1 hIn
    simp (config := {decide := true}) [FInvA] at i1
    repeat' (first | exact pub_safeE hstep (by decide) rfl | apply And.intro)
    rw [appN_of_freeSymN sig (f := "sg") (by decide), appN_of_freeSymN sig (f := "encp") (by decide)]
    refine .sg _ _ (.app _ _ ?_) ⟨pre, σ, _, hstep, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨i1.2.2, fresh_safeE hstep (i := 0) (by decide) (by decide), ?_⟩
      rw [hpk]; exact safeE_pk
    · rw [← hstep.fresh 0 (by decide)]; rfl
  -- H_2: the received ballot
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, hIn⟩ := hp
    have i1 := hinv _ _ hlt1 hIn
    simp (config := {decide := true}) [FInvA] at i1
    repeat' (first | exact pub_safeE hstep (by decide) rfl | exact i1.2.2 | apply And.intro)
  -- S_1a: the received ballot, its parts, and the server's key
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, hIn⟩ := hp
    have i0 := hinv _ _ hlt0 hAg
    simp (config := {decide := true}) [FInvA] at i0
    have hsg := hin _ _ hlt1 hIn
    have henc := safeE_sg_msg hsg
    have hva := (safeE_encp.1 henc).1
    repeat' (first | exact pub_safeE hstep (by decide) rfl | exact i0.2 | exact hsg | exact henc | exact hva |
      apply And.intro)
    rw [appN_of_freeSymN sig (f := "zkp") (by decide)]
    exact .app _ _ (by simp [henc, hva, i0.2])
  -- BB: the received values
  · obtain ⟨⟨hlt0, h0⟩, ⟨hlt1, h1⟩, ⟨hlt2, h2⟩, ⟨hlt3, h3⟩, hlt4, h4⟩ := hp
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvA] at i1
    have i2 := hinv _ _ hlt2 h2
    simp (config := {decide := true}) [FInvA] at i2
    have i3 := hinv _ _ hlt3 h3
    simp (config := {decide := true}) [FInvA] at i3
    have i4 := hinv _ _ hlt4 h4
    simp (config := {decide := true}) [FInvA] at i4
    repeat' (first | exact pub_safeE hstep (by decide) rfl | exact i1.2 | exact i2.2 | exact i3.2 | exact i4.2 |
      apply And.intro)

/-- **Every message sent is safe**: no device key leaks. -/
theorem msg_safeA {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) :
    ∀ (n : Nat) (m : Bytes), es[n]? = some (.net m) → SafeE es m := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih => ?_
  intro m hm
  have hmsg : ∀ n' m', n' < n → es[n']? = some (.net m') → SafeE es m' :=
    fun n' m' h1 h2 => ih n' h1 m' h2
  have hfi := fact_invA hes hmsg
  rcases net_origin hes hm with ⟨pre, s, hpfx, rfl, rfl⟩ | ⟨pre, r, σ, hs, o, ho, hstep, rfl, hpos⟩
  · refine .atom _ (DyLean.bytes_disjoint.app_rnd _ _) ?_
    rintro ⟨pre', σ', hs', hstep', -, he⟩
    exact hstep'.fresh_ne_rand (i := 0) (by decide) hpfx he.symm
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeE es x :=
    fun q x hq hx => of_inA secA_lit hes hx (fun n' m' h' h'' => hmsg n' m' (by omega) h'')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) → FInvA es f :=
    fun q f hq hf => hfi q (by omega) f hf
  suffices hall : ∀ m ∈ r.outs σ (freshVec pre.length r.nFresh), SafeE es m from
    hall _ (List.getElem_mem ho)
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; done)
  all_goals unfold_rules
  all_goals try (simp (config := {decide := true}); done)
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, hs⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals have hp := hstep.prem
  all_goals unfold_rules at hp
  -- H_Send_I, ChanOut_A: the premise's invariant
  all_goals try (
    have i0 := hinv _ _ hp.1 hp.2
    simp (config := {decide := true}) [FInvA] at i0
    repeat' (first | exact pub_safeE hstep (by decide) rfl | exact i0.2 | exact i0.2.2 | apply And.intro)
    done)
  -- H_2: the received ballot
  obtain ⟨-, hlt1, hIn⟩ := hp
  have i1 := hinv _ _ hlt1 hIn
  simp (config := {decide := true}) [FInvA] at i1
  exact i1.2.2

/-! ### From the board back to the device -/

theorem pk_inj {a b : Bytes} (h : appN sig "pk" [a] = appN sig "pk" [b]) : a = b := by
  rw [appN_of_freeSymN sig (f := "pk") (by decide), appN_of_freeSymN sig (f := "pk") (by decide)] at h
  simpa using (node_inj h).2

/-- A safe signature under a device key is one of the device's. -/
theorem prot_of_safe {es : List (Entry DFact DFact)} {m k : Bytes} (hk : SecA es k) (hv : k.view? AppF = none)
    (h : SafeE es (appN sig "sg" [m, k])) : ProtA es (node "sg" [m, k]) := by
  rw [appN_of_freeSymN sig (f := "sg") (by decide)] at h
  rcases h.node_inv rfl with hargs | hf | ⟨m', k', -, he, -, hp⟩
  · exact absurd (hargs k (by simp)) (not_safeA_atom hv hk)
  · rcases hf with hf | hf <;> simp at hf
  · simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hp

/-- The device key of a `Setup` step is a device key. -/
theorem setup_secA {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig Setup.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig Setup.deep) σ hs) :
    SecA es (σ ⟨"sskD1", .fresh⟩) ∧ (σ ⟨"sskD1", .fresh⟩).view? AppF = none := by
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g_0, g_1, rfl⟩ : ∃ g_0 g_1, hs = [g_0, g_1] := by
    match hs, hlen with | [g_0, g_1], _ => exact ⟨g_0, g_1, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  exact ltk_secA hes hp.2.2

/-- `AgSt_S0` is the state that `Setup` gives the server `'S'`. -/
theorem agst_s0_origin {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {q : Nat} {S' k k' : Bytes}
    (hq : es[q]? = some (.st (.user ⟨"AgSt_S0", false, [S', appN sig "pair" [k, appN sig "pk" [k']]]⟩))) :
    ∃ pre σ hs, StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig Setup.deep) σ hs ∧
    S' = pub "S" ∧
      k = σ ⟨"skS", .fresh⟩ ∧ k' = σ ⟨"sskD1", .fresh⟩ := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, -⟩ := fact_origin hes hq
  have hm := hstep.mem
  rule_cases hm
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc; rw [hf] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  exact ⟨pre, σ, hs, hstep, hmem⟩

/-- `AgSt_BB0` is the state that `Setup` gives the board `'BB'`. -/
theorem agst_bb0_origin {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {q : Nat} {B S' x : Bytes}
    (hq : es[q]? = some (.st (.user ⟨"AgSt_BB0", false, [B, appN sig "pair" [S', x]]⟩))) :
    B = pub "BB" ∧ S' = pub "S" := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, -⟩ := fact_origin hes hq
  have hm := hstep.mem
  rule_cases hm
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc; rw [hf] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  exact ⟨hmem.1, hmem.2.1⟩

/-- `In_A(A, x)` comes from `Out_A(A, x)`. -/
theorem out_a_of_in_a {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {q : Nat} {A x : Bytes}
    (hq : es[q]? = some (.st (.user ⟨"In_A", false, [A, x]⟩))) :
    ∃ q' : Nat, es[q']? = some (Entry.st (LFact.user (⟨"Out_A", false, [A, x]⟩ : DFact))) := by
  obtain ⟨pre4, r4, σ4, hs4, c4, hc4, hstep4, hf4, -⟩ := fact_origin hes hq
  have hm4 := hstep4.mem
  rule_cases hm4
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc4; rw [hf4] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA4, ex4⟩ := hmem
  have hlen4 := hstep4.checks.1
  unfold_rules at hlen4
  obtain ⟨g4_0, rfl⟩ : ∃ g4_0, hs4 = [g4_0] := by
    match hs4, hlen4 with | [g4_0], _ => exact ⟨g4_0, rfl⟩
  have hp4 := hstep4.prem
  unfold_rules at hp4
  obtain ⟨-, hAuth⟩ := hp4
  obtain ⟨pre5, r5, σ5, hs5, c5, hc5, hstep5, hf5, -⟩ := fact_origin hes hAuth
  have hm5 := hstep5.mem
  rule_cases hm5
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc5; rw [hf5] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA5, ex5⟩ := hmem
  have hlen5 := hstep5.checks.1
  unfold_rules at hlen5
  obtain ⟨g5_0, rfl⟩ : ∃ g5_0, hs5 = [g5_0] := by
    match hs5, hlen5 with | [g5_0], _ => exact ⟨g5_0, rfl⟩
  have hp5 := hstep5.prem
  unfold_rules at hp5
  obtain ⟨-, hOutA⟩ := hp5
  rw [← ex5, ← eA5, ← ex4, ← eA4] at hOutA
  exact ⟨_, hOutA⟩

/-- `In_S(A, B, x)` comes from `Out_S(A, B, x)`. -/
theorem out_s_of_in_s {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {q : Nat} {A B x : Bytes}
    (hq : es[q]? = some (.st (.user ⟨"In_S", false, [A, B, x]⟩))) :
    ∃ q' : Nat, es[q']? = some (Entry.st (LFact.user (⟨"Out_S", false, [A, B, x]⟩ : DFact))) := by
  obtain ⟨pre4, r4, σ4, hs4, c4, hc4, hstep4, hf4, -⟩ := fact_origin hes hq
  have hm4 := hstep4.mem
  rule_cases hm4
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc4; rw [hf4] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA4, eB4, ex4⟩ := hmem
  have hlen4 := hstep4.checks.1
  unfold_rules at hlen4
  obtain ⟨g4_0, rfl⟩ : ∃ g4_0, hs4 = [g4_0] := by
    match hs4, hlen4 with | [g4_0], _ => exact ⟨g4_0, rfl⟩
  have hp4 := hstep4.prem
  unfold_rules at hp4
  obtain ⟨-, hSec⟩ := hp4
  obtain ⟨pre5, r5, σ5, hs5, c5, hc5, hstep5, hf5, -⟩ := fact_origin hes hSec
  have hm5 := hstep5.mem
  rule_cases hm5
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc5; rw [hf5] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA5, eB5, ex5⟩ := hmem
  have hlen5 := hstep5.checks.1
  unfold_rules at hlen5
  obtain ⟨g5_0, rfl⟩ : ∃ g5_0, hs5 = [g5_0] := by
    match hs5, hlen5 with | [g5_0], _ => exact ⟨g5_0, rfl⟩
  have hp5 := hstep5.prem
  unfold_rules at hp5
  obtain ⟨-, hOutS⟩ := hp5
  rw [← ex5, ← eA5, ← eB5, ← ex4, ← eA4, ← eB4] at hOutS
  exact ⟨_, hOutS⟩

/-- `AgSt_H0` is the state that `Setup` gives the voter `'H1'`. -/
theorem agst_h0_origin {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {q : Nat} {H D B v : Bytes}
    (hq : es[q]? = some (.st (.user ⟨"AgSt_H0", false, [H, appN sig "pair" [D, appN sig "pair" [B, v]]]⟩))) :
    ∃ pre σ hs, StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig Setup.deep) σ hs ∧
    H = pub "H1" ∧ D = pub "D1" ∧
      B = pub "BB" ∧ v = σ ⟨"v1", .pub⟩ := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, -⟩ := fact_origin hes hq
  have hm := hstep.mem
  rule_cases hm
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc; rw [hf] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  exact ⟨pre, σ, hs, hstep, hmem⟩

/-- **The server's ballot is the device's signature.** The server accepts `sg(encp(va, ra, pk(skS)),
    sskDa)` for the device key `sskDa` of its `Setup`; the attacker cannot sign under it, so a `D_1`
    step signed it. -/
theorem s1a_ballot {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig S_1a.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig S_1a.deep) σ hs) :
    σ ⟨"S",
        .pub⟩ = pub "S" ∧
        ∃ pre1 σ1 hs1, StepAt (List.map (Rule.model deep.sig) deep.rules) es pre1
            (Rule.model sig D_1.deep) σ1 hs1 ∧
      σ ⟨"va", .msg⟩ = σ1 ⟨"v", .msg⟩ ∧ σ ⟨"sskDa", .fresh⟩ = σ1 ⟨"sskD", .fresh⟩ := by
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g_0, g_1, rfl⟩ : ∃ g_0 g_1, hs = [g_0, g_1] := by
    match hs, hlen with | [g_0, g_1], _ => exact ⟨g_0, g_1, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨⟨-, hAg⟩, -, hIn⟩ := hp
  obtain ⟨preS, σS, hsS, hstepS, hS, -, hk⟩ := agst_s0_origin hes hAg
  obtain ⟨hsec, hv⟩ := setup_secA hes hstepS
  have hsafe := of_inA secA_lit hes hIn (fun n m _ h => msg_safeA hes n m h)
  rw [hk] at hsafe
  obtain ⟨pre1, σ1, hs1, hstep1, he⟩ := prot_of_safe hsec hv hsafe
  rw [appN_of_freeSymN sig (f := "encp") (by decide)] at he
  obtain ⟨-, he⟩ := node_inj he
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨he1, he2⟩ := he
  obtain ⟨-, he1⟩ := node_inj he1
  simp only [List.cons.injEq, and_true] at he1
  exact ⟨hS, pre1, σ1, hs1, hstep1, he1.1, hk.trans he2⟩

/-- **A ballot on the board is the device's signature.** `Out_A('BB', <'bs', b>)` comes from `BB`,
    which logs `BB_rec('BB', <'bs', b>)` and read it from the server, which signed nothing: it
    forwarded a `D_1` step's signature. -/
theorem board_ballot {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {q : Nat} {b : Bytes}
    (hq : es[q]? = some (.st (.user ⟨"Out_A", false, [pub "BB", appN sig "pair" [pub "bs", b]]⟩))) :
    (∃ l, ActionAt (build es) l
      (LAction.user (⟨"BB_rec", false, [pub "BB", appN sig "pair" [pub "bs", b]]⟩ : DFact))) ∧
    ∃ pre1 σ1 hs1, StepAt (List.map (Rule.model deep.sig) deep.rules) es pre1
        (Rule.model sig D_1.deep) σ1 hs1 ∧
      ∃ r pk, b = appN sig "sg" [appN sig "encp" [σ1 ⟨"v", .msg⟩, r, pk], σ1 ⟨"sskD", .fresh⟩] := by
  obtain ⟨pre6, r6, σ6, hs6, c6, hc6, hstep6, hf6, -⟩ := fact_origin hes hq
  have hm6 := hstep6.mem
  rule_cases hm6
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc6; rw [hf6] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  -- `S_1a` concludes `Out_A` for the server `'S'`
  · have hS := (s1a_ballot hes hstep6).1
    rw [← hmem.1] at hS
    exact absurd (pub_inj hS) (by decide)
  -- `BB` logs `BB_rec` and read the ballot from the server `'S'` of its `Setup`
  obtain ⟨eB6, eb6⟩ := hmem
  have hRec := act_of_step hstep6 (a := ⟨"BB_rec", false, [σ6 ⟨"BB", .pub⟩,
    appN sig "pair" [pub "bs", σ6 ⟨"ba", .msg⟩]]⟩) (by unfold_rules)
  rw [← eB6, ← eb6] at hRec
  refine ⟨⟨_, hRec⟩, ?_⟩
  have hlen6 := hstep6.checks.1
  unfold_rules at hlen6
  obtain ⟨g_0, g_1, g_2, g_3, g_4, rfl⟩ : ∃ g_0 g_1 g_2 g_3 g_4, hs6 = [g_0, g_1, g_2, g_3, g_4] := by
    match hs6, hlen6 with | [g_0, g_1, g_2, g_3, g_4], _ => exact ⟨g_0, g_1, g_2, g_3, g_4, rfl⟩
  have hp6 := hstep6.prem
  unfold_rules at hp6
  obtain ⟨⟨-, hAg⟩, ⟨-, hInA⟩, -⟩ := hp6
  have hS6 := (agst_bb0_origin hes hAg).2
  rw [hS6, ← eb6] at hInA
  obtain ⟨q7, hOut⟩ := out_a_of_in_a hes hInA
  obtain ⟨pre7, r7, σ7, hs7, c7, hc7, hstep7, hf7, -⟩ := fact_origin hes hOut
  have hm7 := hstep7.mem
  rule_cases hm7
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc7; rw [hf7] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  -- `S_1a`: the server's ballot
  · obtain ⟨-, eb7⟩ := hmem
    obtain ⟨-, pre1, σ1, hs1, hstep1, hv, hk⟩ := s1a_ballot hes hstep7
    refine ⟨pre1, σ1, hs1, hstep1, σ7 ⟨"ra", .msg⟩, appN sig "pk" [σ7 ⟨"skS", .fresh⟩], ?_⟩
    rw [eb7, hv, hk]
  -- `BB` for the board `'S'`: but the board's state is for `'BB'`
  · obtain ⟨eB7, -⟩ := hmem
    have hlen7 := hstep7.checks.1
    unfold_rules at hlen7
    obtain ⟨h_0, h_1, h_2, h_3, h_4, rfl⟩ : ∃ h_0 h_1 h_2 h_3 h_4, hs7 = [h_0, h_1, h_2, h_3, h_4] := by
      match hs7, hlen7 with | [h_0, h_1, h_2, h_3, h_4], _ => exact ⟨h_0, h_1, h_2, h_3, h_4, rfl⟩
    have hp7 := hstep7.prem
    unfold_rules at hp7
    have hB := (agst_bb0_origin hes hp7.1.2).1
    rw [← eB7] at hB
    exact absurd (pub_inj hB) (by decide)

/-- The `D_1` step's key is the device key of a `Setup`, which logs `DeviceKey('D1', 'H1', key)`, and
    it read its vote from `In_S('H1', 'D1', <'v', v>)`. -/
theorem d1_setup {es pre1 : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ1 : (Rule.model sig D_1.deep).Vars} {hs1 : List Nat}
    (hstep1 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre1 (Rule.model sig D_1.deep) σ1 hs1) :
    (∃ d, ActionAt (build es) d
      (LAction.user (⟨"DeviceKey", false, [pub "D1", pub "H1", σ1 ⟨"sskD", .fresh⟩]⟩ : DFact))) ∧
    ∃ q : Nat, es[q]? = some (Entry.st (LFact.user (⟨"In_S", false,
      [pub "H1", pub "D1", appN sig "pair" [pub "v", σ1 ⟨"v", .msg⟩]]⟩ : DFact))) := by
  have hlen := hstep1.checks.1
  unfold_rules at hlen
  obtain ⟨g_0, g_1, rfl⟩ : ∃ g_0 g_1, hs1 = [g_0, g_1] := by
    match hs1, hlen with | [g_0, g_1], _ => exact ⟨g_0, g_1, rfl⟩
  have hp := hstep1.prem
  unfold_rules at hp
  obtain ⟨⟨-, hAg⟩, -, hIn⟩ := hp
  obtain ⟨preS, σS, hsS, hstepS, hD, hH, -, -, hk⟩ := agst_d0_origin hes hAg
  have hDK := act_of_step hstepS (a := ⟨"DeviceKey", false, [pub "D1", pub "H1", σS ⟨"sskD1", .fresh⟩]⟩)
    (by unfold_rules)
  rw [← hk] at hDK
  rw [hD, hH] at hIn
  exact ⟨⟨_, hDK⟩, _, hIn⟩

/-- **The ballot that `H_3` finds on the board is the device's signature**, and `H_3` read it from
    an `H_2` step's state. -/
theorem h3_ballot {es pre3 : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ3 : (Rule.model sig H_3.deep).Vars} {hs3 : List Nat}
    (hstep3 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre3 (Rule.model sig H_3.deep) σ3 hs3) :
    (∃ l, ActionAt (build es) l
      (LAction.user (⟨"BB_rec", false, [pub "BB", appN sig "pair" [pub "bs", σ3 ⟨"b", .msg⟩]]⟩ : DFact))) ∧
    (∃ pre1 σ1 hs1, StepAt (List.map (Rule.model deep.sig) deep.rules) es pre1
        (Rule.model sig D_1.deep) σ1 hs1 ∧
      ∃ r pk, σ3 ⟨"b", .msg⟩ = appN sig "sg" [appN sig "encp" [σ1 ⟨"v", .msg⟩, r, pk], σ1 ⟨"sskD", .fresh⟩]) ∧
    ∃ pre2 σ2 hs2, StepAt (List.map (Rule.model deep.sig) deep.rules) es pre2
        (Rule.model sig H_2.deep) σ2 hs2 ∧ σ2 ⟨"b", .msg⟩ = σ3 ⟨"b", .msg⟩ := by
  have hlen := hstep3.checks.1
  unfold_rules at hlen
  obtain ⟨g_0, g_1, rfl⟩ : ∃ g_0 g_1, hs3 = [g_0, g_1] := by
    match hs3, hlen with | [g_0, g_1], _ => exact ⟨g_0, g_1, rfl⟩
  have hp := hstep3.prem
  unfold_rules at hp
  obtain ⟨⟨-, hAg⟩, -, hInA⟩ := hp
  obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, -⟩ := fact_origin hes hAg
  have hm2 := hstep2.mem
  rule_cases hm2
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc2; rw [hf2] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  -- `AgSt_H2` comes from `H_2`, from `AgSt_H1`, from `H_1`, from `AgSt_H0`, which `Setup` gives for `'BB'`
  obtain ⟨-, -, eBB2, -, eb2⟩ := hmem
  have hlen2 := hstep2.checks.1
  unfold_rules at hlen2
  obtain ⟨h_0, h_1, rfl⟩ : ∃ h_0 h_1, hs2 = [h_0, h_1] := by
    match hs2, hlen2 with | [h_0, h_1], _ => exact ⟨h_0, h_1, rfl⟩
  have hp2 := hstep2.prem
  unfold_rules at hp2
  obtain ⟨⟨-, hAg1⟩, -⟩ := hp2
  obtain ⟨pre8, r8, σ8, hs8, c8, hc8, hstep8, hf8, -⟩ := fact_origin hes hAg1
  have hm8 := hstep8.mem
  rule_cases hm8
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc8; rw [hf8] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  obtain ⟨-, -, eBB8, -⟩ := hmem
  have hlen8 := hstep8.checks.1
  unfold_rules at hlen8
  obtain ⟨k_0, rfl⟩ : ∃ k_0, hs8 = [k_0] := by
    match hs8, hlen8 with | [k_0], _ => exact ⟨k_0, rfl⟩
  have hp8 := hstep8.prem
  unfold_rules at hp8
  obtain ⟨-, -, -, hstepS, -, -, hBB, -⟩ := agst_h0_origin hes hp8.2
  rw [eBB2, eBB8, hBB] at hInA
  obtain ⟨q', hOut⟩ := out_a_of_in_a hes hInA
  obtain ⟨hRec, hball⟩ := board_ballot hes hOut
  exact ⟨hRec, hball, pre2, σ2, _, hstep2, eb2.symm⟩

/-- In `-D=infallible`, the vote that `'D1'` received from `'H1'` is the vote of a `Setup`: `H_1` sent
    it, since `H_Send_S` by `'H1'` logs `Untrained('H1')`. -/
theorem vote_inf {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hInf : ∀ (x : Nat), ¬ActionAt (build es) x (LAction.user (⟨"Untrained", false, [pub "H1"]⟩ : DFact)))
    {q : Nat} {x : Bytes}
    (hq : es[q]? = some (Entry.st (LFact.user (⟨"In_S", false,
      [pub "H1", pub "D1", appN sig "pair" [pub "v", x]]⟩ : DFact)))) :
    ∃ pre σ hs, StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig Setup.deep) σ hs ∧
    x = σ ⟨"v1", .pub⟩ := by
  obtain ⟨q', hOut⟩ := out_s_of_in_s hes hq
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, -⟩ := fact_origin hes hOut
  have hm := hstep.mem
  rule_cases hm
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc; rw [hf] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  -- `H_Send_S` by `'H1'` logs `Untrained('H1')`
  · have hU := act_of_step hstep (a := ⟨"Untrained", false, [σ ⟨"H", .pub⟩]⟩) (by unfold_rules)
    rw [← hmem.1] at hU
    exact (hInf _ hU).elim
  -- `H_1` sends the vote of its `AgSt_H0`
  · have hlen := hstep.checks.1
    unfold_rules at hlen
    obtain ⟨g_0, rfl⟩ : ∃ g_0, hs = [g_0] := by
      match hs, hlen with | [g_0], _ => exact ⟨g_0, rfl⟩
    have hp := hstep.prem
    unfold_rules at hp
    obtain ⟨preS, σS, hsS, hstepS, -, -, -, hv⟩ := agst_h0_origin hes hp.2
    exact ⟨preS, σS, hsS, hstepS, hmem.2.2.trans hv⟩

/-- `OneSetup`: all `Setup` steps have the same vote. -/
theorem setup_v1 {es pre pre' : List (Entry DFact DFact)}
    (hOne : ∀ (x y : Nat), ActionAt (build es) x (LAction.user (⟨"Setup", false, []⟩ : DFact)) →
      ActionAt (build es) y (LAction.user (⟨"Setup", false, []⟩ : DFact)) → x = y)
    {σ σ' : (Rule.model sig Setup.deep).Vars} {hs hs' : List Nat}
    (h : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig Setup.deep) σ hs)
    (h' : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre'
        (Rule.model sig Setup.deep) σ' hs') : σ ⟨"v1", .pub⟩ = σ' ⟨"v1", .pub⟩ := by
  have hS := act_of_step h (a := ⟨"Setup", false, []⟩) (by unfold_rules)
  have hS' := act_of_step h' (a := ⟨"Setup", false, []⟩) (by unfold_rules)
  have hpl : pre.length = pre'.length := by have := hOne _ _ hS hS'; omega
  have he := h.conc_eq h' hpl 0 (by unfold_rules) (by unfold_rules)
  unfold_rules at he
  exact he

/-- `onlyonce2`: all `H_2` steps have the same ballot. -/
theorem h2_b {es pre pre' : List (Entry DFact DFact)}
    (h2 : ∀ (x y : Nat), ActionAt (build es) x (LAction.user (⟨"H2", false, []⟩ : DFact)) →
      ActionAt (build es) y (LAction.user (⟨"H2", false, []⟩ : DFact)) → x = y)
    {σ σ' : (Rule.model sig H_2.deep).Vars} {hs hs' : List Nat}
    (h : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig H_2.deep) σ hs)
    (h' : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre'
        (Rule.model sig H_2.deep) σ' hs') : σ ⟨"b", .msg⟩ = σ' ⟨"b", .msg⟩ := by
  have hS := act_of_step h (a := ⟨"H2", false, []⟩) (by unfold_rules)
  have hS' := act_of_step h' (a := ⟨"H2", false, []⟩) (by unfold_rules)
  have hpl : pre.length = pre'.length := by have := h2 _ _ hS hS'; omega
  have he := h.conc_eq h' hpl 0 (by unfold_rules) (by unfold_rules)
  unfold_rules at he
  exact he.2.2.2.2

/-- In `-D=infallible`, `HK_event('H1', 'b', b)` is logged by `H_2`. -/
theorem hk_b_inf {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hInf : ∀ (x : Nat), ¬ActionAt (build es) x (LAction.user (⟨"Untrained", false, [pub "H1"]⟩ : DFact)))
    {n : Nat} {b : Bytes}
    (h : ActionAt (build es) n (LAction.user (⟨"HK_event", false, [pub "H1", pub "b", b]⟩ : DFact))) :
    ∃ pre σ hs, StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig H_2.deep) σ hs ∧
    σ ⟨"b", .msg⟩ = b := by
  rw [actionAt_build DyLean.trace_disjoint] at h
  obtain ⟨ri, hri, ha⟩ := h
  obtain ⟨pre, r, σ, hs, hstep, -, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  all_goals unfold_rules at hact
  -- `H_Fresh`, `H_Receive_I`, `H_Receive_S`, `H_Receive_A` log `Untrained('H1')`
  iterate 4 focus
    have hU := act_of_step hstep (a := ⟨"Untrained", false, [σ ⟨"H", .pub⟩]⟩) (by unfold_rules)
    rw [← hact.1] at hU
    exact (hInf _ hU).elim
  exact ⟨pre, σ, hs, hstep, hact.2.symm⟩

/-- In `-D=infallible`, `'H1'` sends `<'v', v>` only in `H_1`, for the vote of a `Setup`. -/
theorem send_v_inf {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hInf : ∀ (x : Nat), ¬ActionAt (build es) x (LAction.user (⟨"Untrained", false, [pub "H1"]⟩ : DFact)))
    {n : Nat} {A v : Bytes}
    (h : ActionAt (build es) n
      (LAction.user (⟨"Send", false, [pub "H1", A, appN sig "pair" [pub "v", v]]⟩ : DFact))) :
    ∃ pre σ hs, StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig Setup.deep) σ hs ∧
    v = σ ⟨"v1", .pub⟩ := by
  rw [actionAt_build DyLean.trace_disjoint] at h
  obtain ⟨ri, hri, ha⟩ := h
  obtain ⟨pre, r, σ, hs, hstep, -, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  all_goals unfold_rules at hact
  -- `H_Send_I`, `H_Send_S` log `Untrained('H1')`
  iterate 2 focus
    have hU := act_of_step hstep (a := ⟨"Untrained", false, [σ ⟨"H", .pub⟩]⟩) (by unfold_rules)
    rw [← hact.1] at hU
    exact (hInf _ hU).elim
  -- `H_1` sends the vote of its `AgSt_H0`
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g_0, rfl⟩ : ∃ g_0, hs = [g_0] := by
    match hs, hlen with | [g_0], _ => exact ⟨g_0, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨preS, σS, hsS, hstepS, -, -, -, hv⟩ := agst_h0_origin hes hp.2
  exact ⟨preS, σS, hsS, hstepS, hact.2.2.trans hv⟩

/-- **`indivVerif_HE`** of the derived DyLean model. -/
theorem indivVerif_HE_model : DyLean.Holds indivVerif_HE.deep := by
  simp only [DyLean.Holds, DSL.Holds, indivVerif_HE.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hInf, hOne, -, -⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, DistinguishedHuman_Infallible.deep,
    OneSetup.deep, updTime, Term.ev] at hInf hOne
  have h2 := (DyLean.semantics_iff _ (by simp [DyLean.theoryData,
      deep]) (by decide +kernel)).1 onlyonce2_of_file
  simp only [DyLean.Holds, DSL.Holds, onlyonce2.deep, AllTraces, Theory.formula] at h2
  have h2' := h2 _ (by simpa only [DyLean.theoryData, Theory.transition] using hreach) hlin hres
  simp (config := {decide := true}) [Formula.dsl, updTime, DyLean.theoryData] at h2'
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, Term.evs, DyLean.theoryData]
  intro v n b n' n'' hact hGoal hHK
  -- `Claim('H1', 'IVHE')` is logged by `H_3`, or by `H_Claim`, which logs `Untrained('H1')`
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  obtain ⟨pre3, r3, σ3, hs3, hstep3, -, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep3.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  all_goals unfold_rules at hact
  · have hU := act_of_step hstep3 (a := ⟨"Untrained", false, [σ3 ⟨"H", .pub⟩]⟩) (by unfold_rules)
    rw [← hact.1] at hU
    exact (hInf _ hU).elim
  -- the ballot on the board is the device's signature of the vote that `'H1'` sent it
  obtain ⟨⟨l, hRec⟩, ⟨pre1, σ1, hs1, hstep1, r, pk, hb⟩, pre2, σ2, hs2, hstep2, hb2⟩ := h3_ballot hes hstep3
  obtain ⟨-, q, hIn⟩ := d1_setup hes hstep1
  obtain ⟨preS, σS, hsS, hstepS, hv⟩ := vote_inf hes hInf hIn
  -- `HK_event('H1', 'b', b)` is logged by `H_2`, the one before `H_3` (`onlyonce2`)
  obtain ⟨pre20, σ20, hs20, hstep20, hb20⟩ := hk_b_inf hes hInf hHK
  have e2 := h2_b h2' hstep20 hstep2
  -- the goal's `v` is the vote of a `Setup`, the same one by `OneSetup`
  rw [actionAt_build hd] at hGoal
  obtain ⟨riG, hriG, haG⟩ := hGoal
  obtain ⟨preG, rG, σG, hsG, hstepG, -, rfl, hactG⟩ := user_action_origin hes hriG haG
  have hmG := hstepG.mem
  rule_cases hmG
  all_goals try (unfold_rules at hactG; done)
  unfold_rules at hactG
  have e1 := setup_v1 hOne hstepS hstepG
  rw [show deep.sig = sig from rfl] at hactG ⊢
  have hvG : v = σG ⟨"v1", .pub⟩ := (pair_inj (pair_inj hactG).2).1
  have hbb : b = σ3 ⟨"b", .msg⟩ := hb20.symm.trans (e2.trans hb2)
  subst hbb
  refine ⟨⟨_, _, hRec⟩, r, pk, σ1 ⟨"sskD", .fresh⟩, ?_⟩
  rw [hb, hv, e1, ← hvG]

/-- **`indivVerif_HE`**: the model's proof, carried over by `semantics_iff`. -/
theorem indivVerif_HE_proof : indivVerif_HE :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 indivVerif_HE_model

/-- **`indivVerif_HE2`** of the derived DyLean model. -/
theorem indivVerif_HE2_model : DyLean.Holds indivVerif_HE2.deep := by
  simp only [DyLean.Holds, DSL.Holds, indivVerif_HE2.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hInf, hOne, -, -⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, DistinguishedHuman_Infallible.deep,
    OneSetup.deep, updTime, Term.ev] at hInf hOne
  have h2 := (DyLean.semantics_iff _ (by simp [DyLean.theoryData,
      deep]) (by decide +kernel)).1 onlyonce2_of_file
  simp only [DyLean.Holds, DSL.Holds, onlyonce2.deep, AllTraces, Theory.formula] at h2
  have h2' := h2 _ (by simpa only [DyLean.theoryData, Theory.transition] using hreach) hlin hres
  simp (config := {decide := true}) [Formula.dsl, updTime, DyLean.theoryData] at h2'
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, Term.evs, DyLean.theoryData]
  intro v n n' hact hGoal
  -- `Claim('H1', 'IVHE2')` is logged by `H_3`, or by `H_Claim`, which logs `Untrained('H1')`
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  obtain ⟨pre3, r3, σ3, hs3, hstep3, -, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep3.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  all_goals unfold_rules at hact
  · have hU := act_of_step hstep3 (a := ⟨"Untrained", false, [σ3 ⟨"H", .pub⟩]⟩) (by unfold_rules)
    rw [← hact.1] at hU
    exact (hInf _ hU).elim
  -- the ballot on the board is the device's signature of the vote that `'H1'` sent it
  obtain ⟨⟨l, hRec⟩, ⟨pre1, σ1, hs1, hstep1, r, pk, hb⟩, pre2, σ2, hs2, hstep2, hb2⟩ := h3_ballot hes hstep3
  obtain ⟨⟨d, hDK⟩, q, hIn⟩ := d1_setup hes hstep1
  obtain ⟨preS, σS, hsS, hstepS, hv⟩ := vote_inf hes hInf hIn
  -- the goal's `v` is the vote of a `Setup`, the same one by `OneSetup`
  rw [actionAt_build hd] at hGoal
  obtain ⟨riG, hriG, haG⟩ := hGoal
  obtain ⟨preG, rG, σG, hsG, hstepG, -, rfl, hactG⟩ := user_action_origin hes hriG haG
  have hmG := hstepG.mem
  rule_cases hmG
  all_goals try (unfold_rules at hactG; done)
  unfold_rules at hactG
  have e1 := setup_v1 hOne hstepS hstepG
  rw [show deep.sig = sig from rfl] at hactG ⊢
  have hvG : v = σG ⟨"v1", .pub⟩ := (pair_inj hactG).2
  refine ⟨σ3 ⟨"b", .msg⟩, ⟨_, _, hRec⟩, r, pk, σ1 ⟨"sskD", .fresh⟩, ?_, _, _, hDK⟩
  rw [hb, hv, e1, ← hvG]

/-- **`indivVerif_HE2`**: the model's proof, carried over by `semantics_iff`. -/
theorem indivVerif_HE2_proof : indivVerif_HE2 :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 indivVerif_HE2_model

/-- **`indivVerif_HE3`** of the derived DyLean model. -/
theorem indivVerif_HE3_model : DyLean.Holds indivVerif_HE3.deep := by
  simp only [DyLean.Holds, DSL.Holds, indivVerif_HE3.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hInf, hOne, -, -⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, DistinguishedHuman_Infallible.deep,
    OneSetup.deep, updTime, Term.ev] at hInf hOne
  have h2 := (DyLean.semantics_iff _ (by simp [DyLean.theoryData,
      deep]) (by decide +kernel)).1 onlyonce2_of_file
  simp only [DyLean.Holds, DSL.Holds, onlyonce2.deep, AllTraces, Theory.formula] at h2
  have h2' := h2 _ (by simpa only [DyLean.theoryData, Theory.transition] using hreach) hlin hres
  simp (config := {decide := true}) [Formula.dsl, updTime, DyLean.theoryData] at h2'
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, Term.evs, DyLean.theoryData]
  intro v n n' A hact hSend
  -- `Claim('H1', 'IVHE3')` is logged by `H_3`, or by `H_Claim`, which logs `Untrained('H1')`
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  obtain ⟨pre3, r3, σ3, hs3, hstep3, -, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep3.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  all_goals unfold_rules at hact
  · have hU := act_of_step hstep3 (a := ⟨"Untrained", false, [σ3 ⟨"H", .pub⟩]⟩) (by unfold_rules)
    rw [← hact.1] at hU
    exact (hInf _ hU).elim
  -- the ballot on the board is the device's signature of the vote that `'H1'` sent it
  obtain ⟨⟨l, hRec⟩, ⟨pre1, σ1, hs1, hstep1, r, pk, hb⟩, pre2, σ2, hs2, hstep2, hb2⟩ := h3_ballot hes hstep3
  obtain ⟨⟨d, hDK⟩, q, hIn⟩ := d1_setup hes hstep1
  obtain ⟨preS, σS, hsS, hstepS, hv⟩ := vote_inf hes hInf hIn
  -- the sent `v` is the vote of a `Setup`, the same one by `OneSetup`
  obtain ⟨preG, σG, hsG, hstepG, hvG⟩ := send_v_inf hes hInf hSend
  have e1 := setup_v1 hOne hstepS hstepG
  rw [show deep.sig = sig from rfl]
  refine ⟨σ3 ⟨"b", .msg⟩, ⟨_, _, hRec⟩, r, pk, σ1 ⟨"sskD", .fresh⟩, ?_, _, _, hDK⟩
  rw [hb, hv, e1, ← hvG]

/-- **`indivVerif_HE3`**: the model's proof, carried over by `semantics_iff`. -/
theorem indivVerif_HE3_proof : indivVerif_HE3 :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 indivVerif_HE3_model

/-- **`indivVerif_HE4`** of the derived DyLean model. -/
theorem indivVerif_HE4_model : DyLean.Holds indivVerif_HE4.deep := by
  simp only [DyLean.Holds, DSL.Holds, indivVerif_HE4.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hInf, hOne, -, -⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, DistinguishedHuman_Infallible.deep,
    OneSetup.deep, updTime, Term.ev] at hInf hOne
  have h2 := (DyLean.semantics_iff _ (by simp [DyLean.theoryData,
      deep]) (by decide +kernel)).1 onlyonce2_of_file
  simp only [DyLean.Holds, DSL.Holds, onlyonce2.deep, AllTraces, Theory.formula] at h2
  have h2' := h2 _ (by simpa only [DyLean.theoryData, Theory.transition] using hreach) hlin hres
  simp (config := {decide := true}) [Formula.dsl, updTime, DyLean.theoryData] at h2'
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, Term.evs, DyLean.theoryData]
  intro v n b n1 n2 n3 n4 n5 bs hC hGoal hC4 hG4 hHK hHKbs
  -- `Claim('H1', 'IVHE4')` is logged by `H_3`, or by `H_Claim`, which logs `Untrained('H1')`
  rw [actionAt_build hd] at hC4
  obtain ⟨ri, hri, ha⟩ := hC4
  obtain ⟨pre3, r3, σ3, hs3, hstep3, -, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep3.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  all_goals unfold_rules at hact
  · have hU := act_of_step hstep3 (a := ⟨"Untrained", false, [σ3 ⟨"H", .pub⟩]⟩) (by unfold_rules)
    rw [← hact.1] at hU
    exact (hInf _ hU).elim
  -- the ballot on the board is the device's signature of the vote that `'H1'` sent it
  obtain ⟨⟨l, hRec⟩, ⟨pre1, σ1, hs1, hstep1, r, pk, hb⟩, pre2, σ2, hs2, hstep2, hb2⟩ := h3_ballot hes hstep3
  obtain ⟨-, q, hIn⟩ := d1_setup hes hstep1
  obtain ⟨preS, σS, hsS, hstepS, hv⟩ := vote_inf hes hInf hIn
  -- `HK_event('H1', 'b', b)` is logged by `H_2`, the one before `H_3` (`onlyonce2`)
  obtain ⟨pre20, σ20, hs20, hstep20, hb20⟩ := hk_b_inf hes hInf hHK
  have e2 := h2_b h2' hstep20 hstep2
  -- the goal's `v` is the vote of a `Setup`, the same one by `OneSetup`
  rw [actionAt_build hd] at hGoal
  obtain ⟨riG, hriG, haG⟩ := hGoal
  obtain ⟨preG, rG, σG, hsG, hstepG, -, rfl, hactG⟩ := user_action_origin hes hriG haG
  have hmG := hstepG.mem
  rule_cases hmG
  all_goals try (unfold_rules at hactG; done)
  unfold_rules at hactG
  have e1 := setup_v1 hOne hstepS hstepG
  rw [show deep.sig = sig from rfl] at hactG ⊢
  have hvG : v = σG ⟨"v1", .pub⟩ := (pair_inj hactG).2
  have hbb : b = σ3 ⟨"b", .msg⟩ := hb20.symm.trans (e2.trans hb2)
  subst hbb
  refine ⟨⟨_, _, hRec⟩, r, pk, σ1 ⟨"sskD", .fresh⟩, ?_⟩
  rw [hb, hv, e1, ← hvG]

/-- **`indivVerif_HE4`**: the model's proof, carried over by `semantics_iff`. -/
theorem indivVerif_HE4_proof : indivVerif_HE4 :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 indivVerif_HE4_model

end aletheaD_vot_HE_ShHh_infallible
