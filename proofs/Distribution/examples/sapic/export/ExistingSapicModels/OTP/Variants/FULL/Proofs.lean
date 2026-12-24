/- Proofs about `OTP.spthy` read with `-D=FULL`
(`examples/sapic/export/ExistingSapicModels/OTP+FULL.spthy`).

Tamarin's proofs of the lemmas below hold of this configuration only: the file's proofs do not
give them (design decision D415). Each is proved in the DyLean model that `#tamarin_dylean`
derives from the configuration's theory, with Bob DyLean's method: `<lemma>_model` follows a
trace back through the rule instances that logged its actions and concluded their premises, and
uses the restrictions; `<lemma>_proof` carries it to Tamarin's semantics with the model's
`semantics_iff`, which `#tamarin_model_correspondence` proves for this theory. -/
import Distribution.examples.sapic.export.ExistingSapicModels.OTP.Variants.FULL.Theory
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.Secrecy
import Generated.SemanticResults.Distribution.examples.sapic.export.ExistingSapicModels.OTP.SapicLocOTPExportProofs
import Generated.SemanticResults.Distribution.examples.sapic.export.ExistingSapicModels.OTP.SapicXOTPExportProofs
import Tamarin.Proofs.Restrictions

#tamarin_dylean OTP_ExistingSapicModels_FULL.deep as OTP_ExistingSapicModels_FULL.DyLean

namespace OTP_ExistingSapicModels_FULL.DyLean
#tamarin_model_correspondence
end OTP_ExistingSapicModels_FULL.DyLean

namespace OTP_ExistingSapicModels_FULL
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- The rules' data, unfolded: premises, actions and conclusions of an instance as `DFact`s. -/
syntax "unfold_rules" (Lean.Parser.Tactic.location)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| unfold_rules $[$loc]?) => `(tactic| simp (config := {decide := true}) [Rule.model,
      ReportRule.deep, Init.deep, newskV_0_.deep, newpcchannel_0_1.deep, newcuchannel_0_11.deep,
      newpw_0_111.deep, eventChancuchannel_0_1111.deep, eventChanpcchannel_0_11111.deep,
      outpw_0_111111.deep, eventKeyskV_0_1111111.deep, outpkskV_0_11111111.deep,
      p_0_111111111.deep, p_1_111111111.deep, p_0_1111111111.deep, server_0_11111111111.deep,
      inshare_0_111111111111.deep, letcyphersigneddsharedshare_0_1111111111111.deep,
      letcyphersigneddsharedshare_1_1111111111111.deep,
      letsharedkadeccypherskV_0_11111111111111.deep, letsharedkadeccypherskV_1_11111111111111.deep,
      letsharedkadeccypherskV_2_11111111111111.deep,
      ifaencsharedkpkskVcheckrepsignedloc_0_111111111111111.deep,
      ifaencsharedkpkskVcheckrepsignedloc_1_111111111111111.deep,
      eventSessionVpkskVsharedk_0_1111111111111111.deep, newcode_0_11111111111111111.deep,
      outpcchannelcode_0_111111111111111111.deep, outpcchannelcode_1_111111111111111111.deep,
      insccypher_0_1111111111111111111.deep,
      letcodebsdecdscodesccyphersharedk_0_11111111111111111111.deep,
      letcodebsdecdscodesccyphersharedk_1_11111111111111111111.deep,
      letcodebsdecdscodesccyphersharedk_2_11111111111111111111.deep,
      ifcodebcode_0_111111111111111111111.deep, ifcodebcode_1_111111111111111111111.deep,
      eventProvScode_0_1111111111111111111111.deep, newkOTP_0_11111111111111111111111.deep,
      outskosenckOTPsharedk_0_111111111111111111111111.deep, p_0_1111111111111111111111111.deep,
      p_1_1111111111111111111111111.deep, newchallenge_0_11111111111111111111111111.deep,
      eventChallchallengesharedk_0_111111111111111111111111111.deep,
      outsencchallengesharedk_0_1111111111111111111111111111.deep,
      inhashed_0_11111111111111111111111111111.deep,
      ifhashedhpwhashkOTPchallenge_0_111111111111111111111111111111.deep,
      ifhashedhpwhashkOTPchallenge_1_111111111111111111111111111111.deep,
      eventAcceptpwchallenge_0_1111111111111111111111111111111.deep,
      p_0_11111111111111111111111111111111.deep, p_0_1111111111111111111111111111112.deep,
      p_0_1111111111111111111112.deep, p_0_1111111111111112.deep, p_0_11111111112.deep,
      p_1_11111111112.deep, p_0_111111111121.deep, user_0_1111111111211.deep,
      inpcchannelcode_0_11111111112111.deep, inpcchannelcode_1_11111111112111.deep,
      eventProvUcode_0_111111111121111.deep, outcdecode_0_1111111111211111.deep,
      p_0_11111111112111111.deep, p_1_11111111112111111.deep, newfr_0_111111111121111111.deep,
      eventAskUpwfr_0_1111111111211111111.deep, outcuchannelpwfr_0_11111111112111111111.deep,
      outcuchannelpwfr_1_11111111112111111111.deep, p_0_111111111121111111111.deep,
      p_0_1111111111212.deep, p_1_1111111111212.deep, enclave_0_11111111112121.deep,
      newsharedk_0_111111111121211.deep, eventSessionPpkskVsharedk_0_1111111111212111.deep,
      outsharedaencsharedkpkskVrepaencsharedkpkskVloc_0_11111111112121111.deep,
      incdcode_0_111111111121211111.deep, eventProvEdcdecdcode_0_1111111111212111111.deep,
      outdscodesencdcdecdcodesharedk_0_11111111112121111111.deep,
      inskosenc_0_111111111121211111111.deep,
      letkOTPsdecdskoskosencsharedk_0_1111111111212111111111.deep,
      letkOTPsdecdskoskosencsharedk_1_1111111111212111111111.deep,
      letkOTPsdecdskoskosencsharedk_2_1111111111212111111111.deep,
      p_0_11111111112121111111111.deep, p_1_11111111112121111111111.deep,
      incuchannelpwfr_0_111111111121211111111111.deep,
      incuchannelpwfr_1_111111111121211111111111.deep, incypher_0_1111111111212111111111111.deep,
      letchallengesdeccyphersharedk_0_11111111112121111111111111.deep,
      letchallengesdeccyphersharedk_1_11111111112121111111111111.deep,
      letchallengesdeccyphersharedk_2_11111111112121111111111111.deep,
      eventAskpwchallengefrsharedk_0_111111111121211111111111111.deep,
      outhpwhashkOTPchallenge_0_1111111111212111111111111111.deep,
      p_0_11111111112121111111111111111.deep, Rule.premE, Rule.factE, Prem.fact, Term.ev, Term.evs,
      Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] $[$loc]?)

/-- The rule of a step: one of the theory's rules. -/
syntax "rule_cases" ident : tactic

set_option hygiene false in
macro_rules
  | `(tactic| rule_cases $h) => `(tactic| (simp only [deep, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at $h:ident; rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- An action of a step is logged at the step's event. -/
theorem act_of_step {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs)
    {a : DFact} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build DyLean.trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

set_option maxHeartbeats 4000000 in
/-- **The user's `AskU` comes before the enclave's `Ask`**: the enclave reads `fr` from the user's
    message `<pw, fr>` on the private channel `cu`, which the user sends after `AskU(pw, fr)`. -/
theorem asku_before_ask {es pre86 : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ86 : (Rule.model sig eventAskpwchallengefrsharedk_0_111111111121211111111111111.deep).Vars}
    {hs86 : List Nat}
    (hstep86 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre86
        (Rule.model sig eventAskpwchallengefrsharedk_0_111111111121211111111111111.deep) σ86 hs86) :
    ∃ tU, tU < pre86.length +
        (Rule.model sig eventAskpwchallengefrsharedk_0_111111111121211111111111111.deep).nFresh ∧
      ActionAt (build es) tU
        (LAction.user (⟨"AskU", false, [σ86 ⟨"pw.1", .msg⟩, σ86 ⟨"fr.2", .msg⟩]⟩ : DFact)) := by
  -- the premise of step 86
  have hlen86 := hstep86.checks.1
  unfold_rules at hlen86
  obtain ⟨g86_0, rfl⟩ : ∃ g86_0, hs86 = [g86_0] := by
    match hs86, hlen86 with | [g86_0], _ => exact ⟨g86_0, rfl⟩
  have hp86 := hstep86.prem
  unfold_rules at hp86
  obtain ⟨hlt86, hS86⟩ := hp86
  obtain ⟨pre85, r85, σ85, hs85, c85, hc85, hstep85, hf85, hk85⟩ := fact_origin hes hS86
  have hm85 := hstep85.mem
  rule_cases hm85
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc85; rw [hf85] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, ep86, -, -, -, -, ef86, -, -⟩ := hmem
  -- the premise of step 85
  have hlen85 := hstep85.checks.1
  unfold_rules at hlen85
  obtain ⟨g85_0, rfl⟩ : ∃ g85_0, hs85 = [g85_0] := by
    match hs85, hlen85 with | [g85_0], _ => exact ⟨g85_0, rfl⟩
  have hp85 := hstep85.prem
  unfold_rules at hp85
  obtain ⟨hlt85, hS85⟩ := hp85
  obtain ⟨pre84, r84, σ84, hs84, c84, hc84, hstep84, hf84, hk84⟩ := fact_origin hes hS85
  have hm84 := hstep84.mem
  rule_cases hm84
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc84; rw [hf84] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, -, ep85, -, -, -, ef85, -, -⟩ := hmem
  -- the premise of step 84
  have hlen84 := hstep84.checks.1
  unfold_rules at hlen84
  obtain ⟨g84_0, rfl⟩ : ∃ g84_0, hs84 = [g84_0] := by
    match hs84, hlen84 with | [g84_0], _ => exact ⟨g84_0, rfl⟩
  have hp84 := hstep84.prem
  unfold_rules at hp84
  obtain ⟨hlt84, hS84⟩ := hp84
  obtain ⟨pre83, r83, σ83, hs83, c83, hc83, hstep83, hf83, hk83⟩ := fact_origin hes hS84
  have hm83 := hstep83.mem
  rule_cases hm83
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc83; rw [hf83] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, -, ep84, -, -, -, ef84, -, -⟩ := hmem
  -- the premise of step 83
  have hlen83 := hstep83.checks.1
  unfold_rules at hlen83
  obtain ⟨g83_0, rfl⟩ : ∃ g83_0, hs83 = [g83_0] := by
    match hs83, hlen83 with | [g83_0], _ => exact ⟨g83_0, rfl⟩
  have hp83 := hstep83.prem
  unfold_rules at hp83
  obtain ⟨hlt83, hS83⟩ := hp83
  obtain ⟨pre82, r82, σ82, hs82, c82, hc82, hstep82, hf82, hk82⟩ := fact_origin hes hS83
  have hm82 := hstep82.mem
  rule_cases hm82
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc82; rw [hf82] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, ep83, -, -, -, ef83, -, -⟩ := hmem
  -- the premise of step 82
  have hlen82 := hstep82.checks.1
  unfold_rules at hlen82
  obtain ⟨g82_0, g82_1, rfl⟩ : ∃ g82_0 g82_1, hs82 = [g82_0, g82_1] := by
    match hs82, hlen82 with | [g82_0, g82_1], _ => exact ⟨g82_0, g82_1, rfl⟩
  have hp82 := hstep82.prem
  unfold_rules at hp82
  obtain ⟨⟨hlt82, hS82⟩, -⟩ := hp82
  obtain ⟨pre81, r81, σ81, hs81, c81, hc81, hstep81, hf81, hk81⟩ := fact_origin hes hS82
  have hm81 := hstep81.mem
  rule_cases hm81
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc81; rw [hf81] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, ep82, -, -, ef82, -, -⟩ := hmem
  -- the premise of step 81
  have hlen81 := hstep81.checks.1
  unfold_rules at hlen81
  obtain ⟨g81_0, rfl⟩ : ∃ g81_0, hs81 = [g81_0] := by
    match hs81, hlen81 with | [g81_0], _ => exact ⟨g81_0, rfl⟩
  have hp81 := hstep81.prem
  unfold_rules at hp81
  obtain ⟨hlt81, hS81⟩ := hp81
  obtain ⟨pre80, r80, σ80, hs80, c80, hc80, hstep80, hf80, hk80⟩ := fact_origin hes hS81
  have hm80 := hstep80.mem
  rule_cases hm80
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc80; rw [hf80] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨hx81, -⟩ := hmem
  -- the premise of step 80
  have hlen80 := hstep80.checks.1
  unfold_rules at hlen80
  obtain ⟨g80_0, g80_1, rfl⟩ : ∃ g80_0 g80_1, hs80 = [g80_0, g80_1] := by
    match hs80, hlen80 with | [g80_0, g80_1], _ => exact ⟨g80_0, g80_1, rfl⟩
  have hp80 := hstep80.prem
  unfold_rules at hp80
  obtain ⟨-, hlt80, hS80⟩ := hp80
  obtain ⟨pre62, r62, σ62, hs62, c62, hc62, hstep62, hf62, hk62⟩ := fact_origin hes hS80
  have hm62 := hstep62.mem
  rule_cases hm62
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc62; rw [hf62] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  -- the server's `Message(pc, code)`: its code is a fresh value, not a pair
  · obtain ⟨-, hx80⟩ := hmem
  -- the premise of step 62
    have hlen62 := hstep62.checks.1
    unfold_rules at hlen62
    obtain ⟨g62_0, rfl⟩ : ∃ g62_0, hs62 = [g62_0] := by
      match hs62, hlen62 with | [g62_0], _ => exact ⟨g62_0, rfl⟩
    have hp62 := hstep62.prem
    unfold_rules at hp62
    obtain ⟨hlt62, hS62⟩ := hp62
    obtain ⟨pre61, r61, σ61, hs61, c61, hc61, hstep61, hf61, hk61⟩ := fact_origin hes hS62
    have hm61 := hstep61.mem
    rule_cases hm61
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc61; rw [hf61] at hmem)
    all_goals try (unfold_rules at hmem; done)
    all_goals unfold_rules at hmem
    obtain ⟨hcode, -⟩ := hmem
    have hc : σ62 ⟨"code.1", .msg⟩ = freshValue (pre61.length + 0) 32 :=
      hcode.trans (hstep61.fresh 0 (by decide))
    have hv := DyLean.bytes_disjoint.app_rnd (pre61.length + 0) 32
    rw [← hc, ← hx80, ← hx81, appN_of_freeSymN sig (f := "pair") (by decide), node_view] at hv
    cases hv
  -- the user's `Message(cu, <pw, fr>)`, sent after `AskU(pw, fr)`
  obtain ⟨-, hx80⟩ := hmem
  -- the premise of step 62
  have hlen62 := hstep62.checks.1
  unfold_rules at hlen62
  obtain ⟨g62_0, rfl⟩ : ∃ g62_0, hs62 = [g62_0] := by
    match hs62, hlen62 with | [g62_0], _ => exact ⟨g62_0, rfl⟩
  have hp62 := hstep62.prem
  unfold_rules at hp62
  obtain ⟨hlt62, hS62⟩ := hp62
  obtain ⟨pre61, r61, σ61, hs61, c61, hc61, hstep61, hf61, hk61⟩ := fact_origin hes hS62
  have hm61 := hstep61.mem
  rule_cases hm61
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc61; rw [hf61] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, ef62, -, ep62, -, -⟩ := hmem
  have hA := act_of_step hstep61 (a := ⟨"AskU", false, [σ61 ⟨"pw.1", .msg⟩, σ61 ⟨"fr.1", .msg⟩]⟩)
    (by unfold_rules)
  obtain ⟨e1, e2⟩ := pair_inj (hx81.trans hx80)
  refine ⟨pre61.length + (Rule.model sig eventAskUpwfr_0_1111111111211111111.deep).nFresh, by omega, ?_⟩
  rw [ep86, ep85, ep84, ep83, ep82, ef86, ef85, ef84, ef83, ef82, e1, e2, ep62, ef62]
  exact hA

/-- **`valid`**: the file's proof (`Distribution/examples/sapic/export/ExistingSapicModels/OTP/SapicLocOTPExportProofs.lean`). -/
theorem valid_of_file : valid :=
  OTP.valid.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`unic`**: the file's proof (`Distribution/examples/sapic/export/ExistingSapicModels/OTP/SapicXOTPExportProofs.lean`). -/
theorem unic_of_file : unic :=
  OTP.unic.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`unic_2`**: the file's proof (`Distribution/examples/sapic/export/ExistingSapicModels/OTP/SapicXOTPExportProofs.lean`). -/
theorem unic_2_of_file : unic_2 :=
  OTP.unic_2.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`valid_final`** of the derived DyLean model. -/
theorem valid_final_model : DyLean.Holds valid_final.deep := by
  simp only [DyLean.Holds, DSL.Holds, valid_final.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  have hv := (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).1
    valid_of_file
  have hu := (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).1
    unic_of_file
  have hu2 := (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).1
    unic_2_of_file
  simp only [DyLean.Holds, DSL.Holds, valid.deep, unic.deep, unic_2.deep, AllTraces,
    Theory.formula] at hv hu hu2
  have hv' := hv _ (by simpa only [DyLean.theoryData, Theory.transition] using hreach) hlin hres
  have hu' := hu _ (by simpa only [DyLean.theoryData, Theory.transition] using hreach) hlin hres
  have hu2' := hu2 _ (by simpa only [DyLean.theoryData, Theory.transition] using hreach) hlin hres
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, DyLean.theoryData]
    at hv' hu' hu2'
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, DyLean.theoryData]
  intro t1 pw ch hAcc
  obtain ⟨t2, ⟨-, fr, ⟨k, hAsk⟩, -⟩, hlt⟩ := hv' t1 pw ch hAcc
  -- the `Ask` is logged by the enclave's `eventAsk` step, after the user's `AskU(pw, fr)`
  have hAsk' := hAsk
  rw [actionAt_build hd] at hAsk'
  obtain ⟨ri, hri, ha⟩ := hAsk'
  obtain ⟨pre, r, σ, hs, hstep, hj, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  unfold_rules at hact
  obtain ⟨tU, htU, hU⟩ := asku_before_ask hes hstep
  obtain ⟨rfl, -, rfl, -⟩ := hact
  subst hj
  refine ⟨_, tU, _, ⟨k, ⟨⟨⟨hAsk, hU⟩, hlt⟩, htU⟩, fun t5 h5 => hu2' _ _ _ _ _ _ hAsk h5⟩, ?_⟩
  -- `unic`: the user's `AskU(pw, fr)` is the only one
  exact fun t6 h6 => hu' _ _ _ _ hU h6

/-- **`valid_final`**: the model's proof, carried over by `semantics_iff`. -/
theorem valid_final_proof : valid_final :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 valid_final_model

end OTP_ExistingSapicModels_FULL
