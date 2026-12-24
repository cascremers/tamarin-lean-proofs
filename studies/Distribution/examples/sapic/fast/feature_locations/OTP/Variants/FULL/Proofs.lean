/- Proofs about `OTP.spthy` read with `-D=FULL`
(`examples/sapic/fast/feature-locations/OTP+FULL.spthy`).

Tamarin's proofs of the lemmas below hold of this configuration only: the file's proofs do not
give them (design decision D415). Each is proved in the DyLean model that `#tamarin_dylean`
derives from the configuration's theory, with Bob DyLean's method: `<lemma>_model` follows a
trace back through the rule instances that logged its actions and concluded their premises, and
uses the restrictions; `<lemma>_proof` carries it to Tamarin's semantics with the model's
`semantics_iff`, which `#tamarin_model_correspondence` proves for this theory. -/
import Distribution.examples.sapic.fast.feature_locations.OTP.Variants.FULL.Theory
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.Secrecy
import Generated.SemanticResults.Distribution.examples.sapic.fast.feature_locations.OTP.SapicLocOTPProofs
import Generated.SemanticResults.Distribution.examples.sapic.fast.feature_locations.OTP.SapicXOTPLocProofs
import Tamarin.Proofs.Restrictions

#tamarin_dylean OTP_feature_locations_FULL.deep as OTP_feature_locations_FULL.DyLean

namespace OTP_feature_locations_FULL.DyLean
#tamarin_model_correspondence
end OTP_feature_locations_FULL.DyLean

namespace OTP_feature_locations_FULL
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- The rules' data, unfolded: premises, actions and conclusions of an instance as `DFact`s. -/
syntax "unfold_rules" (Lean.Parser.Tactic.location)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| unfold_rules $[$loc]?) => `(tactic| simp (config := {decide := true}) [Rule.model,
      ReportRule.deep, Init.deep, newskV_0_.deep, newpcchannel_0_1.deep, newcuchannel_0_11.deep,
      newpw_0_111.deep, eventChancuchannel_0_1111.deep, eventChanpcchannel_0_11111.deep,
      outpw_0_111111.deep, eventKeyskV_0_1111111.deep, outpkskV_0_11111111.deep,
      p_0_111111111.deep, p_1_111111111.deep, p_0_1111111111.deep,
      userpcchannelcuchannelpw_0_11111111111.deep, inpcchannelcode_0_111111111111.deep,
      inpcchannelcode_1_111111111111.deep, eventProvUcode_0_1111111111111.deep,
      outcdecode_0_11111111111111.deep, p_0_111111111111111.deep, p_1_111111111111111.deep,
      newfr_0_1111111111111111.deep, eventAskUpwfr_0_11111111111111111.deep,
      outcuchannelpwfr_0_111111111111111111.deep, outcuchannelpwfr_1_111111111111111111.deep,
      p_0_1111111111111111111.deep, p_0_11111111112.deep, p_1_11111111112.deep,
      p_0_111111111121.deep, enclavepkskVcuchannelpw_0_1111111111211.deep,
      newsharedk_0_11111111112111.deep, eventSessionPpkskVsharedk_0_111111111121111.deep,
      outsharedaencsharedkpkskVrepaencsharedkpkskVloc_0_1111111111211111.deep,
      incdcode_0_11111111112111111.deep, eventProvEdcdecdcode_0_111111111121111111.deep,
      outdscodesencdcdecdcodesharedk_0_1111111111211111111.deep,
      inskosenc_0_11111111112111111111.deep, p_0_111111111121111111111.deep,
      p_1_111111111121111111111.deep, incuchannelpwfr_0_1111111111211111111111.deep,
      incuchannelpwfr_1_1111111111211111111111.deep, incypher_0_11111111112111111111111.deep,
      eventAskpwsdeccyphersharedkfrsharedk_0_111111111121111111111111.deep,
      outhpwhashsdecdskoskosencsharedksdeccyphersharedk_0_1111111111211111111111111.deep,
      p_0_11111111112111111111111111.deep, p_0_1111111111212.deep, p_1_1111111111212.deep,
      serverskVpcchannelpw_0_11111111112121.deep, inshare_0_111111111121211.deep,
      letcyphersigneddsharedshare_0_1111111111212111.deep,
      letcyphersigneddsharedshare_1_1111111111212111.deep,
      ifaencadeccypherskVpkskVcheckrepsignedloc_0_11111111112121111.deep,
      ifaencadeccypherskVpkskVcheckrepsignedloc_1_11111111112121111.deep,
      eventSessionVpkskVadeccypherskV_0_111111111121211111.deep,
      newcode_0_1111111111212111111.deep, outpcchannelcode_0_11111111112121111111.deep,
      outpcchannelcode_1_11111111112121111111.deep, insccypher_0_111111111121211111111.deep,
      ifsdecdscodesccypheradeccypherskVcode_0_1111111111212111111111.deep,
      ifsdecdscodesccypheradeccypherskVcode_1_1111111111212111111111.deep,
      eventProvScode_0_11111111112121111111111.deep, newkOTP_0_111111111121211111111111.deep,
      outskosenckOTPadeccypherskV_0_1111111111212111111111111.deep,
      p_0_11111111112121111111111111.deep, p_1_11111111112121111111111111.deep,
      newchallenge_0_111111111121211111111111111.deep,
      eventChallchallengeadeccypherskV_0_1111111111212111111111111111.deep,
      outsencchallengeadeccypherskV_0_11111111112121111111111111111.deep,
      inhashed_0_111111111121211111111111111111.deep,
      ifhashedhpwhashkOTPchallenge_0_1111111111212111111111111111111.deep,
      ifhashedhpwhashkOTPchallenge_1_1111111111212111111111111111111.deep,
      eventAcceptpwchallenge_0_11111111112121111111111111111111.deep,
      p_0_111111111121211111111111111111111.deep, p_0_11111111112121111111111111111112.deep,
      p_0_11111111112121111111112.deep, p_0_111111111121211112.deep, Rule.premE, Rule.factE,
      Prem.fact, Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?,
      List.findIdx?.go] $[$loc]?)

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
theorem asku_before_ask {es pre42 : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ42 : (Rule.model sig eventAskpwsdeccyphersharedkfrsharedk_0_111111111121111111111111.deep).Vars}
    {hs42 : List Nat}
    (hstep42 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre42
        (Rule.model sig eventAskpwsdeccyphersharedkfrsharedk_0_111111111121111111111111.deep) σ42 hs42) :
    ∃ tU, tU < pre42.length +
        (Rule.model sig eventAskpwsdeccyphersharedkfrsharedk_0_111111111121111111111111.deep).nFresh ∧
      ActionAt (build es) tU
        (LAction.user (⟨"AskU", false, [σ42 ⟨"pw.1", .msg⟩, σ42 ⟨"fr.2", .msg⟩]⟩ : DFact)) := by
  -- the premise of step 42
  have hlen42 := hstep42.checks.1
  unfold_rules at hlen42
  obtain ⟨g42_0, rfl⟩ : ∃ g42_0, hs42 = [g42_0] := by
    match hs42, hlen42 with | [g42_0], _ => exact ⟨g42_0, rfl⟩
  have hp42 := hstep42.prem
  unfold_rules at hp42
  obtain ⟨hlt42, hS42⟩ := hp42
  obtain ⟨pre41, r41, σ41, hs41, c41, hc41, hstep41, hf41, hk41⟩ := fact_origin hes hS42
  have hm41 := hstep41.mem
  rule_cases hm41
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc41; rw [hf41] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, -, ep42, -, -, -, ef42⟩ := hmem
  -- the premise of step 41
  have hlen41 := hstep41.checks.1
  unfold_rules at hlen41
  obtain ⟨g41_0, g41_1, rfl⟩ : ∃ g41_0 g41_1, hs41 = [g41_0, g41_1] := by
    match hs41, hlen41 with | [g41_0, g41_1], _ => exact ⟨g41_0, g41_1, rfl⟩
  have hp41 := hstep41.prem
  unfold_rules at hp41
  obtain ⟨⟨hlt41, hS41⟩, -⟩ := hp41
  obtain ⟨pre40, r40, σ40, hs40, c40, hc40, hstep40, hf40, hk40⟩ := fact_origin hes hS41
  have hm40 := hstep40.mem
  rule_cases hm40
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc40; rw [hf40] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, ep41, -, -, -, ef41⟩ := hmem
  -- the premise of step 40
  have hlen40 := hstep40.checks.1
  unfold_rules at hlen40
  obtain ⟨g40_0, rfl⟩ : ∃ g40_0, hs40 = [g40_0] := by
    match hs40, hlen40 with | [g40_0], _ => exact ⟨g40_0, rfl⟩
  have hp40 := hstep40.prem
  unfold_rules at hp40
  obtain ⟨hlt40, hS40⟩ := hp40
  obtain ⟨pre39, r39, σ39, hs39, c39, hc39, hstep39, hf39, hk39⟩ := fact_origin hes hS40
  have hm39 := hstep39.mem
  rule_cases hm39
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc39; rw [hf39] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨hx40, -⟩ := hmem
  -- the premise of step 39
  have hlen39 := hstep39.checks.1
  unfold_rules at hlen39
  obtain ⟨g39_0, g39_1, rfl⟩ : ∃ g39_0 g39_1, hs39 = [g39_0, g39_1] := by
    match hs39, hlen39 with | [g39_0, g39_1], _ => exact ⟨g39_0, g39_1, rfl⟩
  have hp39 := hstep39.prem
  unfold_rules at hp39
  obtain ⟨-, hlt39, hS39⟩ := hp39
  obtain ⟨pre23, r23, σ23, hs23, c23, hc23, hstep23, hf23, hk23⟩ := fact_origin hes hS39
  have hm23 := hstep23.mem
  rule_cases hm23
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc23; rw [hf23] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  -- the user's `Message(cu, <pw, fr>)`, sent after `AskU(pw, fr)`
  · obtain ⟨-, hx39⟩ := hmem
  -- the premise of step 23
    have hlen23 := hstep23.checks.1
    unfold_rules at hlen23
    obtain ⟨g23_0, rfl⟩ : ∃ g23_0, hs23 = [g23_0] := by
      match hs23, hlen23 with | [g23_0], _ => exact ⟨g23_0, rfl⟩
    have hp23 := hstep23.prem
    unfold_rules at hp23
    obtain ⟨hlt23, hS23⟩ := hp23
    obtain ⟨pre22, r22, σ22, hs22, c22, hc22, hstep22, hf22, hk22⟩ := fact_origin hes hS23
    have hm22 := hstep22.mem
    rule_cases hm22
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc22; rw [hf22] at hmem)
    all_goals try (unfold_rules at hmem; done)
    all_goals unfold_rules at hmem
    obtain ⟨-, -, ef23, -, ep23, -⟩ := hmem
    have hA := act_of_step hstep22 (a := ⟨"AskU", false, [σ22 ⟨"pw.1", .msg⟩, σ22 ⟨"fr.1", .msg⟩]⟩)
      (by unfold_rules)
    obtain ⟨e1, e2⟩ := pair_inj (hx40.trans hx39)
    refine ⟨pre22.length + (Rule.model sig eventAskUpwfr_0_11111111111111111.deep).nFresh, by omega, ?_⟩
    rw [ep42, ep41, ef42, ef41, e1, e2, ep23, ef23]
    exact hA
  -- the server's `Message(pc, code)`: its code is a fresh value, not a pair
  obtain ⟨-, hx39⟩ := hmem
  -- the premise of step 23
  have hlen23 := hstep23.checks.1
  unfold_rules at hlen23
  obtain ⟨g23_0, rfl⟩ : ∃ g23_0, hs23 = [g23_0] := by
    match hs23, hlen23 with | [g23_0], _ => exact ⟨g23_0, rfl⟩
  have hp23 := hstep23.prem
  unfold_rules at hp23
  obtain ⟨hlt23, hS23⟩ := hp23
  obtain ⟨pre54, r54, σ54, hs54, c54, hc54, hstep54, hf54, hk54⟩ := fact_origin hes hS23
  have hm54 := hstep54.mem
  rule_cases hm54
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc54; rw [hf54] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, -, -, -, -, hcode⟩ := hmem
  have hc : σ23 ⟨"code.3", .msg⟩ = freshValue (pre54.length + 0) 32 :=
    hcode.trans (hstep54.fresh 0 (by decide))
  have hv := DyLean.bytes_disjoint.app_rnd (pre54.length + 0) 32
  rw [← hc, ← hx39, ← hx40, appN_of_freeSymN sig (f := "pair") (by decide), node_view] at hv
  cases hv

/-- **`valid`**: the file's proof (`Distribution/examples/sapic/fast/feature_locations/OTP/SapicLocOTPProofs.lean`). -/
theorem valid_of_file : valid :=
  OTP.valid.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`unic`**: the file's proof (`Distribution/examples/sapic/fast/feature_locations/OTP/SapicXOTPLocProofs.lean`). -/
theorem unic_of_file : unic :=
  OTP.unic.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`unic_2`**: the file's proof (`Distribution/examples/sapic/fast/feature_locations/OTP/SapicXOTPLocProofs.lean`). -/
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

end OTP_feature_locations_FULL
