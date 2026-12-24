import Distribution.examples.accountability.Shared.WhoDunitSigningSafety

namespace WhoDunit.Blame
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def report (signer value : String) : TheoryTerm :=
  .app "sig" [.app "pair" [.var ⟨"sid.1",.msg⟩,.var ⟨value,.msg⟩],.app "sk" [.var ⟨signer,.pub⟩]]
private abbrev senderReport := report "x.1" "v.1"
private abbrev auditorReport := report "y.1" "v.2"
private abbrev disclosedKey : TheoryTerm := .app "sk" [.var ⟨"p.1",.pub⟩]

private def additional (r : Tamarin.Semantics.Rule) : List TheoryTerm := match r.name with
  | "outcSAsidvsigsidvskx_0_111111121111111" | "outcSAsidvsigsidvskx_1_111111121111111" | "outcSJsidvsigsidvskx_0_1111111211111111" | "outcSJsidvsigsidvskx_1_1111111211111111" => [senderReport]
  | "outcAJsidvsigssigsidvsky_0_1111111211112111" | "outcAJsidvsigssigsidvsky_1_1111111211112111" => [auditorReport]
  | "outcskpsidcSAcSJ_0_1111111211211111" | "outcskpsidcSAcSJ_1_1111111211211111" | "outcskpsidcSAcAJ_0_11111112112111121" | "outcskpsidcSAcAJ_1_11111112112111121" => [disclosedKey]
  | _ => []

private theorem additionalSafe {ctx} (w : Investigation ctx) {i r σ} (f : Fired ctx.ex i r σ)
    (hr : r ∈ R ++ [freshRule]) (pre : ∀ p ∈ r.premises, Good w (p.inst E σ))
    (t : TheoryTerm) (mem : t ∈ additional r) : Safe w (v (t.inst σ)) := by
  have found : (r,t) ∈ (R ++ [freshRule]).flatMap (fun rule => (additional rule).map (fun a => (rule,a))) :=
    List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨t,mem,rfl⟩⟩
  change (r,t) ∈ [(R[19],senderReport),
    (R[20],senderReport),
    (R[22],senderReport),
    (R[23],senderReport),
    (R[33],auditorReport),
    (R[34],auditorReport),
    (R[73],disclosedKey),
    (R[74],disclosedKey),
    (R[79],disclosedKey),
    (R[80],disclosedKey)] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with h | h | h | h | h | h | h | h | h | h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · have evidenceAt := fromPremise ctx f R[19].premises[0] (.head _) (by change "State_111111121111111" ∈ _; decide +kernel)
    exact senderSigns w (availableSafe (w := w) (r := R[19]) pre (.var ⟨"sid.1",.msg⟩) (by decide +kernel))
      (availableSafe (w := w) (r := R[19]) pre (.var ⟨"v.1",.msg⟩) (by decide +kernel)) evidenceAt
  · have evidenceAt := fromPremise ctx f R[20].premises[0] (.head _) (by change "State_111111121111111" ∈ _; decide +kernel)
    exact senderSigns w (availableSafe (w := w) (r := R[20]) pre (.var ⟨"sid.1",.msg⟩) (by decide +kernel))
      (availableSafe (w := w) (r := R[20]) pre (.var ⟨"v.1",.msg⟩) (by decide +kernel)) evidenceAt
  · have evidenceAt := fromPremise ctx f R[22].premises[0] (.head _) (by change "State_1111111211111111" ∈ _; decide +kernel)
    exact senderSigns w (availableSafe (w := w) (r := R[22]) pre (.var ⟨"sid.1",.msg⟩) (by decide +kernel))
      (availableSafe (w := w) (r := R[22]) pre (.var ⟨"v.1",.msg⟩) (by decide +kernel)) evidenceAt
  · have evidenceAt := fromPremise ctx f R[23].premises[0] (.head _) (by change "State_1111111211111111" ∈ _; decide +kernel)
    exact senderSigns w (availableSafe (w := w) (r := R[23]) pre (.var ⟨"sid.1",.msg⟩) (by decide +kernel))
      (availableSafe (w := w) (r := R[23]) pre (.var ⟨"v.1",.msg⟩) (by decide +kernel)) evidenceAt
  · have evidenceAt := fromPremise ctx f R[33].premises[0] (.head _) (by change "State_1111111211112111" ∈ _; decide +kernel)
    exact auditorSigns w (availableSafe (w := w) (r := R[33]) pre (.var ⟨"sid.1",.msg⟩) (by decide +kernel))
      (availableSafe (w := w) (r := R[33]) pre (.var ⟨"v.2",.msg⟩) (by decide +kernel)) evidenceAt
  · have evidenceAt := fromPremise ctx f R[34].premises[0] (.head _) (by change "State_1111111211112111" ∈ _; decide +kernel)
    exact auditorSigns w (availableSafe (w := w) (r := R[34]) pre (.var ⟨"sid.1",.msg⟩) (by decide +kernel))
      (availableSafe (w := w) (r := R[34]) pre (.var ⟨"v.2",.msg⟩) (by decide +kernel)) evidenceAt
  · have evidenceAt := fromPremise ctx f R[73].premises[0] (.head _) (by change "State_1111111211211111" ∈ _; decide +kernel)
    change P σ "p.1" ≠ w.sender
    intro same
    exact w.honest (same ▸ evidenceAt)
  · have evidenceAt := fromPremise ctx f R[74].premises[0] (.head _) (by change "State_1111111211211111" ∈ _; decide +kernel)
    change P σ "p.1" ≠ w.sender
    intro same
    exact w.honest (same ▸ evidenceAt)
  · have evidenceAt := fromPremise ctx f R[79].premises[0] (.head _) (by change "State_11111112112111121" ∈ _; decide +kernel)
    change P σ "p.1" ≠ w.sender
    intro same
    exact w.honest (same ▸ evidenceAt)
  · have evidenceAt := fromPremise ctx f R[80].premises[0] (.head _) (by change "State_11111112112111121" ∈ _; decide +kernel)
    change P σ "p.1" ≠ w.sender
    intro same
    exact w.honest (same ▸ evidenceAt)

private def covered (r : Tamarin.Semantics.Rule) := (r.conclusions ++ r.actions).all (fun p =>
  p.args.all (derivable (available r ++ additional r) 8))

private theorem ruleCheck : (R ++ [freshRule]).all covered = true := by decide +kernel

theorem goodStep {ctx} (w : Investigation ctx) {i r σ} (f : Fired ctx.ex i r σ)
    (hr : r ∈ R ++ [freshRule]) (pre : ∀ p ∈ r.premises, Good w (p.inst E σ))
    (p : Tamarin.Semantics.Fact TheoryTerm) (hp : p ∈ r.conclusions ++ r.actions) : Good w (p.inst E σ) := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  have checked := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ruleCheck r hr) p hp) t ht
  exact deriveSafe w _ σ f.sorted (fun a h => (List.mem_append.mp h).elim
    (availableSafe pre a) (additionalSafe w f hr pre a)) _ t checked

/-- Two different values verified by the judge would both have to be the one
value chosen by this sender session. -/
theorem corruptionOfBlame (ctx : Context) {i σ} (f : Fired ctx.ex i R[58] σ) : Corrupted ctx.ex (P σ "x.1") := by
  apply Classical.byContradiction
  intro honest
  obtain ⟨session,first,second,ne⟩ := fromPremise ctx f R[58].premises[0] (.head _)
    (by change "State_11111112111211111121" ∈ _; decide +kernel)
  let w : Investigation ctx := ⟨X σ "sid.1",P σ "x.1",P σ "y.1",session,honest⟩
  have safe := f.premise_invariant ctx.valid (Good w) (goodStep w) R[58].premises[0] (.head _)
  have one : Safe w (X σ "sig1_s.1") := safe _ (List.getElem_mem (n := 7) (by change 7 < 13; decide))
  have two : Safe w (X σ "sig2_s.1") := safe _ (List.getElem_mem (n := 8) (by change 8 < 13; decide))
  change signedBy (X σ "sig1_s.1") (X σ "sid.1") (X σ "v_s.1") (P σ "x.1") at first
  change signedBy (X σ "sig2_s.1") (X σ "sid.1") (X σ "v_a.1") (P σ "x.1") at second
  rw [first] at one
  rw [second] at two
  exact ne (chosenValue ctx.valid (one.2 _ rfl rfl) (two.2 _ rfl rfl))

end WhoDunit.Blame
