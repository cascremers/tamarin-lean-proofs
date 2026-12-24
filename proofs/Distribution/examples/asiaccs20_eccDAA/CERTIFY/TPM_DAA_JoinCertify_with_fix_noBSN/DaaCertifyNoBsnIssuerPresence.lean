import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyNoBsnVerification

namespace TPM_DAA_JoinCertify_with_fix_noBSN.IssuerPresence
open Tamarin.Semantics Unforgeable
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

/-- An execution in which neither issuer participation nor its key reveal was observed. -/
structure History where
  ex : Exe
  valid : Valid ex
  adm : deep.IsAdmissibleTrace ex.trace
  θ : Valuation FV PV
  sorted : θ.RespectsSorts deep.sig
  absent : ∀ t, ¬ Act ex "Alive" [lit "Issuer"] t
  hidden : ∀ t, ¬ Act ex "KeyReveal" [lit "Issuer_KeyReveal",lit "Issuer"] t

abbrev IssuerScalar (H : History) (y : M) :=
  ∃ i σ, Fire H.ex i R[2] σ ∧ F σ "y" = y

private theorem atomic {H : History} {y : M} (key : IssuerScalar H y) :
    ∃ n, y = Term.fresh n := by
  obtain ⟨i,σ,f,rfl⟩ := key
  obtain ⟨n,h⟩ := f.sorted ⟨"y",.fresh⟩
  unfold F Fr
  rw [h]
  exact ⟨n,rfl⟩

/-- Public messages expose pair components and encrypted payloads. A point
of the form y·(r·P1) cannot carry an unrevealed issuer scalar y before issuance. -/
def Allowed (H : History) : M → Prop
  | .fresh x => ¬ IssuerScalar H (.fresh x)
  | .app "pair" [x,y] => Allowed H x ∧ Allowed H y
  | .app "aenc" [x,_] | .app "senc" [x,_] => Allowed H x
  | .app "multp" [x,.app "multp" [_,_]] => ¬ IssuerScalar H x
  | _ => True

private theorem notScalar {H : History} {x : M} (h : Allowed H x) : ¬ IssuerScalar H x := by
  intro key
  obtain ⟨n,rfl⟩ := atomic key
  exact h key

private theorem product {H : History} {x : M} (hx : Allowed H x) (y : M) :
    Allowed H (.app "multp" [x,y]) := by
  by_cases shape : ∃ a b, y = Term.app "multp" [a,b]
  · obtain ⟨a,b,rfl⟩ := shape
    exact notScalar hx
  · rw [Allowed]
    all_goals first
      | exact True.intro
      | (intros; contradiction)
      | (intro a b c eq; exact shape ⟨b,c,(List.cons.inj (List.cons.inj (Term.app.inj eq).2).2).1⟩)
      | (intros; exact absurd (Term.app.inj (by assumption)).1 (by decide +kernel))

private theorem freshAllowed {H : History} {i σ r} (f : Fire H.ex i r σ) (s : String)
    (fr : ⟨"Fr",false,[Q (Fr σ s)]⟩ ∈ (r.inst E σ).premises)
    (different : (r.actions[0]?.map Fact.name) ≠ some "Issuer_Init") :
    Allowed H (F σ s) := by
  obtain ⟨n,hs⟩ := f.sorted ⟨s,.fresh⟩
  have hn : F σ s = Term.fresh n := by unfold F Fr; rw [hs]; rfl
  rw [hn]
  rintro ⟨j,τ,g,e⟩
  have same : Q (Fr σ s) = Q (Fr τ "y") :=
    (classNorm _).symm.trans ((congrArg Q (hn.trans e.symm)).trans (classNorm _))
  have ij := H.ex.fresh_consumers_unique H.valid (fun rr hr p hp => bne_iff_ne.mp
    (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) (Q (Fr σ s)) f.within g.within
    (f.same ▸ fr) (by rw [same,g.same]; exact .tail _ (.head _))
  subst i
  have names := congrArg (fun z : GroundRuleInstance FV PV E => z.actions[0]?.map Fact.name)
    (f.same.symm.trans g.same)
  apply different
  change ((r.actions.map (Fact.inst E σ))[0]?.map Fact.name) = some "Issuer_Init" at names
  simpa only [List.getElem?_map,Option.map_map,Function.comp_def,Fact.inst] using names

variable {H : History} {i : Nat} {σ : GS} {x y : M}
abbrev pair (x y : M) : M := .app "pair" [x,y]
private theorem splitFirst {x : M} (h : Allowed H x) : Allowed H (reduce "fst" [x]) := by
  change Allowed H (rewriteRoot E[0] (.app "fst" [x]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = pair (yes.choose 0) (yes.choose 1) := (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h.1
  · exact True.intro

private theorem splitLast {x : M} (h : Allowed H x) : Allowed H (reduce "snd" [x]) := by
  change Allowed H (rewriteRoot E[1] (.app "snd" [x]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = pair (yes.choose 0) (yes.choose 1) := (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h.2
  · exact True.intro

private theorem asymmetric {x : M} (h : Allowed H x) (y : M) : Allowed H (reduce "adec" [x,y]) := by
  change Allowed H (rewriteRoot E[2] (.app "adec" [x,y]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = Term.app "aenc" [yes.choose 0,.app "pk" [yes.choose 1]] :=
      (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h
  · exact True.intro

private theorem symmetric {x : M} (h : Allowed H x) (y : M) : Allowed H (reduce "sdec" [x,y]) := by
  change Allowed H (rewriteRoot E[3] (.app "sdec" [x,y]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = Term.app "senc" [yes.choose 0,yes.choose 1] :=
      (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h
  · exact True.intro


private def field (xs : List M) (n : Nat) := xs.getD n (lit "missing")

def invariant (H : History) (name : String) (xs : List M) : Prop :=
  let v := field xs
  match name with
  | "In" | "Out" | "K" => Allowed H (v 0)
  | "Pk" => ∃ y, v 2 = Term.app "PkY" [y,lit "P2"] ∧ IssuerScalar H y
  | "Ltk" => v 0 = lit "Issuer"
  | "TPM_AES_Key" => Allowed H (v 1)
  | "TPM_DAA_SK" => Allowed H (v 2)
  | "TPM_Generic_DAA_SK" => Allowed H (atArg 0 (atArg 1 (v 1)))
  | "Host_State_06" => Allowed H (v 4)
  | "Commit" | "Host_State_07" | "Host_Org_Creds" | "Host_Rnd_Creds"
  | "Host_State_08" | "Host_State_09" | "Host_State_10" => False
  | _ => True

abbrev Holds (H : History) (p : GFact FV PV E) := invariant H p.name (p.args.map view)
abbrev Preserves (H : History) (r : Rule) :=
  ∀ {i σ}, Fire H.ex i r σ → (∀ p ∈ r.premises, Holds H (p.inst E σ)) →
    ∀ q ∈ r.conclusions ++ r.actions, Holds H (q.inst E σ)


private theorem rejectJoin (H : History) {i σ} (f : Fire H.ex i R[27] σ)
    (pre : ∀ p ∈ R[27].premises, Holds H (p.inst E σ)) : False := by
  obtain ⟨y,pk,key⟩ := pre _ (.tail _ (.head _))
  have same : X σ "y" = y := (List.cons.inj (Term.app.inj pk).2).1
  have payload := pre _ (.tail _ (.tail _ (.head _)))
  have hb : Allowed H (X σ "B") := payload.2.1
  let check : M := .app "verifyCre1" [V σ "A",.app "PkY" [V σ "y",lit "P2"],V σ "B",lit "P2"]
  let accept : M := .app "accept" []
  have checkBuilt : Built check := ok4 _ rfl (f.sorted ⟨"A",.msg⟩)
    (ok2 _ rfl (f.sorted ⟨"y",.msg⟩) (.pub _)) (f.sorted ⟨"B",.msg⟩) (.pub _)
  have acceptBuilt : Built accept := .app _ _ rfl (by simp)
  have eq := model.sound respects (H.adm.2 deep.restrictions[0] (List.getElem_mem ..) H.θ H.sorted
    (tick i) check checkBuilt accept acceptBuilt ((f.firingAt H.valid).action _ (.tail _ (.tail _ (.head _)))))
  change rewriteRoot E[9] (.app "verifyCre1" [X σ "A",.app "PkY" [X σ "y",lit "P2"],X σ "B",lit "P2"]) = .app "accept" [] at eq
  unfold rewriteRoot at eq
  split at eq
  · rename_i h
    let θ := h.choose
    have pubkey : X σ "y" = θ 2 :=
      congrArg (fun m => atArg 0 (atArg 1 m)) h.choose_spec
    have b : X σ "B" = Term.app "multp" [θ 2,.app "multp" [θ 0,θ 1]] :=
      congrArg (atArg 2) h.choose_spec
    rw [b] at hb
    exact hb ((pubkey.symm.trans same) ▸ key)
  · exact absurd (Term.app.inj eq).1 (by decide +kernel)

private theorem setup (H : History) {r : Rule} (hr : r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13]]) :
    Preserves H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
    | rfl
  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)
  · exact ⟨_,rfl,i,σ,f,rfl⟩
  · have principal : X σ "I" = lit "Issuer" := pre _ (.head _)
    have event := (f.firingAt H.valid).action _ (.head _)
    have name : Q (V σ "I") = Q (lit "Issuer") := (classNorm _).symm.trans (congrArg Q principal)
    change Act H.ex "KeyReveal" [lit "Issuer_KeyReveal", V σ "I"] (tick i) at event
    simp only [Act,List.map_cons,List.map_nil,name] at event
    exact (H.hidden _ event).elim
  · exact pre R[5].premises[0] (.head _)
  · exact freshAllowed (H := H) f "f" (.tail _ (.tail _ (.head _))) (by decide +kernel)
  · exact pre R[12].premises[0] (.head _)

private theorem enrol (H : History) {r : Rule} (hr : r ∈ [R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28]]) :
    Preserves H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
    | rfl
  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)
  all_goals first
    | exact (H.absent _ ((f.firingAt H.valid).action _ (.tail _ (.tail _ (.tail _ (.head _)))))).elim
    | exact (H.absent _ ((f.firingAt H.valid).action _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).elim
    | exact (rejectJoin H f pre).elim
    | exact (show False from pre _ (.head _)).elim
    | (have input := pre _ (.head _); exact input.2.2.2.2.1)

private theorem later (H : History) {r : Rule} (hr : r ∈ [R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36], R[37], R[38]]) :
    Preserves H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
    | rfl
  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)
  all_goals first
    | exact (show False from pre _ (.head _)).elim
    | exact (show False from pre _ (.tail _ (.head _))).elim
    | exact (show False from pre _ (.tail _ (.tail _ (.head _)))).elim
    | exact freshAllowed (H := H) f "g" (.tail _ (.head _)) (by decide +kernel)
    | exact pre R[34].premises[0] (.head _)

private theorem operations (H : History) {r : Rule}
    (hr : r ∈ [R[39], R[40], R[41], R[42], R[43], R[44], R[45], R[46], R[47], R[48], R[49], R[50]]) :
    Preserves H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · exact freshAllowed (H := H) f "x" (.head _) (by decide +kernel)
  · obtain ⟨p,hp⟩ := f.sorted ⟨"x",.pub⟩
    change Allowed H (norm (Pub σ "x"))
    unfold Pub
    rw [hp]
    exact True.intro
  · exact ⟨(pre _ (.head _)),(pre _ (.tail _ (.head _)))⟩
  · exact splitFirst (x := X σ "x1") (pre _ (.head _))
  · exact splitLast (x := X σ "x1") (pre _ (.head _))
  · have a := (pre _ (.head _))
    exact a
  · exact asymmetric (x := X σ "x1") (pre _ (.head _)) (X σ "x2")
  · have a := (pre _ (.head _))
    exact a
  · exact symmetric (x := X σ "x1") (pre _ (.head _)) (X σ "x2")

private theorem functions (H : History) {r : Rule}
    (hr : r ∈ [R[51], R[52], R[53], R[54], R[55], R[56], R[57], R[58], R[59], R[60], R[61], R[62], R[63], R[64], R[65], R[66], R[67], R[68], R[69], R[70], R[71], R[72], R[73], R[74], R[75], R[76], R[77], R[78], R[79], R[80], R[81], R[82], R[83], R[84], R[85], R[86], R[87], R[88], R[89], R[90], R[91], R[92], R[93], R[94], R[95], R[96], R[97], R[98], freshRule]) :
    Preserves H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact product (x := X σ "x1") (pre _ (.head _)) (X σ "x2")
  · change Allowed H (rewriteRoot E[4] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Allowed H (rewriteRoot E[8] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Allowed H (rewriteRoot E[7] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Allowed H (rewriteRoot E[5] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Allowed H (rewriteRoot E[6] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Allowed H (rewriteRoot E[9] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Allowed H (rewriteRoot E[10] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Allowed H (rewriteRoot E[11] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Allowed H (rewriteRoot E[12] _)
    unfold rewriteRoot
    split <;> exact True.intro


theorem preserves (H : History) {r : Rule} (hr : r ∈ R ++ [freshRule]) : Preserves H r := by
  change r ∈ ([R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13]] ++
    [R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28]] ++
    [R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36], R[37], R[38]] ++
    [R[39], R[40], R[41], R[42], R[43], R[44], R[45], R[46], R[47], R[48], R[49], R[50]] ++
    [R[51], R[52], R[53], R[54], R[55], R[56], R[57], R[58], R[59], R[60], R[61], R[62], R[63], R[64], R[65], R[66], R[67], R[68], R[69], R[70], R[71], R[72], R[73], R[74], R[75], R[76], R[77], R[78], R[79], R[80], R[81], R[82], R[83], R[84], R[85], R[86], R[87], R[88], R[89], R[90], R[91], R[92], R[93], R[94], R[95], R[96], R[97], R[98], freshRule]) at hr
  simp only [List.mem_append] at hr
  rcases hr with (((h | h) | h) | h) | h
  · exact setup H h
  · exact enrol H h
  · exact later H h
  · exact operations H h
  · exact functions H h

end TPM_DAA_JoinCertify_with_fix_noBSN.IssuerPresence
