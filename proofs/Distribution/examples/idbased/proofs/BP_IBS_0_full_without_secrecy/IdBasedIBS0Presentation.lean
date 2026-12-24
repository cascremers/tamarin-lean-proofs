import Distribution.examples.idbased.BP_IBS_0.Theory
import Distribution.examples.idbased.proofs.BP_IBS_0_full_without_secrecy.Theory
import Tamarin.Semantics.Lemmas

/-! The printed IBS0 presentation repeats the projection equations, reorders
function declarations and reverses the arguments of the symmetric pairing
in two rules. We show that every admissible execution of the source theory
has the same observations in the printed presentation. This one direction
suffices to pull back universal properties. -/

namespace IBS0Presentation
open Tamarin.Semantics
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev A := BP_IBS_0.deep
abbrev B := BP_IBS_0__BPIBS_0_ORACLE_auth_4005.deep
abbrev E := A.sig.equations
abbrev D := B.sig.equations
abbrev M := Msg FV PV
abbrev Q := Msg.cls (FreshValue := FV) (PublicConstant := PV)
abbrev F (e : List Equation) := GFact FV PV e
abbrev G (e : List Equation) := GroundRuleInstance FV PV e
abbrev S (e : List Equation) := State FV PV e
abbrev GS := GSubst FV PV

theorem included : ∀ e ∈ E, e ∈ D := fun _ h => (show E ⊆ D by decide +kernel) h
theorem reflected : ∀ e ∈ D, e ∈ E := fun _ h => (show D ⊆ E by decide +kernel) h

def forward : MsgE FV PV E → MsgE FV PV D :=
  Quotient.lift (Q D) (fun _ _ h => Quotient.sound (EqE.mono included h))
def back : MsgE FV PV D → MsgE FV PV E :=
  Quotient.lift (Q E) (fun _ _ h => Quotient.sound (EqE.mono reflected h))
theorem left (x : MsgE FV PV E) : back (forward x) = x := by induction x using Quotient.inductionOn; rfl
theorem right (x : MsgE FV PV D) : forward (back x) = x := by induction x using Quotient.inductionOn; rfl

def send (p : F E) : F D := ⟨p.name,p.persistent,p.args.map forward⟩
def pull (p : F D) : F E := ⟨p.name,p.persistent,p.args.map back⟩
@[simp] theorem pullSend (p : F E) : pull (send p) = p := by
  cases p; simp [pull,send,List.map_map,Function.comp_def,left]
@[simp] theorem sendPull (p : F D) : send (pull p) = p := by
  cases p; simp [pull,send,List.map_map,Function.comp_def,right]
theorem inst (σ : GS) (p : Fact TheoryTerm) : send (p.inst E σ) = p.inst D σ := by
  cases p; simp only [send,Fact.inst,List.map_map]; rfl

def label (g : G E) : G D := ⟨g.premises.map send,g.actions.map send,g.conclusions.map send⟩
theorem ground (σ : GS) (r : Rule) : label (r.inst E σ) = r.inst D σ := by
  simp [label,Rule.inst,List.map_map,Function.comp_def,inst]

theorem symmPair (a b : M) : EqE D (.app "em" [a,b]) (.app "em" [b,a]) := by
  exact EqE.inst (List.getElem_mem (l := D) (n := 12) (by decide)) (fun n => if n = 3 then a else b)

abbrev orig := A.protocolAndDeductionRules
abbrev printed := B.protocolAndDeductionRules

abbrev msg (σ : GS) (s : String) := σ ⟨s,.msg⟩
abbrev nonce (σ : GS) (s : String) := σ ⟨s,.fresh⟩
abbrev pub (x : String) : M := .pub x.toUTF8
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev body (a b : String) (key : M) := pair (pub a) (pair (pub b) key)
abbrev key (x y : M) : M := .app "KDF" [.app "em" [x,y]]
abbrev mul (x y : M) : M := .app "pmult" [x,y]
theorem keySymm (a b : M) : EqE D (key a b) (key b a) :=
  .cong "KDF" [] [] (symmPair a b)
theorem bodySymm (x y : String) (a b : M) :
    Q D (body x y (key a b)) = Q D (body x y (key b a)) :=
  Quotient.sound (EqE.cong "pair" [pub x] [] (.cong "pair" [pub y] [] (keySymm a b)))

theorem responder (σ : GS) : orig[7].inst D σ = printed[7].inst D σ := by
  let a := mul (nonce σ "b") (msg σ "Auth_pk")
  let b := msg σ "ini_share"
  let part := fun x y => (⟨(orig[7].inst D σ).premises,
    (orig[7].inst D σ).actions.take 5 ++ [⟨"Running",false,[Q D (msg σ "Resp"),Q D (msg σ "Ini"),x]⟩],
    [(orig[7].conclusions[0].inst D σ),⟨"St_Resp_1",false,
      (orig[7].conclusions[1].inst D σ).args.take 9 ++ [y]⟩]⟩ : G D)
  have eq : Q D (key a b) = Q D (key b a) := Quotient.sound (keySymm a b)
  have both := congr (congrArg part (bodySymm "Responder" "Initiator" a b)) eq
  exact both

theorem initiator (σ : GS) : orig[8].inst D σ = printed[8].inst D σ := by
  let a := mul (nonce σ "a") (msg σ "Auth_pk")
  let b := msg σ "resp_share"
  let part := fun x y => (⟨(orig[8].inst D σ).premises,
    (orig[8].inst D σ).actions.take 3 ++ [⟨"Secret",false,[Q D (pub "KEY"), Q D (msg σ "Ini"),y]⟩,
      (orig[8].actions[4].inst D σ),
      ⟨"Running",false,[Q D (msg σ "Ini"),Q D (msg σ "Resp"),x]⟩,
      ⟨"Commit",false,[Q D (msg σ "Ini"),Q D (msg σ "Resp"),x]⟩],
    (orig[8].inst D σ).conclusions⟩ : G D)
  have eq : Q D (key a b) = Q D (key b a) := Quotient.sound (keySymm a b)
  have both := congr (congrArg part (bodySymm "Initiator" "Responder" a b)) eq
  exact both

theorem symbols : A.sig.funs.Perm B.sig.funs := by decide +kernel

theorem symbol (f : FunctionSymbolName) (n : Nat) :
    A.sig.hasSym f n = B.sig.hasSym f n := symbols.any_eq

theorem domain (s : MSort) (t : M) : InDomain A.sig s t ↔ InDomain B.sig s t := by
  cases s
  · constructor
    · intro h
      induction (show Msg.Built A.sig t from h) with
      | fresh n => exact .fresh n
      | pub p => exact .pub p
      | app f xs hn hp ih => exact .app f xs ((symbol f _).symm.trans hn) (fun u hu => ih u hu (hp u hu))
      | nat t hn _ => contradiction
    · intro h
      induction (show Msg.Built B.sig t from h) with
      | fresh n => exact .fresh n
      | pub p => exact .pub p
      | app f xs hn hp ih => exact .app f xs ((symbol f _).trans hn) (fun u hu => ih u hu (hp u hu))
      | nat t hn _ => contradiction
  all_goals exact Iff.rfl

theorem sorted (σ : GS) : σ.RespectsSorts A.sig ↔ σ.RespectsSorts B.sig :=
  forall_congr' (fun x => domain x.sort (σ x))

theorem corresponding (σ : GS) (r : Rule) (hr : r ∈ orig ++ [freshRule]) :
    ∃ r' ∈ printed ++ [freshRule], r.inst D σ = r'.inst D σ := by
  unfold orig at hr
  rw [Theory.protocolAndDeductionRules, List.mem_append, List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · change r ∈ [orig[0],orig[1],orig[2],orig[3],orig[4],orig[5],orig[6],orig[7],orig[8],orig[9]] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨printed[0],List.mem_append_left _ (List.getElem_mem ..),rfl⟩
    · exact ⟨printed[1],List.mem_append_left _ (List.getElem_mem ..),rfl⟩
    · exact ⟨printed[2],List.mem_append_left _ (List.getElem_mem ..),rfl⟩
    · exact ⟨printed[3],List.mem_append_left _ (List.getElem_mem ..),rfl⟩
    · exact ⟨printed[4],List.mem_append_left _ (List.getElem_mem ..),rfl⟩
    · exact ⟨printed[5],List.mem_append_left _ (List.getElem_mem ..),rfl⟩
    · exact ⟨printed[6],List.mem_append_left _ (List.getElem_mem ..),rfl⟩
    · exact ⟨printed[7],List.mem_append_left _ (List.getElem_mem ..),responder σ⟩
    · exact ⟨printed[8],List.mem_append_left _ (List.getElem_mem ..),initiator σ⟩
    · exact ⟨printed[9],List.mem_append_left _ (List.getElem_mem ..),rfl⟩
  · have perm : (messageDeductionRules A.sig).Perm (messageDeductionRules B.sig) :=
      List.Perm.append_left [outRule,inRule,freshKRule,pubKRule] (symbols.map appKRule)
    exact ⟨r,List.mem_append_left _ (List.mem_append_right _ (perm.mem_iff.mp hr)),rfl⟩
  · exact ⟨r,List.mem_append_right _ hr,rfl⟩

def state (s : S E) : S D := fun p => s (pull p)
theorem count (l : List (F E)) (p : F D) :
    Multiset.ofList (l.map send) p = Multiset.ofList l (pull p) := by
  classical
  unfold Multiset.ofList
  induction l with
  | nil => rfl
  | cons a xs ih =>
    have eq : send a = p ↔ a = pull p := ⟨fun h => by rw [← h,pullSend],fun h => by rw [h,sendPull]⟩
    simp only [List.map_cons,List.count_cons,ih,beq_iff_eq,eq]

theorem counts (l : List (F E)) (p : F D) :
    lfacts (l.map send) p = lfacts l (pull p) ∧ pfacts (l.map send) p = pfacts l (pull p) := by
  unfold lfacts pfacts
  rw [List.filter_map,List.filter_map,count,count]
  exact ⟨rfl,rfl⟩

theorem preserves {s s' : S E} {g : G E} (h : Steps A.sig orig s g s') :
    Steps B.sig printed (state s) (label g) (state s') := by
  obtain ⟨⟨r,hr,σ,ok,e⟩,rfl,lin,pers⟩ := h
  obtain ⟨r',hr',eq⟩ := corresponding σ r hr
  refine ⟨⟨r',hr',σ,(sorted σ).mp ok,by rw [e,ground,eq]⟩,?_,?_,?_⟩
  · funext p
    unfold state label Multiset.union Multiset.diff
    rw [count,(counts ..).1]
  · intro p
    exact (counts g.premises p).1 ▸ lin (pull p)
  · intro p h
    apply pers
    change 0 < pfacts _ _
    rw [← (counts _ p).2]
    exact h

def seq (s : StepSequence FV PV E) : StepSequence FV PV D :=
  s.map (fun p => (label p.1,state p.2))

theorem flow {s : S E} {xs : StepSequence FV PV E} (h : followsSteps A.sig orig s xs) :
    followsSteps B.sig printed (state s) (seq xs) := by
  induction xs generalizing s with
  | nil => exact trivial
  | cons a xs ih => exact ⟨preserves h.1, ih h.2⟩

def unlabel (g : G D) : G E := ⟨g.premises.map pull,g.actions.map pull,g.conclusions.map pull⟩
theorem unlabelLabel (g : G E) : unlabel (label g) = g := by
  cases g; simp [label,unlabel,List.map_map,Function.comp_def]

theorem fresh {xs : StepSequence FV PV E} (h : freshValuesUnique xs) :
    freshValuesUnique (seq xs) := by
  intro i j n l r
  have reflect {k : Nat} (e : (seq xs)[k]?.map Prod.fst = some (freshInst n)) :
      xs[k]?.map Prod.fst = some (freshInst (back n)) := by
    have same := congrArg (Option.map unlabel) e
    simp only [seq,List.getElem?_map,Option.map_map,Function.comp_def,unlabelLabel,Option.map_some] at same
    exact same
  exact h i j (back n) (reflect l) (reflect r)

def traces (t : Trace FV PV E) : Trace FV PV D := t.map (fun entry p => entry (pull p))

theorem underlying {t : Trace FV PV E} (h : IsTrace A.sig orig t) :
    IsTrace B.sig printed (traces t) := by
  obtain ⟨ex,⟨init,steps,unique⟩,rfl⟩ := h
  refine ⟨⟨state ex.init,seq ex.seq⟩,⟨?_,flow steps,fresh unique⟩,?_⟩
  · change state ex.init = _
    rw [show ex.init = Multiset.empty from init]
    rfl
  · simp only [Execution.trace,traceOf,seq,traces,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro x _
    funext p
    apply propext
    change p ∈ x.1.actions.map send ↔ pull p ∈ x.1.actions
    rw [List.mem_map]
    exact ⟨by rintro ⟨a,m,rfl⟩; simpa using m,fun m => ⟨_,m,sendPull p⟩⟩

theorem action (tr : Trace FV PV E) (p : F E) (i : Rat) :
    (traces tr).actionOccursAt (send p) i ↔ tr.actionOccursAt p i := by
  unfold Trace.actionOccursAt idx Trace.at traces
  simp only [List.length_map,List.getElem?_map]
  apply exists_congr
  intro k
  cases tr[k-1]? <;> simp

theorem modelsAction (tr : Trace FV PV E) (p : Fact TheoryTerm) (σ : GS) (i : Rat) :
    (traces tr).actionOccursAt (p.inst D σ) i ↔ tr.actionOccursAt (p.inst E σ) i := by
  rw [← inst,action]

theorem eq (x y : M) : EqE D x y ↔ EqE E x y :=
  ⟨EqE.mono reflected,EqE.mono included⟩

theorem admissible {tr : Trace FV PV E} (h : A.IsAdmissibleTrace tr) :
    B.IsAdmissibleTrace (traces tr) := by
  refine ⟨underlying h.1,?_⟩
  intro ρ m θ ht
  have source := h.2 ρ m θ ((sorted θ.msg).mpr ht)
  change ρ ∈ [A.restrictions[0],A.restrictions[1]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · intro x hx y hy t action
    exact (eq x y).mpr (source x ((domain _ _).mpr hx) y ((domain _ _).mpr hy) t
      ((modelsAction tr _ _ _).mp action))
  · intro x hx t u both
    exact source x ((domain _ _).mpr hx) t u
      ⟨(modelsAction tr _ _ _).mp both.1,(modelsAction tr _ _ _).mp both.2⟩

end
end IBS0Presentation
