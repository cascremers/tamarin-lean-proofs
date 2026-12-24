import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnStarOrigins

namespace «5G_xn_handover».KeySecurity
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

abbrev cipher : Pattern := { name := "senc", retained := some (.arg 0), views := fun f => if f.text == "sdec" then some (.project true (.arg 0)) else none }
theorem cipherLaws (guard : Guard E) : (model cipher guard).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl
    all_goals first | rfl | funext p; exact (Bool.or_assoc ..).symm | funext p; exact Bool.or_comm ..

def cipherColumns : Columns := [("In",[0]),("Intermediate_key",[3]),("K",[0]),("Out",[0]),
  ("Sec",[3]),("Session_key",[2]),("SndS",[3]),("St_2_SRAN",[5]),("St_3_SRAN",[5])]
abbrev cipherSites := obligations cipher cipherColumns rules
theorem pairNotPublic (a b : M) (name : String) : cls (.app "pair" [a,b]) ≠ cls (.pub name.toUTF8) :=
  Ne.symm (TamarinDyLean.public_ne_free_app signatureOK (by decide) name.toUTF8
    (by decide : TamarinDyLean.freeSym T.sig "pair" = true) [a,b] (by decide : T.sig.hasSym "pair" 2 = true))

abbrev lit (s : String) : M := .pub s.toUTF8
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev count (σ : GSubst FV PV) := msg σ "NCC"
def Handover.counter (l : Handover) (n : M) : M := match l with
  | .horizontal => n | .vertical => .app "union" [n,lit "1"]
abbrev airCmd (l : Handover) (σ : GSubst FV PV) := tag "ho_init" (pair (σ target) (pair (l.counter (count σ)) (msg σ "C_RNTI_new")))

/-- With the initial radio key protected, only the serving RAN's command
can supply the accepted ciphertext. It fixes both the handover counter and target. -/
theorem commandAuthenticated {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (l : Handover) (finish : Execution.Fired T ex i l.rule σ) (e : Epoch ex)
    (value : cls (msg σ "K_gNB") = cls e.kgnb)
    (safe : Protected ex patternK (radioGuard e) (modelLaws _) network) :
    ∃ τ j, Execution.Fired T ex j R[19] τ ∧ cls (msg τ "K_gNB") = cls e.kgnb ∧
      cls (count τ) = cls (l.counter (count σ)) ∧ cls (τ target) = cls (σ target) := by
  classical
  let want := [cls (airCmd l σ),cls e.kgnb]
  let input := l.rule.premises[2]'(by cases l <;> decide)
  have field : input.inst E σ = row "In" [cls (.app "senc" [airCmd l σ,msg σ "K_gNB"])] := by
    cases l <;> rfl
  have dirty : ¬ Clear (exactArgs want) (cipherLaws _) cipherColumns (input.inst E σ) := by
    intro clean
    rw [field] at clean
    have observed := clean _ (List.mem_singleton_self _)
    change ((model cipher (exactArgs want)).eval (.app "senc" [airCmd l σ,msg σ "K_gNB"])).2 = clear at observed
    have bit := congrFun observed [false]
    rw [applicationMark cipher _ [airCmd l σ,msg σ "K_gNB"]] at bit
    simp [exactArgs,clear,want,value] at bit
  obtain ⟨ep,found,τ,u,_,made,hit⟩ := earlier cipher (exactArgs want) (cipherLaws _) cipherColumns valid finish input
    (List.getElem_mem (h := by cases l <;> decide)) dirty
  change ep ∈ [cipherSites[0],cipherSites[1],cipherSites[2],cipherSites[3],cipherSites[4]] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl
  all_goals
    have args := arguments_of_hit (symbol := cipher) hit
    have text := Option.some.inj (congrArg (fun xs : List Q => xs[0]?) args)
    have key := Option.some.inj (congrArg (fun xs : List Q => xs[1]?) args)
    first
      | exact False.elim (pairNotPublic _ _ _ text.symm)
      | exact False.elim ((by decide : "MRU".toUTF8 ≠ "ho_init".toUTF8) (tagParts (s := "MRU") (t := "ho_init") text).1)
      | skip
  · have rest := pairParts (tagParts (s := "ho_init") (t := "ho_init") text).2
    exact ⟨τ,u,made,key,(pairParts rest.2).1,rest.1⟩
  · apply False.elim
    apply kdfInputExcluded safe made T.protocolAndDeductionRules[42].premises[1] (List.getElem_mem ..)
    change (⟨"K",true,[cls (msg τ "x2")]⟩ : GFact FV PV E) = _
    rw [show cls (msg τ "x2") = cls e.kgnb from key]

end «5G_xn_handover».KeySecurity
