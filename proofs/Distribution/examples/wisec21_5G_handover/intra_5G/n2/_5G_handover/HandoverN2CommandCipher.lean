import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2CommandChannel

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber Exposure ConstructorOccurrence
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

abbrev pair (x y : Seaf.M) : Seaf.M := .app "pair" [x,y]
def Mode.counter (l : Mode) (σ : GSubst FV PV) : Seaf.M := match l with
  | .keep => .app "union" [msg σ "NCC",lit "1"] | .change => lit "0"
abbrev command (counter flag node : Seaf.M) := tag "ho_cmd" (pair counter (pair (tag "NASC" flag) (tag "TRAN" node)))
abbrev airCmd (l : Mode) (σ : GSubst FV PV) := command (l.counter σ) l.flag (σ tran)

/-- With the initial radio key protected, only the serving RAN's command
can supply the accepted ciphertext. It fixes both the rekey flag and target. -/
theorem commandAuthenticated {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (l : Mode) (finish : Execution.Fired T ex i l.user σ) (e : Basis ex)
    (value : cls (msg σ "K_gNB") = cls e.radio)
    (safe : Protected ex patternK (radioGuard e) (modelLaws _) network) :
    ∃ τ j, Execution.Fired T ex j R[22] τ ∧ cls (msg τ "K_gNB") = cls e.radio ∧
      cls (flag τ) = cls l.flag ∧ cls (τ tran) = cls (σ tran) := by
  classical
  let want := [cls (airCmd l σ),cls e.radio]
  let input := l.user.premises[2]'(by cases l <;> decide)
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
  change ep ∈ [cipherSites[0],cipherSites[1],cipherSites[2],cipherSites[3],cipherSites[4],cipherSites[5],
    cipherSites[6],cipherSites[7],cipherSites[8],cipherSites[9],cipherSites[10],cipherSites[11]] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    have args := arguments_of_hit (symbol := cipher) hit
    have text := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[0]?) args)
    have key := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[1]?) args)
    first
      | exact False.elim (pairNotPublic _ _ _ text.symm)
      | exact False.elim ((by decide : "MRU".toUTF8 ≠ "ho_cmd".toUTF8) (Amf.tagParts (s := "MRU") (t := "ho_cmd") text).1)
      | exact False.elim ((by decide : "identity_request".toUTF8 ≠ "ho_cmd".toUTF8) (Amf.tagParts (s := "identity_request") (t := "ho_cmd") text).1)
      | exact False.elim ((by decide : "identity_response".toUTF8 ≠ "ho_cmd".toUTF8) (Amf.tagParts (s := "identity_response") (t := "ho_cmd") text).1)
      | skip
  · have rest := pairParts (pairParts (Amf.tagParts (s := "ho_cmd") (t := "ho_cmd") text).2).2
    exact ⟨τ,u,made,key,(Amf.tagParts (s := "NASC") (t := "NASC") rest.1).2,
      (Amf.tagParts (s := "TRAN") (t := "TRAN") rest.2).2⟩
  · apply False.elim
    apply kdfInputExcluded safe made T.protocolAndDeductionRules[55].premises[1] (List.getElem_mem ..)
    change (⟨"K",true,[cls (msg τ "x2")]⟩ : GFact FV PV E) = _
    rw [show cls (msg τ "x2") = cls e.radio from key]

end «5G_n2_handover».Amf
