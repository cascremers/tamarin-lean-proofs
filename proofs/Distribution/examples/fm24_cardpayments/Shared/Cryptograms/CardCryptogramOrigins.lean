import Distribution.examples.fm24_cardpayments.Shared.Cryptograms.CardCryptogramMasterKey

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
open ConstructorOccurrence (exactArgs)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def symbols := ["f","MAC"]
theorem constructorOK (s : String) (supported : s ∈ symbols) (g : ConstructorOccurrence.Guard E) :
    (ConstructorOccurrence.model s g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [ConstructorOccurrence.payload,ConstructorOccurrence.payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14],E[15]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at supported
    all_goals rcases supported with rfl | rfl
    all_goals first
      | rfl
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

theorem macOK (g : ConstructorOccurrence.Guard E) : (ConstructorOccurrence.model "MAC" g).Respects E :=
  constructorOK _ (by decide) g
theorem fOK (g : ConstructorOccurrence.Guard E) : (ConstructorOccurrence.model "f" g).Respects E :=
  constructorOK _ (by decide) g

def network : Exposure.Columns := [("AIP",[1]),
  ("ATC",[0]),
  ("Card_Ready_For_Cryptogram_C8",[1]),
  ("Card_Responded_To_ERRD_C8",[1]),
  ("Card_Responded_To_GPO_C8",[1]),
  ("CertIssuer",[1]),
  ("In",[0]),
  ("K",[0]),
  ("Out",[0]),
  ("Protected_Records",[1]),
  ("Set_Records_C8",[3]),
  ("Terminal_Ready_For_Cryptogram_C8",[6]),
  ("Terminal_Sent_ERRD_C8",[7]),
  ("Terminal_Sent_ReadRecord_C8",[7]),
  ("Unprotected_Records",[1])]

def calls (s : ConstructorOccurrence.Pattern) (t : TheoryTerm) :=
  (ConstructorOccurrence.encode s t).fields.filterMap fun
    | .application args => some args
    | _ => none

private theorem hiddenDerived {ex} (valid : Valid ex) (owner : Registration ex) (quiet : ¬ Seen ex "Compromise" [owner.pan])
    (atc : M) {i σ} (app : Fire ex i R[64] σ)
    (key : cls (V σ "x1") = cls (.app "f" [F owner.subst "MK",atc])) : False := by
  classical
  let g := exactArgs [owner.master,cls atc]
  have dirty := ConstructorOccurrence.dirtyVariable (σ := σ) (fOK g) network
    (p := R[64].premises[0]) (t := R[64].premises[0].args[0]) (List.mem_singleton_self _)
    (v := ⟨"x1",.msg⟩) (by decide +kernel) key (by simp [g,exactArgs,Registration.master])
  obtain ⟨ep,he,τ,j,_,made,hit⟩ := ConstructorOccurrence.earlier "f" g (fOK g) network valid app
    R[64].premises[0] (.head _) dirty
  change ep ∈ [(R[63],.application [.var ⟨"x1",.msg⟩,.var ⟨"x2",.msg⟩])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq := (List.cons.inj (ConstructorOccurrence.arguments_of_hit hit)).1
  exact hiddenMaster valid owner quiet made R[63].premises[0] (.head _) rfl (congrArg some eq)

abbrev cardSites (t : TheoryTerm) := calls "MAC" t

abbrev macSite24_0 := (cardSites R[24].conclusions[0].args[0])[0]'(by decide +kernel)
abbrev macSite24_1 := (cardSites R[24].conclusions[0].args[0])[1]'(by decide +kernel)
abbrev macSite25_0 := (cardSites R[25].conclusions[0].args[0])[0]'(by decide +kernel)
abbrev macSite25_1 := (cardSites R[25].conclusions[0].args[0])[1]'(by decide +kernel)

/-- Each observed cryptogram under this card's derived key originates at a
card response. The alternate MAC at either response authenticates a different message format. -/
theorem cardMacOrigin {ex} (valid : Valid ex) (owner : Registration ex) (quiet : ¬ Seen ex "Compromise" [owner.pan])
    (atc body : M) {i r σ} (fire : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (dirty : ¬ ConstructorOccurrence.Clear (exactArgs [cls (.app "f" [F owner.subst "MK",atc]),cls body])
      (macOK _) network (p.inst E σ)) :
    ∃ ep ∈ ([(R[24],macSite24_0),(R[24],macSite24_1),
              (R[25],macSite25_0),(R[25],macSite25_1)] : List (Rule × List TheoryTerm)),
      ∃ τ j, j < i ∧ Fire ex j ep.1 τ ∧
        ep.2.map (fun x => cls (x.inst τ)) = [cls (.app "f" [F owner.subst "MK",atc]),cls body] := by
  let guard := exactArgs [cls (.app "f" [F owner.subst "MK",atc]),cls body]
  obtain ⟨ep,h,τ,j,lt,made,hit⟩ := ConstructorOccurrence.earlier "MAC" guard (macOK guard) network valid fire p mem dirty
  change ep ∈ [(R[24],.application macSite24_0),(R[24],.application macSite24_1),
    (R[25],.application macSite25_0),(R[25],.application macSite25_1),
    (R[64],.application [.var ⟨"x1",.msg⟩,.var ⟨"x2",.msg⟩])] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,.head _,τ,j,lt,made,ConstructorOccurrence.arguments_of_hit hit⟩
  · exact ⟨_,.tail _ (.head _),τ,j,lt,made,ConstructorOccurrence.arguments_of_hit hit⟩
  · exact ⟨_,.tail _ (.tail _ (.head _)),τ,j,lt,made,ConstructorOccurrence.arguments_of_hit hit⟩
  · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),τ,j,lt,made,ConstructorOccurrence.arguments_of_hit hit⟩
  · exact (hiddenDerived valid owner quiet atc made (List.cons.inj (ConstructorOccurrence.arguments_of_hit hit)).1).elim

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
