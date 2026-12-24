import External.ikev2_rfc8784_psk.IKEv2_PSK_main.Theory
import TamarinDyLean.ProtocolProofs.ProjectionSecrecy

namespace IKEv2PSK_main.PresharedKeys
set_option maxHeartbeats 1500000
open Tamarin.Semantics Exposure

abbrev T := IKEv2PSK_main.deep
abbrev E := T.sig.equations
abbrev R := T.rules
abbrev Q := MsgE FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev row (s : String) (xs : List Q) : GFact FV PV E := ⟨s,false,xs⟩
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]

/-- Follow the preshared key through PRF and the first component of the
model's nested key schedule. The DH equations remain valid under this view. -/
def ops (f : Tamarin.Semantics.FunctionSymbolName) : Op :=
  match f.text with
  | "h" => .left
  | "prf" | "select" => .first
  | _ => operation f

private theorem respects (tr : Trace FV PV E) : (ProjectionFlow.algebra ops (ProjectionFlow.namedAtoms tr "GenPPK")).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
    | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
    | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
    | funext p
      change xor _ (xor _ _) = xor (xor _ _) _
      exact (Bool.xor_assoc ..).symm
    | funext p
      change xor _ _ = xor _ _
      exact Bool.xor_comm ..
    | funext p
      change xor _ false = _
      exact Bool.xor_false ..
    | funext p
      change xor _ _ = false
      exact Bool.xor_self ..

def columns : Columns := [("Agent",[1]), ("DHtoReveal",[1]), ("In",[0]), ("Init_PPK",[2]), ("Init_PSK",[4]), ("K",[0]), ("Out",[0]), ("REKEY_SA_RequestI",[5]), ("SecurityAssociation",[4, 5]), ("StateInitI",[4])]
def paths : ProjectionFlow.Paths := [
  ("Init_PPK",[(3,[])]),
  ("KeysMade",[(2,[]), (7,[]), (8,[])]),
  ("NewKeysMade",[(2,[]), (3,[]), (4,[]), (5,[]), (6,[])]),
  ("Resp_PPK",[(3,[])]),
  ("SecurityAssociation",[(7,[false])]),
  ("StateAuthI",[(4,[false]), (4,[true,true,true,true,true,false]), (4,[true,true,true,true,true,true])])]
private def extra (r : Rule) (v : Var) :=
  independent "GenPPK" r v || (r.name == "generate_ppk" && v == ⟨"id_ppk",.fresh⟩)
private theorem clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel
private theorem fresh : rules.all (·.freshArgument "GenPPK" 0) = true := by decide +kernel

private theorem independentVar {tr : Trace FV PV E} {t r σ} (fire : FiringAt T tr t r σ) (hr : r ∈ rules)
    (v : Var) (hc : extra r v = true) :
    ProjectionFlow.environment ops (ProjectionFlow.namedAtoms tr "GenPPK") σ v = clear := by
  simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  rcases hc with eligible | ⟨name,rfl⟩
  · exact ProjectionFlow.clearIndependent fire clean ops _ fresh _ eligible
  · have only : r ∈ rules.filter (fun r => r.name == "generate_ppk") := List.mem_filter.mpr ⟨hr,beq_iff_eq.mpr name⟩
    change r ∈ [R[3]] at only
    obtain rfl := List.mem_singleton.mp only
    apply ProjectionFlow.clearFresh fire clean ops _ fresh _ rfl (List.getElem_mem (l := R[3].premises) (n := 1) (by decide))
    intro a ha eq
    change a ∈ [R[3].actions[0],R[3].actions[1]] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · have ne := fire.distinctFreshPremises clean (x := cls (σ ⟨"ppk",.fresh⟩)) (y := cls (σ ⟨"id_ppk",.fresh⟩))
        (.cons_cons _ (.cons_cons _ (List.Sublist.refl [])))
      exact ne (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq))
    · exact (by decide : "UniqueID" ≠ "GenPPK") (congrArg Fact.name eq)

theorem neverKnown {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {f : GFact FV PV E} {x : Q} {t j : Rat} (seen : tr.actionOccursAt f t)
    (marked : (x,[]) ∈ ProjectionFlow.fields paths f) (known : tr.actionOccursAt (row "K" [x]) j) : False :=
  ProjectionFlow.disjoint valid ops "GenPPK" (respects tr) columns extra paths
    (by decide +kernel) (by decide +kernel) (fun fire hr => independentVar fire hr) seen known marked (List.mem_singleton_self _)

end IKEv2PSK_main.PresharedKeys
