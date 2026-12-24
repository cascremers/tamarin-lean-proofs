import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.Executables.Trace
import TamarinDyLean.ProtocolProofs.GroundSeparation

namespace SAML_signed_norelaystate_weakid.ExecutionRestrictions
open Tamarin.Semantics GroundExecution SAML_signed_norelaystate_weakid_Executables

private abbrev M := EquationModel.pairing FV PV
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) deep.sig.equations
private abbrev atLabel (steps : List (Application deep)) (name : String) (args : List (MsgE FV PV deep.sig.equations)) (t : Rat) :=
  (actionsTrace steps).actionOccursAt ⟨name, false, args⟩ t

/-- An agent's public name determines its initialization time. -/
def uniqueNames (steps : List (Application deep)) : Bool :=
  let entries := rows steps "Initialize_Agent"
  entries.all fun a => entries.all fun b =>
    a.2.map M.eval != b.2.map M.eval || a.1 == b.1

/-- Every TLS connection has an endpoint outside the compromised set. -/
def connections (steps : List (Application deep)) : Bool :=
  let compromised := images M steps "Compromise_Agent"
  (images M steps "Client_Starts_TLS").all fun args => match args with
    | [c,s,_] => !(compromised.contains [c] && compromised.contains [s])
    | _ => false

/-- Each named role starts and initializes at most once in these witnesses. -/
def oneRole (steps : List (Application deep)) (name : String) : Bool :=
  let entries := rows steps name
  entries.all fun a => entries.all fun b => a == b

private theorem sameRole {steps name x y i j} (check : oneRole steps name = true)
    (hx : atLabel steps name [cls x] i) (hy : atLabel steps name [cls y] j) :
    EqE deep.sig.equations x y ∧ i = j := by
  obtain ⟨a, ha, hi, hax⟩ := row_of_occurs hx
  obtain ⟨b, hb, hj, hby⟩ := row_of_occurs hy
  have eq : a = b := eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp check a ha) b hb)
  subst b
  exact ⟨Msg.cls_eq_iff.mp (List.cons.inj (hax.symm.trans hby)).1, hi.trans hj.symm⟩

private theorem agentLaw {steps} (check : uniqueNames steps = true) :
    Models deep.sig (actionsTrace steps) Agent_Initializes_Once.deep := by
  intro θ _ x _ i j ⟨hx, hy⟩
  obtain ⟨a, ha, hi, hax⟩ := row_of_occurs hx
  obtain ⟨b, hb, hj, hby⟩ := row_of_occurs hy
  have same := congrArg (List.map (M.onClass respects)) (hax.trans hby.symm)
  simp only [List.map_map] at same
  change a.2.map M.eval = b.2.map M.eval at same
  have checked := List.all_eq_true.mp (List.all_eq_true.mp check a ha) b hb
  have equal : a.1 = b.1 := by simpa [same] using checked
  exact hi.trans ((congrArg Nat.cast equal).trans hj.symm)

private theorem connectionLaw {steps} (check : connections steps = true) :
    Models deep.sig (actionsTrace steps) No_Corrupt_to_Corrupt_TLS.deep := by
  intro θ _ c _ s _ id _ i j k ⟨⟨ht, hc⟩, hs⟩
  have ht' := image_of_occurs M respects ht
  have hc' := image_of_occurs M respects hc
  have hs' := image_of_occurs M respects hs
  change [M.eval c, M.eval s, M.eval id] ∈ images M steps "Client_Starts_TLS" at ht'
  change [M.eval c] ∈ images M steps "Compromise_Agent" at hc'
  change [M.eval s] ∈ images M steps "Compromise_Agent" at hs'
  have impossible := List.all_eq_true.mp check _ ht'
  change False
  simpa [hc', hs'] using impossible

def roles (steps : List (Application deep)) : Bool :=
  ["Initialize_Client", "Initialize_SP", "Initialize_IdP", "Start_Client", "Start_SP", "Start_IdP"].all (oneRole steps)

theorem admissible {steps : List (Application deep)}
    (trace : IsTrace deep.sig deep.protocolAndDeductionRules (actionsTrace steps))
    (names : uniqueNames steps = true) (tls : connections steps = true) (starts : roles steps = true) :
    deep.IsAdmissibleTrace (actionsTrace steps) := by
  refine ⟨trace, ?_⟩
  intro r hr
  change r ∈ [Agent_Initializes_Once.deep, No_Corrupt_to_Corrupt_TLS.deep, One_Client.deep,
    One_SP.deep, One_IdP.deep, One_Client_Session.deep, One_SP_Session.deep, One_IdP_Session.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact agentLaw names
  · exact connectionLaw tls
  all_goals first
    | (intro θ _ a _ b _ i j ⟨h, h'⟩; exact sameRole (List.all_eq_true.mp starts _ (by decide)) h h')
    | (intro θ _ a _ i j ⟨h, h'⟩; exact (sameRole (List.all_eq_true.mp starts _ (by decide)) h h').2)

end SAML_signed_norelaystate_weakid.ExecutionRestrictions
