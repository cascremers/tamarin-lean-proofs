import External.oauth_wim.OAuth_proof.RedirectBody
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.PairingModel
import TamarinDyLean.ProtocolProofs.GroundBindings

namespace OAuth.Redirect
open Tamarin.Semantics CausalPredecessor GroundExecution
abbrev R := T.rules
abbrev lit (s : String) : Msg FV PV := .pub s.toUTF8
abbrev getHead (m : C) := m = cls (lit "GET") ∨ m = cls (lit "HEAD")
abbrev compromised (tr : Tr) (b : C) := ∃ t, tr.actionOccursAt ⟨"CompromiseBrowser",false,[b]⟩ t

private theorem respects : (EquationModel.pairing FV PV).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem litInj {s t : String} (h : cls (lit s) = cls (lit t)) : s = t :=
  String.toByteArray_inj.mp (Term.pub.inj (congrArg ((EquationModel.pairing FV PV).onClass respects) h))

private theorem postNotGet : ¬getHead (cls (lit "POST")) := by
  rintro (eq | eq)
  · exact (by decide : "POST" ≠ "GET") (litInj eq)
  · exact (by decide : "POST" ≠ "HEAD") (litInj eq)

private def view (name : String) (is : List Nat) : TermProjection := ⟨name,false,is.map KeyExpr.arg⟩
private def methodViews := [
  view "BrowserData" [0,3,12],view "Browser_Out" [0,7,15],
  view "Browser_Send_HTTP" [0,8,13],view "Browser_Send_HTTP_Post_Ref" [0,8,12],
  view "ProcessRedirect" [1,5,6],view "ProcessRedirectFinish" [1,5,6],
  view "ProcessRedirectFragment" [1,5,6],view "ProcessRedirectOrigin" [1,5,6],
  view "Send_Request" [0,4,12],view "Send_Request_Browser" [0,8,13]]
private def sources := [(R[21],R[21].conclusions[1]),(R[40],R[40].conclusions[0]),(R[60],R[60].conclusions[0]),(R[62],R[62].conclusions[0]),(R[63],R[63].conclusions[0]),
  (R[64],R[64].conclusions[0]),(R[65],R[65].conclusions[0]),(R[66],R[66].conclusions[0]),(R[76],R[76].conclusions[0]),(R[78],R[78].conclusions[0])]

theorem methodInvariant {tr : Tr} (adm : T.IsAdmissibleTrace tr)
    {r t σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    {b m body : C} (key : StateProvenance.key (KeyExpr.classAlgebra FV PV E) methodViews (p.inst E σ) =
      some [b,m,body]) (method : getHead m) : body = cls empty ∨ compromised tr b := by
  obtain ⟨ep,he,τ,u,_,producer,same⟩ := StateProvenance.origin methodViews sources (by decide +kernel) fire p hp key
  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals change some [_,_,_] = some [b,m,body] at same
  all_goals simp only [Option.some.injEq,List.cons.injEq,and_true] at same
  · exact .inl (same.2.2).symm
  · exact .inl (same.2.2).symm
  · have browser : cls (τ ⟨"Browser",.pub⟩) = b := same.1
    obtain ⟨ep,he,ρ,q,_,prior,matchBrowser⟩ := producer.origin R[60].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[57],R[57].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have eq : cls (ρ ⟨"Browser",.pub⟩) = cls (τ ⟨"Browser",.pub⟩) :=
      Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) matchBrowser)
    have seen := prior.action R[57].actions[0] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"CompromiseBrowser",false,[cls (ρ ⟨"Browser",.pub⟩)]⟩ q at seen
    exact .inr ⟨q,(eq.trans browser) ▸ seen⟩
  · have eq : cls (lit "POST") = m := same.2.1
    exact False.elim (postNotGet (eq ▸ method))
  · exact .inl (same.2.2).symm
  · exact .inl (same.2.2).symm
  · exact .inl (same.2.2).symm
  · have eq : cls (τ ⟨"method",.pub⟩) = m := same.2.1
    let names : GroundBindings T.sig := {}
    let θ : Valuation FV PV := ⟨names.subst,fun _ => 0⟩
    let met := τ ⟨"method",.pub⟩
    have built := T.built_term (by intro h; contradiction) producer.sorted (.var ⟨"method",.pub⟩) (by decide +kernel)
    have law := adm.2 OAuth.Restr_AdversaryRunScriptXHROther_1.deep
      (List.getElem_mem (l := T.restrictions) (n := 13) (by decide)) θ names.sorted
      met built u met built met built met built met built (producer.action R[66].actions[3] (List.getElem_mem ..))
    rcases method with get | head
    · exact False.elim (law (.inl (.inl (.inl (.inl (Msg.cls_eq_iff.mp (eq.trans get)))))))
    · exact False.elim (law (.inl (.inl (.inl (.inr (Msg.cls_eq_iff.mp (eq.trans head)))))))
  · have eq : cls (lit "POST") = m := same.2.1
    exact False.elim (postNotGet (eq ▸ method))
  · have eq : cls (lit "POST") = m := same.2.1
    exact False.elim (postNotGet (eq ▸ method))

theorem sentMethod {tr : Tr} (adm : T.IsAdmissibleTrace tr) {b m body : C} {t : Rat}
    (seen : tr.actionOccursAt ⟨"Sent_Method",false,[b,m,body]⟩ t) (method : getHead m) :
    body = cls empty ∨ compromised tr b := by
  obtain ⟨ep,he,σ,fire,same⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[44],R[44].actions[10])] at he
  obtain rfl := List.mem_singleton.mp he
  apply methodInvariant adm fire R[44].premises[0] (List.getElem_mem ..) (m := m) _ method
  exact congrArg (fun f : GFact FV PV E => some f.args) same

private abbrev field (n : Nat) (f : GFact FV PV E) := f.args[n]?.getD (cls empty)

theorem responseStatus {tr : Tr} (adm : T.IsAdmissibleTrace tr)
    {b d i n status o body : C} {t : Rat}
    (seen : tr.actionOccursAt ⟨"Continue_Redir",false,[b,d,i,n,status,o,body]⟩ t) :
    (status = cls (lit "303") ∨ status = cls (lit "307")) ∧
      (status = cls (lit "303") → body = cls empty ∨ compromised tr b) := by
  obtain ⟨ep,he,σ,fire,event⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[43],R[43].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have browser : cls (σ ⟨"Browser",.pub⟩) = b := congrArg (field 0) event
  have code : cls (σ ⟨"status",.pub⟩) = status := congrArg (field 4) event
  have payload : cls (σ ⟨"body",.msg⟩) = body := congrArg (field 6) event
  obtain ⟨ep,he,τ,u,_,prior,same⟩ := fire.origin R[43].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[40],R[40].conclusions[0]),(R[41],R[41].conclusions[0]),(R[42],R[42].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · have c : cls (lit "303") = cls (σ ⟨"status",.pub⟩) := congrArg (field 3) same
    have v : cls empty = cls (σ ⟨"body",.msg⟩) := congrArg (field 6) same
    exact ⟨.inl (c.trans code).symm,fun _ => .inl (v.trans payload).symm⟩
  · have c : cls (lit "303") = cls (σ ⟨"status",.pub⟩) := congrArg (field 3) same
    refine ⟨.inl (c.trans code).symm,fun _ => ?_⟩
    let m := τ ⟨"method",.pub⟩
    have built := T.built_term (by intro h; contradiction) prior.sorted (.var ⟨"method",.pub⟩) (by decide +kernel)
    let names : GroundBindings T.sig := {}
    let θ : Valuation FV PV := ⟨names.subst,fun _ => 0⟩
    have law := adm.2 OAuth.Restr_ProcessRedirect303_1.deep
      (List.getElem_mem (l := T.restrictions) (n := 8) (by decide)) θ names.sorted
      m built u m built (prior.action R[41].actions[0] (List.getElem_mem ..))
    have br : cls (τ ⟨"Browser",.pub⟩) = cls (σ ⟨"Browser",.pub⟩) := congrArg (field 1) same
    have pay : cls (τ ⟨"body",.msg⟩) = cls (σ ⟨"body",.msg⟩) := congrArg (field 6) same
    rw [← br.trans browser,← pay.trans payload]
    exact methodInvariant adm prior R[41].premises[0] (List.getElem_mem ..) (m := cls m) rfl
      (law.imp Msg.cls_eq_iff.mpr Msg.cls_eq_iff.mpr)
  · have c : cls (lit "307") = cls (σ ⟨"status",.pub⟩) := congrArg (field 3) same
    refine ⟨.inr (c.trans code).symm,fun eq => ?_⟩
    exact False.elim ((by decide : "307" ≠ "303") (litInj (c.trans (code.trans eq))))

end OAuth.Redirect
