import External.saml_sso.Shared.Theory
import TamarinDyLean.ProtocolProofs.PrivateFiring
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.Replay.Kernel

namespace SAML_signed_norelaystate_weakid.Envelope
open Tamarin.Semantics GroundExecution PrivateOrigin
abbrev T := SAML_signed_norelaystate_weakid_Executables.deep
abbrev R := T.rules
abbrev E := T.sig.equations
abbrev Q := MsgE FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev row (s : String) (xs : List Q) : GFact FV PV E := ⟨s,false,xs⟩
abbrev pair (a b : Message) : Message := .app "pair" [a,b]
abbrev lit (s : String) : Message := .pub s.toUTF8

theorem equations : SigningEquations E := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem respects : signingAlgebra.Respects E := signingAlgebra_respects (by decide +kernel)
theorem class_eq {a b : Message} (h : signingAlgebra.eval a = signingAlgebra.eval b) : cls a = cls b :=
  (signingAlgebra_class equations a).symm.trans ((congrArg cls h).trans (signingAlgebra_class equations b))

variable {tr : Trace FV PV E}

def requestSites : List (Rule × TheoryTerm) := [(R[13],R[13].conclusions[0].args[0]), (R[19],R[19].conclusions[1].args[0]), (R[24],R[24].conclusions[1].args[0]), (R[25],R[25].conclusions[1].args[0]), (R[26],R[26].conclusions[1].args[0]), (R[27],R[27].conclusions[1].args[0])]

/-- Every accepted request envelope originated in an earlier firing that
constructed the complete envelope, including its TLS session identifier. -/
theorem requestOrigin {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (xs : List Message) (inputs : (p.inst E σ).args = [cls (.app "https_request" xs)]) :
    ∃ ep ∈ requestSites, ∃ τ u, u < t ∧ FiringAt T tr u ep.1 τ ∧
      cls (ep.2.inst τ) = cls (.app "https_request" xs) := by
  let ys := xs.map signingAlgebra.eval
  have canon : signingAlgebra.eval (.app "https_request" xs) = .app "https_request" ys := by
    rw [EquationModel.eval,EquationModel.evalList_eq_map]
    cases xs with
    | nil => rfl
    | cons h t => rfl
  have carries : marked respects (.app "https_request" ys) (p.inst E σ) := by
    refine ⟨cls (.app "https_request" xs),inputs ▸ .head _,?_⟩
    change Within (.app "https_request" ys) (signingAlgebra.eval (.app "https_request" xs))
    rw [canon]
    exact .here
  obtain ⟨ep,mem,τ,u,lt,producer,hit⟩ := earlierSite respects "https_request" (by decide) ys fire p hp carries
  change ep ∈ [(R[13],⟨true,R[13].conclusions[0].args[0]⟩), (R[19],⟨true,R[19].conclusions[1].args[0]⟩), (R[24],⟨true,R[24].conclusions[1].args[0]⟩), (R[25],⟨true,R[25].conclusions[1].args[0]⟩), (R[26],⟨true,R[26].conclusions[1].args[0]⟩), (R[27],⟨true,R[27].conclusions[1].args[0]⟩)] at mem
  have source : (ep.1,ep.2.term) ∈ requestSites ∧ ep.2.introduced = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [requestSites],rfl⟩
  refine ⟨(ep.1,ep.2.term),source.1,τ,u,lt,producer,class_eq ?_⟩
  rw [canon]
  simpa only [Site.Hit,source.2,if_true,normal] using hit

def responseSites : List (Rule × TheoryTerm) := [(R[16],R[16].conclusions[0].args[0]), (R[18],R[18].conclusions[1].args[0]), (R[20],R[20].conclusions[0].args[0]), (R[21],R[21].conclusions[1].args[0]), (R[22],R[22].conclusions[1].args[0]), (R[23],R[23].conclusions[0].args[0])]

/-- Every accepted response envelope originated in an earlier firing that
constructed the complete envelope, including its TLS session identifier. -/
theorem responseOrigin {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (xs : List Message) (inputs : (p.inst E σ).args = [cls (.app "https_response" xs)]) :
    ∃ ep ∈ responseSites, ∃ τ u, u < t ∧ FiringAt T tr u ep.1 τ ∧
      cls (ep.2.inst τ) = cls (.app "https_response" xs) := by
  let ys := xs.map signingAlgebra.eval
  have canon : signingAlgebra.eval (.app "https_response" xs) = .app "https_response" ys := by
    rw [EquationModel.eval,EquationModel.evalList_eq_map]
    cases xs with
    | nil => rfl
    | cons h t => rfl
  have carries : marked respects (.app "https_response" ys) (p.inst E σ) := by
    refine ⟨cls (.app "https_response" xs),inputs ▸ .head _,?_⟩
    change Within (.app "https_response" ys) (signingAlgebra.eval (.app "https_response" xs))
    rw [canon]
    exact .here
  obtain ⟨ep,mem,τ,u,lt,producer,hit⟩ := earlierSite respects "https_response" (by decide) ys fire p hp carries
  change ep ∈ [(R[16],⟨true,R[16].conclusions[0].args[0]⟩), (R[18],⟨true,R[18].conclusions[1].args[0]⟩), (R[20],⟨true,R[20].conclusions[0].args[0]⟩), (R[21],⟨true,R[21].conclusions[1].args[0]⟩), (R[22],⟨true,R[22].conclusions[1].args[0]⟩), (R[23],⟨true,R[23].conclusions[0].args[0]⟩)] at mem
  have source : (ep.1,ep.2.term) ∈ responseSites ∧ ep.2.introduced = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [responseSites],rfl⟩
  refine ⟨(ep.1,ep.2.term),source.1,τ,u,lt,producer,class_eq ?_⟩
  rw [canon]
  simpa only [Site.Hit,source.2,if_true,normal] using hit

end SAML_signed_norelaystate_weakid.Envelope
