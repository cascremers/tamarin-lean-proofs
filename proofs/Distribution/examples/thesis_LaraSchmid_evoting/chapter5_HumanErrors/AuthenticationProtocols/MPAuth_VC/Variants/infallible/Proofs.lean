/- Message authentication for the trained human in MP-Auth_VC. -/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_VC.Variants.infallible.Theory
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_VC.Variants.ruleBased.Proofs

#tamarin_dylean MPAuth_VC_infallible.deep as MPAuth_VC_infallible.DyLean

namespace MPAuth_VC_infallible.DyLean
#tamarin_model_correspondence
end MPAuth_VC_infallible.DyLean

namespace MPAuth_VC_infallible
open Tamarin Tamarin.Semantics TamarinDyLean DY

theorem message_authentication_model : DyLean.Holds message_authentication.deep := by
  simp only [DyLean.Holds, DSL.Holds, message_authentication.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable DyLean.trace_disjoint hreach
  have hrestrict := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hrestrict
  obtain ⟨htrained, -⟩ := hrestrict
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, only_infallible_humans.deep, updTime,
    Term.ev] at htrained
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, DyLean.theoryData]
  exact MPAuth_VC_ruleBased.authentication_of_receive_init hes (fun x _ r _ =>
    MPAuth_VC_ruleBased.trained_receive_init hes htrained x r)

theorem message_authentication_proof : message_authentication :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 message_authentication_model

end MPAuth_VC_infallible
