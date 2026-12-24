import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.ProtocolProofs.PrivateOrigin

namespace Reference_SSI.PrivateTags

open Tamarin.Semantics GroundExecution

theorem equations : SigningEquations Reference_SSI.deep.sig.equations :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem respects : signingAlgebra.Respects Reference_SSI.deep.sig.equations :=
  signingAlgebra_respects (by decide +kernel)

theorem class_eq {x y : Message} (h : signingAlgebra.eval x = signingAlgebra.eval y) :
    Msg.cls Reference_SSI.deep.sig.equations x = Msg.cls Reference_SSI.deep.sig.equations y :=
  (signingAlgebra_class equations x).symm.trans
    ((congrArg (Msg.cls _) h).trans (signingAlgebra_class equations y))

end Reference_SSI.PrivateTags
