import External.tls13_draft21.proofs.uniqueness.Theory
import TamarinDyLean.Replay.Semantics
import TamarinDyLean.Replay.Kernel
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.LinearStages

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

#tamarin_dylean TLS13_uniqueness.deep as TLS13Draft21.Replay

namespace TLS13Draft21.Replay
#tamarin_model_correspondence
end TLS13Draft21.Replay

namespace TLS13Draft21
open Tamarin.Semantics

abbrev sig := TLS13_uniqueness.deep.sig
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sig.equations
theorem ok : TamarinDyLean.SigOK sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

theorem different {a b : String} (h : a ≠ b) : cls (.pub a.toUTF8) ≠ cls (.pub b.toUTF8) :=
  fun eq => h (String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective ok rfl rfl rfl eq)))

theorem pairParts {a b c d : Msg FV PV}
    (eq : cls (.app "pair" [a,b]) = cls (.app "pair" [c,d])) : cls a = cls c ∧ cls b = cls d :=
  pairClassParts (by decide +kernel) (by decide +kernel) eq

#tamarin_check_axioms different
#tamarin_check_axioms pairParts
end TLS13Draft21
