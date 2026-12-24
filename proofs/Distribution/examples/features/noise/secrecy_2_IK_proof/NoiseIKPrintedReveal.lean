import Distribution.examples.features.noise.secrecy_2_IK_proof.Theory
import Distribution.examples.features.noise.secrecy_2_IK_proof.NoiseSecrecy2IKPrintedExecutableProofs

set_option tamarin.corpusLemmas true
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace secrecy_2_IK.Replay
open DY Tamarin

-- At step 28 both claims have occurred. Extend the certified execution
-- separately with the initiator's or the responder's two reveal events.
-- The two branches share no linear facts after the prefix.
def bsIkI1 : TamarinDyLean.Replay.Bindings := [(⟨"s", .fresh⟩, .fresh 32)]
def iIkI1 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsIkI1, [34])⟩
def sIkI1 : ExecTrace := runStep transition s28 iIkI1
theorem rIkI1 : sIkI1.Reachable transition := reachable_step r28 iIkI1 (TamarinDyLean.Replay.wf sig secrecy_2_IK.static_reveal.deep bsIkI1 (by native_decide) (by native_decide))
def bsIkI2 : TamarinDyLean.Replay.Bindings := [(⟨"e", .fresh⟩, .fresh 27)]
def iIkI2 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsIkI2, [30])⟩
def sIkI2 : ExecTrace := runStep transition sIkI1 iIkI2
theorem rIkI2 : sIkI2.Reachable transition := reachable_step rIkI1 iIkI2 (TamarinDyLean.Replay.wf sig secrecy_2_IK.ephemeral_reveal.deep bsIkI2 (by native_decide) (by native_decide))
def iIkI3 : transition.Input := ⟨.isend, (.fresh 62 : GTerm).eval sig⟩
def sIkI3 : ExecTrace := runStep transition sIkI2 iIkI3
theorem rIkI3 : sIkI3.Reachable transition := reachable_step rIkI2 iIkI3 (Deriv.sound sig sIkI2 (.app "decrypt" [.app "kdf2" [.app "pair" [.app "kdf1" [.app "pair" [.app "kdf1" [.app "pair" [.app "kdf1" [.app "pair" [.pub "IK", .app "exp" [.sent 3, .sent 86]]], .app "exp" [.sent 3, .sent 84]]], .app "exp" [.sent 26, .sent 86]]], .app "exp" [.sent 26, .sent 84]]], .pub "0", .app "snd" [.sent 74]]) _ (by native_decide))
theorem linearIkI3 : Linear TamarinDyLean.DFact sIkI3 := linear_of_nodup sIkI3 (by native_decide)
theorem restrictionsIkI3 : theoryData.restrictionsHold sIkI3 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)

def bsIkR1 : TamarinDyLean.Replay.Bindings := [(⟨"s", .fresh⟩, .fresh 0)]
def iIkR1 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsIkR1, [2])⟩
def sIkR1 : ExecTrace := runStep transition s28 iIkR1
theorem rIkR1 : sIkR1.Reachable transition := reachable_step r28 iIkR1 (TamarinDyLean.Replay.wf sig secrecy_2_IK.static_reveal.deep bsIkR1 (by native_decide) (by native_decide))
def bsIkR2 : TamarinDyLean.Replay.Bindings := [(⟨"e", .fresh⟩, .fresh 22)]
def iIkR2 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsIkR2, [25])⟩
def sIkR2 : ExecTrace := runStep transition sIkR1 iIkR2
theorem rIkR2 : sIkR2.Reachable transition := reachable_step rIkR1 iIkR2 (TamarinDyLean.Replay.wf sig secrecy_2_IK.ephemeral_reveal.deep bsIkR2 (by native_decide) (by native_decide))
def iIkR3 : transition.Input := ⟨.isend, (.fresh 62 : GTerm).eval sig⟩
def sIkR3 : ExecTrace := runStep transition sIkR2 iIkR3
theorem rIkR3 : sIkR3.Reachable transition := reachable_step rIkR2 iIkR3 (Deriv.sound sig sIkR2 (.app "decrypt" [.app "kdf2" [.app "pair" [.app "kdf1" [.app "pair" [.app "kdf1" [.app "pair" [.app "kdf1" [.app "pair" [.pub "IK", .app "exp" [.sent 31, .sent 84]]], .app "exp" [.sent 35, .sent 84]]], .app "exp" [.sent 31, .sent 86]]], .app "exp" [.sent 35, .sent 86]]], .pub "0", .app "snd" [.sent 74]]) _ (by native_decide))
theorem linearIkR3 : Linear TamarinDyLean.DFact sIkR3 := linear_of_nodup sIkR3 (by native_decide)
theorem restrictionsIkR3 : theoryData.restrictionsHold sIkR3 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)

end secrecy_2_IK.Replay
