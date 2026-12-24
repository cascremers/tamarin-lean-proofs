/-
  The exists-trace lemma `executable` of `ToySecrecyAuthentication`, proven by
  constructing the witness trace. This exercises the attacker path
  `Out` (network) → attacker knowledge → `isend` (`K`, `In`) → `In` premise.

    GenerateSharedKey : fresh ~k at 0, event 1, !SharedKey(~k) stored at 2
    SendEncrypted     : fresh ~n at 3, event 4 (Sent), senc(~n,~k) sent at 5
    isend             : event 6 (K), In(senc(~n,~k)) stored at 7
    ReceiveEncrypted  : reads handles 2 (persistent) and 7 (linear), event 8 (Received)
-/
import Regression.LanguageExamples.ToySecrecyAuthentication

open DY Tamarin
open Tamarin.Notation

namespace ToySecrecyAuthentication.Tests

def run (tr : ExecTrace) (inp : transition.Input) : ExecTrace :=
  ((transition.step inp).2.run tr).2.val

def k : Bytes := freshValue 0
def n : Bytes := freshValue 3
def c : Bytes := senc(n, k)

def inGen : transition.Input := ⟨.rule ⟨0, by decide⟩, (⟨⟩, [])⟩
def inSend : transition.Input := ⟨.rule ⟨1, by decide⟩, ({ k := k }, [2])⟩
def inK : transition.Input := ⟨.isend, c⟩
def inRecv : transition.Input := ⟨.rule ⟨2, by decide⟩, ({ k := k, n := n }, [2, 7])⟩

def tr1 : ExecTrace := run (run Trace.empty inGen) inSend
def tr2 : ExecTrace := run tr1 inK
def tr : ExecTrace := run tr2 inRecv

/-- The ciphertext was sent on the network (index 5), so the attacker knows it. -/
theorem knows_c : c.AttackerKnows tr1 := by
  apply Trace.attackerKnows_of_messageSentAt tr1 c 5
  rw [Trace.messageSentAt_iff_messageSentAt?_eq_some]
  native_decide

theorem tr_reachable : tr.Reachable transition :=
  .step inRecv (show isFresh k = true ∧ isFresh n = true by native_decide)
    (.step inK knows_c
      (.step inSend (show isFresh k = true by native_decide)
        (.step inGen trivial .base)))

theorem tr_linear : Linear Action tr := linear_of_nodup tr (by native_decide)

theorem executable' : executable :=
  ⟨tr, tr_reachable, tr_linear, trivial, n, k, 8, 4,
    (actionAt_iff tr 8 _).2 (by native_decide), (actionAt_iff tr 4 _).2 (by native_decide)⟩

end ToySecrecyAuthentication.Tests
