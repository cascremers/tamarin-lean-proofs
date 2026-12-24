import External._5g_eap_tls.pk_ausf_source.executability_honest
import TamarinDyLean.ProtocolProofs.TracePrefix
import TamarinDyLean.ProtocolProofs.GroundPattern
import TamarinDyLean.ProtocolProofs.GroundSingle

namespace «5G_EAP_TLS».HonestPrefixes
open Tamarin.Semantics GroundExecution

abbrev T := «5G_EAP_TLS».deep
abbrev initialSteps (n : Nat) := executability_honest.witness.take n

theorem valid (n : Nat) : T.IsAdmissibleTrace (actionsTrace (initialSteps n)) := by
  simpa [actionsTrace,initialSteps,List.map_take] using T.admissible_take executability_honest.admissible (by decide +kernel) n

theorem signatureOK : TamarinDyLean.SigOK T.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

theorem matchedPair {l r : GroundPattern} {a b : Message}
    (hl : l.Holds (Msg.cls T.sig.equations a)) (hr : r.Holds (Msg.cls T.sig.equations b)) :
    (l.pair r).Holds (Msg.cls T.sig.equations (.app "pair" [a,b])) := by
  change l.Holds _ ∧ r.Holds _
  rw [TupleTags.left_pair (by decide +kernel),TupleTags.right_pair (by decide +kernel)]
  exact ⟨hl,hr⟩

abbrev m1 := executability_honest.m1
abbrev m14 := executability_honest.m14
abbrev m43 := executability_honest.m43
abbrev m46 := executability_honest.m46
abbrev m52 := executability_honest.m52
abbrev m53 := executability_honest.m53
abbrev m58 := executability_honest.m58
abbrev m113 := executability_honest.m113
abbrev m114 := executability_honest.m114
def m133 : Value T.sig := .pub "supi"
def m134 : Value T.sig := .app "pair" [m133, m46] (by decide)
def m135 : Value T.sig := .app "pair" [m53, m134] (by decide)
def m136 : Value T.sig := .app "pair" [m114, m135] (by decide)
def m137 : Value T.sig := .pub "Kseaf"
def m138 : Value T.sig := .app "pair" [m137, m113] (by decide)
def m139 : Value T.sig := .app "pair" [m52, m138] (by decide)
def m140 : Value T.sig := .app "pair" [m114, m139] (by decide)
def m141 : Value T.sig := .app "pair" [m53, m138] (by decide)
def m142 : Value T.sig := .app "pair" [m114, m141] (by decide)
def m143 : Value T.sig := .app "pair" [m52, m135] (by decide)
def m144 : Value T.sig := .pub "idSN"
def m145 : Value T.sig := .app "pair" [m144, m1] (by decide)
def m146 : Value T.sig := .app "pair" [m114, m145] (by decide)
def m147 : Value T.sig := .app "pair" [m52, m146] (by decide)
def m148 : Value T.sig := .app "pair" [m52, m141] (by decide)
def m149 : Value T.sig := .app "pair" [m58, m135] (by decide)
def m150 : Value T.sig := .app "pair" [m58, m146] (by decide)
def m151 : Value T.sig := .app "pair" [m52, m134] (by decide)
def m152 : Value T.sig := .app "pair" [m58, m151] (by decide)

end «5G_EAP_TLS».HonestPrefixes
