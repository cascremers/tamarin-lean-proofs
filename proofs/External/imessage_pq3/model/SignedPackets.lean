import External.imessage_pq3.model.SignatureOrigin
import External.imessage_pq3.model.IdentityKeys
import TamarinDyLean.ProtocolProofs.TupleTags

namespace iMessagePQ3.SignedPackets
open Tamarin.Semantics GroundExecution CausalPredecessor Exposure BranchingViews SessionIndex SignatureViews
open SessionEvents (T R Q row)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

inductive Send where | start | symmetric | withKem | withoutKem
def Send.rule : Send → Rule
  | .start => R[12]
  | .symmetric => R[13]
  | .withKem => R[18]
  | .withoutKem => R[19]
def Send.event : Send → Fact TheoryTerm
  | .start => R[12].actions[7]
  | .symmetric => R[13].actions[2]
  | .withKem => R[18].actions[5]
  | .withoutKem => R[19].actions[5]
def Send.secrets : Send → Fact TheoryTerm
  | .start => R[12].actions[8]
  | .symmetric => R[13].actions[3]
  | .withKem => R[18].actions[6]
  | .withoutKem => R[19].actions[6]

inductive Receive where | start | symmetric | withoutKem | withKem
def Receive.rule : Receive → Rule
  | .start => R[14]
  | .symmetric => R[15]
  | .withoutKem => R[20]
  | .withKem => R[21]
def Receive.event : Receive → Fact TheoryTerm
  | .start => R[14].actions[13]
  | .symmetric => R[15].actions[6]
  | .withoutKem => R[20].actions[10]
  | .withKem => R[21].actions[11]
def Receive.secrets : Receive → Fact TheoryTerm
  | .start => R[14].actions[14]
  | .symmetric => R[15].actions[7]
  | .withoutKem => R[20].actions[11]
  | .withKem => R[21].actions[12]
def Receive.verify : Receive → Fact TheoryTerm
  | .start => R[14].actions[4]
  | .symmetric => R[15].actions[4]
  | .withoutKem => R[20].actions[3]
  | .withKem => R[21].actions[4]
def Receive.indicator : Receive → Fact TheoryTerm
  | .start => R[14].actions[6]
  | .symmetric => R[15].actions[3]
  | .withoutKem => R[20].actions[4]
  | .withKem => R[21].actions[5]
def Receive.input : Receive → Fact TheoryTerm
  | .start => R[14].premises[1]
  | .symmetric => R[15].premises[2]
  | .withoutKem => R[20].premises[2]
  | .withKem => R[21].premises[2]
def Receive.state : Receive → Fact TheoryTerm
  | .start => R[14].premises[5]
  | .symmetric => R[15].premises[1]
  | .withoutKem => R[20].premises[1]
  | .withKem => R[21].premises[1]

def path (n : Nat) : List TupleTags.Side := List.replicate n .right ++ [.left]
private def children : TheoryTerm → List TheoryTerm | .app _ xs => xs | _ => []
private def get (xs : List TheoryTerm) (i : Nat) := xs[i]?.getD (.pub "")
def Send.body (k : Send) : TheoryTerm :=
  let packet := get (k.rule.conclusions.head?.map Fact.args |>.getD []) 0
  get (children ((TupleTags.rawField (path 2) packet).getD (.pub ""))) 0
def Receive.body (k : Receive) := get (children (get k.verify.args 0)) 1
def Send.key (k : Send) := get k.secrets.args 6
def Receive.key (k : Receive) := get k.secrets.args 6
def Send.index (k : Send) := get k.event.args 1
def Receive.index (k : Receive) := get k.event.args 1

private def credentials : List TermProjection :=
  [⟨"Session",false,[.arg 6,.arg 7]⟩,⟨"IDSQuery",false,[.arg 0,.arg 1]⟩,
   ⟨"IDSIdentityData",true,[.arg 0,.arg 1]⟩]

theorem peer {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (k : Receive)
    (fire : Execution.Fired T ex i k.rule σ) :
    ∃ ν j, Execution.Fired T ex j R[2] ν ∧ cls (pub ν "A") = cls (pub σ "Them") ∧
      cls (pk (fr ν "idKey")) = cls (msg σ "theirIdPk") := by
  obtain ⟨ep,he,ν,j,_,registered,eq⟩ := StateProvenance.originIn credentials [(R[2],R[2].conclusions[7])]
    (by decide +kernel) valid fire k.state (by cases k <;> decide +kernel)
    (k := [cls (pub σ "Them"),cls (msg σ "theirIdPk")]) (by cases k <;> rfl)
  obtain rfl := List.mem_singleton.mp he
  have data := Option.some.inj eq
  change [cls (pub ν "A"),cls (pk (fr ν "idKey"))] = [_,_] at data
  exact ⟨ν,j,registered,(List.cons.inj data).1,(List.cons.inj (List.cons.inj data).2).1⟩

private theorem eqOfAction {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ) (a : Fact TheoryTerm) (mem : a ∈ r.actions)
    (x y : TheoryTerm) (declX : x.declared T.sig = true) (declY : y.declared T.sig = true)
    (shape : a = ⟨"Eq",false,[x,y]⟩) : cls (x.inst σ) = cls (y.inst σ) := by
  let env : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨env.subst,fun _ => 0⟩
  have eq := adm iMessagePQ3.Eq.deep (List.getElem_mem (l := T.restrictions) (n := 0) (by decide)) θ env.sorted
  have seen := (fire.firingAt valid).action a mem
  rw [shape] at seen
  have hn := (TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1).natsyms
  exact Msg.cls_eq_iff.mpr (eq _ (T.built_term hn fire.sorted x declX) _ (T.built_term hn fire.sorted y declY) _ seen)

theorem verified {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (k : Receive) (fire : Execution.Fired T ex i k.rule σ) :
    cls (.app "verify" [msg σ "signature",k.body.inst σ,msg σ "theirIdPk"]) = cls (.app "true" []) := by
  exact eqOfAction adm valid fire k.verify (by cases k <;> decide +kernel)
    (.app "verify" [.var ⟨"signature",.msg⟩,k.body,.var ⟨"theirIdPk",.msg⟩]) (.app "true" [])
    (by cases k <;> decide +kernel) (by decide) (by cases k <;> rfl)

theorem indicatorKey {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (k : Receive) (fire : Execution.Fired T ex i k.rule σ) :
    cls (msg σ "msgKeyIndicator") = cls (.app "hkdf" [k.key.inst σ,lit "msg_key_ind"]) :=
  eqOfAction adm valid fire k.indicator (by cases k <;> decide +kernel)
    (.var ⟨"msgKeyIndicator",.msg⟩) (.app "hkdf" [k.key,.pub "msg_key_ind"])
    (by decide) (by cases k <;> decide +kernel) (by cases k <;> rfl)

end iMessagePQ3.SignedPackets
