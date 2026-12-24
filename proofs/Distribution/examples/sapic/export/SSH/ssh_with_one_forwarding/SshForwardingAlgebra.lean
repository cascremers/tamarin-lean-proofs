import Generated.SemanticResults.Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SapicBigSshOneFwdProofs
import TamarinDyLean.ProtocolProofs.ConstructorVerification
import TamarinDyLean.ProtocolProofs.AllocationCheck
import TamarinDyLean.ProtocolProofs.ExposureBefore
import TamarinDyLean.ProtocolProofs.ColumnInvariant
import TamarinDyLean.ProtocolProofs.TupleTags
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.DHObservation
import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SshForwardingCommon

namespace SSH.Forwarding
abbrev Fact := Tamarin.Semantics.Fact
end SSH.Forwarding

#forwarding_algebra
#forwarding_verification
#forwarding_signing_keys

namespace SSH.Forwarding
open Tamarin.Semantics
noncomputable section
abbrev ruleAt (n : Nat) := R.getD n freshRule
abbrev noFact : Fact TheoryTerm := ⟨"",false,[]⟩
abbrev arg0 (r : Nat) := (ruleAt r).premises.getD 0 noFact
abbrev conc0 (r : Nat) := (ruleAt r).conclusions.getD 0 noFact
abbrev act0 (r : Nat) := (ruleAt r).actions.getD 0 noFact
abbrev field (i : Nat) (f : GFact FV PV E) := f.args[i]?.getD (Q (lit "missing"))

theorem pkCong {x y : M} (h : Q x = Q y) : Q (pk x) = Q (pk y) := by
  change Msg.cls E (.app "pk" [x]) = Msg.cls E (.app "pk" [y])
  rw [Msg.cls_app,Msg.cls_app]; simp only [List.map_cons,List.map_nil,h]

theorem shareCong {x y : M} (h : Q x = Q y) : Q (share x) = Q (share y) := by
  change Msg.cls E (.app "exp" [lit "g",x]) = Msg.cls E (.app "exp" [lit "g",y])
  rw [Msg.cls_app,Msg.cls_app]; simp only [List.map_cons,List.map_nil,h]

end
end SSH.Forwarding

#forwarding_DH
#forwarding_state_paths
#forwarding_packet_algebra
