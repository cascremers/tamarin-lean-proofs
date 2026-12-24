/-
  Tests: a theory may use Tamarin's rule arrows `--[ … ]->` and `-->`, although `--` starts a
  comment in Lean (design document §7.1, §14 item 22). The DSL's `-[ … ]->` and `->` still
  work, comments stay comments, and string literals are not changed.
-/
import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

theory ArrowTests begin
-- A comment that mentions an arrow --> stays a comment.
/- So does a block comment with --[ and -->, and a line that starts with
end
-/
rule Init: [ Fr(~i) ] --[ Init(~i) ]-> [ Token(~i) ]
rule Use: [ Token(i) ]
  --[ Use(i), Tag("--[") ]->
  [ ]
rule Plain: [ In(x) ] --> [ Seen(x) ]
rule Old: [ Seen(x) ] -[ Again(x) ]-> [ ]   -- the DSL's spelling, with a comment -->
lemma tagged: exists-trace Ex #i. Tag("--[") @ i
end

namespace ArrowTests.Tests

/-- The desugared rules, in Tamarin syntax (`#tamarin_msr`). -/
def has (s : String) : Bool := (ArrowTests.msr.splitOn s).length > 1

#guard has "rule Init:\n   [ Fr(~i) ]\n  --[ Init(~i) ]->\n   [ Token(~i) ]"
#guard has "rule Use:\n   [ Token(i) ]\n  --[ Use(i), Tag('--[') ]->\n   [  ]"
#guard has "rule Plain:\n   [ In(x) ]\n  -->\n   [ Seen(x) ]"
#guard has "rule Old:\n   [ Seen(x) ]\n  --[ Again(x) ]->\n   [  ]"
#guard has "Ex #i. Tag('--[') @ #i"
-- Four rules: the comments added none.
#guard ArrowTests.ruleFields.length == 4

end ArrowTests.Tests
