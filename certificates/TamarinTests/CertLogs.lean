/- The Rust writer shares events in a lemma across all its logs. -/
import TamarinCertCore.Builder.Export
import TamarinCertCore.Version

set_option autoImplicit false

#tamarin_certificate_version 8

/-- error: unsupported Tamarin certificate module version 7, expected 8 -/
#guard_msgs in
#tamarin_certificate_version 7

/-- error: unsupported Tamarin certificate module version 9, expected 8 -/
#guard_msgs in
#tamarin_certificate_version 9

namespace CertLogs

open Lean (Json)
open Tamarin.Cert.Builder

#guard varName "x" 0 == "x"
#guard varName "x" 1 == "x.1"
#guard varName "x.1" 0 != varName "x" 1
#guard varName "x.1.2" 0 != varName "x.1" 2

-- Both files must use the same supported format, including diagnostics
-- with no proof and no theory file.
private def accepts (s : String) : Bool := Id.run do
  let .ok h := Json.parse s | return false
  return (readExport h none).isOk && (TheoryFile.ofBytes s.toUTF8).isOk

#guard accepts r#"{"version":8}"#
#guard accepts r#"{"version":8,"revision":0}"#
#guard !accepts r#"{"version":8,"revision":1}"#
#guard !accepts r#"{"version":8,"revision":null}"#
#guard !accepts r#"{"version":8,"revision":"0"}"#
#guard !accepts r#"{"version":7}"#

private def decoder : Except String ExportDecoder := do
  let rules ← Json.parse r#"{"protocol":[{"name":"Read"}]}"#
  return { rules, srcs := #[9] }

private def dropRecord (s : String) : Except String Json := do
  (← decoder).pruned #[#[]] (← Json.parse s)

#guard (dropRecord r#"{"log":0}"#).isOk
#guard (dropRecord r#"{"log":0,"srcId":0,"caseId":1}"#).toOption.bind
  (fun j => (j.getObjValAs? Nat "srcId").toOption) == some 9
#guard !(dropRecord r#"{"log":0,"srcId":0}"#).isOk
#guard !(dropRecord r#"{"log":0,"caseId":1}"#).isOk
#guard !(dropRecord r#"{"log":0,"srcId":0,"caseId":null}"#).isOk
#guard !(dropRecord r#"{"log":0,"srcId":1,"caseId":0}"#).isOk

private def read (text : String) : Except String (Array (Array Json)) := do
  (← decoder).proofLogs (← Json.parse text)

-- Reference semantics on the event sequences before dictionary encoding.
private def unshared (text : String) : Except String (Array (Array Json)) := do
  ExportDecoder.logs (← decoder).event (← (← Json.parse text).getArr?)

-- An equation event can give the query domain directly, including in a
-- nested source application. Its references use the same variable table.
private def domain (fields : String) := read (
  r#"{"vars":[{"n":"x","i":1,"s":"msg"}],"unifiers":[],
  "events":[{"ev":"source","srcId":0,"app":[{"ev":"eqs","# ++ fields ++
  r#"}]}],"entries":[{"ev":[0]}]}"#)

#guard Id.run do
  let .ok shared := domain r#""posedVars":[0]"# | return false
  let .ok explicit := domain r#""posedVars":[{"n":"x","i":1,"s":"msg"}]"# | return false
  return shared == explicit
#guard !(domain r#""posedVars":[1]"#).isOk
#guard !(domain r#""posedVars":[],"posed":[]"#).isOk
#guard !(domain r#""posedVars":[],"eqs":0"#).isOk

-- A nested source application uses its outer event's variable table.
-- Numeric bound variables, sort distinctions and duplicate fields survive.
private def nested (ref : String) (binding : String := "1") := read (
  r#"{"vars":[{"n":"x","i":1,"s":"msg"},{"n":"x","i":1,"s":"fresh"}],
     "unifiers":[],"events":[[{"ev":"source","srcId":0,"app":[{"ev":"eqs",
     "free":[{"v":"# ++ binding ++ r#","t":{"f":"f","a":[{"v":{"b":0}},{"v":"# ++ ref ++
  r#"}]}}],"chosen":0}]}]],"entries":[{"ev":[0]}]}"#)

#guard Id.run do
  let .ok shared := nested r#"{"$v":0}"# r#"{"$v":1}"# | return false
  let .ok direct := nested "0" | return false
  let .ok expected := unshared r#"[{"ev":[{"ev":"source","srcId":0,"app":[{"ev":"eqs",
    "free":[{"v":{"n":"x","i":1,"s":"fresh"},"t":{"f":"f","a":[{"v":{"b":0}},{"v":{"n":"x","i":1,"s":"msg"}}]}}],
    "chosen":[{"v":{"n":"x","i":1,"s":"fresh"},"t":{"f":"f","a":[{"v":{"b":0}},{"v":{"n":"x","i":1,"s":"msg"}}]}}]}]}]}]"# | return false
  return shared == expected && direct == expected

#guard !(nested "2").isOk
#guard !(nested "-1").isOk
#guard !(nested "0" "2").isOk
#guard !(nested r#"{"$v":2}"#).isOk
#guard !(nested r#"{"$v":"0"}"#).isOk
#guard !(nested r#"{"$v":0,"b":0}"#).isOk
#guard !(read r#"{"vars":[{"$v":0}],"unifiers":[],"events":[],"entries":[]}"#).isOk

-- Direct fresh ordering shares both node names and the fresh variable.
private def order (why : String) (w : String) := read (
  r#"{"vars":[{"n":"i","i":0,"s":"node"},{"n":"j","i":1,"s":"node"},{"n":"x","i":2,"s":"fresh"}],
    "unifiers":[],"events":[{"ev":"less","i":0,"j":1,"why":""# ++ why ++
    r#"","witness":"# ++ w ++ r#"}],"entries":[{"ev":[0]}]}"#)

#guard Id.run do
  let .ok shared := order "fresh value" "2" | return false
  let .ok expected := unshared r#"[{"ev":[{"ev":"less","why":"fresh value",
    "i":{"n":"i","i":0,"s":"node"},"j":{"n":"j","i":1,"s":"node"},
    "witness":{"supplier":{"n":"i","i":0,"s":"node"},"fresh":{"n":"x","i":2,"s":"fresh"},
      "at":{"contains":{"v":{"n":"x","i":2,"s":"fresh"}}}}}]}]"# | return false
  return shared == expected
#guard !(order "fresh value" "3").isOk
#guard !(order "formula" "2").isOk

private def compact (events : String) := read (
  r#"{"vars":[{"n":"i","i":0,"s":"node"},{"n":"j","i":1,"s":"node"},{"n":"x","i":2,"s":"fresh"}],
      "unifiers":[],"clauses":[{"conj":[]}],"entries":[{"ev":[0]}],"events":["# ++ events ++ "]}")

#guard (compact r#"["fresh",0,1,2]"#).toOption == (order "fresh value" "2").toOption
#guard !(compact r#"["fresh",0,1,3]"#).isOk
#guard !(compact r#"["fresh",0,1,{}]"#).isOk
#guard !(compact r#"["fresh",0,1]"#).isOk

-- An even tag denotes an identity. An odd tag precedes a target. Both the
-- order and the live domain survive in source applications and renamings.
#guard Id.run do
  let .ok shared := compact r#"{"ev":"source","srcId":0,"inst":[4,1,1],"app":[
    {"ev":"rename","map":[0,1,1,4]},{"ev":"allInst","clause":0}]}"# | return false
  let .ok full := compact r#"{"ev":"source","srcId":0,"inst":[[2,2],[0,1]],"app":[
    {"ev":"rename","map":[[0,0],[0,1],[2,2]]},{"ev":"allInst","clause":{"conj":[]}}]}"# | return false
  return shared == full

#guard !(compact r#"{"ev":"rename","map":[3]}"#).isOk
#guard !(compact r#"{"ev":"rename","map":[6]}"#).isOk
#guard !(compact r#"{"ev":"rename","map":[1,3]}"#).isOk
#guard !(compact r#"{"ev":"rename","map":[1,[0,1]]}"#).isOk
#guard !(compact r#"{"ev":"source","inst":[-1,0]}"#).isOk
#guard !(compact r#"{"ev":"rename","map":[[2]]}"#).isOk
#guard !(compact r#"{"ev":"allInst","clause":1}"#).isOk
#guard !(compact r#"{"ev":"allInst","clause":"0"}"#).isOk
#guard !(read r#"{"vars":[],"unifiers":[],"clauses":[0],"events":[],"entries":[]}"#).isOk

-- Shared subterms in a node's variants must give the same event as the
-- explicit substitutions, including repeated arguments and empty alternatives.
private def family (rows : String) (args := "[0,0]") := read (
  r#"{"vars":[],"unifiers":[],"events":[{"ev":"node","rule":["protocol",0],
    "variantSubsts":{"terms":[{"v":{"i":1,"n":"x","s":"msg"}},{"f":"f","k":"free","a":"# ++
    args ++ "}],\"rows\":" ++ rows ++ r#"}}],"entries":[{"ev":[0]}]}"#)

#guard Id.run do
  let .ok shared := family "[[[0,1]],[]]" | return false
  let .ok expected := unshared r#"[{"ev":[{"ev":"node","rule":["protocol",0],
    "variantSubsts":[[{"v":{"i":1,"n":"x","s":"msg"},"t":{"f":"f","k":"free","a":[
      {"v":{"i":1,"n":"x","s":"msg"}},{"v":{"i":1,"n":"x","s":"msg"}}]}}],[]]}]}]"# | return false
  return shared == expected
#guard !(family "[[[0,1]]]" "[1]").isOk
#guard !(family "[[[0,2]]]").isOk
#guard !(family "[[[1,0]]]").isOk
#guard !(family "[[[0]]]").isOk

#guard Id.run do
  let .ok shared := read r#"{"vars":[],"unifiers":[{"terms":[],"rows":[[],[]]}],
    "events":[{"ev":"eqs","unifiers":0},{"ev":"eqSimp","from":[1,3],"kept":0}],
    "entries":[{"ev":[0,1]}]}"# | return false
  let .ok expected := unshared r#"[{"ev":[{"ev":"eqs","unifiers":[[],[]]},
    {"ev":"eqSimp","from":[1,3],"kept":[1,3]}]}]"# | return false
  return shared == expected

-- A shared substitution delta adds y to two different domains. A source
-- application always starts with its own empty domain, even after a prefix.
private def packed := r#"{
  "vars":[], "unifiers":[],
  "events":[{"ev":"subst","add":["x"]},{"ev":"subst","add":["y"]},
            {"ev":"source","srcId":0,"app":[{"ev":"subst","add":["z"]}]},
            {"ev":"node","rule":["protocol",0]}],
  "entries":[{"ev":[0,3]},{"base":0,"n":1,"ev":[1,2,3]},{"ev":[1,2]}]}"#

private def inlineLogs := r#"[
  {"ev":[{"ev":"subst","add":["x"]},{"ev":"node","rule":["protocol",0]}]},
  {"base":0,"n":1,
   "ev":[{"ev":"subst","add":["y"]},
         {"ev":"source","srcId":0,"app":[{"ev":"subst","add":["z"]}]},
         {"ev":"node","rule":["protocol",0]}]},
  {"ev":[{"ev":"subst","add":["y"]},
         {"ev":"source","srcId":0,"app":[{"ev":"subst","add":["z"]}]}]}]"#

#guard Id.run do
  let .ok logs := read packed | return false
  let .ok expected := unshared inlineLogs | return false
  return logs == expected && logs[1]![1]! != logs[2]![0]! &&
    logs[1]![2]! == logs[2]![1]! &&
    (logs[2]![1]!.getObjValAs? Nat "srcId").toOption == some 9 &&
    (logs[0]![1]!.getObjVal? "rule").toOption == (Json.parse r#"{"name":"Read"}"#).toOption

-- Reuse the same y delta after x, in an empty domain, and in a prefix
-- whose source is itself a suffix reference.
private def tails (entries : String) := read (
  r#"{"vars":[],"unifiers":[],"events":[{"ev":"subst","add":["x"]},
  {"ev":"subst","add":["y"]}],"entries":"# ++ entries ++ "}")

#guard Id.run do
  let .ok logs := tails r#"[{"ev":[0]},{"base":0,"n":1,"ev":[1]},
    {"ev":1},{"base":2,"n":1,"ev":1},{"base":3,"n":1,"ev":0}]"# | return false
  let .ok flat := tails r#"[{"ev":[0]},{"ev":[0,1]},{"ev":[1]},{"ev":[1,1]},{"ev":[1,0]}]"#
    | return false
  return logs == flat && logs[1]![1]! != logs[2]![0]!

#guard !(tails r#"[{"ev":0}]"#).isOk
#guard !(tails r#"[{"ev":1},{"ev":[0]}]"#).isOk
#guard !(tails r#"[{"ev":[0]},{"ev":0},{"ev":1}]"#).isOk
#guard !(tails r#"[{"ev":[0]},{"ev":false}]"#).isOk
#guard !(tails r#"[{"ev":[0]},{"ev":0,"base":0,"n":2}]"#).isOk

-- A range refers to the encoded suffix. It replays under the receiving
-- domain, including when that suffix is itself reused.
#guard Id.run do
  let .ok shared := tails r#"[{"ev":[0,1,0]},{"ev":[1,[0,0,2],1]},
    {"ev":1},{"base":2,"n":2,"ev":[[1,2,1]]}]"# | return false
  let .ok flat := tails r#"[{"ev":[0,1,0]},{"ev":[1,0,1,1]},{"ev":[1,0,1,1]},{"ev":[1,0,1]}]"#
    | return false
  return shared == flat

#guard !(tails r#"[{"ev":[[0,0,1]]}]"#).isOk
#guard !(tails r#"[{"ev":[[1,0,1]]},{"ev":[0]}]"#).isOk
#guard !(tails r#"[{"ev":[0]},{"ev":[[0,0,0]]}]"#).isOk
#guard !(tails r#"[{"ev":[0]},{"ev":[[0,1,1]]}]"#).isOk
#guard !(tails r#"[{"ev":[0]},{"ev":[[0,0]]}]"#).isOk
#guard !(tails r#"[{"ev":[0]},{"ev":[[0,0,1]]},{"ev":[[1,0,1]]}]"#).isOk
#guard !(tails r#"[{"ev":[0]},{"ev":0},{"ev":[[1,0,1]]}]"#).isOk

-- An application has its own substitution domain. A decoded source ID
-- must not be looked up again when its application log is shared.
private def sources (events : String) := read (
  r#"{"vars":[{"n":"v","s":"msg","i":0}],"unifiers":[],"entries":[{"ev":[0,1]}],"events":["#
  ++ events ++ "]}")

#guard Id.run do
  let .ok shared := sources r#"{"ev":"source","srcId":0,"new":[0],"app":[
    {"ev":"source","srcId":0,"app":[]},{"ev":"subst","add":["x"]}]},
    {"ev":"source","srcId":0,"new":0,"app":0}"# | return false
  let .ok flat := sources r#"{"ev":"source","srcId":0,"new":[0],"app":[
    {"ev":"source","srcId":0,"app":[]},{"ev":"subst","add":["x"]}]},
    {"ev":"source","srcId":0,"new":[0],"app":[
    {"ev":"source","srcId":0,"app":[]},{"ev":"subst","add":["x"]}]}"# | return false
  return shared == flat

-- Mapping ranges copy the encoded stream. An odd tag can end a range
-- and consume its target from the following literal index.
#guard Id.run do
  let .ok shared := sources r#"[{"ev":"source","srcId":0,"inst":[0,1,0],"goal":{"t":{"v":0}}}],
    {"ev":"rename","map":[[0,0,2],0]}"# | return false
  let .ok flat := sources r#"[{"ev":"source","srcId":0,"inst":[0,1,0],"goal":{"t":{"v":0}}}],
    {"ev":"rename","map":[0,1,0]}"# | return false
  return shared == flat

#guard Id.run do
  let .ok shared := sources r#"[{"ev":"source","srcId":0,"goal":{"t":{"v":0}}}],
    {"ev":"source","srcId":0,"goal":0}"# | return false
  let .ok flat := sources r#"[{"ev":"source","srcId":0,"goal":{"t":{"v":0}}}],
    [{"ev":"source","srcId":0,"goal":{"t":{"v":0}}}]"# | return false
  return shared == flat

#guard !(sources r#"{"ev":"source","srcId":0,"goal":[]},{"ev":"source","srcId":0,"goal":0}"#).isOk
#guard !(sources r#"{"ev":"source","srcId":0,"goal":1},{"ev":"source","srcId":0,"goal":{}}"#).isOk
#guard !(sources r#"{"ev":"rename","map":[[1,0,1]]},{"ev":"rename","map":[0]}"#).isOk
#guard !(sources r#"{"ev":"rename","map":[0]},{"ev":"source","srcId":0,"inst":[[0,0,2]]}"#).isOk
#guard !(sources r#"{"ev":"step","map":[0]},{"ev":"rename","map":[[0,0,1]]}"#).isOk
#guard !(sources r#"{"ev":"source","srcId":0,"inst":[1,0]},{"ev":"rename","map":[[0,0,1]]}"#).isOk

#guard !(sources r#"{"ev":"rename","map":[0]},{"ev":"rename","map":[[0,0,1]]},
    {"ev":"rename","map":[[1,0,1]]}"#).isOk
#guard !(sources r#"{"ev":"rename","map":[0]},
    {"ev":"source","srcId":0,"app":[{"ev":"rename","map":[[0,0,1]]}]}"#).isOk

#guard !(sources r#"{"ev":"source","app":1},{"ev":"source","app":[]}"#).isOk
#guard !(sources r#"{"ev":"source","app":[]},{"ev":"source","app":1}"#).isOk
#guard !(sources r#"{"ev":"step","app":[]},{"ev":"source","app":0}"#).isOk
#guard !(sources r#"{"ev":"source","app":[]},{"ev":"source","new":0}"#).isOk

-- Delta order does not affect event equality. A prefix ending before
-- the last substitution must inherit only the domain at the split.
#guard Id.run do
  let .ok logs := unshared r#"[
    {"ev":[{"ev":"subst","add":["c","a","b"]},{"ev":"step"},{"ev":"subst","del":["a"]}]},
    {"base":0,"n":2,"ev":[{"ev":"subst","del":["c"]}]},
    {"base":1,"n":3,"ev":[{"ev":"subst","add":["c"]}]},
    {"ev":[{"ev":"subst","add":["a","b"]}]}]"# | return false
  return logs[1]![2]! == logs[3]![0]! && logs[2]![3]! == logs[0]![0]! &&
    logs[0]![2]! != logs[1]![2]!

-- The prefix is always an initial segment of a strictly earlier row.
#guard !(tails r#"[{"ev":[0,1]},{"base":0,"from":1,"n":1,"ev":[]}]"#).isOk
#guard !(tails r#"[{"ev":[0]},{"base":0,"n":0,"ev":[]}]"#).isOk
#guard !(tails r#"[{"ev":[0]},{"base":0,"ev":[]}]"#).isOk
#guard !(tails r#"[{"n":1,"ev":[0]}]"#).isOk
#guard !(tails r#"[{"base":1,"n":1,"ev":[]},{"ev":[0]}]"#).isOk

-- The same variable can occur in a source, its application and another
-- event. Restore whole events before replay decides which prefixes agree.
#guard Id.run do
  let .ok shared := read r#"{
    "unifiers":[],"vars":[{"i":1,"n":"x","s":"msg"},{"i":1,"n":"x","s":"node"}],
    "events":[{"ev":"source","srcId":0,"new":[0],"inst":[[0,1]],"app":[
      {"ev":"rename","eliminated":[1],"map":[[1,0]]},
      {"ev":"eqs","eqs":0,"posed":[[1,2]],"chosen":0,"free":[]}]},
      {"ev":"eqs","eqs":[[2,1]],"posed":[[1,2]]}],
    "entries":[{"ev":[0,1]}]}"# | return false
  let .ok expected := unshared r#"[{"ev":[
    {"ev":"source","srcId":0,"new":[{"i":1,"n":"x","s":"msg"}],
     "inst":[[{"i":1,"n":"x","s":"msg"},{"i":1,"n":"x","s":"node"}]],
     "app":[{"ev":"rename","eliminated":[{"i":1,"n":"x","s":"node"}],
             "map":[[{"i":1,"n":"x","s":"node"},{"i":1,"n":"x","s":"msg"}]]},
            {"ev":"eqs","eqs":[[1,2]],"posed":[[1,2]],"chosen":[],"free":[]}]},
    {"ev":"eqs","eqs":[[2,1]],"posed":[[1,2]]}]}]"# | return false
  return shared == expected

-- The same ordered family is used both directly and inside a source.
#guard Id.run do
  let .ok shared := read r#"{
    "vars":[],"unifiers":[[[1],[2]]],
    "events":[{"ev":"eqs","k":0,"unifiers":0},
              {"ev":"source","app":[{"ev":"eqs","k":1,"unifiers":0}]}],
    "entries":[{"ev":[0,1]}]}"# | return false
  let .ok expected := unshared r#"[{"ev":[{"ev":"eqs","k":0,"unifiers":[[1],[2]]},
    {"ev":"source","app":[{"ev":"eqs","k":1,"unifiers":[[1],[2]]}]}]}]"# | return false
  return shared == expected

private def bad (event : String) : Bool :=
  !(read (r#"{"vars":[],"unifiers":[],"events":["# ++ event ++ r#"],"entries":[{"ev":[0]}]}"#)).isOk

#guard bad r#"{"ev":"source","new":[0]}"#
#guard bad r#"{"ev":"source","new":[{"n":"x","i":1}]}"#
#guard !bad r#"{"ev":"source","new":[{"n":"x","i":1,"s":"msg"}]}"#
#guard Id.run do
  let .ok objs := Json.parse r#"[{},{"log":[]},{"log":-1},{"log":1}]"# | return false
  let .ok xs := objs.getArr? | return false
  return xs.all fun x => !(ExportDecoder.logOf #[#[]] x).isOk
#guard bad r#"{"ev":"source","app":[{"ev":"rename","map":[[-1,"0"]]}]}"#
#guard bad r#"{"ev":"source","inst":[[0]]}"#
#guard bad r#"{"ev":"eqs","unifiers":0}"#
#guard bad r#"{"ev":"eqs","unifiers":-1}"#
#guard !(read r#"{"vars":[],"unifiers":[0],"events":[],"entries":[]}"#).isOk
#guard bad r#"{"ev":"eqs","eqs":0}"#
#guard bad r#"{"ev":"eqs","chosen":0,"free":0}"#
#guard bad r#"{"ev":"eqs","eqs":1,"posed":[]}"#
#guard !(read r#"{"vars":[0],"unifiers":[],"events":[],"entries":[]}"#).isOk

-- An event table contains only events. Indices are natural numbers into that
-- table. The ordinary checks on source references and log prefixes still apply.
#guard (read r#"{"vars":[],"unifiers":[],"events":[0],"entries":[{"ev":[0]}]}"#).isOk == false
#guard (read r#"{"vars":[],"unifiers":[],"events":[{}],"entries":[{"ev":[0]}]}"#).isOk == false
#guard (read r#"{"vars":[],"unifiers":[],"events":[{"ev":"step"}],"entries":[{"ev":[1]}]}"#).isOk == false
#guard (read r#"{"vars":[],"unifiers":[],"events":[{"ev":"step"}],"entries":[{"ev":["0"]}]}"#).isOk == false
#guard (read r#"{"vars":[],"unifiers":[],"events":[{"ev":"step"}],"entries":[{"ev":[-1]}]}"#).isOk == false
#guard (read r#"{"vars":[],"unifiers":[],"events":[{"ev":"source","srcId":1}],"entries":[{"ev":[0]}]}"#).isOk == false
#guard (read r#"{"vars":[],"unifiers":[],"events":[],"entries":[{"base":0,"n":0,"ev":[]}]}"#).isOk == false

-- Keep the ordering of proof-node and log dependencies. An instantiation
-- within a source application is private to that event.
#guard Id.run do
  let .ok j := Json.parse r#"{
    "method":"solve","goal":{},"srcId":1,
    "cases":[{"proof":{"method":"solve","goal":{},"srcId":2}}],
    "log":[{"ev":"source","goal":{},"srcId":3,
            "app":[{"ev":"source","goal":{},"srcId":7}]},
           {"ev":"source","goal":null,"srcId":4}],
    "pruned":[{"log":[{"ev":"source","goal":{},"srcId":5}]}]}"# | return false
  return srcRefs j == [1, 2, 3, 5]

-- Record identity depends on the exact payload, not the layout of the envelope.
#guard Id.run do
  let key := "sha256:" ++ String.ofList (List.replicate 64 'a')
  let head := "{\"version\":8}\n"
  let compact := r#"{"digest":""# ++ key ++ r#"","rules":{"x":1}}"#
  let swapped := r#" {"rules":{"x":1}, "digest" : ""# ++ key ++ r#""} "#
  let spaced := r#"{"digest":""# ++ key ++ r#"", "rules": {"x":1}}"#
  for line in [compact, swapped, spaced] do
    let .ok tf := TheoryFile.ofBytes (head ++ line).toUTF8 | return false
    let .ok (0, r) := tf.record id key false | return false
    unless r == Json.mkObj [("x", Lean.toJson 1)] do return false
    if (tf.record id key true).isOk then return false
  return !(TheoryFile.ofBytes (head ++ compact ++ "\n" ++ swapped).toUTF8).isOk

-- Source records use the same tables as lemma logs. Keep references to
-- the compact record digest and reject a broken event index even inside a source.
private def decodeSource (logs : String) : Except String Json := do
  let key := "sha256:" ++ String.ofList (List.replicate 64 '0')
  let text := r#"{"version":8}
{"digest":""# ++ key ++ r#"","source":{"refs":[],"cases":[{"log":0}],"logs":"# ++ logs ++ "}}"
  let tf ← TheoryFile.ofBytes text.toUTF8
  let (n, src) ← tf.record id key true
  decodeSourceRecord tf .null n src

#guard !(read r#"[]"#).isOk
#guard !(read r#"{"events":[],"entries":[]}"#).isOk
#guard !(read r#"{"vars":[],"unifiers":[],"events":[],"entries":[{"from":1,"ev":[]}]}"#).isOk
#guard !(read r#"{"vars":[],"unifiers":[],"events":[],"entries":[{"base":false,"ev":[]}]}"#).isOk
#guard bad r#"{"ev":"eqs","unifiers":"0"}"#
#guard (decodeSource r#"{"vars":[],"unifiers":[],"events":[{"ev":"test"}],"entries":[{"ev":[0,0]}]}"#).isOk
#guard !(decodeSource r#"{"vars":[],"unifiers":[],"events":[],"entries":[{"ev":[0]}]}"#).isOk

end CertLogs
