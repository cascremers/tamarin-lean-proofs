import Lean

namespace SharedProofCommands
open Lean Elab Command

/-- Elaborate shared proof declarations in the environment containing
the selected source theory. Imports are supplied by the calling module. -/
def check (file source : String) : CommandElabM Unit := do
  let body := String.intercalate "\n" ((source.splitOn "\n").dropWhile (fun line => line.startsWith "import " || line.isEmpty))
  let input := Parser.mkInputContext body file
  let mut state : Parser.ModuleParserState := {}
  repeat
    let scope ← getScope
    let ctx := { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (cmd,next,messages) := Parser.parseCommand input ctx state {}
    if messages.hasErrors then throwError "could not parse shared proof in {file} at {state.pos.byteIdx}"
    if Parser.isTerminalCommand cmd then break
    -- The embedded positions refer to the template, so keep its editor information
    -- out of the calling module’s source map.
    withEnableInfoTree false <| withReader (fun ctx =>
      {ctx with fileName := file, fileMap := input.fileMap, cmdPos := state.pos, ref := cmd}) (elabCommand cmd)
    state := next

end SharedProofCommands
