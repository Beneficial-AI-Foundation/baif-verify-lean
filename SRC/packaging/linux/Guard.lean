import Lean

open Lean Parser

/- Parse the staged Lean sources before invoking Lake. We use only Lean's own
   syntax, without elaborating the app or loading its modules. This checks
   explicit declarations and attributes, including standalone attribute commands.
   Comments, docstrings and string literals do not carry these syntax nodes. -/
private def violation (stx : Syntax) : Option String := do
  if stx.isOfKind ``Command.unsafe then return "unsafe"
  if stx.isOfKind ``Attr.extern then return "extern"
  guard (stx.isOfKind ``Attr.simple && stx[0].getId ∈ [`implemented_by, `extern])
  return stx[0].getId.toString

private def target (stack : Syntax.Stack) : String := Id.run do
  for (stx, _) in stack do
    if stx.isOfKind ``Command.attribute then
      return String.intercalate " " (stx[4].getArgs.toList.map (·.getId.toString))
    if stx.isOfKind ``Command.declaration then
      if let some ((id, _) :: _) := stx.findStack? (fun _ => true) (·.isOfKind ``Command.declId) then
        return id[0].getId.toString
  return "(anonymous declaration)"

private def checkFile (path : System.FilePath) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let input := mkInputContext (← IO.FS.readFile path) path.toString
  let (_, state, messages) ← parseHeader input
  let mut state := state
  let mut messages := messages
  repeat
    let (cmd, next, log) := parseCommand input { env, options := {} } state messages
    if log.hasErrors then
      for msg in log.toList do
        if msg.severity == .error then
          logError m!"{path}:{msg.pos.line}: guard parse error: {← msg.data.toString}"
      break
    if isTerminalCommand cmd then break
    if let some stack@((bad, _) :: _) := cmd.findStack? (fun _ => true) (violation · |>.isSome) then
      let pos := input.fileMap.toPosition (bad.getPos?.getD 0)
      logError m!"{path}:{pos.line}: forbidden {(violation bad).get!} on {target stack}"
    state := next
    messages := log

run_cmd do
  let some root ← IO.getEnv "CHECKER_STAGE" | throwError "guard: missing CHECKER_STAGE"
  let files := (← System.FilePath.walkDir root).filter (·.extension == some "lean")
  if files.isEmpty then throwError "guard: no staged Lean files"
  for file in files do checkFile file
