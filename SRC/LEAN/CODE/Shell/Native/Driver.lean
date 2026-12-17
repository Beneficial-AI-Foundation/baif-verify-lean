import CODE.Shell.Native.Session

open Checker

namespace Shell

/-- The only operations available to the command loop. -/
structure Tools (m : Type → Type) where
  now : m Moment
  readFile : List UInt8 → m FileRead
  hashFile : List UInt8 → m DigestRead
  request : List UInt8 → Question → m HttpReply
  write : List UInt8 → List UInt8 → m Unit

/-- Check a provider reply against this session before the core consumes it.
File and digest events leave the provider history unchanged. -/
def Session.advance (s : Session) (event : Event) : Session :=
  let (view, checked) := match s.action, event with
    | .ask _ q, .answer a =>
      let (view, answer) := ProviderView.checkSiblings s.view s.state q a
      (view, Event.answer answer)
    | _, _ => (s.view, event)
  let (state, action) := step s.state checked
  { state, action, view }

/-- Start a fresh session and carry out its actions until the command ends. -/
def drive [Monad m] (tools : Tools m) (args : List String) : m UInt32 := do
  let now ← tools.now
  let (state, action) := start { argv := args.map (fun a => a.toUTF8.toList), now }
  let mut s : Session := { state, action, view := ([], []) }
  repeat
    match s.action with
    | .finish e =>
      let r := render e
      let code := plannedCode e
      tools.write r.stdout r.stderr
      return code
    | .readFile p => s := s.advance (.file (← tools.readFile p))
    | .hashFile p => s := s.advance (.digest (← tools.hashFile p))
    | .ask url q => s := s.advance (.answer (httpAnswer (← tools.request url q)))
  return 1

end Shell
