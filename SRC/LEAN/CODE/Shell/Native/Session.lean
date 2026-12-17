import CODE.Checker.Run

namespace Shell

/-- Everything retained between actions of one command, including the provider
observations and skipped transaction hashes used to check later replies. -/
structure Session where
  state : Checker.State
  action : Checker.Action
  view : Checker.ProviderView.View

end Shell
