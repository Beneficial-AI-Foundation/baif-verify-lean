/-
The entry of the native program `baif-verify-lean`: everything it does is in `Shell/Native.lean`
(the shell) and the core it drives. Built with `lake build baif-verify-lean`.
-/
import CODE.Shell.Native

def main (args : List String) : IO UInt32 := Shell.main args
