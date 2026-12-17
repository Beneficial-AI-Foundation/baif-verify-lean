module

public import CODE.Checker.Report

@[expose] public section

namespace Checker.ReportContract

def ascii (s : String) : List UInt8 := s.toList.map (fun c => c.toNat.toUInt8)

/-- argparse names the option with the empty value. -/
def emptyDocument (pdf : Bool) : List UInt8 :=
  if pdf then ascii "argument --pdf: value must not be empty"
  else ascii "argument --sha256: value must not be empty"

end Checker.ReportContract
