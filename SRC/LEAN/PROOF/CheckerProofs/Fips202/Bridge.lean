module

public import PROOF.CheckerProofs.Fips202.Main
public import PROOF.CheckerProofs.Fips202.Absorb
public import PROOF.CheckerProofs.Fips202.Permute
public import PROOF.CheckerProofs.Fips202.Squeeze

@[expose] public section

namespace CheckerProofs.Fips202

/-- THE MAIN THEOREM: our `keccak256` is the specification's Keccak-256 for every message
(`MainStatement`, Statements.lean). -/
theorem keccak256_eq_spec : MainStatement :=
  main_of_absorb_squeeze (absorb_spec permute_spec) squeeze_spec

end CheckerProofs.Fips202
