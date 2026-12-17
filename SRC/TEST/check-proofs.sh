#!/bin/sh
# Run after "lake build". The Challenge and the proofs declare the same names,
# so check each in its own Lean process against the shared Prop definitions.
set -eu
cd "$(dirname "$0")/../LEAN"
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
mkdir -p "$stage/Challenge/Correctness"

# Keep all Challenge objects out of the libraries, even on a failed check.
project_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$stage:$project_path"
for topic in SPEC/Challenge/Correctness/*.lean; do
    name=${topic##*/}
    lean -R SPEC -o "$stage/Challenge/Correctness/${name%.lean}.olean" "$topic"
done
lean -R SPEC -o "$stage/Challenge.olean" SPEC/Challenge.lean

# Compare the elaborated type, not a pretty-printed approximation. A normal
# Challenge run warns about its placeholders. The real proofs must be clean.
for target in Challenge PROOF.Guarantees; do
    {
        echo "import $target"
        cat <<'LEAN'
import Lean

open Lean

run_cmd do
  let env ← getEnv
  let challenge := env.header.moduleNames.contains `Challenge
  let claims := #["confirmation", "plannedSuccess", "reportDelivered", "evidenceBytes",
                  "pdfMismatch", "digestMismatch", "confirmedTransaction", "finalEvidence",
                  "signerHistory", "recordedTime", "providerFailure"]
  let expected := claims.map (Name.str `Checker.Guarantees)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if challenge && (`PROOF).isPrefixOf mod then
      throwError "Challenge imports proof module {mod}"
    if (`Challenge).isPrefixOf mod || mod == `PROOF.Guarantees then
      for c in data.constants do
        if let .thmInfo thm := c then
          if (challenge || thm.name.getPrefix == `Checker.Guarantees) &&
              !expected.contains thm.name then
            throwError "unexpected theorem {thm.name} in {mod}"
  for claim in claims, name in expected do
    let some (.thmInfo thm) := env.find? name
      | throwError "missing theorem {name}"
    let some idx := env.getModuleIdxFor? name
      | throwError "missing module for {name}"
    let owner := env.header.moduleNames[idx]!
    let spec := Name.str `Checker.Specifications claim
    let some specIdx := env.getModuleIdxFor? spec
      | throwError "missing property {spec}"
    unless env.header.moduleNames[specIdx]! == `SPEC.Checker.Guarantees do
      throwError "{spec} must come from the shared specifications"
    unless thm.type == mkConst spec do
      throwError "{name} must state {spec}, found {thm.type}"
    let axs ← collectAxioms name
    if challenge then
      unless (`Challenge.Correctness).isPrefixOf owner && axs.contains `sorryAx do
        throwError "{name} must be a Challenge placeholder in a Correctness topic"
      let doc := (← findSimpleDocString? env name).getD ""
      if doc.trimAscii.isEmpty then throwError "missing description for {name}"
    else
      unless owner == `PROOF.Guarantees do throwError "wrong proof module {owner} for {name}"
      for ax in axs do
        unless allowed.contains ax do throwError "{name} depends on {ax}"
      IO.println s!"{name} : {spec}   axioms {axs}"
  IO.println s!"Checked {claims.size} declarations"
LEAN
    } > "$stage/Check.lean"
    echo "Checking $target"
    lean -R "$stage" "$stage/Check.lean"
done
