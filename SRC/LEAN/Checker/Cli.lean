module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import Checker.Api

@[expose] public section

namespace Checker

/-- What argparse gave (independent.py:149-160), after the range check of :161-162. Each text is
the argument's UTF-8 bytes as given. `pdf`, `sha256` and `signers` are `none` when not given.
The parser rejects an empty value for either document option at each occurrence.
The command checks the signers path when it needs the file. -/
structure Args where
  evidence : List UInt8
  rpc : List UInt8
  pdf : Option (List UInt8)
  sha256 : Option (List UInt8)
  signers : Option (List UInt8)
  back : Nat
  ahead : Nat

/-- What the command line came to: arguments to run with, an argparse error (or the range error
of :162) with its message, or help. -/
inductive Parsed where
  | args (a : Args)
  | usage (message : List UInt8)
  | help

namespace Cli

/-! ## Text -/

/-- A lowercase hexadecimal digit (ASCII) of a value below 16. -/
def hexDigitN (n : Nat) : Nat := if n < 10 then 0x30 + n else 0x57 + n

/-- `bytes`, read as UTF-8 the way Python decodes the process's arguments (`surrogateescape`):
each well-formed sequence gives its code point; each byte that starts none gives the lone
surrogate `0xDC00 + byte`. The code points come in front of the reversed `acc`. Structural
recursion on the bytes, each call the last thing a step does. -/
def decodeEsc : List Nat → List UInt8 → List Nat
  | acc, [] => acc.reverse
  | acc, b :: rest =>
    if b < 0x80 then decodeEsc (b.toNat :: acc) rest
    else
      match rest with
      | c1 :: r1 =>
        if 0xC2 ≤ b ∧ b ≤ 0xDF ∧ 0x80 ≤ c1 ∧ c1 ≤ 0xBF then
          decodeEsc (((b.toNat - 0xC0) * 0x40 + (c1.toNat - 0x80)) :: acc) r1
        else
          match r1 with
          | c2 :: r2 =>
            let v3 := ((b.toNat - 0xE0) * 0x40 + (c1.toNat - 0x80)) * 0x40 + (c2.toNat - 0x80)
            if 0xE0 ≤ b ∧ b ≤ 0xEF ∧ 0x80 ≤ c1 ∧ c1 ≤ 0xBF ∧ 0x80 ≤ c2 ∧ c2 ≤ 0xBF ∧
                0x800 ≤ v3 ∧ ¬ (0xD800 ≤ v3 ∧ v3 < 0xE000) then
              decodeEsc (v3 :: acc) r2
            else
              match r2 with
              | c3 :: r3 =>
                let v4 := (((b.toNat - 0xF0) * 0x40 + (c1.toNat - 0x80)) * 0x40 + (c2.toNat - 0x80)) * 0x40 +
                  (c3.toNat - 0x80)
                if 0xF0 ≤ b ∧ b ≤ 0xF4 ∧ 0x80 ≤ c1 ∧ c1 ≤ 0xBF ∧ 0x80 ≤ c2 ∧ c2 ≤ 0xBF ∧
                    0x80 ≤ c3 ∧ c3 ≤ 0xBF ∧ 0x10000 ≤ v4 ∧ v4 < 0x110000 then
                  decodeEsc (v4 :: acc) r3
                else decodeEsc ((0xDC00 + b.toNat) :: acc) (c1 :: c2 :: c3 :: r3)
              | [] => decodeEsc ((0xDC00 + b.toNat) :: acc) (c1 :: c2 :: [])
          | [] => decodeEsc ((0xDC00 + b.toNat) :: acc) (c1 :: [])
      | [] => decodeEsc ((0xDC00 + b.toNat) :: acc) []

/-- The bytes of `\u` and four lowercase hexadecimal digits of `c` (below 0x10000), reversed, in
front of `acc`. -/
def escU4 (c : Nat) (acc : List UInt8) : List UInt8 :=
  UInt8.ofNat (hexDigitN (c % 16)) :: UInt8.ofNat (hexDigitN (c / 16 % 16)) ::
    UInt8.ofNat (hexDigitN (c / 256 % 16)) :: UInt8.ofNat (hexDigitN (c / 4096 % 16)) :: 0x75 :: 0x5C :: acc

/-- Code points written as Python writes a text to stderr (UTF-8, `backslashreplace`): each
code point as UTF-8, a lone surrogate as `\u` and four lowercase hexadecimal digits. The bytes
come, reversed, in front of `acc`; the result is in order. A loop. -/
def encodeOut : List UInt8 → List Nat → List UInt8
  | acc, [] => acc.reverse
  | acc, c :: rest =>
    if c < 0x80 then encodeOut (UInt8.ofNat c :: acc) rest
    else if c < 0x800 then
      encodeOut (UInt8.ofNat (0x80 + c % 0x40) :: UInt8.ofNat (0xC0 + c / 0x40) :: acc) rest
    else if 0xD800 ≤ c ∧ c < 0xE000 then encodeOut (escU4 c acc) rest
    else if c < 0x10000 then
      encodeOut (UInt8.ofNat (0x80 + c % 0x40) :: UInt8.ofNat (0x80 + c / 0x40 % 0x40) ::
        UInt8.ofNat (0xE0 + c / 0x1000) :: acc) rest
    else
      encodeOut (UInt8.ofNat (0x80 + c % 0x40) :: UInt8.ofNat (0x80 + c / 0x40 % 0x40) ::
        UInt8.ofNat (0x80 + c / 0x1000 % 0x40) :: UInt8.ofNat (0xF0 + c / 0x40000) :: acc) rest

/-- An argument as Python writes it to stderr: decoded with `surrogateescape`, written with
`backslashreplace` (`unrecognized arguments: %s`). -/
def echo (b : List UInt8) : List UInt8 := encodeOut [] (decodeEsc [] b)

/-- Whether Python's `str.isprintable` holds for a code point above U+007E, as far as this file
knows it: not for U+007F to U+00A0, U+00AD and the surrogates (exact for every code point below
U+0100); every other one is taken as printable (the listed limit, DIS-24). -/
def printableHigh (c : Nat) : Bool :=
  !(c ≤ 0xA0 || c == 0xAD || (0xD800 ≤ c && c < 0xE000))

/-- The code points of `repr`'s body for `cs` with the quote `q`, reversed, in front of `acc`
(CPython's `unicode_repr`): the quote and `\` escaped with `\`; tab, line feed and carriage
return as `\t`, `\n`, `\r`; other control characters as `\x` and two digits; printable ASCII as
it is; above it, a printable character as it is and another as `\x`, `\u` or `\U00` and its
digits. A loop. -/
def reprLoop (q : Nat) : List Nat → List Nat → List Nat
  | acc, [] => acc
  | acc, c :: rest =>
    if c == q || c == 0x5C then reprLoop q (c :: 0x5C :: acc) rest
    else if c == 0x09 then reprLoop q (0x74 :: 0x5C :: acc) rest
    else if c == 0x0A then reprLoop q (0x6E :: 0x5C :: acc) rest
    else if c == 0x0D then reprLoop q (0x72 :: 0x5C :: acc) rest
    else if c < 0x20 || c == 0x7F then
      reprLoop q (hexDigitN (c % 16) :: hexDigitN (c / 16) :: 0x78 :: 0x5C :: acc) rest
    else if c < 0x7F then reprLoop q (c :: acc) rest
    else if printableHigh c then reprLoop q (c :: acc) rest
    else if c ≤ 0xFF then
      reprLoop q (hexDigitN (c % 16) :: hexDigitN (c / 16) :: 0x78 :: 0x5C :: acc) rest
    else if c ≤ 0xFFFF then
      reprLoop q (hexDigitN (c % 16) :: hexDigitN (c / 16 % 16) :: hexDigitN (c / 256 % 16) ::
        hexDigitN (c / 4096 % 16) :: 0x75 :: 0x5C :: acc) rest
    else
      reprLoop q (hexDigitN (c % 16) :: hexDigitN (c / 16 % 16) :: hexDigitN (c / 256 % 16) ::
        hexDigitN (c / 4096 % 16) :: hexDigitN (c / 65536 % 16) :: hexDigitN (c / 1048576 % 16) ::
        0x30 :: 0x30 :: 0x55 :: 0x5C :: acc) rest

/-- Python's `repr` of an argument (argparse's `%r`), as stderr gets it: `"` as the quote when
the text holds `'` and no `"`, else `'`. -/
def pyRepr (b : List UInt8) : List UInt8 :=
  let cs := decodeEsc [] b
  let q : Nat := if cs.contains 0x27 && !cs.contains 0x22 then 0x22 else 0x27
  encodeOut [] (q :: reprLoop q [q] cs).reverse

/-- The texts of a reversed list joined with `sep`, in their original order, in front of
`acc`. A loop. -/
def joinRev (sep : List UInt8) : List (List UInt8) → List UInt8 → List UInt8
  | [], acc => acc
  | [x], acc => x ++ acc
  | x :: rest, acc => joinRev sep rest (sep ++ x ++ acc)

/-! ## The options -/

/-- The actions of the parser (independent.py:148-159; `-h`/`--help` is argparse's own). -/
inductive Act where
  | help
  | rpc
  | pdf
  | sha256
  | signers
  | back
  | ahead

/-- `-h`. -/
def optH : List UInt8 := [0x2D, 0x68]
/-- `--help`. -/
def optHelp : List UInt8 := [0x2D, 0x2D, 0x68, 0x65, 0x6C, 0x70]
/-- `--rpc`. -/
def optRpc : List UInt8 := [0x2D, 0x2D, 0x72, 0x70, 0x63]
/-- `--pdf`. -/
def optPdf : List UInt8 := [0x2D, 0x2D, 0x70, 0x64, 0x66]
/-- `--sha256`. -/
def optSha256 : List UInt8 := [0x2D, 0x2D, 0x73, 0x68, 0x61, 0x32, 0x35, 0x36]
/-- `--signers`. -/
def optSigners : List UInt8 := [0x2D, 0x2D, 0x73, 0x69, 0x67, 0x6E, 0x65, 0x72, 0x73]
/-- `--search-back`. -/
def optBack : List UInt8 := [0x2D, 0x2D, 0x73, 0x65, 0x61, 0x72, 0x63, 0x68, 0x2D, 0x62, 0x61, 0x63, 0x6B]
/-- `--search-ahead`. -/
def optAhead : List UInt8 := [0x2D, 0x2D, 0x73, 0x65, 0x61, 0x72, 0x63, 0x68, 0x2D, 0x61, 0x68, 0x65, 0x61, 0x64]

/-- The action an option string names exactly (`_option_string_actions`). -/
def actOf (s : List UInt8) : Option Act :=
  if s == optH || s == optHelp then some .help
  else if s == optRpc then some .rpc
  else if s == optPdf then some .pdf
  else if s == optSha256 then some .sha256
  else if s == optSigners then some .signers
  else if s == optBack then some .back
  else if s == optAhead then some .ahead
  else none

/-- The name argparse gives an action in a message (`_get_action_name`). -/
def actName : Act → List UInt8
  | .help => optH ++ [0x2F] ++ optHelp
  | .rpc => optRpc
  | .pdf => optPdf
  | .sha256 => optSha256
  | .signers => optSigners
  | .back => optBack
  | .ahead => optAhead

/-! ## Classifying an argument (`_parse_optional`, with `allow_abbrev=False`) -/

/-- What an argument is, before any is consumed:
  - `value`: a value (argparse's `A`);
  - `dashes`: the first `--` (`-`), after which every argument is a value;
  - `opt a x cluster`: an option of the action `a` (`O`), with its explicit value `x` after `=`
    (`--rpc=URL`), or, when `cluster`, the rest of a `-h...` argument (`-hX`: the tail `X` of a
    single-dash option, which argparse reads as more short options);
  - `unknown`: an argument that looks like an option and names none (`O` with no action). -/
inductive Kind where
  | value
  | dashes
  | opt (a : Act) (x : Option (List UInt8)) (cluster : Bool)
  | unknown

/-- The text before the first `=` (reversed `acc` and what follows) and the text after it, if
there is one (`str.partition`). A loop. -/
def splitEq : List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | _, [] => none
  | acc, b :: rest => if b == 0x3D then some (acc.reverse, rest) else splitEq (b :: acc) rest

/-- An ASCII digit. -/
def isDigitB (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39

/-- `\d+$` after the sign: one or more digits, then nothing or one line feed (`$` matches
before a final line feed). -/
def digitsEnd (s : List UInt8) : Bool :=
  let r := s.dropWhile isDigitB
  s.length != r.length && (r == [] || r == [0x0A])

/-- `^-\d+$|^-\d*\.\d+$` (`_negative_number_matcher`), with ASCII digits (DIS-24). -/
def negNumber (s : List UInt8) : Bool :=
  match s with
  | 0x2D :: t =>
    digitsEnd t ||
      (match t.dropWhile isDigitB with
       | 0x2E :: u => digitsEnd u
       | _ => false)
  | _ => false

/-- `_parse_optional` with `allow_abbrev=False`, for an argument before the first `--`: the
empty text and a text that does not start with `-` are values; an option string is that option;
`-` alone is a value; `--opt=x` and `-h=x` are the option with the value `x`; `-hX` is `-h`
with the cluster `X`; then a negative number, or a text with a blank, is a value; anything else
is an unknown option. -/
def classify (s : List UInt8) : Kind :=
  match s with
  | [] => .value
  | c :: rest =>
    if c != 0x2D then .value
    else
      match actOf s with
      | some a => .opt a none false
      | none =>
        if rest == [] then .value
        else
          match (match splitEq [] s with
                 | some (o, x) => (actOf o).map (fun a => (a, x))
                 | none => none) with
          | some (a, x) => .opt a (some x) false
          | none =>
            match rest with
            | 0x68 :: x => if x == [] then .opt .help none false else .opt .help (some x) true
            | _ =>
              if negNumber s then .value
              else if s.contains 0x20 then .value
              else .unknown

/-- Every argument classified, in order, in front of the reversed `acc`: after the first `--`
every argument is a value. A loop. -/
def classifyAll : Bool → List (Kind × List UInt8) → List (List UInt8) → List (Kind × List UInt8)
  | _, acc, [] => acc.reverse
  | true, acc, s :: rest => classifyAll true ((.value, s) :: acc) rest
  | false, acc, s :: rest =>
    if s == [0x2D, 0x2D] then classifyAll true ((.dashes, s) :: acc) rest
    else classifyAll false ((classify s, s) :: acc) rest

/-! ## Consuming the arguments (`_parse_known_args`, `parse_args`) -/

/-- What has been read so far: the values stored (`evidence` and `--rpc` are the required
arguments: `some` once seen; `--pdf` and `--sha256` are the mutually exclusive group: `some` once
seen with a nonempty value), and the unrecognized arguments, last first. -/
structure Seen where
  evidence : Option (List UInt8)
  rpc : Option (List UInt8)
  pdf : Option (List UInt8)
  sha256 : Option (List UInt8)
  signers : Option (List UInt8)
  back : Option Int
  ahead : Option Int
  extras : List (List UInt8)

/-- Nothing read yet. -/
def Seen.empty : Seen :=
  { evidence := none, rpc := none, pdf := none, sha256 := none, signers := none, back := none,
    ahead := none, extras := [] }

/-- How the reading went on: still reading, or ended with help or an error message. -/
inductive Went where
  | reading (s : Seen)
  | help
  | error (message : List UInt8)

/-- `argument ` -/
def msgArgument : List UInt8 := [0x61, 0x72, 0x67, 0x75, 0x6D, 0x65, 0x6E, 0x74, 0x20]
/-- The document option's type error, after its name. -/
def msgEmptyDocument : List UInt8 :=
  [58, 32, 118, 97, 108, 117, 101, 32, 109, 117, 115, 116, 32, 110, 111, 116, 32, 98, 101, 32, 101, 109, 112, 116, 121]
/-- `: expected one argument` -/
def msgExpected : List UInt8 :=
  [0x3A, 0x20, 0x65, 0x78, 0x70, 0x65, 0x63, 0x74, 0x65, 0x64, 0x20, 0x6F, 0x6E, 0x65, 0x20, 0x61, 0x72,
   0x67, 0x75, 0x6D, 0x65, 0x6E, 0x74]
/-- `: invalid int value: ` -/
def msgInvalidInt : List UInt8 :=
  [0x3A, 0x20, 0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x20, 0x69, 0x6E, 0x74, 0x20, 0x76, 0x61, 0x6C,
   0x75, 0x65, 0x3A, 0x20]
/-- `: not allowed with argument ` -/
def msgNotAllowed : List UInt8 :=
  [0x3A, 0x20, 0x6E, 0x6F, 0x74, 0x20, 0x61, 0x6C, 0x6C, 0x6F, 0x77, 0x65, 0x64, 0x20, 0x77, 0x69, 0x74,
   0x68, 0x20, 0x61, 0x72, 0x67, 0x75, 0x6D, 0x65, 0x6E, 0x74, 0x20]
/-- `: ignored explicit argument ` -/
def msgIgnored : List UInt8 :=
  [0x3A, 0x20, 0x69, 0x67, 0x6E, 0x6F, 0x72, 0x65, 0x64, 0x20, 0x65, 0x78, 0x70, 0x6C, 0x69, 0x63, 0x69,
   0x74, 0x20, 0x61, 0x72, 0x67, 0x75, 0x6D, 0x65, 0x6E, 0x74, 0x20]
/-- `the following arguments are required: ` -/
def msgRequired : List UInt8 :=
  [0x74, 0x68, 0x65, 0x20, 0x66, 0x6F, 0x6C, 0x6C, 0x6F, 0x77, 0x69, 0x6E, 0x67, 0x20, 0x61, 0x72, 0x67,
   0x75, 0x6D, 0x65, 0x6E, 0x74, 0x73, 0x20, 0x61, 0x72, 0x65, 0x20, 0x72, 0x65, 0x71, 0x75, 0x69, 0x72,
   0x65, 0x64, 0x3A, 0x20]
/-- `unrecognized arguments: ` -/
def msgUnrecognized : List UInt8 :=
  [0x75, 0x6E, 0x72, 0x65, 0x63, 0x6F, 0x67, 0x6E, 0x69, 0x7A, 0x65, 0x64, 0x20, 0x61, 0x72, 0x67, 0x75,
   0x6D, 0x65, 0x6E, 0x74, 0x73, 0x3A, 0x20]
/-- `evidence` (the positional's name). -/
def nameEvidence : List UInt8 := [0x65, 0x76, 0x69, 0x64, 0x65, 0x6E, 0x63, 0x65]
/-- `--search-back and --search-ahead take 0 to 7200 blocks` (independent.py:162;
`Spec.rangeMessage`). -/
def msgRange : List UInt8 :=
  [0x2D, 0x2D, 0x73, 0x65, 0x61, 0x72, 0x63, 0x68, 0x2D, 0x62, 0x61, 0x63, 0x6B, 0x20, 0x61, 0x6E, 0x64,
   0x20, 0x2D, 0x2D, 0x73, 0x65, 0x61, 0x72, 0x63, 0x68, 0x2D, 0x61, 0x68, 0x65, 0x61, 0x64, 0x20, 0x74,
   0x61, 0x6B, 0x65, 0x20, 0x30, 0x20, 0x74, 0x6F, 0x20, 0x37, 0x32, 0x30, 0x30, 0x20, 0x62, 0x6C, 0x6F,
   0x63, 0x6B, 0x73]

/-- The value of decimal digits (`Spec.digitsVal`). -/
def digitsVal (ds : List UInt8) : Nat := ds.foldl (fun n b => 10 * n + (b.toNat - 0x30)) 0

/-- `int()` on `-?[0-9]{1,4300}` (the strict subset of what `int()` takes: DIS-24); `none`
otherwise (argparse's "invalid int value"). -/
def intOf (v : List UInt8) : Option Int :=
  match v with
  | 0x2D :: ds =>
    if ds ≠ [] ∧ ds.length ≤ 4300 ∧ ds.all isDigitB = true then some (-(Int.ofNat (digitsVal ds))) else none
  | ds => if ds ≠ [] ∧ ds.length ≤ 4300 ∧ ds.all isDigitB = true then some (Int.ofNat (digitsVal ds)) else none

/-- `take_action` for an option that stores a value (argparse's `_get_values`, then the
mutually exclusive group, then the store): reject an empty document option or a bad integer, then the conflict with an option of the group seen before, then the value kept (the
last of repeated options wins). -/
def store (s : Seen) (a : Act) (v : List UInt8) : Went :=
  match a with
  | .rpc => .reading { s with rpc := some v }
  | .pdf =>
    if v = [] then .error (msgArgument ++ optPdf ++ msgEmptyDocument)
    else if s.sha256.isSome then .error (msgArgument ++ optPdf ++ msgNotAllowed ++ optSha256)
    else .reading { s with pdf := some v }
  | .sha256 =>
    if v = [] then .error (msgArgument ++ optSha256 ++ msgEmptyDocument)
    else if s.pdf.isSome then .error (msgArgument ++ optSha256 ++ msgNotAllowed ++ optPdf)
    else .reading { s with sha256 := some v }
  | .signers => .reading { s with signers := some v }
  | .back =>
    match intOf v with
    | some n => .reading { s with back := some n }
    | none => .error (msgArgument ++ optBack ++ msgInvalidInt ++ pyRepr v)
  | .ahead =>
    match intOf v with
    | some n => .reading { s with ahead := some n }
    | none => .error (msgArgument ++ optAhead ++ msgInvalidInt ++ pyRepr v)
  | .help => .help

/-- The rest `x` of a `-h...` argument after the `h`, as argparse reads it (`consume_optional`,
the single-dash branch): a `-` next is an error; another `h` is `-h` again (help), and after it
nothing is help, `=` is an error on the text after it, and anything else goes on; any other
character makes the rest an unknown option `-X...`, after which the `-h` already read prints
the help. A loop. -/
def cluster : List UInt8 → Went
  | [] => .help
  | c :: rest =>
    if c == 0x2D then .error (msgArgument ++ actName .help ++ msgIgnored ++ pyRepr (c :: rest))
    else if c == 0x68 then
      match rest with
      | [] => .help
      | 0x3D :: y => .error (msgArgument ++ actName .help ++ msgIgnored ++ pyRepr y)
      | _ => cluster rest
    else .help

/-- `evidence` taken from a value (argparse's `consume_positionals` and `take_action`). -/
def takeEvidence (s : Seen) (v : List UInt8) : Seen := { s with evidence := some v }

/-- The arguments consumed from left to right (`_parse_known_args`'s loop and its last call of
`consume_positionals`), on the classified arguments:
  - a value: `evidence` if it is still to be given (with a `--` right after it, which argparse's
    pattern `-*A-*` takes along and drops), else an unrecognized argument;
  - the first `--`: with a value after it while `evidence` is still to be given, that value is
    `evidence`; else the `--` is unrecognized;
  - an unknown option: unrecognized;
  - an option: help, or its value (after `=`, or the next argument, which must be a value: else
    "expected one argument"), stored by `store`.
A loop, structural on the list. -/
def consume : Seen → List (Kind × List UInt8) → Went
  | s, [] => .reading s
  | s, (k, v) :: rest =>
    match k with
    | .value =>
      if s.evidence.isNone then
        match rest with
        | (.dashes, _) :: rest' => consume (takeEvidence s v) rest'
        | (.value, w) :: rest' => consume (takeEvidence s v) ((.value, w) :: rest')
        | (.opt a x c, w) :: rest' => consume (takeEvidence s v) ((.opt a x c, w) :: rest')
        | (.unknown, w) :: rest' => consume (takeEvidence s v) ((.unknown, w) :: rest')
        | [] => consume (takeEvidence s v) []
      else consume { s with extras := v :: s.extras } rest
    | .dashes =>
      match rest with
      | (k2, w) :: rest' =>
        if s.evidence.isNone then consume (takeEvidence s w) rest'
        else consume { s with extras := v :: s.extras } ((k2, w) :: rest')
      | [] => consume { s with extras := v :: s.extras } []
    | .unknown => consume { s with extras := v :: s.extras } rest
    | .opt .help none _ => .help
    | .opt .help (some x) true => cluster x
    | .opt .help (some x) false => .error (msgArgument ++ actName .help ++ msgIgnored ++ pyRepr x)
    | .opt a (some x) _ =>
      match store s a x with
      | .reading s' => consume s' rest
      | w => w
    | .opt a none _ =>
      match rest with
      | (.value, w) :: rest' =>
        match store s a w with
        | .reading s' => consume s' rest'
        | x => x
      | _ => .error (msgArgument ++ actName a ++ msgExpected)

/-- The value of a numeric option, or its default. -/
def numberOr (v : Option Int) (dflt : Nat) : Int :=
  match v with
  | some n => n
  | none => Int.ofNat dflt

/-- After the arguments: the required ones (`the following arguments are required: evidence,
--rpc`, in the parser's order), then the unrecognized ones (`parse_args`), then the range check
of independent.py:161-162 on the final values, with the defaults `SEARCH_BACK = 8` and
`SEARCH_AHEAD = 64` (checks.py:69). -/
def finish (s : Seen) : Parsed :=
  match s.evidence, s.rpc with
  | none, none => .usage (msgRequired ++ nameEvidence ++ [0x2C, 0x20] ++ optRpc)
  | none, some _ => .usage (msgRequired ++ nameEvidence)
  | some _, none => .usage (msgRequired ++ optRpc)
  | some ev, some rpc =>
    if s.extras ≠ [] then .usage (msgUnrecognized ++ joinRev [0x20] (s.extras.map echo) [])
    else
      let b := numberOr s.back 8
      let a := numberOr s.ahead 64
      if 0 ≤ b ∧ b ≤ 7200 ∧ 0 ≤ a ∧ a ≤ 7200 then
        .args { evidence := ev, rpc := rpc, pdf := s.pdf, sha256 := s.sha256, signers := s.signers,
                back := b.toNat, ahead := a.toNat }
      else .usage msgRange

end Cli

/-- argparse on `argv` (without the program name), as `main` sets it up, with the range check of
:161-162 (the algorithm, and the strict subset's two changes, are in this file's header). On the
argument lists of `Spec.argvOf` it rejects empty document values, otherwise it gives `Spec.argsOf` (full option names in any order,
`--opt value` or `--opt=value`, the last of repeated options, the defaults 8 and 64); `-h` and
`--help` win as argparse acts on them while parsing. argparse's quirks (option prefixes, `int()`
of `+5`, `1_000`, non-ASCII digits or blanks) are usage errors in the Lean. The
usage and help texts are tested (T5), not stated. -/
def parseArgs (argv : List (List UInt8)) : Parsed :=
  match Cli.consume Cli.Seen.empty (Cli.classifyAll false [] argv) with
  | .reading s => Cli.finish s
  | .help => .help
  | .error m => .usage m

namespace Cli

/-! ## `--sha256` (independent.py:170) -/

/-- Strict UTF-8 decoding (`Spec.utf8Decode`), the code points in front of the reversed `acc`;
`none` for bytes that are not UTF-8. A loop. -/
def utf8Loop : List Nat → List UInt8 → Option (List Nat)
  | acc, [] => some acc.reverse
  | acc, b :: rest =>
    if b < 0x80 then utf8Loop (b.toNat :: acc) rest
    else match rest with
      | c1 :: r1 =>
        if 0xC2 ≤ b ∧ b ≤ 0xDF ∧ 0x80 ≤ c1 ∧ c1 ≤ 0xBF then
          utf8Loop (((b.toNat - 0xC0) * 0x40 + (c1.toNat - 0x80)) :: acc) r1
        else match r1 with
          | c2 :: r2 =>
            let v3 := ((b.toNat - 0xE0) * 0x40 + (c1.toNat - 0x80)) * 0x40 + (c2.toNat - 0x80)
            if 0xE0 ≤ b ∧ b ≤ 0xEF ∧ 0x80 ≤ c1 ∧ c1 ≤ 0xBF ∧ 0x80 ≤ c2 ∧ c2 ≤ 0xBF ∧
                0x800 ≤ v3 ∧ ¬ (0xD800 ≤ v3 ∧ v3 < 0xE000) then
              utf8Loop (v3 :: acc) r2
            else match r2 with
              | c3 :: r3 =>
                let v4 := (((b.toNat - 0xF0) * 0x40 + (c1.toNat - 0x80)) * 0x40 + (c2.toNat - 0x80)) * 0x40 +
                  (c3.toNat - 0x80)
                if 0xF0 ≤ b ∧ b ≤ 0xF4 ∧ 0x80 ≤ c1 ∧ c1 ≤ 0xBF ∧ 0x80 ≤ c2 ∧ c2 ≤ 0xBF ∧
                    0x80 ≤ c3 ∧ c3 ≤ 0xBF ∧ 0x10000 ≤ v4 ∧ v4 < 0x110000 then
                  utf8Loop (v4 :: acc) r3
                else none
              | [] => none
          | [] => none
      | [] => none

/-- Python's `str.isspace` (Python 3.13; `Spec.isPySpace`): the blanks `strip()` removes. -/
def isPySpace (c : Nat) : Bool :=
  (0x09 ≤ c && c ≤ 0x0D) || (0x1C ≤ c && c ≤ 0x20) || c == 0x85 || c == 0xA0 || c == 0x1680 ||
    (0x2000 ≤ c && c ≤ 0x200A) || c == 0x2028 || c == 0x2029 || c == 0x202F || c == 0x205F ||
    c == 0x3000

/-- ASCII lower case of a code point (`Spec.lowerC`). -/
def lowerC (c : Nat) : Nat := if 0x41 ≤ c ∧ c ≤ 0x5A then c + 32 else c

/-- A hexadecimal digit of either case, as a code point. -/
def hexValC (c : Nat) : Option Nat :=
  if 0x30 ≤ c ∧ c ≤ 0x39 then some (c - 0x30)
  else if 0x41 ≤ c ∧ c ≤ 0x46 then some (c - 0x37)
  else if 0x61 ≤ c ∧ c ≤ 0x66 then some (c - 0x57)
  else none

/-- `bytes.fromhex` (`Spec.fromhexSpec`) on the code points lowered by `lowerC` as they are read,
the bytes in front of the reversed `acc`: pairs of hexadecimal digits, with ASCII blanks skipped
before each pair and at the end, never inside a pair. A loop. -/
def fromhexLoop : List UInt8 → List Nat → Option (List UInt8)
  | acc, [] => some acc.reverse
  | acc, c :: rest =>
    let c' := lowerC c
    if c' == 0x20 || (0x09 ≤ c' && c' ≤ 0x0D) then fromhexLoop acc rest
    else match rest with
      | d :: rest' =>
        match hexValC c', hexValC (lowerC d) with
        | some x, some y => fromhexLoop (UInt8.ofNat (16 * x + y) :: acc) rest'
        | _, _ => none
      | [] => none

end Cli

/-- `bytes.fromhex(text.strip().lower())` (independent.py:170): the bytes, or `none` where the
Python raises `ValueError`. No length check (spec section 3.2). Exactly `Spec.digestOfTextSpec`:
the text decoded as UTF-8 (the process's argument bytes), Python's blanks stripped from both ends
(`str.isspace`, the non-ASCII ones included), ASCII letters lowered, then pairs of hexadecimal
digits with ASCII blanks allowed between pairs. -/
def digestOfText (t : List UInt8) : Option (List UInt8) :=
  match Cli.utf8Loop [] t with
  | some cs => Cli.fromhexLoop [] ((cs.dropWhile Cli.isPySpace).reverse.dropWhile Cli.isPySpace).reverse
  | none => none

end Checker
