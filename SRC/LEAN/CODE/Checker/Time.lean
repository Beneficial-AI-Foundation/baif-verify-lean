module

prelude
public import Init.Data.List.Basic
public import Init.Data.List.Impl
public import Init.Data.UInt.Basic
public import CODE.Checker.Api

@[expose] public section

namespace Checker.Time

/-! ## Reading: the one form -/

/-- The most code points a text of the form has: `YYYY-MM-DDTHH:MM:SS.ffffff+HH:MM`. -/
def dateMax : Nat := 32

/-- An ASCII digit's value. -/
def digitN (c : Nat) : Option Nat := if 0x30 ≤ c ∧ c ≤ 0x39 then some (c - 0x30) else none

/-- Two ASCII digits' value. -/
def num2 (a b : Nat) : Option Nat :=
  match digitN a, digitN b with
  | some x, some y => some (10 * x + y)
  | _, _ => none

/-- A leap year of the proleptic Gregorian calendar (Python's `datetime`). -/
def isLeap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- The days of month `m` of year `y`. -/
def daysIn (y m : Nat) : Nat :=
  if m = 2 then (if isLeap y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- The days from 1970-01-01 to the date `y-m-d` (`y` at least 1), negative before it
(H. Hinnant's `days_from_civil`). -/
def daysFromCivil (y m d : Nat) : Int :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := y' / 400
  let yoe := y' % 400
  let mp := (m + 9) % 12
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  Int.ofNat (era * 146097 + doe) - 719468

/-- The microseconds of a fraction of 1 to 6 digits (`.5` is 500000). -/
def fracMicros (f : List Nat) : Nat := f.foldl (fun n c => 10 * n + (c - 0x30)) 0 * 10 ^ (6 - f.length)

/-- **The date form**. `timeOf cs` reads the code points
`cs` of a JSON string as `YYYY-MM-DDTHH:MM:SS[.f]` then `Z`, or `+HH:MM` / `-HH:MM`, or nothing,
with a year 0001-9999, a month 01-12, a day of that month, hours 00-23, minutes and seconds 00-59,
1 to 6 fraction digits, and an offset of hours 00-23 and minutes 00-59. With `Z` or an offset it
is an instant (`StatedTime.aware`, microseconds from 1970-01-01T00:00:00Z); with none it is a
time without offset (`StatedTime.naive`, counted the same way). pydantic and
`datetime.fromisoformat` read every text of this form with this meaning. -/
def timeOf (cs : List Nat) : Option StatedTime :=
  match cs with
  | y1 :: y2 :: y3 :: y4 :: 0x2D :: mo1 :: mo2 :: 0x2D :: d1 :: d2 :: 0x54 ::
      h1 :: h2 :: 0x3A :: mi1 :: mi2 :: 0x3A :: s1 :: s2 :: rest =>
    match num2 y1 y2, num2 y3 y4, num2 mo1 mo2, num2 d1 d2, num2 h1 h2, num2 mi1 mi2, num2 s1 s2 with
    | some ya, some yb, some mo, some d, some h, some mi, some sec =>
      let y := 100 * ya + yb
      let (frac, tz) : List Nat × List Nat :=
        match rest with
        | 0x2E :: r => (r.takeWhile (fun c => (digitN c).isSome), r.dropWhile (fun c => (digitN c).isSome))
        | _ => ([], rest)
      let fracOk : Bool := match rest with
        | 0x2E :: _ => 1 ≤ frac.length && frac.length ≤ 6
        | _ => true
      if 1 ≤ y ∧ 1 ≤ mo ∧ mo ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysIn y mo ∧ h ≤ 23 ∧ mi ≤ 59 ∧ sec ≤ 59 ∧ fracOk = true then
        let loc : Int := (daysFromCivil y mo d * 86400 + Int.ofNat (h * 3600 + mi * 60 + sec)) * 1000000 +
          Int.ofNat (fracMicros frac)
        match tz with
        | [] => some (.naive loc)
        | [0x5A] => some (.aware loc)
        | [sg, oh1, oh2, 0x3A, om1, om2] =>
          match num2 oh1 oh2, num2 om1 om2 with
          | some oh, some om =>
            if oh ≤ 23 ∧ om ≤ 59 ∧ (sg = 0x2B ∨ sg = 0x2D) then
              let off : Int := Int.ofNat (oh * 3600 + om * 60) * 1000000
              some (.aware (if sg = 0x2B then loc - off else loc + off))
            else none
          | _, _ => none
        | _ => none
      else none
    | _, _, _, _, _, _, _ => none
  | _ => none

/-! ## Writing -/

/-- The decimal digits of `n` in front of `acc`, at most `fuel` of them: `Nat.toDigitsCore 10`
over bytes. The recursive call is the last thing a step does, so the compiled code is a loop. -/
def decLoop : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc' := UInt8.ofNat (0x30 + n % 10) :: acc
    if n / 10 = 0 then acc' else decLoop fuel (n / 10) acc'

/-- The decimal digits of `n` (ASCII), with no leading zero: `Spec.decText`. -/
def decText (n : Nat) : List UInt8 := decLoop (n + 1) n []

/-- At least `n` decimal digits, with leading zeros (`Spec.padDec`). -/
def padDec (n v : Nat) : List UInt8 :=
  let d := decText v
  List.replicate (n - d.length) 0x30 ++ d

/-- The date of a day count from 1970-01-01 (H. Hinnant's `civil_from_days`): year, month, day
(`Spec.civilFromDays`). -/
def civilFromDays (days : Nat) : Nat × Nat × Nat :=
  let z := days + 719468
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (yoe + era * 400 + (if m ≤ 2 then 1 else 0), m, d)

/-- `YYYY-MM-DDTHH:MM:SS`, then `.ffffff` (six digits) only when the microseconds are not zero, of a
moment in UTC, then `ending`. -/
def stamp (t : Moment) (ending : List UInt8) : List UInt8 :=
  let secs := t / 1000000
  let us := t % 1000000
  let (y, m, d) := civilFromDays (secs / 86400)
  let s := secs % 86400
  padDec 4 y ++ [0x2D] ++ padDec 2 m ++ [0x2D] ++ padDec 2 d ++ [0x54] ++ padDec 2 (s / 3600) ++ [0x3A] ++
    padDec 2 (s / 60 % 60) ++ [0x3A] ++ padDec 2 (s % 60) ++
    (if us = 0 then [] else [0x2E] ++ padDec 6 us) ++ ending

/-- A moment as pydantic writes an aware UTC `datetime` in JSON mode (`Spec.timeText`):
`YYYY-MM-DDTHH:MM:SSZ`, with `.ffffff` only when the microseconds are not zero. -/
def jsonTime (t : Moment) : List UInt8 := stamp t [0x5A]

/-- A moment as Python's `datetime.isoformat()` writes an aware UTC `datetime` (independent.py:183):
`YYYY-MM-DDTHH:MM:SS+00:00`, with `.ffffff` only when the microseconds are not zero. -/
def isoTime (t : Moment) : List UInt8 := stamp t [0x2B, 0x30, 0x30, 0x3A, 0x30, 0x30]  -- "+00:00"

end Checker.Time
