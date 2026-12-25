module

@[expose] public section


namespace Emst109.Cert

def D : Nat := 4096
def D2 : Nat := D * D
def Ku : Nat := 32
def du : Nat := D / Ku
def S : Nat := 1000000000000
def piLoNum : Nat := 31415926
def piLoDen : Nat := 10000000

structure CellSpec where
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat
  pa : Nat
  strips : List (Nat × Nat × Nat)
  deriving Repr

def CellSpec.ca (c : CellSpec) : Nat := (c.x1 - c.x0) * (c.y1 - c.y0)

def checkStrip (c : CellSpec) (st : Nat × Nat × Nat) : Bool :=
  let (m, lo, hi) := st
  let u0 : Int := -(D : Int) + (m * du : Int)
  let u1 : Int := u0 + (du : Int)
  let x1 : Int := c.x1
  let y0 : Int := c.y0
  let y1 : Int := c.y1
  let loI : Int := lo
  let hiI : Int := hi
  let D2I : Int := D2
  decide (m < Ku) &&
  decide (lo < hi) &&
  decide (u1 * u1 + loI * loI > D2I) &&
  decide ((x1 - u0) * (x1 - u0) + (y1 - loI) * (y1 - loI) ≤ D2I) &&
  decide ((x1 - u0) * (x1 - u0) + (hiI - y0) * (hiI - y0) ≤ D2I)

def checkStripsSorted : List (Nat × Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.1 < b.1) && checkStripsSorted (b :: rest)

def stripAreaSum (sts : List (Nat × Nat × Nat)) : Nat :=
  sts.foldl (fun acc st => acc + (st.2.2 - st.2.1) * du) 0

def checkCell (c : CellSpec) : Bool :=
  decide (c.x0 < c.x1) &&
  decide (c.y0 < c.y1) &&
  decide (c.x1 ≤ D) &&
  decide (c.y1 ≤ D) &&
  decide (c.x1 * c.x1 + c.y1 * c.y1 ≤ D2) &&
  checkStripsSorted c.strips &&
  c.strips.all (checkStrip c) &&
  decide (c.pa ≤ stripAreaSum c.strips)

def pairDisjoint (a b : CellSpec) : Bool :=
  decide (a.x1 ≤ b.x0) || decide (b.x1 ≤ a.x0) || decide (a.y1 ≤ b.y0) || decide (b.y1 ≤ a.y0)

def checkDisjoint : List CellSpec → Bool
  | [] => true
  | a :: rest => rest.all (pairDisjoint a) && checkDisjoint rest

def checkSortedPa : List CellSpec → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (b.pa ≤ a.pa) && checkSortedPa (b :: rest)

def checkAllCells (cs : List CellSpec) : Bool :=
  cs.all checkCell && checkDisjoint cs && checkSortedPa cs

def halvings : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | fuel + 1, x, s =>
    if x ≤ (S / 4) * (1 <<< s) then s else halvings fuel x (s + 1)

def sqPow (v : Nat) (isUp : Bool) : Nat → Nat
  | 0 => v
  | k + 1 =>
    let v' := if isUp then min S ((v * v + S - 1) / S) else (v * v) / S
    sqPow v' isUp k

def expNegLo (x : Nat) : Nat :=
  let s := halvings 16 x 0
  let den := 1 <<< s
  let y := (x + den - 1) / den
  let t1 := y
  let t2 := (y * y) / (2 * S)
  let t3 := (y * y * y + 6 * S * S - 1) / (6 * S * S)
  let y4 := y * y * y * y
  let t4 := y4 / (24 * S * S * S)
  let t5 := (y4 * y + 120 * S * S * S * S - 1) / (120 * S * S * S * S)
  let pos := S + t2 + t4
  let neg := t1 + t3 + t5
  let base := if neg ≤ pos then pos - neg else 0
  sqPow base false s

def expNegHi (x : Nat) : Nat :=
  let s := halvings 16 x 0
  let den := 1 <<< s
  let y := x / den
  let p1 := y
  let p2 := (y * y) / (2 * S)
  let p3 := (y * y * y) / (6 * S * S)
  let y4 := y * y * y * y
  let p4 := y4 / (24 * S * S * S)
  let p5 := (y4 * y) / (120 * S * S * S * S)
  let polyLo := S + p1 + p2 + p3 + p4 + p5
  let base := (S * S + polyLo - 1) / polyLo
  sqPow base true s

def mulCeilS (a b : Nat) : Nat := (a * b + S - 1) / S

def argFloor (areaD2 rNum rDen : Nat) : Nat :=
  (S * areaD2 * rNum * rNum) / (D2 * rDen * rDen)

def argCeil (areaD2 rNum rDen : Nat) : Nat :=
  let num := S * areaD2 * rNum * rNum
  let den := D2 * rDen * rDen
  (num + den - 1) / den

def w1TailLoop (rNum rDen cumCa prevPa acc : Nat) : List CellSpec → Nat
  | [] =>
    let sHi := expNegHi (argFloor cumCa rNum rDen)
    let aLo := expNegLo (argCeil prevPa rNum rDen)
    acc + mulCeilS sHi (S - aLo)
  | c :: rest =>
    let sHi := expNegHi (argFloor cumCa rNum rDen)
    let aNextHi := expNegHi (argFloor c.pa rNum rDen)
    let aPrevLo := expNegLo (argCeil prevPa rNum rDen)
    let diff := if aPrevLo ≤ aNextHi then aNextHi - aPrevLo else 0
    w1TailLoop rNum rDen (cumCa + c.ca) c.pa (acc + mulCeilS sHi diff) rest

def w1Hi (cs : List CellSpec) (rNum rDen : Nat) : Nat :=
  match cs with
  | [] => S
  | c0 :: rest =>
    let a0Hi := expNegHi (argFloor c0.pa rNum rDen)
    min S (w1TailLoop rNum rDen c0.ca c0.pa a0Hi rest)

def gaussPtHi (rNum rDen : Nat) : Nat :=
  expNegHi ((S * piLoNum * rNum * rNum) / (2 * piLoDen * rDen * rDen))

def gaussSliceHi (k hDen : Nat) : Nat :=
  if (k + 1) * 100 ≤ 56 * hDen then
    gaussPtHi (2 * k + 1) (2 * hDen)
  else if k * 100 ≥ 57 * hDen then
    (gaussPtHi k hDen + gaussPtHi (k + 1) hDen + 1) / 2
  else
    gaussPtHi k hDen

def sliceBound (cs : List CellSpec) (hDen k : Nat) : Nat :=
  let w := w1Hi cs k hDen
  let w2 := mulCeilS w w
  let g := gaussSliceHi k hDen
  (mulCeilS g w2 + hDen - 1) / hDen

def sumSlices (cs : List CellSpec) (hDen : Nat) : List Nat → Nat
  | [] => 0
  | k :: rest => sliceBound cs hDen k + sumSlices cs hDen rest

end Emst109.Cert
