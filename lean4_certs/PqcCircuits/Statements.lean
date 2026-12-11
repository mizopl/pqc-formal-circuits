/-
  PqcCircuits/Statements.lean — Zero-Import Trusted Computing Base (TCB)
  Defines NIST FIPS 203 §4.2.1 ML-KEM Compress_d and modular conditional subtraction
  verbatim in pure Nat arithmetic, plus exact XAG Boolean circuit semantics.
-/

namespace PqcCircuits.Statements

def qMLKEM : Nat := 3329

/-- Verbatim NIST FIPS 203 §4.2.1 Compress_d(x) = floor((2^d * x + 1664) / 3329) mod 2^d. -/
def fips203Compress (d : Nat) (x : Nat) : Nat :=
  (((1 <<< d) * x + 1664) / qMLKEM) % (1 <<< d)

/-- Strict 12-bit indicator 1_{833 <= x <= 2496} agreeing with Compress_1 on [0, 3328]. -/
def fips203Compress1Strict (x : Nat) : Bool :=
  833 <= x && x <= 2496

/-- Conditional modular subtraction mod 3329 on 13-bit sum x in [0, 6657] (= [0, 2*qMLKEM - 1]). -/
def fips203ModSub13 (x : Nat) : Nat :=
  if qMLKEM <= x then x - qMLKEM else x

/-- NIST HQC-128 code length parameter n = 17669. -/
def nHQC128 : Nat := 17669

/-- NIST HQC-128 RM(1,7) find_peaks predicate |t| > peak (10-bit signed t in [0,1024), 9-bit unsigned peak). -/
def hqcAbsGt (t peak : Nat) : Bool :=
  decide ((if t < 512 then t else 1024 - t) > peak)

/-- NIST HQC-128 masked vector sampling modular reduction x mod 17669 on 16-bit x. -/
def hqcMod17669 (x : Nat) : Nat :=
  x % nHQC128

inductive Gate where
  | and (a b : Nat)
  | xor (a b : Nat)
  | not (a : Nat)
  | const0
  | const1
  deriving Repr, DecidableEq, Inhabited

structure Circuit where
  nIn : Nat
  gates : Array Gate
  outputs : Array Nat
  deriving Repr

/-- Topological DAG well-formedness: every gate reads only strictly earlier wires. -/
def Circuit.wellFormed (c : Circuit) : Bool :=
  let gatesOk := (List.range c.gates.size).all fun idx =>
    let w := c.nIn + idx
    match c.gates[idx]! with
    | .and a b => a < w && b < w
    | .xor a b => a < w && b < w
    | .not a   => a < w
    | .const0  => true
    | .const1  => true
  let totalW := c.nIn + c.gates.size
  let outsOk := c.outputs.toList.all fun o => o < totalW
  gatesOk && outsOk

def Circuit.andCount (c : Circuit) : Nat :=
  c.gates.foldl (fun acc g => match g with | .and _ _ => acc + 1 | _ => acc) 0

def Circuit.andDepth (c : Circuit) : Nat :=
  let init := Array.replicate c.nIn 0
  let depths := c.gates.foldl (fun arr g =>
    let d := match g with
      | .and a b => max (arr.getD a 0) (arr.getD b 0) + 1
      | .xor a b => max (arr.getD a 0) (arr.getD b 0)
      | .not a   => arr.getD a 0
      | .const0  => 0
      | .const1  => 0
    arr.push d) init
  c.outputs.foldl (fun acc o => max acc (depths.getD o 0)) 0

/-- Bit-exact single-input evaluation of an XAG circuit on integer input x (LSB-first). -/
def Circuit.evalWires (c : Circuit) (x : Nat) : Array Bool :=
  let init := Array.ofFn (n := c.nIn) (fun i => Nat.testBit x i.val)
  c.gates.foldl (fun arr g =>
    let v := match g with
      | .and a b => arr.getD a false && arr.getD b false
      | .xor a b => xor (arr.getD a false) (arr.getD b false)
      | .not a   => !(arr.getD a false)
      | .const0  => false
      | .const1  => true
    arr.push v) init

def Circuit.evalBit (c : Circuit) (x : Nat) (outIdx : Nat) : Bool :=
  let wires := c.evalWires x
  wires.getD (c.outputs.getD outIdx 0) false

def Circuit.evalNat (c : Circuit) (x : Nat) : Nat :=
  let wires := c.evalWires x
  (List.range c.outputs.size).foldl (fun acc i =>
    if wires.getD (c.outputs.getD i 0) false then acc + (1 <<< i) else acc) 0

def compress1OptAnd10 : Circuit :=
{
  nIn := 12,
  gates := #[
    .not 0,
    .not 1,
    .not 2,
    .not 3,
    .not 4,
    .not 5,
    .and 12 13,
    .and 14 15,
    .and 16 17,
    .and 18 19,
    .and 21 20,
    .not 22,
    .and 6 23,
    .not 11,
    .xor 7 25,
    .xor 24 25,
    .and 26 27,
    .xor 28 25,
    .and 8 29,
    .xor 9 11,
    .xor 30 11,
    .and 31 32,
    .not 10,
    .xor 33 25,
    .and 34 35,
    .xor 36 25
  ],
  outputs := #[37]
}

def compress1Ad4 : Circuit :=
{
  nIn := 12,
  gates := #[
    .not 0,
    .not 1,
    .not 2,
    .not 3,
    .not 4,
    .not 5,
    .and 12 13,
    .and 14 15,
    .and 16 17,
    .and 18 19,
    .and 21 20,
    .not 22,
    .xor 7 8,
    .xor 24 9,
    .xor 7 8,
    .xor 26 10,
    .xor 27 11,
    .and 25 28,
    .xor 6 7,
    .xor 30 9,
    .xor 7 9,
    .xor 32 29,
    .and 31 33,
    .xor 7 9,
    .xor 35 10,
    .xor 36 29,
    .xor 8 9,
    .xor 38 10,
    .and 37 39,
    .xor 7 9,
    .xor 41 29,
    .xor 42 34,
    .xor 6 7,
    .xor 44 9,
    .xor 45 10,
    .xor 46 11,
    .xor 47 34,
    .xor 48 40,
    .and 43 49,
    .xor 6 9,
    .xor 51 23,
    .xor 52 34,
    .xor 53 40,
    .xor 54 50,
    .xor 8 9,
    .xor 56 11,
    .xor 57 34,
    .xor 58 40,
    .xor 59 50,
    .and 55 60,
    .xor 6 7,
    .xor 62 8,
    .xor 63 11,
    .xor 64 23,
    .xor 65 29,
    .xor 66 34,
    .xor 67 50,
    .xor 6 23,
    .xor 69 34,
    .xor 70 40,
    .xor 71 50,
    .and 68 72,
    .xor 6 9,
    .xor 74 10,
    .xor 75 11,
    .xor 76 23,
    .xor 77 34,
    .xor 78 40,
    .xor 79 50,
    .xor 80 61,
    .xor 81 73
  ],
  outputs := #[82]
}

def compress1StrictAnd11Ad5 : Circuit :=
{
  nIn := 12,
  gates := #[
    .not 0,
    .not 1,
    .not 2,
    .not 3,
    .not 4,
    .not 5,
    .and 12 13,
    .and 14 15,
    .and 16 17,
    .and 18 19,
    .and 21 20,
    .not 22,
    .xor 8 9,
    .xor 24 10,
    .xor 25 11,
    .and 26 8,
    .xor 7 9,
    .xor 28 10,
    .xor 9 11,
    .and 29 30,
    .xor 9 10,
    .xor 9 31,
    .and 32 33,
    .xor 6 7,
    .xor 35 9,
    .xor 6 7,
    .xor 37 8,
    .xor 38 9,
    .xor 39 27,
    .and 36 40,
    .xor 6 23,
    .xor 42 31,
    .xor 43 41,
    .xor 7 10,
    .xor 45 11,
    .xor 46 23,
    .and 44 47,
    .xor 34 48,
    .xor 8 9,
    .xor 50 10,
    .xor 51 11,
    .xor 52 27,
    .xor 53 31,
    .and 49 54,
    .xor 10 11,
    .xor 56 34,
    .xor 57 55
  ],
  outputs := #[58]
}

def compress4And28 : Circuit :=
{
  nIn := 12,
  gates := #[
    .xor 0 2,
    .and 0 2,
    .xor 1 13,
    .xor 3 13,
    .xor 3 14,
    .and 14 15,
    .xor 13 17,
    .xor 2 18,
    .xor 4 18,
    .xor 4 19,
    .and 19 20,
    .xor 18 22,
    .xor 3 23,
    .xor 5 23,
    .xor 5 24,
    .and 24 25,
    .xor 23 27,
    .xor 4 28,
    .xor 6 28,
    .xor 6 29,
    .and 29 30,
    .xor 28 32,
    .xor 5 33,
    .xor 7 33,
    .xor 7 34,
    .and 34 35,
    .xor 33 37,
    .xor 6 38,
    .xor 8 38,
    .xor 8 39,
    .and 39 40,
    .xor 38 42,
    .xor 7 43,
    .xor 9 43,
    .xor 9 44,
    .and 44 45,
    .xor 43 47,
    .xor 8 48,
    .xor 10 48,
    .xor 10 49,
    .and 49 50,
    .xor 48 52,
    .xor 9 53,
    .xor 11 53,
    .xor 11 54,
    .and 54 55,
    .xor 53 57,
    .xor 10 58,
    .and 58 59,
    .xor 58 60,
    .xor 11 61,
    .and 61 62,
    .xor 61 63,
    .not 31,
    .not 36,
    .not 41,
    .not 46,
    .not 51,
    .not 56,
    .not 59,
    .not 62,
    .not 64,
    .xor 46 51,
    .and 46 51,
    .xor 56 75,
    .and 56 75,
    .xor 59 77,
    .and 59 77,
    .xor 62 79,
    .and 0 65,
    .xor 1 81,
    .xor 66 81,
    .and 82 83,
    .xor 81 84,
    .xor 12 85,
    .xor 67 85,
    .and 86 87,
    .xor 85 88,
    .xor 16 89,
    .xor 68 89,
    .and 90 91,
    .xor 89 92,
    .xor 21 93,
    .xor 69 93,
    .and 94 95,
    .xor 93 96,
    .xor 26 97,
    .xor 70 97,
    .and 98 99,
    .xor 97 100,
    .xor 31 101,
    .xor 71 101,
    .and 102 103,
    .xor 101 104,
    .xor 36 105,
    .xor 72 105,
    .and 106 107,
    .xor 105 108,
    .xor 41 109,
    .xor 73 109,
    .and 110 111,
    .xor 109 112,
    .xor 68 113,
    .not 113,
    .and 114 115,
    .xor 113 116,
    .xor 74 117,
    .not 117,
    .not 118,
    .and 118 119,
    .xor 117 121,
    .xor 76 122,
    .not 122,
    .not 123,
    .and 123 124,
    .xor 122 126,
    .xor 78 127,
    .not 127,
    .not 128,
    .and 128 129,
    .xor 127 131,
    .xor 80 132,
    .not 133
  ],
  outputs := #[120, 125, 130, 134]
}

def compress5And29 : Circuit :=
{
  nIn := 12,
  gates := #[
    .xor 0 2,
    .and 0 2,
    .xor 1 13,
    .xor 3 13,
    .xor 3 14,
    .and 14 15,
    .xor 13 17,
    .xor 2 18,
    .xor 4 18,
    .xor 4 19,
    .and 19 20,
    .xor 18 22,
    .xor 3 23,
    .xor 5 23,
    .xor 5 24,
    .and 24 25,
    .xor 23 27,
    .xor 4 28,
    .xor 6 28,
    .xor 6 29,
    .and 29 30,
    .xor 28 32,
    .xor 5 33,
    .xor 7 33,
    .xor 7 34,
    .and 34 35,
    .xor 33 37,
    .xor 6 38,
    .xor 8 38,
    .xor 8 39,
    .and 39 40,
    .xor 38 42,
    .xor 7 43,
    .xor 9 43,
    .xor 9 44,
    .and 44 45,
    .xor 43 47,
    .xor 8 48,
    .xor 10 48,
    .xor 10 49,
    .and 49 50,
    .xor 48 52,
    .xor 9 53,
    .xor 11 53,
    .xor 11 54,
    .and 54 55,
    .xor 53 57,
    .xor 10 58,
    .and 58 59,
    .xor 58 60,
    .xor 11 61,
    .and 61 62,
    .xor 61 63,
    .not 31,
    .not 36,
    .not 41,
    .not 46,
    .not 51,
    .not 56,
    .not 59,
    .not 62,
    .not 64,
    .xor 41 46,
    .and 41 46,
    .xor 51 75,
    .and 51 75,
    .xor 56 77,
    .and 56 77,
    .xor 59 79,
    .and 59 79,
    .xor 62 81,
    .and 0 65,
    .xor 1 83,
    .xor 66 83,
    .and 84 85,
    .xor 83 86,
    .xor 12 87,
    .xor 67 87,
    .and 88 89,
    .xor 87 90,
    .xor 16 91,
    .xor 68 91,
    .and 92 93,
    .xor 91 94,
    .xor 21 95,
    .xor 69 95,
    .and 96 97,
    .xor 95 98,
    .xor 26 99,
    .xor 70 99,
    .and 100 101,
    .xor 99 102,
    .xor 31 103,
    .xor 71 103,
    .and 104 105,
    .xor 103 106,
    .xor 36 107,
    .xor 72 107,
    .and 108 109,
    .xor 107 110,
    .xor 67 111,
    .xor 73 111,
    .and 112 113,
    .xor 111 114,
    .xor 74 115,
    .not 115,
    .not 116,
    .and 116 117,
    .xor 115 119,
    .xor 76 120,
    .not 120,
    .not 121,
    .and 121 122,
    .xor 120 124,
    .xor 78 125,
    .not 125,
    .not 126,
    .and 126 127,
    .xor 125 129,
    .xor 80 130,
    .not 130,
    .not 131,
    .and 131 132,
    .xor 130 134,
    .xor 82 135,
    .not 136
  ],
  outputs := #[118, 123, 128, 133, 137]
}

def compress4Ad6 : Circuit :=
{
  nIn := 12,
  gates := #[
    .not 4,
    .not 5,
    .not 6,
    .not 7,
    .not 8,
    .not 9,
    .not 10,
    .not 11,
    .xor 0 14,
    .xor 0 12,
    .and 20 21,
    .xor 0 22,
    .xor 1 15,
    .xor 1 13,
    .xor 13 24,
    .and 24 25,
    .xor 1 27,
    .xor 2 16,
    .xor 2 14,
    .xor 14 29,
    .and 29 30,
    .xor 2 32,
    .xor 3 17,
    .xor 3 15,
    .xor 15 34,
    .and 34 35,
    .xor 3 37,
    .xor 4 18,
    .xor 4 16,
    .xor 16 39,
    .and 39 40,
    .xor 4 42,
    .xor 5 19,
    .xor 5 17,
    .xor 17 44,
    .and 44 45,
    .xor 5 47,
    .xor 6 18,
    .not 49,
    .and 10 14,
    .not 51,
    .xor 7 19,
    .not 53,
    .and 11 15,
    .not 55,
    .and 23 26,
    .xor 0 31,
    .xor 0 28,
    .xor 28 58,
    .and 58 59,
    .xor 0 61,
    .xor 1 36,
    .xor 1 33,
    .xor 33 63,
    .and 63 64,
    .xor 1 66,
    .xor 2 41,
    .xor 2 38,
    .xor 38 68,
    .and 68 69,
    .xor 2 71,
    .xor 3 46,
    .xor 3 43,
    .xor 43 73,
    .and 73 74,
    .xor 3 76,
    .xor 4 50,
    .xor 4 48,
    .xor 48 78,
    .and 78 79,
    .xor 4 81,
    .xor 5 54,
    .xor 5 52,
    .xor 52 83,
    .and 83 84,
    .xor 5 86,
    .xor 6 8,
    .xor 6 56,
    .xor 56 88,
    .and 88 89,
    .xor 6 91,
    .xor 7 9,
    .and 7 9,
    .xor 8 10,
    .and 8 10,
    .xor 9 11,
    .and 9 11,
    .and 57 60,
    .xor 62 65,
    .and 62 65,
    .xor 67 70,
    .and 67 70,
    .xor 72 75,
    .and 72 75,
    .xor 77 80,
    .and 77 80,
    .xor 82 85,
    .and 82 85,
    .xor 87 90,
    .and 87 90,
    .xor 92 93,
    .and 92 93,
    .xor 94 95,
    .and 94 95,
    .xor 96 97,
    .and 96 97,
    .xor 10 98,
    .and 10 98,
    .and 109 110,
    .xor 111 120,
    .and 108 110,
    .and 105 106,
    .xor 107 123,
    .and 122 124,
    .xor 121 125,
    .and 104 106,
    .and 122 127,
    .and 101 102,
    .xor 103 129,
    .and 100 102,
    .and 99 131,
    .xor 130 132,
    .and 128 133,
    .xor 126 134,
    .and 112 135,
    .xor 113 136,
    .and 113 114,
    .xor 115 138,
    .and 112 114,
    .and 135 140,
    .xor 139 141,
    .and 116 139,
    .xor 117 143,
    .and 116 140,
    .and 135 145,
    .xor 144 146,
    .and 118 144,
    .xor 119 148,
    .and 118 145,
    .and 135 150,
    .xor 149 151,
    .xor 114 137,
    .xor 116 142,
    .xor 118 147,
    .xor 11 152
  ],
  outputs := #[153, 154, 155, 156]
}

def compress5Ad6 : Circuit :=
{
  nIn := 12,
  gates := #[
    .not 4,
    .not 5,
    .not 6,
    .not 7,
    .not 8,
    .not 9,
    .not 10,
    .not 11,
    .xor 0 14,
    .xor 0 12,
    .and 20 21,
    .xor 0 22,
    .xor 1 15,
    .xor 1 13,
    .xor 13 24,
    .and 24 25,
    .xor 1 27,
    .xor 2 16,
    .xor 2 14,
    .xor 14 29,
    .and 29 30,
    .xor 2 32,
    .xor 3 17,
    .xor 3 15,
    .xor 15 34,
    .and 34 35,
    .xor 3 37,
    .xor 4 18,
    .xor 4 16,
    .xor 16 39,
    .and 39 40,
    .xor 4 42,
    .xor 5 19,
    .xor 5 17,
    .xor 17 44,
    .and 44 45,
    .xor 5 47,
    .xor 6 18,
    .not 49,
    .and 10 14,
    .not 51,
    .xor 7 19,
    .not 53,
    .and 11 15,
    .not 55,
    .and 23 26,
    .xor 0 31,
    .xor 0 28,
    .xor 28 58,
    .and 58 59,
    .xor 0 61,
    .xor 1 36,
    .xor 1 33,
    .xor 33 63,
    .and 63 64,
    .xor 1 66,
    .xor 2 41,
    .xor 2 38,
    .xor 38 68,
    .and 68 69,
    .xor 2 71,
    .xor 3 46,
    .xor 3 43,
    .xor 43 73,
    .and 73 74,
    .xor 3 76,
    .xor 4 50,
    .xor 4 48,
    .xor 48 78,
    .and 78 79,
    .xor 4 81,
    .xor 5 54,
    .xor 5 52,
    .xor 52 83,
    .and 83 84,
    .xor 5 86,
    .xor 6 16,
    .xor 6 56,
    .xor 56 88,
    .and 88 89,
    .xor 6 91,
    .xor 7 17,
    .xor 7 8,
    .xor 8 93,
    .and 93 94,
    .xor 7 96,
    .xor 8 18,
    .xor 8 9,
    .xor 9 98,
    .and 98 99,
    .xor 8 101,
    .xor 9 19,
    .xor 9 10,
    .xor 10 103,
    .and 103 104,
    .xor 9 106,
    .xor 10 11,
    .not 108,
    .and 18 19,
    .not 110,
    .and 57 60,
    .xor 62 65,
    .and 62 65,
    .xor 67 70,
    .and 67 70,
    .xor 72 75,
    .and 72 75,
    .xor 77 80,
    .and 77 80,
    .xor 82 85,
    .and 82 85,
    .xor 87 90,
    .and 87 90,
    .xor 92 95,
    .and 92 95,
    .xor 97 100,
    .and 97 100,
    .xor 102 105,
    .and 102 105,
    .xor 107 109,
    .and 107 109,
    .xor 19 111,
    .and 122 123,
    .xor 124 134,
    .and 121 123,
    .and 118 119,
    .xor 120 137,
    .and 136 138,
    .xor 135 139,
    .and 117 119,
    .and 136 141,
    .and 114 115,
    .xor 116 143,
    .and 113 115,
    .and 112 145,
    .xor 144 146,
    .and 142 147,
    .xor 140 148,
    .and 125 149,
    .xor 126 150,
    .and 126 127,
    .xor 128 152,
    .and 125 127,
    .and 149 154,
    .xor 153 155,
    .and 129 153,
    .xor 130 157,
    .and 129 154,
    .and 149 159,
    .xor 158 160,
    .and 131 158,
    .xor 132 162,
    .and 131 159,
    .and 149 164,
    .xor 163 165,
    .xor 125 149,
    .xor 127 151,
    .xor 129 156,
    .xor 131 161,
    .xor 133 166
  ],
  outputs := #[167, 168, 169, 170, 171]
}

def mod3329Sub13Ad5 : Circuit :=
{
  nIn := 13,
  gates := #[
    .not 0,
    .not 1,
    .not 2,
    .not 3,
    .not 4,
    .not 5,
    .not 6,
    .not 7,
    .not 9,
    .not 12,
    .and 13 14,
    .and 15 16,
    .and 17 18,
    .and 19 20,
    .and 15 23,
    .and 23 24,
    .and 25 26,
    .and 17 28,
    .and 25 28,
    .and 19 31,
    .and 28 29,
    .not 33,
    .and 10 11,
    .and 22 35,
    .and 9 36,
    .and 8 21,
    .and 36 38,
    .and 34 39,
    .xor 37 40,
    .xor 12 41,
    .xor 0 42,
    .and 13 42,
    .xor 1 44,
    .and 23 42,
    .xor 2 46,
    .and 27 42,
    .xor 3 48,
    .and 28 42,
    .xor 4 50,
    .and 30 42,
    .xor 5 52,
    .and 31 42,
    .xor 6 54,
    .and 32 42,
    .xor 7 56,
    .and 8 34,
    .and 34 38,
    .xor 9 59,
    .and 34 42,
    .xor 8 61,
    .xor 9 42,
    .and 42 58,
    .xor 63 64,
    .and 42 60,
    .xor 10 66,
    .and 10 12,
    .xor 11 41,
    .and 60 68,
    .xor 69 70
  ],
  outputs := #[43, 45, 47, 49, 51, 53, 55, 57, 62, 65, 67, 71]
}

def hqcRm17AbsGtAnd9 : Circuit :=
{
  nIn := 19,
  gates := #[
    .xor 1 9,
    .xor 2 9,
    .xor 3 9,
    .xor 4 9,
    .xor 5 9,
    .xor 6 9,
    .xor 7 9,
    .xor 8 9,
    .not 10,
    .not 11,
    .not 12,
    .not 13,
    .not 14,
    .not 15,
    .not 16,
    .not 17,
    .not 18,
    .xor 9 27,
    .and 0 36,
    .xor 9 37,
    .xor 19 38,
    .xor 28 38,
    .and 39 40,
    .xor 38 41,
    .xor 20 42,
    .xor 29 42,
    .and 43 44,
    .xor 42 45,
    .xor 21 46,
    .xor 30 46,
    .and 47 48,
    .xor 46 49,
    .xor 22 50,
    .xor 31 50,
    .and 51 52,
    .xor 50 53,
    .xor 23 54,
    .xor 32 54,
    .and 55 56,
    .xor 54 57,
    .xor 24 58,
    .xor 33 58,
    .and 59 60,
    .xor 58 61,
    .xor 25 62,
    .xor 34 62,
    .and 63 64,
    .xor 62 65,
    .xor 26 66,
    .xor 35 66,
    .and 67 68,
    .xor 66 69
  ],
  outputs := #[70]
}

def hqcRm17AbsGtAd4 : Circuit :=
{
  nIn := 19,
  gates := #[
    .xor 1 9,
    .xor 2 9,
    .xor 3 9,
    .xor 4 9,
    .xor 5 9,
    .xor 6 9,
    .xor 7 9,
    .xor 8 9,
    .not 10,
    .not 11,
    .not 12,
    .not 13,
    .not 14,
    .not 15,
    .not 16,
    .not 17,
    .not 18,
    .xor 9 27,
    .and 0 36,
    .xor 9 37,
    .and 19 28,
    .xor 19 28,
    .and 20 29,
    .xor 20 29,
    .and 21 30,
    .xor 21 30,
    .and 22 31,
    .xor 22 31,
    .and 23 32,
    .xor 23 32,
    .and 24 33,
    .xor 24 33,
    .and 25 34,
    .xor 25 34,
    .and 26 35,
    .xor 26 35,
    .and 38 40,
    .xor 39 55,
    .and 43 46,
    .xor 45 57,
    .and 44 46,
    .and 41 59,
    .xor 58 60,
    .and 42 59,
    .and 51 54,
    .xor 53 63,
    .and 52 54,
    .and 47 50,
    .xor 49 66,
    .and 48 50,
    .and 65 67,
    .xor 64 69,
    .and 65 68,
    .and 61 71,
    .xor 70 72,
    .and 62 71,
    .and 56 74,
    .xor 73 75
  ],
  outputs := #[76]
}

def hqcMod17669And45 : Circuit :=
{
  nIn := 16,
  gates := #[
    .not 4,
    .not 5,
    .not 6,
    .not 7,
    .not 12,
    .not 13,
    .and 16 17,
    .and 18 19,
    .and 22 23,
    .and 0 1,
    .xor 0 1,
    .xor 25 26,
    .and 2 3,
    .xor 2 28,
    .xor 3 28,
    .and 27 29,
    .xor 3 31,
    .and 1 30,
    .xor 28 33,
    .and 25 28,
    .not 32,
    .and 24 36,
    .not 37,
    .not 34,
    .and 24 39,
    .not 40,
    .not 35,
    .and 24 42,
    .not 43,
    .and 20 21,
    .not 45,
    .and 8 9,
    .and 10 11,
    .xor 10 48,
    .xor 11 48,
    .xor 8 47,
    .xor 9 47,
    .and 9 49,
    .xor 11 53,
    .and 49 51,
    .and 47 50,
    .xor 48 56,
    .and 50 52,
    .and 47 48,
    .and 14 15,
    .xor 15 60,
    .xor 14 60,
    .and 46 60,
    .and 46 61,
    .and 46 62,
    .xor 62 65,
    .xor 61 64,
    .xor 60 63,
    .xor 15 65,
    .and 54 66,
    .and 55 66,
    .and 38 71,
    .xor 70 72,
    .xor 69 73,
    .xor 60 64,
    .and 57 67,
    .and 58 67,
    .and 41 77,
    .xor 76 78,
    .xor 75 79,
    .and 59 68,
    .and 44 81,
    .xor 63 82,
    .xor 74 80,
    .xor 83 84,
    .xor 74 83,
    .xor 80 83,
    .xor 0 85,
    .and 0 85,
    .xor 1 89,
    .xor 86 89,
    .xor 86 90,
    .and 90 91,
    .xor 89 93,
    .xor 2 94,
    .xor 87 94,
    .xor 87 95,
    .and 95 96,
    .xor 94 98,
    .xor 3 99,
    .xor 84 99,
    .xor 84 100,
    .and 100 101,
    .xor 99 103,
    .xor 4 104,
    .xor 74 104,
    .xor 74 105,
    .and 105 106,
    .xor 104 108,
    .xor 5 109,
    .xor 74 109,
    .xor 74 110,
    .and 110 111,
    .xor 109 113,
    .xor 6 114,
    .xor 74 114,
    .xor 74 115,
    .and 115 116,
    .xor 114 118,
    .xor 7 119,
    .xor 74 119,
    .xor 74 120,
    .and 120 121,
    .xor 119 123,
    .xor 8 124,
    .xor 87 124,
    .xor 87 125,
    .and 125 126,
    .xor 124 128,
    .xor 9 129,
    .xor 84 129,
    .xor 84 130,
    .and 130 131,
    .xor 129 133,
    .xor 10 134,
    .xor 87 134,
    .xor 87 135,
    .and 135 136,
    .xor 134 138,
    .xor 11 139,
    .xor 84 139,
    .xor 84 140,
    .and 140 141,
    .xor 139 143,
    .xor 12 144,
    .xor 74 144,
    .xor 74 145,
    .and 145 146,
    .xor 144 148,
    .xor 13 149,
    .xor 74 149,
    .xor 74 150,
    .and 150 151,
    .xor 149 153,
    .xor 14 154,
    .xor 87 155
  ],
  outputs := #[88, 92, 97, 102, 107, 112, 117, 122, 127, 132, 137, 142, 147, 152, 156]
}

def hqcMod17669Ad8 : Circuit :=
{
  nIn := 16,
  gates := #[
    .not 4,
    .not 5,
    .not 6,
    .not 7,
    .not 12,
    .not 13,
    .and 16 17,
    .and 18 19,
    .and 22 23,
    .and 0 1,
    .xor 0 1,
    .xor 25 26,
    .and 2 3,
    .xor 2 28,
    .xor 3 28,
    .and 27 29,
    .xor 3 31,
    .and 1 30,
    .xor 28 33,
    .and 25 28,
    .not 32,
    .and 24 36,
    .not 37,
    .not 34,
    .and 24 39,
    .not 40,
    .not 35,
    .and 24 42,
    .not 43,
    .and 20 21,
    .not 45,
    .and 8 9,
    .and 10 11,
    .xor 10 48,
    .xor 11 48,
    .xor 8 47,
    .xor 9 47,
    .and 9 49,
    .xor 11 53,
    .and 49 51,
    .and 47 50,
    .xor 48 56,
    .and 50 52,
    .and 47 48,
    .and 14 15,
    .xor 15 60,
    .xor 14 60,
    .and 46 60,
    .and 46 61,
    .and 46 62,
    .xor 62 65,
    .xor 61 64,
    .xor 60 63,
    .xor 15 65,
    .and 54 66,
    .and 55 66,
    .and 38 71,
    .xor 70 72,
    .xor 69 73,
    .xor 60 64,
    .and 57 67,
    .and 58 67,
    .and 41 77,
    .xor 76 78,
    .xor 75 79,
    .and 59 68,
    .and 44 81,
    .xor 63 82,
    .xor 74 80,
    .xor 83 84,
    .xor 74 83,
    .xor 80 83,
    .and 32 74,
    .xor 32 34,
    .and 80 89,
    .xor 34 35,
    .and 83 91,
    .xor 90 92,
    .xor 88 93,
    .and 38 74,
    .xor 38 41,
    .and 80 96,
    .xor 41 44,
    .and 83 98,
    .xor 97 99,
    .xor 95 100,
    .xor 0 85,
    .xor 1 86,
    .xor 2 87,
    .xor 3 84,
    .and 0 85,
    .and 1 86,
    .and 2 87,
    .and 103 106,
    .xor 107 109,
    .and 104 110,
    .xor 108 111,
    .xor 103 106,
    .xor 104 110,
    .xor 105 112,
    .and 18 22,
    .xor 74 94,
    .and 16 117,
    .xor 74 118,
    .and 22 117,
    .xor 74 120,
    .and 116 117,
    .xor 74 122,
    .xor 4 74,
    .xor 94 124,
    .xor 5 74,
    .xor 119 126,
    .xor 6 74,
    .xor 121 128,
    .xor 7 74,
    .xor 123 130,
    .xor 8 87,
    .xor 9 84,
    .xor 10 87,
    .xor 11 84,
    .and 8 87,
    .and 9 84,
    .and 10 87,
    .and 11 84,
    .and 101 132,
    .xor 136 140,
    .and 133 136,
    .xor 137 142,
    .and 132 133,
    .and 135 138,
    .xor 139 145,
    .and 134 135,
    .and 101 144,
    .xor 143 148,
    .and 134 149,
    .xor 138 150,
    .and 143 147,
    .xor 146 152,
    .and 144 147,
    .and 101 154,
    .xor 153 155,
    .xor 74 156,
    .and 20 157,
    .xor 74 158,
    .and 45 157,
    .xor 74 160,
    .xor 101 132,
    .xor 133 141,
    .xor 134 149,
    .xor 135 151,
    .xor 12 74,
    .xor 156 166,
    .xor 13 74,
    .xor 159 168,
    .xor 14 87,
    .xor 161 170
  ],
  outputs := #[102, 113, 114, 115, 125, 127, 129, 131, 162, 163, 164, 165, 167, 169, 171]
}

/-- Headline Theorem Statements (to be proved in Challenge.lean with 0 custom axioms). -/
abbrev Thm_compress1_opt_and10_wf : Prop :=
  compress1OptAnd10.wellFormed = true ∧
  compress1OptAnd10.andCount = 10 ∧
  compress1OptAnd10.andDepth = 8

abbrev Thm_compress1_opt_and10_careset : Prop :=
  ∀ x : Nat, x < qMLKEM → compress1OptAnd10.evalNat x = fips203Compress 1 x

abbrev Thm_compress1_opt_and10_strict : Prop :=
  ∀ x : Nat, x < 4096 → (compress1OptAnd10.evalNat x == 1) = fips203Compress1Strict x

abbrev Thm_compress1_ad4_wf : Prop :=
  compress1Ad4.wellFormed = true ∧
  compress1Ad4.andCount = 11 ∧
  compress1Ad4.andDepth = 4

abbrev Thm_compress1_ad4_careset : Prop :=
  ∀ x : Nat, x < qMLKEM → compress1Ad4.evalNat x = fips203Compress 1 x

abbrev Thm_compress1_strict_and11_ad5_wf : Prop :=
  compress1StrictAnd11Ad5.wellFormed = true ∧
  compress1StrictAnd11Ad5.andCount = 11 ∧
  compress1StrictAnd11Ad5.andDepth = 5

abbrev Thm_compress1_strict_and11_ad5 : Prop :=
  ∀ x : Nat, x < 4096 → (compress1StrictAnd11Ad5.evalNat x == 1) = fips203Compress1Strict x

abbrev Thm_compress1_half_cube_odd_weight : Prop :=
  (List.range 2048).countP (fun x => fips203Compress 1 x == 1) = 1215

abbrev Thm_compress1_exact_lower_bounds : Prop :=
  ∀ c : Circuit,
    (∀ x : Nat, x < qMLKEM → c.evalNat x = fips203Compress 1 x) →
    10 ≤ c.andCount ∧ 4 ≤ c.andDepth

abbrev Thm_compress4_and28_wf : Prop :=
  compress4And28.wellFormed = true ∧
  compress4And28.andCount = 28

abbrev Thm_compress4_and28_careset : Prop :=
  ∀ x : Nat, x < qMLKEM → compress4And28.evalNat x = fips203Compress 4 x

abbrev Thm_compress5_and29_wf : Prop :=
  compress5And29.wellFormed = true ∧
  compress5And29.andCount = 29

abbrev Thm_compress5_and29_careset : Prop :=
  ∀ x : Nat, x < qMLKEM → compress5And29.evalNat x = fips203Compress 5 x

abbrev Thm_compress4_ad6_wf : Prop :=
  compress4Ad6.wellFormed = true ∧
  compress4Ad6.andCount = 50 ∧
  compress4Ad6.andDepth = 6

abbrev Thm_compress4_ad6_careset : Prop :=
  ∀ x : Nat, x < qMLKEM → compress4Ad6.evalNat x = fips203Compress 4 x

abbrev Thm_compress5_ad6_wf : Prop :=
  compress5Ad6.wellFormed = true ∧
  compress5Ad6.andCount = 51 ∧
  compress5Ad6.andDepth = 6

abbrev Thm_compress5_ad6_careset : Prop :=
  ∀ x : Nat, x < qMLKEM → compress5Ad6.evalNat x = fips203Compress 5 x

abbrev Thm_mod3329_sub13_ad5_wf : Prop :=
  mod3329Sub13Ad5.wellFormed = true ∧
  mod3329Sub13Ad5.andCount = 31 ∧
  mod3329Sub13Ad5.andDepth = 5

abbrev Thm_mod3329_sub13_ad5_careset : Prop :=
  ∀ x : Nat, x < 2 * qMLKEM → mod3329Sub13Ad5.evalNat x = fips203ModSub13 x

abbrev Thm_compress4_factored_barrett : Prop :=
  ∀ x : Nat, x < qMLKEM → (((5 * x) * 63 + 32767) / 65536) % 16 = fips203Compress 4 x

abbrev Thm_compress5_factored_barrett : Prop :=
  ∀ x : Nat, x < qMLKEM → (((5 * x) * 63 + 16383) / 32768) % 32 = fips203Compress 5 x

abbrev Thm_hqc_rm17_abs_gt_and9_wf : Prop :=
  hqcRm17AbsGtAnd9.wellFormed = true ∧
  hqcRm17AbsGtAnd9.andCount = 9 ∧
  hqcRm17AbsGtAnd9.andDepth = 9

abbrev Thm_hqc_rm17_abs_gt_and9_exact : Prop :=
  ∀ t : Nat, t < 1024 → ∀ peak : Nat, peak < 512 →
    (hqcRm17AbsGtAnd9.evalNat (t + 1024 * peak) == 1) = hqcAbsGt t peak

abbrev Thm_hqc_rm17_abs_gt_ad4_wf : Prop :=
  hqcRm17AbsGtAd4.wellFormed = true ∧
  hqcRm17AbsGtAd4.andCount = 23 ∧
  hqcRm17AbsGtAd4.andDepth = 4

abbrev Thm_hqc_rm17_abs_gt_ad4_exact : Prop :=
  ∀ t : Nat, t < 1024 → ∀ peak : Nat, peak < 512 →
    (hqcRm17AbsGtAd4.evalNat (t + 1024 * peak) == 1) = hqcAbsGt t peak

abbrev Thm_hqc_mod17669_and45_wf : Prop :=
  hqcMod17669And45.wellFormed = true ∧
  hqcMod17669And45.andCount = 45 ∧
  hqcMod17669And45.andDepth = 18

abbrev Thm_hqc_mod17669_and45_exact : Prop :=
  ∀ x : Nat, x < 65536 → hqcMod17669And45.evalNat x = hqcMod17669 x

abbrev Thm_hqc_mod17669_ad8_wf : Prop :=
  hqcMod17669Ad8.wellFormed = true ∧
  hqcMod17669Ad8.andCount = 62 ∧
  hqcMod17669Ad8.andDepth = 8

abbrev Thm_hqc_mod17669_ad8_exact : Prop :=
  ∀ x : Nat, x < 65536 → hqcMod17669Ad8.evalNat x = hqcMod17669 x


/-! ### Parametric Signed-Magnitude Complexity Dichotomy & Lazy Tournament Specs (forall w >= 1) -/

/-- Exact |t| for a (w+1)-bit two's-complement integer t in [0, 2^(w+1)), including t = 2^w (-2^w). -/
def signedAbs (w t : Nat) : Nat :=
  if t < 2 ^ w then t else 2 ^ (w + 1) - t

/-- Signed-vs-unsigned strict predicate |t| > p (t < 2^(w+1), p < 2^w). -/
def signedAbsGt (w t p : Nat) : Bool :=
  decide (signedAbs w t > p)

/-- Signed-vs-unsigned non-strict predicate |t| >= p (t < 2^(w+1), p < 2^w). -/
def signedAbsGe (w t p : Nat) : Bool :=
  decide (signedAbs w t ≥ p)

/-- Signed-vs-signed strict predicate |a| > |b| (a, b < 2^(w+1)). -/
def signedAbsGtSigned (w a b : Nat) : Bool :=
  decide (signedAbs w a > signedAbs w b)

/-- Signed-vs-signed non-strict predicate |a| >= |b| (a, b < 2^(w+1)). -/
def signedAbsGeSigned (w a b : Nat) : Bool :=
  decide (signedAbs w a ≥ signedAbs w b)

/-- Lazy (u, s) signed-magnitude tournament comparator:
    u_a + (~u_b) + s_a >= 2^w, where s_a = a / 2^w, u_a = (a % 2^w) ^^^ (if s_a == 1 then 2^w - 1 else 0). -/
def signedAbsCmpTour (w a b : Nat) : Bool :=
  let sA := a / 2 ^ w
  let sB := b / 2 ^ w
  let mask := 2 ^ w - 1
  let uA := (a % 2 ^ w) ^^^ (if sA == 1 then mask else 0)
  let uB := (b % 2 ^ w) ^^^ (if sB == 1 then mask else 0)
  decide (uA + (mask ^^^ uB) + sA ≥ 2 ^ w)

/-- Sequential argmax-by-magnitude fold using `signedAbsCmpTour`. -/
def tourFold (w : Nat) : Nat → List Nat → Nat
  | best, [] => best
  | best, x :: xs => tourFold w (if signedAbsCmpTour w x best then x else best) xs

/-- One pairwise elimination round of a binary tournament tree using `signedAbsCmpTour`. -/
def tourPairRound (w : Nat) : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (if signedAbsCmpTour w a b then a else b) :: tourPairRound w rest

def hqc128CmpTourAnd9 : Circuit :=
{
  nIn := 20,
  gates := #[
    .xor 1 9,
    .xor 2 9,
    .xor 3 9,
    .xor 4 9,
    .xor 5 9,
    .xor 6 9,
    .xor 7 9,
    .xor 8 9,
    .xor 10 19,
    .not 28,
    .xor 11 19,
    .not 30,
    .xor 12 19,
    .not 32,
    .xor 13 19,
    .not 34,
    .xor 14 19,
    .not 36,
    .xor 15 19,
    .not 38,
    .xor 16 19,
    .not 40,
    .xor 17 19,
    .not 42,
    .xor 18 19,
    .not 44,
    .xor 9 29,
    .and 0 46,
    .xor 9 47,
    .xor 20 48,
    .xor 31 48,
    .and 49 50,
    .xor 48 51,
    .xor 21 52,
    .xor 33 52,
    .and 53 54,
    .xor 52 55,
    .xor 22 56,
    .xor 35 56,
    .and 57 58,
    .xor 56 59,
    .xor 23 60,
    .xor 37 60,
    .and 61 62,
    .xor 60 63,
    .xor 24 64,
    .xor 39 64,
    .and 65 66,
    .xor 64 67,
    .xor 25 68,
    .xor 41 68,
    .and 69 70,
    .xor 68 71,
    .xor 26 72,
    .xor 43 72,
    .and 73 74,
    .xor 72 75,
    .xor 27 76,
    .xor 45 76,
    .and 77 78,
    .xor 76 79
  ],
  outputs := #[80]
}

def hqc128CmpTourAd4 : Circuit :=
{
  nIn := 20,
  gates := #[
    .xor 1 9,
    .xor 2 9,
    .xor 3 9,
    .xor 4 9,
    .xor 5 9,
    .xor 6 9,
    .xor 7 9,
    .xor 8 9,
    .xor 10 19,
    .not 28,
    .xor 11 19,
    .not 30,
    .xor 12 19,
    .not 32,
    .xor 13 19,
    .not 34,
    .xor 14 19,
    .not 36,
    .xor 15 19,
    .not 38,
    .xor 16 19,
    .not 40,
    .xor 17 19,
    .not 42,
    .xor 18 19,
    .not 44,
    .xor 9 29,
    .and 0 46,
    .xor 9 47,
    .and 20 31,
    .xor 20 31,
    .and 21 33,
    .xor 21 33,
    .and 22 35,
    .xor 22 35,
    .and 23 37,
    .xor 23 37,
    .and 24 39,
    .xor 24 39,
    .and 25 41,
    .xor 25 41,
    .and 26 43,
    .xor 26 43,
    .and 27 45,
    .xor 27 45,
    .and 48 50,
    .xor 49 65,
    .and 51 54,
    .xor 53 67,
    .and 52 54,
    .and 66 69,
    .xor 68 70,
    .and 61 64,
    .xor 63 72,
    .and 62 64,
    .and 57 60,
    .xor 59 75,
    .and 58 60,
    .and 74 76,
    .xor 73 78,
    .and 74 77,
    .and 55 80,
    .xor 79 81,
    .and 56 80,
    .and 71 83,
    .xor 82 84
  ],
  outputs := #[85]
}

def hqc192CmpTourAnd10 : Circuit :=
{
  nIn := 22,
  gates := #[
    .xor 1 10,
    .xor 2 10,
    .xor 3 10,
    .xor 4 10,
    .xor 5 10,
    .xor 6 10,
    .xor 7 10,
    .xor 8 10,
    .xor 9 10,
    .xor 11 21,
    .not 31,
    .xor 12 21,
    .not 33,
    .xor 13 21,
    .not 35,
    .xor 14 21,
    .not 37,
    .xor 15 21,
    .not 39,
    .xor 16 21,
    .not 41,
    .xor 17 21,
    .not 43,
    .xor 18 21,
    .not 45,
    .xor 19 21,
    .not 47,
    .xor 20 21,
    .not 49,
    .xor 10 32,
    .and 0 51,
    .xor 10 52,
    .xor 22 53,
    .xor 34 53,
    .and 54 55,
    .xor 53 56,
    .xor 23 57,
    .xor 36 57,
    .and 58 59,
    .xor 57 60,
    .xor 24 61,
    .xor 38 61,
    .and 62 63,
    .xor 61 64,
    .xor 25 65,
    .xor 40 65,
    .and 66 67,
    .xor 65 68,
    .xor 26 69,
    .xor 42 69,
    .and 70 71,
    .xor 69 72,
    .xor 27 73,
    .xor 44 73,
    .and 74 75,
    .xor 73 76,
    .xor 28 77,
    .xor 46 77,
    .and 78 79,
    .xor 77 80,
    .xor 29 81,
    .xor 48 81,
    .and 82 83,
    .xor 81 84,
    .xor 30 85,
    .xor 50 85,
    .and 86 87,
    .xor 85 88
  ],
  outputs := #[89]
}

def hqc192CmpTourAd4 : Circuit :=
{
  nIn := 22,
  gates := #[
    .xor 1 10,
    .xor 2 10,
    .xor 3 10,
    .xor 4 10,
    .xor 5 10,
    .xor 6 10,
    .xor 7 10,
    .xor 8 10,
    .xor 9 10,
    .xor 11 21,
    .not 31,
    .xor 12 21,
    .not 33,
    .xor 13 21,
    .not 35,
    .xor 14 21,
    .not 37,
    .xor 15 21,
    .not 39,
    .xor 16 21,
    .not 41,
    .xor 17 21,
    .not 43,
    .xor 18 21,
    .not 45,
    .xor 19 21,
    .not 47,
    .xor 20 21,
    .not 49,
    .xor 10 32,
    .and 0 51,
    .xor 10 52,
    .and 22 34,
    .xor 22 34,
    .and 23 36,
    .xor 23 36,
    .and 24 38,
    .xor 24 38,
    .and 25 40,
    .xor 25 40,
    .and 26 42,
    .xor 26 42,
    .and 27 44,
    .xor 27 44,
    .and 28 46,
    .xor 28 46,
    .and 29 48,
    .xor 29 48,
    .and 30 50,
    .xor 30 50,
    .and 53 55,
    .xor 54 72,
    .and 56 59,
    .xor 58 74,
    .and 57 59,
    .and 73 76,
    .xor 75 77,
    .and 68 71,
    .xor 70 79,
    .and 69 71,
    .and 64 67,
    .xor 66 82,
    .and 65 67,
    .and 60 63,
    .xor 62 85,
    .and 61 63,
    .and 81 83,
    .xor 80 88,
    .and 81 84,
    .and 86 90,
    .xor 89 91,
    .and 87 90,
    .and 78 93,
    .xor 92 94
  ],
  outputs := #[95]
}

abbrev Thm_signed_abs_gt_exact_mc : Prop :=
  ∀ w : Nat, 1 ≤ w →
    (∃ c : Circuit, c.wellFormed = true ∧ c.andCount = w ∧ c.andDepth = w ∧
      ∀ t : Nat, t < 2 ^ (w + 1) → ∀ p : Nat, p < 2 ^ w →
        c.evalBit (t + p * 2 ^ (w + 1)) 0 = signedAbsGt w t p) ∧
    (∀ c : Circuit,
      (∀ t : Nat, t < 2 ^ (w + 1) → ∀ p : Nat, p < 2 ^ w →
        c.evalBit (t + p * 2 ^ (w + 1)) 0 = signedAbsGt w t p) →
      w ≤ c.andCount ∧ w + 1 ≤ 2 ^ c.andDepth)

abbrev Thm_signed_abs_cmp_tour_exact_mc : Prop :=
  ∀ w : Nat, 1 ≤ w →
    (∃ c : Circuit, c.wellFormed = true ∧ c.andCount = w ∧ c.andDepth = w ∧
      ∀ a : Nat, a < 2 ^ (w + 1) → ∀ b : Nat, b < 2 ^ (w + 1) →
        c.evalBit (a + b * 2 ^ (w + 1)) 0 = signedAbsCmpTour w a b) ∧
    (∀ c : Circuit,
      (∀ a : Nat, a < 2 ^ (w + 1) → ∀ b : Nat, b < 2 ^ (w + 1) →
        c.evalBit (a + b * 2 ^ (w + 1)) 0 = signedAbsCmpTour w a b) →
      w ≤ c.andCount ∧ w + 1 ≤ 2 ^ c.andDepth)

abbrev Thm_signed_abs_ge_lower_bound : Prop :=
  ∀ w : Nat, 1 ≤ w → ∀ c : Circuit,
    (∀ t : Nat, t < 2 ^ (w + 1) → ∀ p : Nat, p < 2 ^ w →
      c.evalBit (t + p * 2 ^ (w + 1)) 0 = signedAbsGe w t p) →
    2 * w ≤ c.andCount ∧ 2 * w + 1 ≤ 2 ^ c.andDepth

abbrev Thm_signed_abs_gt_signed_lower_bound : Prop :=
  ∀ w : Nat, 1 ≤ w → ∀ c : Circuit,
    (∀ a : Nat, a < 2 ^ (w + 1) → ∀ b : Nat, b < 2 ^ (w + 1) →
      c.evalBit (a + b * 2 ^ (w + 1)) 0 = signedAbsGtSigned w a b) →
    2 * w + 1 ≤ c.andCount ∧ 2 * w + 2 ≤ 2 ^ c.andDepth

abbrev Thm_signed_abs_ge_signed_lower_bound : Prop :=
  ∀ w : Nat, 1 ≤ w → ∀ c : Circuit,
    (∀ a : Nat, a < 2 ^ (w + 1) → ∀ b : Nat, b < 2 ^ (w + 1) →
      c.evalBit (a + b * 2 ^ (w + 1)) 0 = signedAbsGeSigned w a b) →
    2 * w + 1 ≤ c.andCount ∧ 2 * w + 2 ≤ 2 ^ c.andDepth

abbrev Thm_cmp_tour_order_and_ties : Prop :=
  ∀ w : Nat, 1 ≤ w → ∀ a : Nat, a < 2 ^ (w + 1) → ∀ b : Nat, b < 2 ^ (w + 1) →
    (signedAbs w a > signedAbs w b → signedAbsCmpTour w a b = true) ∧
    (signedAbs w a < signedAbs w b → signedAbsCmpTour w a b = false) ∧
    (signedAbs w a = signedAbs w b → signedAbsCmpTour w a b = decide (2 ^ w ≤ b))

abbrev Thm_cmp_tour_tournament_sound : Prop :=
  ∀ w : Nat, 1 ≤ w →
    (∀ best : Nat, ∀ xs : List Nat, best < 2 ^ (w + 1) → (∀ x ∈ xs, x < 2 ^ (w + 1)) →
      tourFold w best xs ∈ (best :: xs) ∧
      ∀ x ∈ (best :: xs), signedAbs w x ≤ signedAbs w (tourFold w best xs)) ∧
    (∀ xs : List Nat, (∀ x ∈ xs, x < 2 ^ (w + 1)) →
      (∀ y ∈ tourPairRound w xs, y ∈ xs) ∧
      ∀ x ∈ xs, ∃ y ∈ tourPairRound w xs, signedAbs w x ≤ signedAbs w y)

abbrev Thm_hqc128_cmp_tour_and9_wf : Prop :=
  hqc128CmpTourAnd9.wellFormed = true ∧
  hqc128CmpTourAnd9.andCount = 9 ∧
  hqc128CmpTourAnd9.andDepth = 9

abbrev Thm_hqc128_cmp_tour_and9_exact : Prop :=
  ∀ a : Nat, a < 1024 → ∀ b : Nat, b < 1024 →
    (hqc128CmpTourAnd9.evalNat (a + 1024 * b) == 1) = signedAbsCmpTour 9 a b

abbrev Thm_hqc128_cmp_tour_ad4_wf : Prop :=
  hqc128CmpTourAd4.wellFormed = true ∧
  hqc128CmpTourAd4.andCount = 22 ∧
  hqc128CmpTourAd4.andDepth = 4

abbrev Thm_hqc128_cmp_tour_ad4_exact : Prop :=
  ∀ a : Nat, a < 1024 → ∀ b : Nat, b < 1024 →
    (hqc128CmpTourAd4.evalNat (a + 1024 * b) == 1) = signedAbsCmpTour 9 a b

abbrev Thm_hqc192_cmp_tour_and10_wf : Prop :=
  hqc192CmpTourAnd10.wellFormed = true ∧
  hqc192CmpTourAnd10.andCount = 10 ∧
  hqc192CmpTourAnd10.andDepth = 10

abbrev Thm_hqc192_cmp_tour_and10_exact : Prop :=
  ∀ a : Nat, a < 2048 → ∀ b : Nat, b < 2048 →
    (hqc192CmpTourAnd10.evalNat (a + 2048 * b) == 1) = signedAbsCmpTour 10 a b

abbrev Thm_hqc192_cmp_tour_ad4_wf : Prop :=
  hqc192CmpTourAd4.wellFormed = true ∧
  hqc192CmpTourAd4.andCount = 25 ∧
  hqc192CmpTourAd4.andDepth = 4

abbrev Thm_hqc192_cmp_tour_ad4_exact : Prop :=
  ∀ a : Nat, a < 2048 → ∀ b : Nat, b < 2048 →
    (hqc192CmpTourAd4.evalNat (a + 2048 * b) == 1) = signedAbsCmpTour 10 a b

end PqcCircuits.Statements
