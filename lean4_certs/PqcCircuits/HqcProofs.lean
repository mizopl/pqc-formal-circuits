/-
  PqcCircuits/HqcProofs.lean — Pure-Kernel O(nBits) Bit-Parallel Proofs for NIST HQC-128
  Verifies (with 0 Mathlib, 0 sorryAx, 0 native_decide, 0 ofReduceBool, 0 custom axioms):
    - hqcRm17AbsGtAnd9 (9 AND, AD=9) & hqcRm17AbsGtAd4 (23 AND, AD=4) on ALL 2^19 = 524,288 inputs
    - hqcMod17669And45 (45 AND, AD=18) & hqcMod17669Ad8 (62 AND, AD=8) on ALL 2^16 = 65,536 inputs
  Uses O(nBits) doubling input bitmasks + verified bit-parallel GMP arithmetic reference evaluators!
-/
import PqcCircuits.Statements
import PqcCircuits.Proofs

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

namespace PqcCircuits.HqcProofs

open PqcCircuits.Statements
open PqcCircuits

/-! ### 1. O(nBits) Doubling Input Bitmask Engine (Zero 2^nBits Recursion!) -/

/-- Build the 2^nBits-bit mask whose bit x equals `Nat.testBit x i` in O(nBits) GMP ops! -/
def inputMaskFast (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      if k < i then 0
      else if k = i then ((1 <<< (1 <<< i)) - 1) <<< (1 <<< i)
      else
        let prev := inputMaskFast i k
        prev ||| (prev <<< (1 <<< k))

private theorem inputMaskFast_lt (i : Nat) : ∀ k, inputMaskFast i k < 2 ^ (1 <<< k)
  | 0 => by simp [inputMaskFast]
  | k + 1 => by
      simp only [inputMaskFast]
      split
      · exact Nat.two_pow_pos _
      · split
        · rename_i _ heq
          subst heq
          have hpm : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by
            simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two]
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, hpm, Nat.pow_add]
          have hsub : 1 * 2 ^ (1 <<< k) - 1 < 2 ^ (1 <<< k) := by
            have := Nat.two_pow_pos (1 <<< k)
            omega
          exact Nat.mul_lt_mul_of_pos_right hsub (Nat.two_pow_pos _)
        · have ih := inputMaskFast_lt i k
          have hpm : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by
            simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two]
          have hLo : inputMaskFast i k < 2 ^ (1 <<< (k + 1)) := by
            have hle : 2 ^ (1 <<< k) ≤ 2 ^ (1 <<< (k + 1)) :=
              Nat.pow_le_pow_right Nat.zero_lt_two (by rw [hpm]; exact Nat.le_add_right _ _)
            exact Nat.lt_of_lt_of_le ih hle
          have hHi : (inputMaskFast i k <<< (1 <<< k)) < 2 ^ (1 <<< (k + 1)) := by
            rw [Nat.shiftLeft_eq, hpm, Nat.pow_add]
            exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
          exact Nat.or_lt_two_pow hLo hHi

private theorem testBit_add_pow_of_lt_high {i k x : Nat} (hik : i < k) :
    Nat.testBit (x + 2 ^ k) i = Nat.testBit x i := by
  have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hik)]
  have heven : 2 ^ (k - i) % 2 = 0 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - i ≠ 0)
    rw [ht, Nat.pow_succ]; omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
  have hmod : (x / 2 ^ i + 2 ^ (k - i)) % 2 = (x / 2 ^ i) % 2 := by omega
  rw [hmod]

theorem testBit_inputMaskFast (i : Nat) :
    ∀ k x, x < (1 <<< k) → Nat.testBit (inputMaskFast i k) x = Nat.testBit x i
  | 0, x, hx => by
      have hx0 : x = 0 := by omega
      subst hx0
      simp [inputMaskFast]
  | k + 1, x, hx => by
      have hpow : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two]
      have hpow2 : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
      simp only [inputMaskFast]
      by_cases hlt : k < i
      · simp only [hlt, ite_true, Nat.zero_testBit]
        have hxlt : x < 2 ^ i := by
          have h1 : x < 2 ^ (k + 1) := by simpa [Nat.shiftLeft_eq] using hx
          have h2 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
          omega
        exact (Nat.testBit_lt_two_pow hxlt).symm
      · simp only [hlt, ite_false]
        by_cases heq : k = i
        · subst heq
          simp only [ite_true, Nat.testBit_shiftLeft]
          by_cases hxlo : x < (1 <<< k)
          · have hge : ¬ (1 <<< k ≤ x) := by omega
            simp only [hge, decide_false, Bool.false_and]
            exact (Nat.testBit_lt_two_pow (by omega : x < 2 ^ k)).symm
          · have hge : 1 <<< k ≤ x := by omega
            have hsub : x - (1 <<< k) < (1 <<< k) := by omega
            simp only [hge, decide_true, Bool.true_and, testBit_allOnes (1 <<< k) _ hsub]
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : x / 2 ^ k = 1 := by
              have h1 : 2 ^ k ≤ x := by omega
              have h2 : x < 2 * 2 ^ k := by omega
              have h3 : x = (x - 2 ^ k) + 2 ^ k := by omega
              rw [h3, Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt (by omega)]
            rw [hdiv]
            rfl
        · simp only [heq, ite_false, Nat.testBit_or, Nat.testBit_shiftLeft]
          have hik : i < k := by omega
          by_cases hxlo : x < (1 <<< k)
          · have hge : ¬ (1 <<< k ≤ x) := by omega
            simp only [hge, decide_false, Bool.false_and, Bool.or_false]
            exact testBit_inputMaskFast i k x hxlo
          · have hge : 1 <<< k ≤ x := by omega
            have hsub : x - (1 <<< k) < (1 <<< k) := by omega
            have hLoZero : Nat.testBit (inputMaskFast i k) x = false := by
              apply Nat.testBit_lt_two_pow
              exact Nat.lt_of_lt_of_le (inputMaskFast_lt i k)
                (Nat.pow_le_pow_right Nat.zero_lt_two hge)
            simp only [hLoZero, hge, decide_true, Bool.true_and, Bool.false_or]
            rw [testBit_inputMaskFast i k (x - (1 <<< k)) hsub]
            have hxeq : x = (x - 2 ^ k) + 2 ^ k := by omega
            conv => rhs; rw [hxeq]
            rw [testBit_add_pow_of_lt_high hik]
            have : x - (1 <<< k) = x - 2 ^ k := by rw [hpow2]
            rw [this]

/-- Fast O(nBits + |gates|) GMP bit-parallel circuit evaluator! -/
def evalWiresBPFast (c : Circuit) (nBits : Nat) : Array Nat :=
  let fullMask : Nat := (1 <<< (1 <<< nBits)) - 1
  let init := Array.ofFn (n := c.nIn) (fun i => inputMaskFast i.val nBits)
  c.gates.foldl (fun arr g =>
    let v := match g with
      | .and a b => arr.getD a 0 &&& arr.getD b 0
      | .xor a b => arr.getD a 0 ^^^ arr.getD b 0
      | .not a   => fullMask ^^^ arr.getD a 0
      | .const0  => 0
      | .const1  => fullMask
    arr.push v) init

theorem evalWiresBPFast_eq_evalWiresBP (c : Circuit) (nBits : Nat) :
    evalWiresBPFast c nBits = evalWiresBP c nBits := by
  unfold evalWiresBPFast evalWiresBP
  have hinit :
      Array.ofFn (n := c.nIn) (fun i => inputMaskFast i.val nBits) =
      Array.ofFn (n := c.nIn) (fun i => mkMaskTree (fun x => Nat.testBit x i.val) 0 nBits) := by
    congr 1
    funext i
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x < (1 <<< nBits)
    · rw [testBit_inputMaskFast i.val nBits x hx, testBit_mkMaskTree _ nBits 0 x hx, Nat.zero_add]
    · have h1 : Nat.testBit (inputMaskFast i.val nBits) x = false := by
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le (inputMaskFast_lt i.val nBits)
          (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      have h2 : Nat.testBit (mkMaskTree (fun y => Nat.testBit y i.val) 0 nBits) x = false := by
        have hlt : ∀ m lo, mkMaskTree (fun y => Nat.testBit y i.val) lo m < 2 ^ (1 <<< m) := by
          intro m
          induction m with
          | zero => intro lo; simp only [mkMaskTree]; split <;> decide
          | succ m ih =>
              intro lo
              simp only [mkMaskTree]
              have hpm : 1 <<< (m + 1) = (1 <<< m) + (1 <<< m) := by
                simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two]
              have hLo : mkMaskTree (fun y => Nat.testBit y i.val) lo m < 2 ^ (1 <<< (m + 1)) :=
                Nat.lt_of_lt_of_le (ih lo)
                  (Nat.pow_le_pow_right Nat.zero_lt_two (by rw [hpm]; exact Nat.le_add_right _ _))
              have hHi : (mkMaskTree (fun y => Nat.testBit y i.val) (lo + (1 <<< m)) m <<< (1 <<< m)) < 2 ^ (1 <<< (m + 1)) := by
                rw [Nat.shiftLeft_eq, hpm, Nat.pow_add]
                exact Nat.mul_lt_mul_of_pos_right (ih (lo + (1 <<< m))) (Nat.two_pow_pos _)
              exact Nat.or_lt_two_pow hLo hHi
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le (hlt nBits 0)
          (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      rw [h1, h2]
  dsimp only
  rw [hinit]
  rfl

theorem evalWiresBPFast_sound (c : Circuit) (nBits x : Nat) (hx : x < (1 <<< nBits)) :
    ∀ i, Nat.testBit ((evalWiresBPFast c nBits).getD i 0) x = (c.evalWires x).getD i false := by
  rw [evalWiresBPFast_eq_evalWiresBP]
  exact evalWiresBP_sound c nBits x hx

/-! ### 2. Verified Bit-Parallel GMP Ripple Adder / Carry Reference -/

/-- Bit-parallel ripple carry-out of k-bit addition `a + b + cin` (O(k) GMP ops!). -/
def bpCarryOut (a b : Nat → Nat) (cin : Nat) : Nat → Nat
  | 0 => cin
  | k + 1 =>
      let c := bpCarryOut a b cin k
      c ^^^ ((a k ^^^ c) &&& (b k ^^^ c))

/-- Bit-parallel ripple sum bit `k` of `a + b + cin`. -/
def bpSumBit (a b : Nat → Nat) (cin : Nat) (k : Nat) : Nat :=
  a k ^^^ b k ^^^ bpCarryOut a b cin k

private theorem testBit_maj (a b c : Bool) :
    xor c (xor a c && xor b c) =
    decide (2 ≤ (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem testBit_sum (a b c : Bool) :
    xor (xor a b) c =
    decide ((((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)) % 2) = 1) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem mod_pow_succ_decomp (n k : Nat) :
    n % 2 ^ (k + 1) = n % 2 ^ k + (if Nat.testBit n k then 2 ^ k else 0) := by
  have htb : Nat.testBit n k = decide ((n / 2 ^ k) % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  have hdiv : n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
    have h1 : n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
    have h2 : n / 2 ^ k = 2 * ((n / 2 ^ k) / 2) + (n / 2 ^ k) % 2 := (Nat.div_add_mod _ 2).symm
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have h3 : n = 2 ^ (k + 1) * ((n / 2 ^ k) / 2) + (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) := by
      calc n = 2 ^ k * (2 * ((n / 2 ^ k) / 2) + (n / 2 ^ k) % 2) + n % 2 ^ k := by rw [← h2]; exact h1
        _ = (2 ^ k * 2) * ((n / 2 ^ k) / 2) + (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) := by
            rw [Nat.mul_add, Nat.mul_assoc]; omega
        _ = 2 ^ (k + 1) * ((n / 2 ^ k) / 2) + (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) := by rw [hpow]
    have hlt : n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) < 2 ^ (k + 1) := by
      have hm1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hm2 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      have : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by omega
      rcases this with h0 | h1'
      · rw [h0, hpow]; omega
      · rw [h1', hpow]; omega
    conv => lhs; rw [h3]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hdiv, htb]
  have hm2 : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by
    have := Nat.mod_lt (n / 2 ^ k) (by decide : 0 < 2); omega
  rcases hm2 with h0 | h1
  · simp [h0]
  · simp [h1]

theorem testBit_bpCarryOut (a b : Nat → Nat) (cin : Nat) (x : Nat) (va vb : Nat) (vc : Bool)
    (hc : Nat.testBit cin x = vc) :
    ∀ k, (∀ i < k, Nat.testBit (a i) x = Nat.testBit va i) →
         (∀ i < k, Nat.testBit (b i) x = Nat.testBit vb i) →
         Nat.testBit (bpCarryOut a b cin k) x =
         decide (2 ^ k ≤ va % 2 ^ k + vb % 2 ^ k + (if vc then 1 else 0))
  | 0, _, _ => by
      simp only [bpCarryOut, Nat.pow_zero, Nat.mod_one, Nat.zero_add, hc]
      cases vc <;> rfl
  | k + 1, ha, hb => by
      simp only [bpCarryOut, Nat.testBit_xor, Nat.testBit_and]
      have ha_k := ha k (Nat.lt_succ_self k)
      have hb_k := hb k (Nat.lt_succ_self k)
      have ih := testBit_bpCarryOut a b cin x va vb vc hc k
        (fun i hi => ha i (Nat.lt_succ_of_lt hi))
        (fun i hi => hb i (Nat.lt_succ_of_lt hi))
      rw [ha_k, hb_k, ih, testBit_maj]
      rw [mod_pow_succ_decomp va k, mod_pow_succ_decomp vb k]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have hva : va % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hvb : vb % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      cases Nat.testBit va k <;> cases Nat.testBit vb k <;> cases vc <;>
        (by_cases hprev : 2 ^ k ≤ va % 2 ^ k + vb % 2 ^ k + 1 <;>
         by_cases hprev0 : 2 ^ k ≤ va % 2 ^ k + vb % 2 ^ k) <;>
        simp [hprev, hprev0, hpow] <;> omega

theorem testBit_bpSumBit (a b : Nat → Nat) (cin : Nat) (x : Nat) (va vb : Nat) (vc : Bool)
    (hc : Nat.testBit cin x = vc) (k : Nat)
    (ha : ∀ i ≤ k, Nat.testBit (a i) x = Nat.testBit va i)
    (hb : ∀ i ≤ k, Nat.testBit (b i) x = Nat.testBit vb i) :
    Nat.testBit (bpSumBit a b cin k) x = Nat.testBit (va + vb + (if vc then 1 else 0)) k := by
  simp only [bpSumBit, Nat.testBit_xor]
  rw [ha k (Nat.le_refl k), hb k (Nat.le_refl k),
      testBit_bpCarryOut a b cin x va vb vc hc k
        (fun i hi => ha i (Nat.le_of_lt hi))
        (fun i hi => hb i (Nat.le_of_lt hi)),
      testBit_sum]
  conv => rhs; rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : va = 2 ^ k * (va / 2 ^ k) + va % 2 ^ k := (Nat.div_add_mod va (2 ^ k)).symm
  have h2 : vb = 2 ^ k * (vb / 2 ^ k) + vb % 2 ^ k := (Nat.div_add_mod vb (2 ^ k)).symm
  have hva : va % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hvb : vb % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hdiv : (va + vb + (if vc then 1 else 0)) / 2 ^ k =
      va / 2 ^ k + vb / 2 ^ k + (if 2 ^ k ≤ va % 2 ^ k + vb % 2 ^ k + (if vc then 1 else 0) then 1 else 0) := by
    have hsum : va + vb + (if vc then 1 else 0) =
        (va % 2 ^ k + vb % 2 ^ k + (if vc then 1 else 0)) + (va / 2 ^ k + vb / 2 ^ k) * 2 ^ k := by
      rw [Nat.add_mul, Nat.mul_comm (va / 2 ^ k) (2 ^ k), Nat.mul_comm (vb / 2 ^ k) (2 ^ k)]
      omega
    rw [hsum, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    have hrem : (va % 2 ^ k + vb % 2 ^ k + (if vc then 1 else 0)) / 2 ^ k =
        if 2 ^ k ≤ va % 2 ^ k + vb % 2 ^ k + (if vc then 1 else 0) then 1 else 0 := by
      by_cases hge : 2 ^ k ≤ va % 2 ^ k + vb % 2 ^ k + (if vc then 1 else 0)
      · simp only [hge, ↓reduceIte]
        have hlt2 : va % 2 ^ k + vb % 2 ^ k + (if vc then 1 else 0) < 2 ^ k + 2 ^ k := by
          cases vc <;> simp <;> omega
        have hrew : va % 2 ^ k + vb % 2 ^ k + (if vc then 1 else 0) =
            (va % 2 ^ k + vb % 2 ^ k + (if vc then 1 else 0) - 2 ^ k) + 2 ^ k := by omega
        rw [hrew, Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt (by omega)]
      · simp only [hge, ↓reduceIte]
        exact Nat.div_eq_of_lt (by omega)
    rw [hrem]
    omega
  rw [hdiv, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hc' : 2 ^ k ≤ va % 2 ^ k + vb % 2 ^ k + (if vc then 1 else 0)
  · simp only [hc', ↓reduceIte, decide_true]
    by_cases ha1 : va / 2 ^ k % 2 = 1 <;> by_cases hb1 : vb / 2 ^ k % 2 = 1 <;>
      simp [ha1, hb1] <;> omega
  · simp only [hc', ↓reduceIte, decide_false, Bool.false_eq_true, Nat.add_zero]
    by_cases ha1 : va / 2 ^ k % 2 = 1 <;> by_cases hb1 : vb / 2 ^ k % 2 = 1 <;>
      simp [ha1, hb1] <;> omega

/-! ### 3. HQC-128 RM(1,7) find_peaks `|t| > peak` (ALL 2^19 = 524,288 Inputs!) -/

def bpAbsGt19 : Nat :=
  let full19 := (1 <<< (1 <<< 19)) - 1
  let s := inputMaskFast 9 19
  let a := fun i => inputMaskFast i 19 ^^^ s
  let b := fun i => full19 ^^^ inputMaskFast (10 + i) 19
  bpCarryOut a b s 9

private theorem testBit_t_peak_lo {t peak i : Nat} (_ht : t < 1024) (hi : i < 10) :
    Nat.testBit (t + 1024 * peak) i = Nat.testBit t i := by
  have hpow : 1024 = 2 ^ (10 - i) * 2 ^ i := by
    have : 1024 = 2 ^ 10 := by decide
    rw [this, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hi)]
  have heven : 2 ^ (10 - i) % 2 = 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 10 - i ≠ 0)
    rw [hm, Nat.pow_succ]; omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow]
  have hrew : t + 2 ^ (10 - i) * 2 ^ i * peak = t + (2 ^ (10 - i) * peak) * 2 ^ i := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ i) peak, ← Nat.mul_assoc]
  rw [hrew, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
  have hmod : (t / 2 ^ i + 2 ^ (10 - i) * peak) % 2 = (t / 2 ^ i) % 2 := by
    rw [Nat.add_mod, Nat.mul_mod, heven]; simp
  rw [hmod]

private theorem testBit_t_peak_hi {t peak i : Nat} (ht : t < 1024) :
    Nat.testBit (t + 1024 * peak) (10 + i) = Nat.testBit peak i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add]
  have h1024 : 2 ^ 10 = 1024 := by decide
  rw [h1024, ← Nat.div_div_eq_div_mul, Nat.mul_comm 1024 peak, Nat.add_mul_div_right _ _ (by decide : 0 < 1024),
      Nat.div_eq_of_lt ht, Nat.zero_add]

private theorem testBit_511_sub {v i : Nat} (hv : v < 512) (hi : i < 9) :
    Nat.testBit (511 - v) i = !(Nat.testBit v i) := by
  have hxor : 511 - v = 511 ^^^ v := by
    have h : checkTree (fun y => decide (y < 512 → 511 - y = 511 ^^^ y)) 0 9 = true := rfl
    exact of_decide_eq_true (checkTree_sound _ 9 0 h v (Nat.zero_le v) (by omega)) hv
  rw [hxor, Nat.testBit_xor]
  have h511 : Nat.testBit 511 i = true := by
    have : (511 : Nat) = 2 ^ 9 - 1 := by decide
    rw [this, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  rw [h511]
  cases Nat.testBit v i <;> rfl

theorem testBit_bpAbsGt19 (t peak : Nat) (ht : t < 1024) (hp : peak < 512) :
    Nat.testBit bpAbsGt19 (t + 1024 * peak) = hqcAbsGt t peak := by
  let x := t + 1024 * peak
  have hx : x < (1 <<< 19) := by
    have : 1 <<< 19 = 524288 := by decide
    omega
  have hs : Nat.testBit (inputMaskFast 9 19) x = decide (512 ≤ t) := by
    rw [testBit_inputMaskFast 9 19 x hx, testBit_t_peak_lo ht (by decide)]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h512 : 2 ^ 9 = 512 := by decide
    rw [h512]
    by_cases hge : 512 ≤ t
    · have hdiv : t / 512 = 1 := by omega
      simp [hge, hdiv]
    · have hdiv : t / 512 = 0 := by omega
      simp [hge, hdiv]
  let va : Nat := if 512 ≤ t then 511 - (t - 512) else t
  let vb : Nat := 511 - peak
  have hva_lt : va < 512 := by dsimp [va]; split <;> omega
  have hvb_lt : vb < 512 := by dsimp [vb]; omega
  have ha : ∀ i < 9, Nat.testBit (inputMaskFast i 19 ^^^ inputMaskFast 9 19) x = Nat.testBit va i := by
    intro i hi
    rw [Nat.testBit_xor, testBit_inputMaskFast i 19 x hx, hs, testBit_t_peak_lo ht (by omega)]
    dsimp [va]
    by_cases hge : 512 ≤ t
    · simp only [hge, decide_true, ↓reduceIte]
      rw [testBit_511_sub (by omega : t - 512 < 512) hi]
      have ht_eq : t = (t - 512) + 2 ^ 9 := by omega
      have htb : Nat.testBit t i = Nat.testBit (t - 512) i := by
        conv => lhs; rw [ht_eq]
        exact testBit_add_pow_of_lt_high hi
      rw [htb]
      cases Nat.testBit (t - 512) i <;> rfl
    · simp only [hge, decide_false, ↓reduceIte, Bool.xor_false]
  have hb : ∀ i < 9, Nat.testBit (((1 <<< (1 <<< 19)) - 1) ^^^ inputMaskFast (10 + i) 19) x = Nat.testBit vb i := by
    intro i hi
    rw [Nat.testBit_xor, testBit_allOnes (1 <<< 19) x hx, testBit_inputMaskFast (10 + i) 19 x hx,
        testBit_t_peak_hi ht]
    dsimp [vb]
    rw [testBit_511_sub hp hi]
    cases Nat.testBit peak i <;> rfl
  unfold bpAbsGt19
  rw [testBit_bpCarryOut _ _ _ x va vb (decide (512 ≤ t)) hs 9 ha hb]
  have h512 : 2 ^ 9 = 512 := by decide
  rw [h512, Nat.mod_eq_of_lt hva_lt, Nat.mod_eq_of_lt hvb_lt]
  unfold hqcAbsGt
  dsimp only [va, vb]
  by_cases hge : 512 ≤ t
  · have hlt : ¬ t < 512 := by omega
    simp only [hge, hlt, decide_true, ↓reduceIte]
    by_cases h1 : 512 ≤ 511 - (t - 512) + (511 - peak) + 1 <;>
      by_cases h2 : 1024 - t > peak <;>
      simp [h1, h2] <;> omega
  · have hlt : t < 512 := by omega
    simp only [hge, hlt, decide_false, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
    by_cases h1 : 512 ≤ t + (511 - peak) <;>
      by_cases h2 : t > peak <;>
      simp [h1, h2] <;> omega

private theorem absGt_of_bp_eq (c : Circuit) (hOut : c.outputs.size = 1)
    (hEq : ((evalWiresBPFast c 19).getD (c.outputs.getD 0 0) 0 == bpAbsGt19) = true) :
    ∀ t < 1024, ∀ peak < 512, (c.evalNat (t + 1024 * peak) == 1) = hqcAbsGt t peak := by
  have hMask := eq_of_beq hEq
  intro t ht peak hp
  let x := t + 1024 * peak
  have hx : x < (1 <<< 19) := by
    have : 1 <<< 19 = 524288 := by decide
    omega
  have hBit := congrArg (fun m => Nat.testBit m x) hMask
  rw [evalWiresBPFast_sound c 19 x hx, testBit_bpAbsGt19 t peak ht hp] at hBit
  unfold Circuit.evalNat
  rw [hOut]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
  rw [hBit]
  cases hqcAbsGt t peak <;> rfl

theorem hqc_rm17_abs_gt_and9_wf : Thm_hqc_rm17_abs_gt_and9_wf :=
  ⟨by decide, by decide, by decide⟩

theorem hqc_rm17_abs_gt_and9_exact : Thm_hqc_rm17_abs_gt_and9_exact :=
  absGt_of_bp_eq hqcRm17AbsGtAnd9 (by decide) rfl

theorem hqc_rm17_abs_gt_ad4_wf : Thm_hqc_rm17_abs_gt_ad4_wf :=
  ⟨by decide, by decide, by decide⟩

theorem hqc_rm17_abs_gt_ad4_exact : Thm_hqc_rm17_abs_gt_ad4_exact :=
  absGt_of_bp_eq hqcRm17AbsGtAd4 (by decide) rfl

/-! ### 4. HQC-128 Masked Vector Sampling `x mod 17669` (ALL 2^16 = 65,536 Inputs!) -/

def bpGeConst16 (C : Nat) : Nat :=
  let full16 := (1 <<< (1 <<< 16)) - 1
  let addC := 65536 - C
  let a := fun i => inputMaskFast i 16
  let b := fun i => if Nat.testBit addC i then full16 else 0
  bpCarryOut a b 0 16

theorem testBit_bpGeConst16 (C : Nat) (hC : 0 < C) (hCle : C ≤ 65536) (x : Nat) (hx : x < 65536) :
    Nat.testBit (bpGeConst16 C) x = decide (C ≤ x) := by
  have hx16 : x < (1 <<< 16) := by simpa [Nat.shiftLeft_eq] using hx
  have ha : ∀ i < 16, Nat.testBit (inputMaskFast i 16) x = Nat.testBit x i :=
    fun i _ => testBit_inputMaskFast i 16 x hx16
  have hb : ∀ i < 16, Nat.testBit (if Nat.testBit (65536 - C) i then ((1 <<< (1 <<< 16)) - 1) else 0) x =
                      Nat.testBit (65536 - C) i := by
    intro i _
    cases Nat.testBit (65536 - C) i
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
    · simp only [↓reduceIte]; exact testBit_allOnes (1 <<< 16) x hx16
  have hc : Nat.testBit 0 x = false := by simp
  unfold bpGeConst16
  rw [testBit_bpCarryOut _ _ 0 x x (65536 - C) false hc 16 ha hb]
  have h65536 : 2 ^ 16 = 65536 := by decide
  rw [h65536, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : 65536 - C < 65536)]
  by_cases h : C ≤ x <;> simp [h] <;> omega

/-- Bit-parallel GMP reference for bit `bitIdx` of `x % 17669` across all 65,536 16-bit inputs! -/
def bpMod17669Bit (bitIdx : Nat) : Nat :=
  let t1 := bpGeConst16 17669
  let t2 := bpGeConst16 35338
  let t3 := bpGeConst16 53007
  let k1 : Nat := 15099  -- (32768 - 17669)
  let k2 : Nat := 30198  -- (65536 - 35338) % 32768
  let k3 : Nat := 12529  -- (65536 - 53007) % 32768
  let kBit := fun i =>
    (if Nat.testBit k1 i then t1 else 0) ^^^
    (if xor (Nat.testBit k1 i) (Nat.testBit k2 i) then t2 else 0) ^^^
    (if xor (Nat.testBit k2 i) (Nat.testBit k3 i) then t3 else 0)
  bpSumBit (fun i => inputMaskFast i 16) kBit 0 bitIdx

theorem testBit_bpMod17669Bit (x : Nat) (hx : x < 65536) (bitIdx : Nat) (hbi : bitIdx < 15) :
    Nat.testBit (bpMod17669Bit bitIdx) x = Nat.testBit (hqcMod17669 x) bitIdx := by
  have hx16 : x < (1 <<< 16) := by simpa [Nat.shiftLeft_eq] using hx
  have ht1 := testBit_bpGeConst16 17669 (by decide) (by decide) x hx
  have ht2 := testBit_bpGeConst16 35338 (by decide) (by decide) x hx
  have ht3 := testBit_bpGeConst16 53007 (by decide) (by decide) x hx
  let kval : Nat :=
    if 53007 ≤ x then 12529
    else if 35338 ≤ x then 30198
    else if 17669 ≤ x then 15099
    else 0
  have ha : ∀ i ≤ bitIdx, Nat.testBit (inputMaskFast i 16) x = Nat.testBit x i :=
    fun i _ => testBit_inputMaskFast i 16 x hx16
  have hb : ∀ i ≤ bitIdx,
      Nat.testBit (
        (if Nat.testBit 15099 i then bpGeConst16 17669 else 0) ^^^
        (if xor (Nat.testBit 15099 i) (Nat.testBit 30198 i) then bpGeConst16 35338 else 0) ^^^
        (if xor (Nat.testBit 30198 i) (Nat.testBit 12529 i) then bpGeConst16 53007 else 0)
      ) x = Nat.testBit kval i := by
    intro i _
    rw [Nat.testBit_xor, Nat.testBit_xor]
    dsimp [kval]
    by_cases h3 : 53007 ≤ x
    · have h2 : 35338 ≤ x := by omega
      have h1 : 17669 ≤ x := by omega
      simp only [h3, ↓reduceIte]
      have b1 : Nat.testBit (bpGeConst16 17669) x = true := by rw [ht1]; exact decide_eq_true h1
      have b2 : Nat.testBit (bpGeConst16 35338) x = true := by rw [ht2]; exact decide_eq_true h2
      have b3 : Nat.testBit (bpGeConst16 53007) x = true := by rw [ht3]; exact decide_eq_true h3
      cases Nat.testBit 15099 i <;> cases Nat.testBit 30198 i <;> cases Nat.testBit 12529 i <;>
        simp [b1, b2, b3]
    · by_cases h2 : 35338 ≤ x
      · have h1 : 17669 ≤ x := by omega
        simp only [h3, h2, ↓reduceIte]
        have b1 : Nat.testBit (bpGeConst16 17669) x = true := by rw [ht1]; exact decide_eq_true h1
        have b2 : Nat.testBit (bpGeConst16 35338) x = true := by rw [ht2]; exact decide_eq_true h2
        have b3 : Nat.testBit (bpGeConst16 53007) x = false := by rw [ht3]; exact decide_eq_false h3
        cases Nat.testBit 15099 i <;> cases Nat.testBit 30198 i <;> cases Nat.testBit 12529 i <;>
          simp [b1, b2, b3]
      · by_cases h1 : 17669 ≤ x
        · simp only [h3, h2, h1, ↓reduceIte]
          have b1 : Nat.testBit (bpGeConst16 17669) x = true := by rw [ht1]; exact decide_eq_true h1
          have b2 : Nat.testBit (bpGeConst16 35338) x = false := by rw [ht2]; exact decide_eq_false h2
          have b3 : Nat.testBit (bpGeConst16 53007) x = false := by rw [ht3]; exact decide_eq_false h3
          cases Nat.testBit 15099 i <;> cases Nat.testBit 30198 i <;> cases Nat.testBit 12529 i <;>
            simp [b1, b2, b3]
        · simp only [h3, h2, h1, ↓reduceIte]
          have b1 : Nat.testBit (bpGeConst16 17669) x = false := by rw [ht1]; exact decide_eq_false h1
          have b2 : Nat.testBit (bpGeConst16 35338) x = false := by rw [ht2]; exact decide_eq_false h2
          have b3 : Nat.testBit (bpGeConst16 53007) x = false := by rw [ht3]; exact decide_eq_false h3
          cases Nat.testBit 15099 i <;> cases Nat.testBit 30198 i <;> cases Nat.testBit 12529 i <;>
            simp [b1, b2, b3]
  have hc : Nat.testBit 0 x = false := by simp
  unfold bpMod17669Bit
  rw [testBit_bpSumBit _ _ 0 x x kval false hc bitIdx ha hb]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  -- Now prove (x + kval) % 32768 = hqcMod17669 x, hence their bits < 15 match!
  have hModEq : (x + kval) % 2 ^ 15 = hqcMod17669 x := by
    unfold hqcMod17669 nHQC128
    dsimp [kval]
    by_cases h3 : 53007 ≤ x
    · simp only [h3, ↓reduceIte]; omega
    · by_cases h2 : 35338 ≤ x
      · simp only [h3, h2, ↓reduceIte]; omega
      · by_cases h1 : 17669 ≤ x
        · simp only [h3, h2, h1, ↓reduceIte]; omega
        · simp only [h3, h2, h1, ↓reduceIte]; omega
  rw [← hModEq, Nat.testBit_mod_two_pow]
  simp [hbi]

def checkMod17669BP (c : Circuit) : Bool :=
  let bp := evalWiresBPFast c 16
  let t1 := bpGeConst16 17669
  let t2 := bpGeConst16 35338
  let t3 := bpGeConst16 53007
  let kBit := fun i =>
    (if Nat.testBit 15099 i then t1 else 0) ^^^
    (if xor (Nat.testBit 15099 i) (Nat.testBit 30198 i) then t2 else 0) ^^^
    (if xor (Nat.testBit 30198 i) (Nat.testBit 12529 i) then t3 else 0)
  (List.range 15).all fun b =>
    bp.getD (c.outputs.getD b 0) 0 == bpSumBit (fun i => inputMaskFast i 16) kBit 0 b

private theorem mod17669_of_bp_eq (c : Circuit) (hSz : c.outputs.size = 15)
    (hOk : checkMod17669BP c = true) :
    ∀ x < 65536, c.evalNat x = hqcMod17669 x := by
  unfold checkMod17669BP at hOk
  rw [List.all_eq_true] at hOk
  intro x hx
  have hx16 : x < (1 <<< 16) := by simpa [Nat.shiftLeft_eq] using hx
  apply Nat.eq_of_testBit_eq
  intro k
  unfold Circuit.evalNat
  rw [hSz, foldl_bits_testBit]
  by_cases hk : k < 15
  · simp only [hk, ite_true]
    have hB := eq_of_beq (hOk k (List.mem_range.mpr hk))
    have hBit := congrArg (fun m => Nat.testBit m x) hB
    rw [evalWiresBPFast_sound c 16 x hx16] at hBit
    rw [hBit]
    exact testBit_bpMod17669Bit x hx k hk
  · simp only [hk, ite_false]
    have hlt : hqcMod17669 x < 2 ^ 15 := by
      unfold hqcMod17669 nHQC128
      have := Nat.mod_lt x (by decide : 0 < 17669)
      omega
    have hpow : 2 ^ 15 ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hpow)).symm

theorem hqc_mod17669_and45_wf : Thm_hqc_mod17669_and45_wf :=
  ⟨by decide, by decide, by decide⟩

theorem hqc_mod17669_and45_exact : Thm_hqc_mod17669_and45_exact :=
  mod17669_of_bp_eq hqcMod17669And45 (by decide) rfl

theorem hqc_mod17669_ad8_wf : Thm_hqc_mod17669_ad8_wf :=
  ⟨by decide, by decide, by decide⟩

theorem hqc_mod17669_ad8_exact : Thm_hqc_mod17669_ad8_exact :=
  mod17669_of_bp_eq hqcMod17669Ad8 (by decide) rfl

end PqcCircuits.HqcProofs
