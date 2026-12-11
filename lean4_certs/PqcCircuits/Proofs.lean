/-
  PqcCircuits/Proofs.lean — Pure-Kernel Bit-Parallel Proofs
  (0 Mathlib, 0 native_decide, 0 ofReduceBool, 0 custom axioms)
-/
import PqcCircuits.Statements
import PqcCircuits.LowerBounds

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

namespace PqcCircuits

open PqcCircuits.Statements

/-- Binary-split universal range checker on [lo, lo + 2^k). -/
def checkTree (p : Nat → Bool) : Nat → Nat → Bool
  | lo, 0     => p lo
  | lo, k + 1 => checkTree p lo k && checkTree p (lo + (1 <<< k)) k

theorem checkTree_sound (p : Nat → Bool) :
    ∀ k lo, checkTree p lo k = true → ∀ x, lo ≤ x → x < lo + (1 <<< k) → p x = true
  | 0, lo, h, x, hlo, hhi => by
      have hx : x = lo := by omega
      subst hx
      exact h
  | k + 1, lo, h, x, hlo, hhi => by
      simp only [checkTree, Bool.and_eq_true] at h
      have hpow : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two]
      by_cases hlt : x < lo + (1 <<< k)
      · exact checkTree_sound p k lo h.1 x hlo hlt
      · exact checkTree_sound p k (lo + (1 <<< k)) h.2 x (by omega) (by omega)

/-- Build a 2^k-bit Nat bitmask encoding `f (lo + i)` at bit `i`, via binary tree (O(k) depth!). -/
def mkMaskTree (f : Nat → Bool) : Nat → Nat → Nat
  | lo, 0     => if f lo then 1 else 0
  | lo, k + 1 =>
      let mLo := mkMaskTree f lo k
      let mHi := mkMaskTree f (lo + (1 <<< k)) k
      mLo ||| (mHi <<< (1 <<< k))

theorem testBit_mkMaskTree (f : Nat → Bool) :
    ∀ k lo i, i < (1 <<< k) → Nat.testBit (mkMaskTree f lo k) i = f (lo + i)
  | 0, lo, i, hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [mkMaskTree, Nat.add_zero]
      cases f lo <;> rfl
  | k + 1, lo, i, hi => by
      have hpow : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two]
      simp only [mkMaskTree, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hlt : i < (1 <<< k)
      · have hge : ¬ (1 <<< k ≤ i) := by omega
        simp only [hge, decide_false, Bool.false_and, Bool.or_false]
        exact testBit_mkMaskTree f k lo i hlt
      · have hge : 1 <<< k ≤ i := by omega
        have hlt2 : i - (1 <<< k) < (1 <<< k) := by omega
        have hLoBound : mkMaskTree f lo k < 2 ^ (1 <<< k) := by
          clear hlt hge hlt2 hi i hpow
          induction k generalizing lo with
          | zero =>
              simp only [mkMaskTree]
              cases f lo <;> decide
          | succ m ih =>
              simp only [mkMaskTree]
              have h1 := ih lo
              have h2 := ih (lo + (1 <<< m))
              have hpm : 1 <<< (m + 1) = (1 <<< m) + (1 <<< m) := by
                simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two]
              have hShiftLt : (mkMaskTree f (lo + (1 <<< m)) m <<< (1 <<< m)) < 2 ^ (1 <<< (m + 1)) := by
                rw [Nat.shiftLeft_eq, hpm, Nat.pow_add]
                exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
              have hLoLt : mkMaskTree f lo m < 2 ^ (1 <<< (m + 1)) := by
                have hle : 2 ^ (1 <<< m) ≤ 2 ^ (1 <<< (m + 1)) :=
                  Nat.pow_le_pow_right Nat.zero_lt_two (by rw [hpm]; exact Nat.le_add_right _ _)
                exact Nat.lt_of_lt_of_le h1 hle
              exact Nat.or_lt_two_pow hLoLt hShiftLt
        have hLoZero : Nat.testBit (mkMaskTree f lo k) i = false := by
          apply Nat.testBit_lt_two_pow
          exact Nat.lt_of_lt_of_le hLoBound (Nat.pow_le_pow_right (Nat.zero_lt_two) hge)
        simp only [hLoZero, hge, decide_true, Bool.true_and, Bool.false_or]
        rw [testBit_mkMaskTree f k (lo + (1 <<< k)) (i - (1 <<< k)) hlt2]
        have hEq : lo + (1 <<< k) + (i - (1 <<< k)) = lo + i := by omega
        rw [hEq]

/-- Bit-parallel GMP evaluator: evaluates an XAG circuit on all 2^nBits inputs simultaneously! -/
def evalWiresBP (c : Circuit) (nBits : Nat) : Array Nat :=
  let fullMask : Nat := (1 <<< (1 <<< nBits)) - 1
  let init := Array.ofFn (n := c.nIn) (fun i => mkMaskTree (fun x => Nat.testBit x i.val) 0 nBits)
  c.gates.foldl (fun arr g =>
    let v := match g with
      | .and a b => arr.getD a 0 &&& arr.getD b 0
      | .xor a b => arr.getD a 0 ^^^ arr.getD b 0
      | .not a   => fullMask ^^^ arr.getD a 0
      | .const0  => 0
      | .const1  => fullMask
    arr.push v) init

theorem testBit_allOnes (n x : Nat) (hx : x < n) : Nat.testBit ((1 <<< n) - 1) x = true := by
  have h : (1 <<< n) - 1 = 2 ^ n - 1 := by simp [Nat.shiftLeft_eq]
  rw [h, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hx

private theorem getD_push_eq_aux {α : Type} (arr : Array α) (v d : α) (i : Nat) :
    (arr.push v).getD i d = if i < arr.size then arr.getD i d else if i = arr.size then v else d := by
  by_cases h1 : i < arr.size
  · have h2 : i < (arr.push v).size := by rw [Array.size_push]; omega
    simp only [h1, ite_true]
    unfold Array.getD
    simp only [h1, h2, dite_true]
    exact Array.getElem_push_lt h1
  · by_cases h2 : i = arr.size
    · subst h2
      have h3 : arr.size < (arr.push v).size := by rw [Array.size_push]; omega
      simp only [h1, ite_false, ite_true]
      unfold Array.getD
      simp only [h3, dite_true]
      exact Array.getElem_push_eq
    · have h3 : ¬ (i < (arr.push v).size) := by rw [Array.size_push]; omega
      simp only [h1, h2, ite_false]
      unfold Array.getD
      simp only [h3, dite_false]

private theorem getD_ofFn_eq_aux {α : Type} {n : Nat} (f : Fin n → α) (d : α) (i : Nat) :
    (Array.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  unfold Array.getD
  by_cases h : i < n
  · have hsz : i < (Array.ofFn f).size := by simpa using h
    simp only [h, hsz, dite_true]
    exact Array.getElem_ofFn hsz
  · have hsz : ¬ i < (Array.ofFn f).size := by simpa using h
    simp only [h, hsz, dite_false]

private theorem evalWiresBP_fold_sound (nBits x : Nat) (hx : x < (1 <<< nBits)) (gates : List Gate) :
    let fullMask := (1 <<< (1 <<< nBits)) - 1
    ∀ (arrBP : Array Nat) (arrB : Array Bool),
      arrBP.size = arrB.size →
      (∀ i, Nat.testBit (arrBP.getD i 0) x = arrB.getD i false) →
      (gates.foldl (fun arr g =>
          let v := match g with
            | .and a b => arr.getD a 0 &&& arr.getD b 0
            | .xor a b => arr.getD a 0 ^^^ arr.getD b 0
            | .not a   => fullMask ^^^ arr.getD a 0
            | .const0  => 0
            | .const1  => fullMask
          arr.push v) arrBP).size =
      (gates.foldl (fun arr g =>
          let v := match g with
            | .and a b => arr.getD a false && arr.getD b false
            | .xor a b => xor (arr.getD a false) (arr.getD b false)
            | .not a   => !(arr.getD a false)
            | .const0  => false
            | .const1  => true
          arr.push v) arrB).size ∧
      ∀ i, Nat.testBit ((gates.foldl (fun arr g =>
          let v := match g with
            | .and a b => arr.getD a 0 &&& arr.getD b 0
            | .xor a b => arr.getD a 0 ^^^ arr.getD b 0
            | .not a   => fullMask ^^^ arr.getD a 0
            | .const0  => 0
            | .const1  => fullMask
          arr.push v) arrBP).getD i 0) x =
        (gates.foldl (fun arr g =>
          let v := match g with
            | .and a b => arr.getD a false && arr.getD b false
            | .xor a b => xor (arr.getD a false) (arr.getD b false)
            | .not a   => !(arr.getD a false)
            | .const0  => false
            | .const1  => true
          arr.push v) arrB).getD i false := by
  intro fullMask
  induction gates with
  | nil =>
      intro arrBP arrB hSz hInv
      exact ⟨hSz, hInv⟩
  | cons g rest ih =>
      intro arrBP arrB hSz hInv
      simp only [List.foldl_cons]
      let vBP : Nat := match g with
        | .and a b => arrBP.getD a 0 &&& arrBP.getD b 0
        | .xor a b => arrBP.getD a 0 ^^^ arrBP.getD b 0
        | .not a   => fullMask ^^^ arrBP.getD a 0
        | .const0  => 0
        | .const1  => fullMask
      let vB : Bool := match g with
        | .and a b => arrB.getD a false && arrB.getD b false
        | .xor a b => xor (arrB.getD a false) (arrB.getD b false)
        | .not a   => !(arrB.getD a false)
        | .const0  => false
        | .const1  => true
      have hStep : Nat.testBit vBP x = vB := by
        cases g with
        | and a b =>
            dsimp only [vBP, vB]
            rw [Nat.testBit_and, hInv a, hInv b]
        | xor a b =>
            dsimp only [vBP, vB]
            rw [Nat.testBit_xor, hInv a, hInv b]
        | not a =>
            dsimp only [vBP, vB]
            rw [Nat.testBit_xor, testBit_allOnes (1 <<< nBits) x hx, hInv a]
            cases arrB.getD a false <;> rfl
        | const0 =>
            dsimp only [vBP, vB]
            simp
        | const1 =>
            dsimp only [vBP, vB]
            exact testBit_allOnes (1 <<< nBits) x hx
      apply ih (arrBP.push vBP) (arrB.push vB)
      · simp [Array.size_push, hSz]
      · intro i
        rw [getD_push_eq_aux, getD_push_eq_aux, hSz]
        by_cases h1 : i < arrB.size
        · simp only [h1, ite_true]; exact hInv i
        · simp only [h1, ite_false]
          by_cases h2 : i = arrB.size
          · simp only [h2, ite_true]; exact hStep
          · simp only [h2, ite_false]; simp

theorem evalWiresBP_sound (c : Circuit) (nBits x : Nat) (hx : x < (1 <<< nBits)) :
    ∀ i, Nat.testBit ((evalWiresBP c nBits).getD i 0) x = (c.evalWires x).getD i false := by
  unfold evalWiresBP Circuit.evalWires
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  refine (evalWiresBP_fold_sound nBits x hx c.gates.toList _ _ ?_ ?_).2
  · simp
  · intro i
    rw [getD_ofFn_eq_aux, getD_ofFn_eq_aux]
    by_cases hlt : i < c.nIn
    · simp only [hlt, dite_true]
      rw [testBit_mkMaskTree _ nBits 0 x hx, Nat.zero_add]
    · simp only [hlt, dite_false]
      simp

/-- Check a 1-output circuit against f on [0, domLim) via ONE GMP Nat equality! -/
def check1BitBP (c : Circuit) (nBits domLim : Nat) (f : Nat → Bool) : Bool :=
  let outMask := (evalWiresBP c nBits).getD (c.outputs.getD 0 0) 0
  let expMask := mkMaskTree f 0 nBits
  let domMask := (1 <<< domLim) - 1
  (outMask &&& domMask) == (expMask &&& domMask)

theorem check1BitBP_sound (c : Circuit) (nBits domLim : Nat) (hLim : domLim ≤ (1 <<< nBits))
    (f : Nat → Bool) (hOut : c.outputs.size = 1)
    (hOk : check1BitBP c nBits domLim f = true) :
    ∀ x, x < domLim → c.evalNat x = (if f x then 1 else 0) := by
  intro x hx
  have hxN : x < (1 <<< nBits) := Nat.lt_of_lt_of_le hx hLim
  have hEq : ((evalWiresBP c nBits).getD (c.outputs.getD 0 0) 0 &&& ((1 <<< domLim) - 1)) =
             (mkMaskTree f 0 nBits &&& ((1 <<< domLim) - 1)) := by
    unfold check1BitBP at hOk
    exact eq_of_beq hOk
  have hBit := congrArg (fun m => Nat.testBit m x) hEq
  simp only [Nat.testBit_and, testBit_allOnes domLim x hx, Bool.and_true] at hBit
  rw [evalWiresBP_sound c nBits x hxN, testBit_mkMaskTree f nBits 0 x hxN, Nat.zero_add] at hBit
  unfold Circuit.evalNat
  rw [hOut]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
  rw [hBit]
  cases f x <;> rfl

/-- Check a d-output circuit against specNat on [0, domLim) via d bit-parallel Nat equalities! -/
def checkDBitsBP (c : Circuit) (nBits d domLim : Nat) (spec : Nat → Nat) : Bool :=
  let bp := evalWiresBP c nBits
  let domMask := (1 <<< domLim) - 1
  (List.range d).all fun b =>
    let outMask := bp.getD (c.outputs.getD b 0) 0
    let expMask := mkMaskTree (fun x => Nat.testBit (spec x) b) 0 nBits
    (outMask &&& domMask) == (expMask &&& domMask)

theorem checkDBitsBP_bit (c : Circuit) (nBits d domLim : Nat) (hLim : domLim ≤ (1 <<< nBits))
    (spec : Nat → Nat) (hOk : checkDBitsBP c nBits d domLim spec = true) :
    ∀ b < d, ∀ x < domLim,
      (c.evalWires x).getD (c.outputs.getD b 0) false = Nat.testBit (spec x) b := by
  intro b hb x hx
  have hxN : x < (1 <<< nBits) := Nat.lt_of_lt_of_le hx hLim
  unfold checkDBitsBP at hOk
  rw [List.all_eq_true] at hOk
  have hB := hOk b (List.mem_range.mpr hb)
  have hEq := eq_of_beq hB
  have hBit := congrArg (fun m => Nat.testBit m x) hEq
  simp only [Nat.testBit_and, testBit_allOnes domLim x hx, Bool.and_true] at hBit
  rw [evalWiresBP_sound c nBits x hxN, testBit_mkMaskTree _ nBits 0 x hxN, Nat.zero_add] at hBit
  exact hBit

/-! ### General d-bit reconstruction theorem (works for ANY output width d: 4, 5, 12, ... with 0 case blowup!) -/

private theorem foldl_bits_lt (wires : Array Bool) (outs : Array Nat) :
    ∀ n : Nat,
      (List.range n).foldl (fun acc i =>
        if wires.getD (outs.getD i 0) false then acc + (1 <<< i) else acc) 0 < 2 ^ n
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ih := foldl_bits_lt wires outs n
      have hpow : 1 <<< n = 2 ^ n := by simp [Nat.shiftLeft_eq]
      have hpow2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      split <;> omega

private theorem testBit_add_pow_of_lt_val {S n k : Nat} (hS : S < 2 ^ n) :
    Nat.testBit (S + 2 ^ n) k = if k = n then true else Nat.testBit S k := by
  by_cases hkn : k = n
  · subst hkn
    simp only [ite_true]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (S + 2 ^ k) / 2 ^ k = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hS]
    rw [hdiv]
    rfl
  · simp only [hkn, ite_false]
    by_cases hlt : k < n
    · have hpow : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
      have heven : 2 ^ (n - k) % 2 = 0 := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k ≠ 0)
        rw [ht, Nat.pow_succ]; omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
      have hmod : (S / 2 ^ k + 2 ^ (n - k)) % 2 = (S / 2 ^ k) % 2 := by omega
      rw [hmod]
    · have hgt : n < k := by omega
      have hle : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hgt
      have hlt1 : S < 2 ^ k := by
        have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        omega
      have hlt2 : S + 2 ^ n < 2 ^ k := by
        have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
        omega
      rw [Nat.testBit_lt_two_pow hlt2, Nat.testBit_lt_two_pow hlt1]

theorem foldl_bits_testBit (wires : Array Bool) (outs : Array Nat) :
    ∀ n k : Nat,
      Nat.testBit ((List.range n).foldl (fun acc i =>
        if wires.getD (outs.getD i 0) false then acc + (1 <<< i) else acc) 0) k =
      if k < n then wires.getD (outs.getD k 0) false else false
  | 0, k => by simp
  | n + 1, k => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ih := foldl_bits_testBit wires outs n k
      have hlt := foldl_bits_lt wires outs n
      have hpow : 1 <<< n = 2 ^ n := by simp [Nat.shiftLeft_eq]
      cases hb : wires.getD (outs.getD n 0) false
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        by_cases hk : k < n
        · have hk1 : k < n + 1 := by omega
          simp [hk, hk1]
        · by_cases hkn : k = n
          · subst hkn
            simp only [Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true]
            exact hb.symm
          · have hk1 : ¬ k < n + 1 := by omega
            simp [hk, hk1]
      · simp only [↓reduceIte, hpow]
        rw [testBit_add_pow_of_lt_val hlt, ih]
        by_cases hkn : k = n
        · subst hkn
          simp only [ite_true, Nat.lt_succ_self]
          exact hb.symm
        · simp only [hkn, ite_false]
          by_cases hk : k < n
          · have hk1 : k < n + 1 := by omega
            simp [hk, hk1]
          · have hk1 : ¬ k < n + 1 := by omega
            simp [hk, hk1]

theorem evalNat_eq_of_checkDBitsBP (c : Circuit) (nBits d domLim : Nat)
    (hLim : domLim ≤ (1 <<< nBits)) (hSz : c.outputs.size = d)
    (spec : Nat → Nat) (hSpecBound : ∀ x < domLim, spec x < 2 ^ d)
    (hOk : checkDBitsBP c nBits d domLim spec = true) :
    ∀ x < domLim, c.evalNat x = spec x := by
  have hBits := checkDBitsBP_bit c nBits d domLim hLim spec hOk
  intro x hx
  apply Nat.eq_of_testBit_eq
  intro k
  unfold Circuit.evalNat
  rw [hSz, foldl_bits_testBit]
  by_cases hk : k < d
  · simp only [hk, ite_true]
    exact hBits k hk x hx
  · simp only [hk, ite_false]
    have hpow : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hSpecBound x hx) hpow)).symm

-- =========================================================================
-- Headline Proofs (All Pure Kernel, 0 native_decide, 0 sorryAx, 0 custom axioms!)
-- =========================================================================

theorem compress1_opt_and10_wf : Thm_compress1_opt_and10_wf :=
  ⟨by decide, by decide, by decide⟩

theorem compress1_opt_and10_careset : Thm_compress1_opt_and10_careset := by
  have h := check1BitBP_sound compress1OptAnd10 12 qMLKEM (by decide)
    (fun x => fips203Compress 1 x == 1) (by decide) rfl
  intro x hx
  rw [h x hx]
  have hlt : fips203Compress 1 x < 2 := by
    unfold fips203Compress
    exact Nat.mod_lt _ (by decide)
  cases hval : fips203Compress 1 x with
  | zero => rfl
  | succ n =>
      have hn : n = 0 := by omega
      subst hn
      rfl

theorem compress1_opt_and10_strict : Thm_compress1_opt_and10_strict := by
  have h := check1BitBP_sound compress1OptAnd10 12 4096 (by decide)
    fips203Compress1Strict (by decide) rfl
  intro x hx
  rw [h x hx]
  cases fips203Compress1Strict x <;> rfl

theorem compress1_ad4_wf : Thm_compress1_ad4_wf :=
  ⟨by decide, by decide, by decide⟩

theorem compress1_ad4_careset : Thm_compress1_ad4_careset := by
  have h := check1BitBP_sound compress1Ad4 12 qMLKEM (by decide)
    (fun x => fips203Compress 1 x == 1) (by decide) rfl
  intro x hx
  rw [h x hx]
  have hlt : fips203Compress 1 x < 2 := by
    unfold fips203Compress
    exact Nat.mod_lt _ (by decide)
  cases hval : fips203Compress 1 x with
  | zero => rfl
  | succ n =>
      have hn : n = 0 := by omega
      subst hn
      rfl

theorem compress1_strict_and11_ad5_wf : Thm_compress1_strict_and11_ad5_wf :=
  ⟨by decide, by decide, by decide⟩

theorem compress1_strict_and11_ad5 : Thm_compress1_strict_and11_ad5 := by
  have h := check1BitBP_sound compress1StrictAnd11Ad5 12 4096 (by decide)
    fips203Compress1Strict (by decide) rfl
  intro x hx
  rw [h x hx]
  cases fips203Compress1Strict x <;> rfl

theorem compress1_half_cube_odd_weight : Thm_compress1_half_cube_odd_weight := rfl

theorem compress1_exact_lower_bounds : Thm_compress1_exact_lower_bounds :=
  PqcCircuits.LowerBounds.compress1_exact_lower_bounds

theorem compress4_and28_wf : Thm_compress4_and28_wf :=
  ⟨by decide, by decide⟩

theorem compress4_and28_careset : Thm_compress4_and28_careset :=
  evalNat_eq_of_checkDBitsBP compress4And28 12 4 qMLKEM (by decide) (by decide)
    (fips203Compress 4) (fun _ _ => by unfold fips203Compress; exact Nat.mod_lt _ (by decide)) rfl

theorem compress5_and29_wf : Thm_compress5_and29_wf :=
  ⟨by decide, by decide⟩

theorem compress5_and29_careset : Thm_compress5_and29_careset :=
  evalNat_eq_of_checkDBitsBP compress5And29 12 5 qMLKEM (by decide) (by decide)
    (fips203Compress 5) (fun _ _ => by unfold fips203Compress; exact Nat.mod_lt _ (by decide)) rfl

theorem compress4_ad6_wf : Thm_compress4_ad6_wf :=
  ⟨by decide, by decide, by decide⟩

theorem compress4_ad6_careset : Thm_compress4_ad6_careset :=
  evalNat_eq_of_checkDBitsBP compress4Ad6 12 4 qMLKEM (by decide) (by decide)
    (fips203Compress 4) (fun _ _ => by unfold fips203Compress; exact Nat.mod_lt _ (by decide)) rfl

theorem compress5_ad6_wf : Thm_compress5_ad6_wf :=
  ⟨by decide, by decide, by decide⟩

theorem compress5_ad6_careset : Thm_compress5_ad6_careset :=
  evalNat_eq_of_checkDBitsBP compress5Ad6 12 5 qMLKEM (by decide) (by decide)
    (fips203Compress 5) (fun _ _ => by unfold fips203Compress; exact Nat.mod_lt _ (by decide)) rfl

theorem mod3329_sub13_ad5_wf : Thm_mod3329_sub13_ad5_wf :=
  ⟨by decide, by decide, by decide⟩

theorem mod3329_sub13_ad5_careset : Thm_mod3329_sub13_ad5_careset :=
  evalNat_eq_of_checkDBitsBP mod3329Sub13Ad5 13 12 (2 * qMLKEM) (by decide) (by decide)
    fips203ModSub13 (fun x hx => by unfold fips203ModSub13 qMLKEM at *; split <;> omega) rfl

theorem compress4_factored_barrett : Thm_compress4_factored_barrett := by
  have h : checkTree (fun x => decide (x < qMLKEM → (((5 * x) * 63 + 32767) / 65536) % 16 = fips203Compress 4 x)) 0 12 = true := rfl
  intro x hx
  have hx12 : x < 0 + (1 <<< 12) := by unfold qMLKEM at hx; omega
  exact of_decide_eq_true (checkTree_sound _ 12 0 h x (Nat.zero_le x) hx12) hx

theorem compress5_factored_barrett : Thm_compress5_factored_barrett := by
  have h : checkTree (fun x => decide (x < qMLKEM → (((5 * x) * 63 + 16383) / 32768) % 32 = fips203Compress 5 x)) 0 12 = true := rfl
  intro x hx
  have hx12 : x < 0 + (1 <<< 12) := by unfold qMLKEM at hx; omega
  exact of_decide_eq_true (checkTree_sound _ 12 0 h x (Nat.zero_le x) hx12) hx

end PqcCircuits
