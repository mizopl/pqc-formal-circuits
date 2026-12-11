/-
  PqcCircuits/Dichotomy.lean — Pure-Kernel Machine-Checked Signed-Magnitude Complexity Dichotomy
  Proves (with 0 Mathlib, 0 sorryAx, 0 native_decide, 0 ofReduceBool, 0 custom axioms):
    For ALL w >= 1 and ALL XAG Boolean circuits c : Circuit:
      1. Exact MC(|t| > p) = w       (constructive w-AND ripple + universal Schnorr & depth lower bounds)
      2. Exact MC(cmp_tour) = w      (constructive w-AND ripple + universal Schnorr & depth lower bounds)
      3. Barrier MC(|t| >= p) >= 2w  and 2w + 1 <= 2^andDepth
      4. Barrier MC(|a| > |b|) >= 2w + 1  and 2w + 2 <= 2^andDepth
      5. Barrier MC(|a| >= |b|) >= 2w + 1 and 2w + 2 <= 2^andDepth
      6. Exact cmp_tour order preservation, tie semantics, and universal sequential + binary-tree
         tournament soundness (max |x| preserved over any non-empty list)
      7. Concrete HQC-128 (9 AND AD=9, 22 AND AD=4) and HQC-192/256 (10 AND AD=10, 25 AND AD=4)
         cmp_tour circuit exactness across all 2^20 and 2^22 signed input pairs.
-/
import PqcCircuits.Statements
import PqcCircuits.LowerBounds

set_option maxRecDepth 20000

namespace PqcCircuits.Dichotomy

open PqcCircuits.Statements
open PqcCircuits.LowerBounds

/-! ### 1. Elementary `xorRange` / `xorIter` Parity & Symmetry Cancellation -/

def xorIter (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xor (xorIter f n) (f n)

private theorem xorIter_congr (f g : Nat → Bool) :
    ∀ n, (∀ i < n, f i = g i) → xorIter f n = xorIter g n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [xorIter]
      rw [xorIter_congr f g n (fun i hi => h i (by omega)), h n (by omega)]

private theorem xorIter_add (f : Nat → Bool) (a : Nat) :
    ∀ b, xorIter f (a + b) = xor (xorIter f a) (xorIter (fun i => f (a + i)) b)
  | 0 => by simp [xorIter]
  | b + 1 => by
      have h : a + (b + 1) = (a + b) + 1 := by omega
      rw [h]
      simp only [xorIter]
      rw [xorIter_add f a b]
      cases xorIter f a <;> cases xorIter (fun i => f (a + i)) b <;> cases f (a + b) <;> rfl

private theorem xorRange_eq_xorIter (f : Nat → Bool) :
    ∀ k lo, xorRange f lo k = xorIter (fun i => f (lo + i)) (2 ^ k)
  | 0, lo => by simp [xorRange, xorIter]
  | k + 1, lo => by
      simp only [xorRange, shiftLeft_one_eq_pow]
      rw [xorRange_eq_xorIter f k lo, xorRange_eq_xorIter f k (lo + 2 ^ k)]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      rw [hpow, xorIter_add (fun i => f (lo + i)) (2 ^ k) (2 ^ k)]
      congr 1
      apply xorIter_congr
      intro i _
      have hcomm : lo + (2 ^ k + i) = lo + 2 ^ k + i := by omega
      rw [hcomm]

private theorem xorIter_succ_left (f : Nat → Bool) (n : Nat) :
    xorIter f (n + 1) = xor (f 0) (xorIter (fun i => f (i + 1)) n) := by
  have h : n + 1 = 1 + n := by omega
  rw [h, xorIter_add f 1 n]
  have h1 : xorIter f 1 = f 0 := by simp [xorIter]
  rw [h1]
  congr 1
  apply xorIter_congr
  intro i _
  have hc : 1 + i = i + 1 := by omega
  rw [hc]

private theorem xorIter_rev (f : Nat → Bool) :
    ∀ n, xorIter (fun i => f (n - 1 - i)) n = xorIter f n
  | 0 => rfl
  | n + 1 => by
      rw [xorIter_succ_left (fun i => f (n + 1 - 1 - i)) n]
      simp only [xorIter]
      have h0 : n + 1 - 1 - 0 = n := by omega
      rw [h0]
      have hrest : xorIter (fun i => f (n + 1 - 1 - (i + 1))) n = xorIter (fun i => f (n - 1 - i)) n := by
        apply xorIter_congr
        intro i hi
        have heq : n + 1 - 1 - (i + 1) = n - 1 - i := by omega
        rw [heq]
      rw [hrest, xorIter_rev f n]
      cases f n <;> cases xorIter f n <;> rfl

theorem xorRange_const (b : Bool) (lo : Nat) :
    ∀ k, 1 ≤ k → xorRange (fun _ => b) lo k = false
  | 0, hk => by omega
  | 1, _ => by simp only [xorRange]; cases b <;> rfl
  | k + 2, _ => by
      unfold xorRange
      rw [xorRange_const b lo (k + 1) (by omega),
          xorRange_const b (lo + (1 <<< (k + 1))) (k + 1) (by omega)]
      rfl

theorem xorRange_eq_lo :
    ∀ k lo, xorRange (fun x => decide (x = lo)) lo k = true
  | 0, lo => by simp [xorRange]
  | k + 1, lo => by
      unfold xorRange
      rw [xorRange_eq_lo k lo]
      have hright : xorRange (fun x => decide (x = lo)) (lo + (1 <<< k)) k = false := by
        rw [xorRange_congr (fun x => decide (x = lo)) (fun _ => false) k (lo + (1 <<< k)) (by
          intro x hlo _
          rw [shiftLeft_one_eq_pow] at hlo
          have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          have hne : x ≠ lo := by omega
          simp [hne])]
        cases k with
        | zero => rfl
        | succ k' => exact xorRange_const false _ (k' + 1) (by omega)
      rw [hright]
      rfl

theorem xorRange_ne_zero (k : Nat) (hk : 1 ≤ k) :
    xorRange (fun x => decide (x ≠ 0)) 0 k = true := by
  have h1 : xorRange (fun x => decide (x ≠ 0)) 0 k =
            xorRange (fun x => xor (decide (x = 0)) true) 0 k := by
    apply xorRange_congr
    intro x _ _
    by_cases hx : x = 0 <;> simp [hx]
  rw [h1, xorRange_xor, xorRange_eq_lo, xorRange_const true 0 k hk]
  rfl

theorem xorRange_split (g : Nat → Nat → Bool) (a : Nat) :
    ∀ b lo,
      xorRange (fun x => g (x % 2 ^ a) (x / 2 ^ a)) (lo * 2 ^ a) (a + b) =
      xorRange (fun p => xorRange (fun t => g t p) 0 a) lo b
  | 0, lo => by
      simp only [Nat.add_zero, xorRange]
      have hlo : lo * 2 ^ a = 0 + lo * 2 ^ a := by omega
      conv => lhs; rw [hlo]
      rw [xorRange_shift]
      apply xorRange_congr
      intro t _ ht
      rw [shiftLeft_one_eq_pow, Nat.zero_add] at ht
      have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
      have hmod : (t + lo * 2 ^ a) % 2 ^ a = t := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
      have hdiv : (t + lo * 2 ^ a) / 2 ^ a = lo := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt ht, Nat.zero_add]
      rw [hmod, hdiv]
  | b + 1, lo => by
      have hab : a + (b + 1) = (a + b) + 1 := by omega
      rw [hab]
      simp only [xorRange, shiftLeft_one_eq_pow]
      have hshift : lo * 2 ^ a + 2 ^ (a + b) = (lo + 2 ^ b) * 2 ^ a := by
        rw [Nat.pow_add, Nat.add_mul, Nat.mul_comm (2 ^ a) (2 ^ b)]
      rw [hshift, xorRange_split g a b lo, xorRange_split g a b (lo + 2 ^ b)]

theorem xorRange_symm_cancel (w : Nat) (_hw : 1 ≤ w) (h : Nat → Bool)
    (hsymm : ∀ k, 1 ≤ k → k < 2 ^ w → h (2 ^ (w + 1) - k) = h k) :
    xorRange h 0 (w + 1) = xor (h 0) (h (2 ^ w)) := by
  unfold xorRange
  rw [shiftLeft_one_eq_pow, Nat.zero_add]
  rw [xorRange_eq_xorIter h w 0, xorRange_eq_xorIter h w (2 ^ w)]
  have hpos : 1 ≤ 2 ^ w := Nat.two_pow_pos w
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ w ≠ 0)
  have h1 : xorIter (fun i => h (0 + i)) (2 ^ w) = xor (h 0) (xorIter (fun i => h (i + 1)) m) := by
    rw [hm, xorIter_succ_left]
    simp only [Nat.zero_add]
  have h2 : xorIter (fun i => h (2 ^ w + i)) (2 ^ w) =
            xor (h (2 ^ w)) (xorIter (fun i => h (2 ^ w + (i + 1))) m) := by
    have ht := xorIter_succ_left (fun i => h (2 ^ w + i)) m
    have hm' : 2 ^ w = m + 1 := hm
    rw [← hm'] at ht
    simpa only [Nat.add_zero] using ht
  rw [h1, h2]
  have hmid : xorIter (fun i => h (2 ^ w + (i + 1))) m = xorIter (fun i => h (i + 1)) m := by
    rw [← xorIter_rev (fun i => h (2 ^ w + (i + 1))) m]
    apply xorIter_congr
    intro i hi
    have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
    have heq : 2 ^ w + (m - 1 - i + 1) = 2 ^ (w + 1) - (i + 1) := by omega
    rw [heq]
    exact hsymm (i + 1) (by omega) (by omega)
  rw [hmid]
  cases h 0 <;> cases h (2 ^ w) <;> cases xorIter (fun i => h (i + 1)) m <;> rfl

/-! ### 2. Exact Two's-Complement Identity `|t| = u + s`, Order, Ties, and Tournament Soundness -/

theorem testBit_mask (w i : Nat) :
    Nat.testBit (2 ^ w - 1) i = decide (i < w) :=
  Nat.testBit_two_pow_sub_one w i

private theorem xor_div2 (x y : Nat) : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_xor]

private theorem xor_mod2 (x y : Nat) : (x ^^^ y) % 2 = (x % 2) ^^^ (y % 2) := by
  have hx := Nat.mod_lt x (by omega : 0 < 2)
  have hy := Nat.mod_lt y (by omega : 0 < 2)
  have hxy := Nat.mod_lt (x ^^^ y) (by omega : 0 < 2)
  have htb : Nat.testBit (x ^^^ y) 0 = xor (Nat.testBit x 0) (Nat.testBit y 0) := Nat.testBit_xor x y 0
  simp only [Nat.testBit_zero] at htb
  have h1 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have h2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have h3 : (x ^^^ y) % 2 = 0 ∨ (x ^^^ y) % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    simp [h1, h2, h3] at htb ⊢

theorem add_xor_mask_eq (w : Nat) :
    ∀ x, x < 2 ^ w → x + (x ^^^ (2 ^ w - 1)) = 2 ^ w - 1 := by
  induction w with
  | zero =>
      intro x hx
      have : x = 0 := by omega
      subst this; rfl
  | succ k ih =>
      intro x hx
      have hdiv : x / 2 < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
      have hpos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmask : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by omega
      have hmask_mod : (2 ^ (k + 1) - 1) % 2 = 1 := by omega
      have hxdiv : (x ^^^ (2 ^ (k + 1) - 1)) / 2 = (x / 2) ^^^ (2 ^ k - 1) := by
        rw [xor_div2, hmask]
      have hxmod : (x ^^^ (2 ^ (k + 1) - 1)) % 2 = (x % 2) ^^^ 1 := by
        rw [xor_mod2, hmask_mod]
      have hih := ih (x / 2) hdiv
      have hbits : x % 2 + (x % 2 ^^^ 1) = 1 := by
        have hlt : x % 2 < 2 := Nat.mod_lt x (by omega)
        have h01 : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases h01 with h | h <;> rw [h] <;> rfl
      have hrecon1 : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
      have hrecon2 : (x ^^^ (2 ^ (k + 1) - 1)) =
          2 * ((x ^^^ (2 ^ (k + 1) - 1)) / 2) + (x ^^^ (2 ^ (k + 1) - 1)) % 2 :=
        (Nat.div_add_mod _ 2).symm
      omega

theorem xor_mask_eq_sub (w x : Nat) (hx : x < 2 ^ w) :
    x ^^^ (2 ^ w - 1) = 2 ^ w - 1 - x := by
  have h := add_xor_mask_eq w x hx
  omega

theorem mask_xor_eq_sub (w x : Nat) (hx : x < 2 ^ w) :
    (2 ^ w - 1) ^^^ x = 2 ^ w - 1 - x := by
  rw [Nat.xor_comm]
  exact xor_mask_eq_sub w x hx

theorem signedAbs_eq_u_add_s (w t : Nat) (ht : t < 2 ^ (w + 1)) :
    signedAbs w t = ((t % 2 ^ w) ^^^ (if t / 2 ^ w == 1 then 2 ^ w - 1 else 0)) + t / 2 ^ w ∧
    ((t % 2 ^ w) ^^^ (if t / 2 ^ w == 1 then 2 ^ w - 1 else 0)) < 2 ^ w ∧
    t / 2 ^ w ≤ 1 := by
  have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  by_cases hlt : t < 2 ^ w
  · have hs : t / 2 ^ w = 0 := Nat.div_eq_of_lt hlt
    have hm : t % 2 ^ w = t := Nat.mod_eq_of_lt hlt
    have hneq : (0 == 1) = false := rfl
    rw [hs, hm, hneq]
    unfold signedAbs
    simp only [hlt, ↓reduceIte, Bool.false_eq_true, Nat.xor_zero, Nat.add_zero]
    exact ⟨trivial, trivial, by omega⟩
  · have hs : t / 2 ^ w = 1 := by
      have h1 : t = (t - 2 ^ w) + 1 * 2 ^ w := by omega
      have h2 : t - 2 ^ w < 2 ^ w := by omega
      rw [h1, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt h2]
    have hm : t % 2 ^ w = t - 2 ^ w := by
      have h1 : t = (t - 2 ^ w) + 1 * 2 ^ w := by omega
      have h2 : t - 2 ^ w < 2 ^ w := by omega
      conv => lhs; rw [h1]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
    have hmlt : t - 2 ^ w < 2 ^ w := by omega
    have heq1 : (1 == 1) = true := rfl
    rw [hs, hm, heq1]
    unfold signedAbs
    simp only [hlt, ↓reduceIte]
    rw [xor_mask_eq_sub w (t - 2 ^ w) hmlt]
    exact ⟨by omega, by omega, by omega⟩

theorem signedAbsGt_iff_carry (w t p : Nat) (ht : t < 2 ^ (w + 1)) (hp : p < 2 ^ w) :
    signedAbsGt w t p =
    decide (((t % 2 ^ w) ^^^ (if t / 2 ^ w == 1 then 2 ^ w - 1 else 0)) + ((2 ^ w - 1) ^^^ p) + t / 2 ^ w ≥ 2 ^ w) := by
  have ⟨habs, _, _⟩ := signedAbs_eq_u_add_s w t ht
  simp only [signedAbsGt]
  rw [habs, mask_xor_eq_sub w p hp]
  have hpos : 1 ≤ 2 ^ w := Nat.two_pow_pos w
  by_cases h : ((t % 2 ^ w) ^^^ (if (t / 2 ^ w == 1) = true then 2 ^ w - 1 else 0)) + t / 2 ^ w > p
  · have h2 : ((t % 2 ^ w) ^^^ (if (t / 2 ^ w == 1) = true then 2 ^ w - 1 else 0)) +
              (2 ^ w - 1 - p) + t / 2 ^ w ≥ 2 ^ w := by omega
    rw [decide_eq_true h, decide_eq_true h2]
  · have h2 : ¬ (((t % 2 ^ w) ^^^ (if (t / 2 ^ w == 1) = true then 2 ^ w - 1 else 0)) +
              (2 ^ w - 1 - p) + t / 2 ^ w ≥ 2 ^ w) := by omega
    rw [decide_eq_false h, decide_eq_false h2]

theorem cmp_tour_order_and_ties : Thm_cmp_tour_order_and_ties := by
  intro w _ a ha b hb
  have ⟨habsA, _, _⟩ := signedAbs_eq_u_add_s w a ha
  have ⟨habsB, huBlt, hsBle⟩ := signedAbs_eq_u_add_s w b hb
  have hpos : 1 ≤ 2 ^ w := Nat.two_pow_pos w
  have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
  unfold signedAbsCmpTour
  dsimp only
  rw [mask_xor_eq_sub w _ huBlt]
  have hsB_iff : b / 2 ^ w = 1 ↔ 2 ^ w ≤ b := by
    constructor
    · intro h; by_cases hlt : b < 2 ^ w
      · rw [Nat.div_eq_of_lt hlt] at h; omega
      · omega
    · intro hge
      have h1 : b = (b - 2 ^ w) + 1 * 2 ^ w := by omega
      have h2 : b - 2 ^ w < 2 ^ w := by omega
      rw [h1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt h2]
  let uA := (a % 2 ^ w) ^^^ (if (a / 2 ^ w == 1) = true then 2 ^ w - 1 else 0)
  let uB := (b % 2 ^ w) ^^^ (if (b / 2 ^ w == 1) = true then 2 ^ w - 1 else 0)
  change (signedAbs w a > signedAbs w b → decide (uA + (2 ^ w - 1 - uB) + a / 2 ^ w ≥ 2 ^ w) = true) ∧
         (signedAbs w a < signedAbs w b → decide (uA + (2 ^ w - 1 - uB) + a / 2 ^ w ≥ 2 ^ w) = false) ∧
         (signedAbs w a = signedAbs w b → decide (uA + (2 ^ w - 1 - uB) + a / 2 ^ w ≥ 2 ^ w) = decide (2 ^ w ≤ b))
  have hA : signedAbs w a = uA + a / 2 ^ w := habsA
  have hB : signedAbs w b = uB + b / 2 ^ w := habsB
  have huB : uB < 2 ^ w := huBlt
  dsimp only [uA, uB] at hA hB huB ⊢
  have hb0 : 0 ≤ b / 2 ^ w := Nat.zero_le _
  refine ⟨?_, ?_, ?_⟩
  · intro hgt
    rw [hA, hB] at hgt
    exact decide_eq_true (by omega)
  · intro hlt
    rw [hA, hB] at hlt
    exact decide_eq_false (by omega)
  · intro heq
    rw [hA, hB] at heq
    by_cases hgeB : 2 ^ w ≤ b
    · have hsB1 : b / 2 ^ w = 1 := hsB_iff.mpr hgeB
      rw [decide_eq_true (by omega), decide_eq_true hgeB]
    · have hsB0 : b / 2 ^ w = 0 := Nat.div_eq_of_lt (by omega)
      rw [decide_eq_false (by omega), decide_eq_false hgeB]

private theorem cmp_tour_pair_le {w a b : Nat} (hw : 1 ≤ w)
    (ha : a < 2 ^ (w + 1)) (hb : b < 2 ^ (w + 1)) :
    signedAbs w a ≤ signedAbs w (if signedAbsCmpTour w a b then a else b) ∧
    signedAbs w b ≤ signedAbs w (if signedAbsCmpTour w a b then a else b) := by
  have ⟨hgt, hlt, _⟩ := cmp_tour_order_and_ties w hw a ha b hb
  cases hc : signedAbsCmpTour w a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, Nat.le_refl _⟩
    by_cases h : signedAbs w a > signedAbs w b
    · have := hgt h; rw [hc] at this; cases this
    · omega
  · simp only [↓reduceIte]
    refine ⟨Nat.le_refl _, ?_⟩
    by_cases h : signedAbs w a < signedAbs w b
    · have := hlt h; rw [hc] at this; cases this
    · omega

private theorem tourFold_sound (w : Nat) (hw : 1 ≤ w) :
    ∀ (xs : List Nat) (best : Nat), best < 2 ^ (w + 1) → (∀ x ∈ xs, x < 2 ^ (w + 1)) →
      tourFold w best xs ∈ (best :: xs) ∧
      ∀ x ∈ (best :: xs), signedAbs w x ≤ signedAbs w (tourFold w best xs)
  | [], best, _, _ => by
      simp only [tourFold]
      refine ⟨List.mem_cons_self, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hnil
      · exact Nat.le_refl _
      · cases hnil
  | y :: rest, best, hbest, hxs => by
      simp only [tourFold]
      have hy : y < 2 ^ (w + 1) := hxs y List.mem_cons_self
      have hrest : ∀ x ∈ rest, x < 2 ^ (w + 1) := fun x hx => hxs x (List.mem_cons_of_mem y hx)
      let nxt := if signedAbsCmpTour w y best then y else best
      have hnxt_lt : nxt < 2 ^ (w + 1) := by
        show (if signedAbsCmpTour w y best then y else best) < 2 ^ (w + 1)
        split <;> assumption
      have ⟨hyle, hble⟩ := cmp_tour_pair_le hw hy hbest
      have ⟨hmem, hmax⟩ := tourFold_sound w hw rest nxt hnxt_lt hrest
      constructor
      · rcases List.mem_cons.mp hmem with heq | htail
        · rw [heq]
          show (if signedAbsCmpTour w y best then y else best) ∈ best :: y :: rest
          split
          · exact List.mem_cons_of_mem best List.mem_cons_self
          · exact List.mem_cons_self
        · exact List.mem_cons_of_mem best (List.mem_cons_of_mem y htail)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact Nat.le_trans hble (hmax nxt List.mem_cons_self)
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact Nat.le_trans hyle (hmax nxt List.mem_cons_self)
          · exact hmax x (List.mem_cons_of_mem nxt hx2)

private theorem tourPairRound_sound (w : Nat) (hw : 1 ≤ w) :
    ∀ (xs : List Nat), (∀ x ∈ xs, x < 2 ^ (w + 1)) →
      (∀ y ∈ tourPairRound w xs, y ∈ xs) ∧
      ∀ x ∈ xs, ∃ y ∈ tourPairRound w xs, signedAbs w x ≤ signedAbs w y
  | [], _ => ⟨fun _ h => h, fun _ h => by cases h⟩
  | [a], _ => ⟨fun _ h => h, fun x hx => ⟨x, hx, Nat.le_refl _⟩⟩
  | a :: b :: rest, hxs => by
      simp only [tourPairRound]
      have ha : a < 2 ^ (w + 1) := hxs a List.mem_cons_self
      have hb : b < 2 ^ (w + 1) := hxs b (List.mem_cons_of_mem a List.mem_cons_self)
      have hrest : ∀ x ∈ rest, x < 2 ^ (w + 1) :=
        fun x hx => hxs x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
      have ⟨hale, hble⟩ := cmp_tour_pair_le hw ha hb
      have ⟨ih_sub, ih_dom⟩ := tourPairRound_sound w hw rest hrest
      let win := if signedAbsCmpTour w a b then a else b
      constructor
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · show (if signedAbsCmpTour w a b then a else b) ∈ a :: b :: rest
          split
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (ih_sub y hy'))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact ⟨win, List.mem_cons_self, hale⟩
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact ⟨win, List.mem_cons_self, hble⟩
          · obtain ⟨y, hy, hxy⟩ := ih_dom x hx2
            exact ⟨y, List.mem_cons_of_mem win hy, hxy⟩

theorem cmp_tour_tournament_sound : Thm_cmp_tour_tournament_sound :=
  fun w hw => ⟨fun best xs hb hxs => tourFold_sound w hw xs best hb hxs,
               fun xs hxs => tourPairRound_sound w hw xs hxs⟩

/-! ### 3. Universal Signed-Magnitude Complexity Lower Bounds (forall w >= 1) -/

private theorem signedAbs_symm (w k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ w) :
    signedAbs w (2 ^ (w + 1) - k) = signedAbs w k := by
  have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
  unfold signedAbs
  have h1 : ¬ (2 ^ (w + 1) - k < 2 ^ w) := by omega
  simp only [h1, hk2, ↓reduceIte]
  omega

theorem signed_abs_ge_lower_bound : Thm_signed_abs_ge_lower_bound := by
  intro w hw c hspec
  have hagree : ∀ x < 2 ^ (2 * w + 1),
      c.evalBit x 0 = signedAbsGe w (x % 2 ^ (w + 1)) (x / 2 ^ (w + 1)) := by
    intro x hx
    have hpow : 2 ^ (2 * w + 1) = 2 ^ (w + 1) * 2 ^ w := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ (w + 1) := Nat.two_pow_pos (w + 1)
    have ht : x % 2 ^ (w + 1) < 2 ^ (w + 1) := Nat.mod_lt x hpos
    have hp : x / 2 ^ (w + 1) < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm]; omega
    have hrecon : x % 2 ^ (w + 1) + (x / 2 ^ (w + 1)) * 2 ^ (w + 1) = x := by
      rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod x (2 ^ (w + 1))
    have h := hspec (x % 2 ^ (w + 1)) ht (x / 2 ^ (w + 1)) hp
    rw [hrecon] at h
    exact h
  have hodd : xorRange (fun x => c.evalBit x 0) 0 (2 * w + 1) = true := by
    rw [xorRange_congr (fun x => c.evalBit x 0)
          (fun x => signedAbsGe w (x % 2 ^ (w + 1)) (x / 2 ^ (w + 1))) (2 * w + 1) 0
          (fun x _ hx => hagree x (by simpa [shiftLeft_one_eq_pow] using hx))]
    have hdim : 2 * w + 1 = (w + 1) + w := by omega
    rw [hdim]
    have h0 : (0 : Nat) = 0 * 2 ^ (w + 1) := by simp
    conv => lhs; rw [h0]
    rw [xorRange_split (fun t p => signedAbsGe w t p) (w + 1) w 0]
    have hinner : ∀ p < 2 ^ w,
        xorRange (fun t => signedAbsGe w t p) 0 (w + 1) = xor (decide (p = 0)) true := by
      intro p hp
      rw [xorRange_symm_cancel w hw (fun t => signedAbsGe w t p) (fun k hk1 hk2 => by
        unfold signedAbsGe; rw [signedAbs_symm w k hk1 hk2])]
      have h0v : signedAbsGe w 0 p = decide (p = 0) := by
        unfold signedAbsGe signedAbs
        have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
        simp only [hpos, ↓reduceIte]
        by_cases hp0 : p = 0 <;> simp [hp0]
      have h2v : signedAbsGe w (2 ^ w) p = true := by
        unfold signedAbsGe signedAbs
        have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
        simp only [Nat.lt_irrefl, ↓reduceIte]
        have hge : 2 ^ (w + 1) - 2 ^ w ≥ p := by omega
        simp [hge]
      rw [h0v, h2v]
    rw [xorRange_congr _ (fun p => xor (decide (p = 0)) true) w 0
          (fun p _ hp => hinner p (by simpa [shiftLeft_one_eq_pow] using hp))]
    rw [xorRange_xor, xorRange_eq_lo, xorRange_const true 0 w hw]
    rfl
  obtain ⟨hmc, hpow⟩ := circuit_lower_bounds_of_xorRange_true c (2 * w + 1) (by omega) hodd
  exact ⟨by omega, hpow⟩

theorem signed_abs_gt_signed_lower_bound : Thm_signed_abs_gt_signed_lower_bound := by
  intro w hw c hspec
  have hagree : ∀ x < 2 ^ (2 * w + 2),
      c.evalBit x 0 = signedAbsGtSigned w (x % 2 ^ (w + 1)) (x / 2 ^ (w + 1)) := by
    intro x hx
    have hpow : 2 ^ (2 * w + 2) = 2 ^ (w + 1) * 2 ^ (w + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ (w + 1) := Nat.two_pow_pos (w + 1)
    have ha : x % 2 ^ (w + 1) < 2 ^ (w + 1) := Nat.mod_lt x hpos
    have hb : x / 2 ^ (w + 1) < 2 ^ (w + 1) := by
      rw [Nat.div_lt_iff_lt_mul hpos]; omega
    have hrecon : x % 2 ^ (w + 1) + (x / 2 ^ (w + 1)) * 2 ^ (w + 1) = x := by
      rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod x (2 ^ (w + 1))
    have h := hspec (x % 2 ^ (w + 1)) ha (x / 2 ^ (w + 1)) hb
    rw [hrecon] at h
    exact h
  have hodd : xorRange (fun x => c.evalBit x 0) 0 (2 * w + 2) = true := by
    rw [xorRange_congr (fun x => c.evalBit x 0)
          (fun x => signedAbsGtSigned w (x % 2 ^ (w + 1)) (x / 2 ^ (w + 1))) (2 * w + 2) 0
          (fun x _ hx => hagree x (by simpa [shiftLeft_one_eq_pow] using hx))]
    have hdim : 2 * w + 2 = (w + 1) + (w + 1) := by omega
    rw [hdim]
    have h0 : (0 : Nat) = 0 * 2 ^ (w + 1) := by simp
    conv => lhs; rw [h0]
    rw [xorRange_split (fun a b => signedAbsGtSigned w a b) (w + 1) (w + 1) 0]
    have hinner : ∀ b,
        xorRange (fun a => signedAbsGtSigned w a b) 0 (w + 1) =
        xor (signedAbsGtSigned w 0 b) (signedAbsGtSigned w (2 ^ w) b) := fun b =>
      xorRange_symm_cancel w hw (fun a => signedAbsGtSigned w a b) (fun k hk1 hk2 => by
        unfold signedAbsGtSigned; rw [signedAbs_symm w k hk1 hk2])
    rw [xorRange_congr _ (fun b => xor (signedAbsGtSigned w 0 b) (signedAbsGtSigned w (2 ^ w) b)) (w + 1) 0
          (fun b _ _ => hinner b)]
    rw [xorRange_symm_cancel w hw _ (fun k hk1 hk2 => by
      unfold signedAbsGtSigned; rw [signedAbs_symm w k hk1 hk2])]
    have hpow1 : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have h00 : signedAbsGtSigned w 0 0 = false := by unfold signedAbsGtSigned signedAbs; simp [hpos]
    have h20 : signedAbsGtSigned w (2 ^ w) 0 = true := by
      unfold signedAbsGtSigned signedAbs; simp only [Nat.lt_irrefl, hpos, ↓reduceIte]
      have : 2 ^ (w + 1) - 2 ^ w > 0 := by omega
      simp [this]
    have h02 : signedAbsGtSigned w 0 (2 ^ w) = false := by
      unfold signedAbsGtSigned signedAbs; simp only [hpos, Nat.lt_irrefl, ↓reduceIte]; simp
    have h22 : signedAbsGtSigned w (2 ^ w) (2 ^ w) = false := by
      unfold signedAbsGtSigned signedAbs; simp
    rw [h00, h20, h02, h22]; rfl
  obtain ⟨hmc, hpow⟩ := circuit_lower_bounds_of_xorRange_true c (2 * w + 2) (by omega) hodd
  exact ⟨by omega, hpow⟩

theorem signed_abs_ge_signed_lower_bound : Thm_signed_abs_ge_signed_lower_bound := by
  intro w hw c hspec
  have hagree : ∀ x < 2 ^ (2 * w + 2),
      c.evalBit x 0 = signedAbsGeSigned w (x % 2 ^ (w + 1)) (x / 2 ^ (w + 1)) := by
    intro x hx
    have hpow : 2 ^ (2 * w + 2) = 2 ^ (w + 1) * 2 ^ (w + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ (w + 1) := Nat.two_pow_pos (w + 1)
    have ha : x % 2 ^ (w + 1) < 2 ^ (w + 1) := Nat.mod_lt x hpos
    have hb : x / 2 ^ (w + 1) < 2 ^ (w + 1) := by
      rw [Nat.div_lt_iff_lt_mul hpos]; omega
    have hrecon : x % 2 ^ (w + 1) + (x / 2 ^ (w + 1)) * 2 ^ (w + 1) = x := by
      rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod x (2 ^ (w + 1))
    have h := hspec (x % 2 ^ (w + 1)) ha (x / 2 ^ (w + 1)) hb
    rw [hrecon] at h
    exact h
  have hodd : xorRange (fun x => c.evalBit x 0) 0 (2 * w + 2) = true := by
    rw [xorRange_congr (fun x => c.evalBit x 0)
          (fun x => signedAbsGeSigned w (x % 2 ^ (w + 1)) (x / 2 ^ (w + 1))) (2 * w + 2) 0
          (fun x _ hx => hagree x (by simpa [shiftLeft_one_eq_pow] using hx))]
    have hdim : 2 * w + 2 = (w + 1) + (w + 1) := by omega
    rw [hdim]
    have h0 : (0 : Nat) = 0 * 2 ^ (w + 1) := by simp
    conv => lhs; rw [h0]
    rw [xorRange_split (fun a b => signedAbsGeSigned w a b) (w + 1) (w + 1) 0]
    have hinner : ∀ b,
        xorRange (fun a => signedAbsGeSigned w a b) 0 (w + 1) =
        xor (signedAbsGeSigned w 0 b) (signedAbsGeSigned w (2 ^ w) b) := fun b =>
      xorRange_symm_cancel w hw (fun a => signedAbsGeSigned w a b) (fun k hk1 hk2 => by
        unfold signedAbsGeSigned; rw [signedAbs_symm w k hk1 hk2])
    rw [xorRange_congr _ (fun b => xor (signedAbsGeSigned w 0 b) (signedAbsGeSigned w (2 ^ w) b)) (w + 1) 0
          (fun b _ _ => hinner b)]
    rw [xorRange_symm_cancel w hw _ (fun k hk1 hk2 => by
      unfold signedAbsGeSigned; rw [signedAbs_symm w k hk1 hk2])]
    have hpow1 : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have h00 : signedAbsGeSigned w 0 0 = true := by unfold signedAbsGeSigned signedAbs; simp [hpos]
    have h20 : signedAbsGeSigned w (2 ^ w) 0 = true := by
      unfold signedAbsGeSigned signedAbs; simp [hpos]
    have h02 : signedAbsGeSigned w 0 (2 ^ w) = false := by
      unfold signedAbsGeSigned signedAbs; simp only [hpos, Nat.lt_irrefl, ↓reduceIte]
      have : ¬ (0 ≥ 2 ^ (w + 1) - 2 ^ w) := by omega
      simp [this]
    have h22 : signedAbsGeSigned w (2 ^ w) (2 ^ w) = true := by
      unfold signedAbsGeSigned signedAbs; simp
    rw [h00, h20, h02, h22]; rfl
  obtain ⟨hmc, hpow⟩ := circuit_lower_bounds_of_xorRange_true c (2 * w + 2) (by omega) hodd
  exact ⟨by omega, hpow⟩

private theorem signed_abs_gt_lower_bound (w : Nat) (hw : 1 ≤ w) (c : Circuit)
    (hspec : ∀ t < 2 ^ (w + 1), ∀ p < 2 ^ w, c.evalBit (t + p * 2 ^ (w + 1)) 0 = signedAbsGt w t p) :
    w ≤ c.andCount ∧ w + 1 ≤ 2 ^ c.andDepth := by
  have hodd : xorRange (fun x => c.evalBit x 0) 0 (w + 1) = true := by
    rw [xorRange_congr (fun x => c.evalBit x 0) (fun x => decide (x ≠ 0)) (w + 1) 0 (by
      intro x _ hx
      rw [shiftLeft_one_eq_pow, Nat.zero_add] at hx
      have h0 : x + 0 * 2 ^ (w + 1) = x := by omega
      have h := hspec x hx 0 (Nat.two_pow_pos w)
      rw [h0] at h; rw [h]
      unfold signedAbsGt signedAbs
      have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
      have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
      by_cases hlt : x < 2 ^ w
      · simp only [hlt, ↓reduceIte]; by_cases hx0 : x = 0 <;> simp [hx0]; omega
      · simp only [hlt, ↓reduceIte]
        have h1 : decide (2 ^ (w + 1) - x > 0) = true := decide_eq_true (by omega)
        have h2 : decide (x ≠ 0) = true := decide_eq_true (by omega)
        rw [h1, h2])]
    exact xorRange_ne_zero (w + 1) (by omega)
  obtain ⟨hmc, hpow⟩ := circuit_lower_bounds_of_xorRange_true c (w + 1) (by omega) hodd
  exact ⟨by omega, hpow⟩

private theorem signed_abs_cmp_tour_lower_bound (w : Nat) (hw : 1 ≤ w) (c : Circuit)
    (hspec : ∀ a < 2 ^ (w + 1), ∀ b < 2 ^ (w + 1),
      c.evalBit (a + b * 2 ^ (w + 1)) 0 = signedAbsCmpTour w a b) :
    w ≤ c.andCount ∧ w + 1 ≤ 2 ^ c.andDepth := by
  have hodd : xorRange (fun x => c.evalBit x 0) 0 (w + 1) = true := by
    rw [xorRange_congr (fun x => c.evalBit x 0) (fun x => decide (x ≠ 0)) (w + 1) 0 (by
      intro x _ hx
      rw [shiftLeft_one_eq_pow, Nat.zero_add] at hx
      have h0 : x + 0 * 2 ^ (w + 1) = x := by omega
      have h := hspec x hx 0 (Nat.two_pow_pos (w + 1))
      rw [h0] at h; rw [h]
      have ⟨hgt, _, heq⟩ := cmp_tour_order_and_ties w hw x hx 0 (Nat.two_pow_pos (w + 1))
      have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
      have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
      have habs0 : signedAbs w 0 = 0 := by unfold signedAbs; simp [hpos]
      by_cases hx0 : x = 0
      · subst hx0
        rw [heq rfl]
        have hng : ¬ (2 ^ w ≤ 0) := by omega
        simp [hng]
      · have habs_pos : signedAbs w x > 0 := by
          unfold signedAbs
          split <;> omega
        rw [hgt (by omega)]
        simp [hx0])]
    exact xorRange_ne_zero (w + 1) (by omega)
  obtain ⟨hmc, hpow⟩ := circuit_lower_bounds_of_xorRange_true c (w + 1) (by omega) hodd
  exact ⟨by omega, hpow⟩

/-! ### 4. Bit-Level Carry Ripple & Associative GP Prefix Engine -/

def maj3 (a b c : Bool) : Bool :=
  xor c ((xor a c) && (xor b c))

def carryRipple (ua nub : Nat → Bool) (cin : Bool) : Nat → Bool
  | 0 => cin
  | k + 1 => maj3 (ua k) (nub k) (carryRipple ua nub cin k)

private theorem testBit_eq_div_mod (x k : Nat) :
    x % 2 ^ (k + 1) = x % 2 ^ k + (if Nat.testBit x k then 2 ^ k else 0) := by
  have hmod2 : (x / 2 ^ k) % 2 = if Nat.testBit x k then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    have h01 : (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 := by omega
    rcases h01 with h | h <;> rw [h] <;> rfl
  have hsplit : x % (2 ^ k * 2) = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) := Nat.mod_mul
  rw [Nat.pow_succ, hsplit, hmod2]
  cases Nat.testBit x k <;> simp

theorem carryRipple_eq_decide (x y : Nat) (cin : Bool) :
    ∀ k, carryRipple (Nat.testBit x) (Nat.testBit y) cin k =
         decide (x % 2 ^ k + y % 2 ^ k + (if cin then 1 else 0) ≥ 2 ^ k)
  | 0 => by cases cin <;> simp [carryRipple, Nat.mod_one]
  | k + 1 => by
      simp only [carryRipple]
      rw [carryRipple_eq_decide x y cin k]
      rw [testBit_eq_div_mod x k, testBit_eq_div_mod y k]
      have hx : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
      have hy : y % 2 ^ k < 2 ^ k := Nat.mod_lt y (Nat.two_pow_pos k)
      have hcin_le : (if cin then 1 else 0) ≤ 1 := by cases cin <;> decide
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      unfold maj3
      cases Nat.testBit x k <;> cases Nat.testBit y k <;>
        by_cases hc : x % 2 ^ k + y % 2 ^ k + (if cin then 1 else 0) ≥ 2 ^ k
      all_goals
        simp only [hc, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        first
        | exact (decide_eq_true (by omega)).symm
        | exact (decide_eq_false (by omega)).symm

theorem carryRipple_congr (u1 u2 v1 v2 : Nat → Bool) (cin : Bool) :
    ∀ k, (∀ i < k, u1 i = u2 i) → (∀ i < k, v1 i = v2 i) →
      carryRipple u1 v1 cin k = carryRipple u2 v2 cin k
  | 0, _, _ => rfl
  | k + 1, hu, hv => by
      simp only [carryRipple]
      rw [hu k (by omega), hv k (by omega),
          carryRipple_congr u1 u2 v1 v2 cin k (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega))]

private theorem testBit_pack_lo {a b shift i : Nat} (_ha : a < 2 ^ shift) (hi : i < shift) :
    Nat.testBit (a + b * 2 ^ shift) i = Nat.testBit a i := by
  have hpow : 2 ^ shift = 2 ^ (shift - i) * 2 ^ i := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hi)]
  have heven : 2 ^ (shift - i) % 2 = 0 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : shift - i ≠ 0)
    rw [ht, Nat.pow_succ]; omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow, ← Nat.mul_assoc]
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
  have hmod : (a / 2 ^ i + b * 2 ^ (shift - i)) % 2 = (a / 2 ^ i) % 2 := by
    have : (b * 2 ^ (shift - i)) % 2 = 0 := by rw [Nat.mul_mod, heven]; simp
    omega
  rw [hmod]

private theorem testBit_pack_hi {a b shift j : Nat} (ha : a < 2 ^ shift) :
    Nat.testBit (a + b * 2 ^ shift) (shift + j) = Nat.testBit b j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos shift), Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem testBit_uA {w a i : Nat} (ha : a < 2 ^ (w + 1)) (hi : i < w) :
    Nat.testBit ((a % 2 ^ w) ^^^ (if a / 2 ^ w == 1 then 2 ^ w - 1 else 0)) i =
    xor (Nat.testBit a i) (Nat.testBit a w) := by
  have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
  have hlt2 : a / 2 ^ w < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)]; omega
  cases hd : a / 2 ^ w with
  | zero =>
      have hs : Nat.testBit a w = false := by rw [Nat.testBit_eq_decide_div_mod_eq, hd]; rfl
      rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, hs]
      simp [hi]
  | succ n =>
      have hn : n = 0 := by omega
      subst hn
      have hs : Nat.testBit a w = true := by rw [Nat.testBit_eq_decide_div_mod_eq, hd]; rfl
      rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, hs]
      simp only [hi, decide_true, Bool.true_and, beq_self_eq_true, ↓reduceIte, testBit_mask]

private theorem testBit_not_uB {w b i : Nat} (hb : b < 2 ^ (w + 1)) (hi : i < w) :
    Nat.testBit ((2 ^ w - 1) ^^^ ((b % 2 ^ w) ^^^ (if b / 2 ^ w == 1 then 2 ^ w - 1 else 0))) i =
    !(xor (Nat.testBit b i) (Nat.testBit b w)) := by
  rw [Nat.testBit_xor, testBit_mask, testBit_uA hb hi]
  simp only [hi, decide_true]
  cases xor (Nat.testBit b i) (Nat.testBit b w) <;> rfl

private theorem testBit_not_p {w p i : Nat} (hi : i < w) :
    Nat.testBit ((2 ^ w - 1) ^^^ p) i = !(Nat.testBit p i) := by
  rw [Nat.testBit_xor, testBit_mask]
  simp only [hi, decide_true]
  cases Nat.testBit p i <;> rfl

/-! ### 5. Constructive Parametric `w`-AND Ripple Circuits (`mkAbsGtRipple` & `mkCmpTourRipple`) -/

def absGtGates (w : Nat) : Nat → List Gate
  | 0 => []
  | k + 1 =>
      let cWire := if k = 0 then w else (2 * w + 1) + 6 * k - 1
      let base := (2 * w + 1) + 6 * k
      absGtGates w k ++ [
        .xor k w,
        .not (w + 1 + k),
        .xor base cWire,
        .xor (base + 1) cWire,
        .and (base + 2) (base + 3),
        .xor cWire (base + 4)
      ]

def mkAbsGtRipple (w : Nat) : Circuit :=
  { nIn := 2 * w + 1
    gates := (absGtGates w w).toArray
    outputs := #[if w = 0 then 0 else (2 * w + 1) + 6 * w - 1] }

def cmpTourGates (w : Nat) : Nat → List Gate
  | 0 => []
  | k + 1 =>
      let cWire := if k = 0 then w else (2 * w + 2) + 7 * k - 1
      let base := (2 * w + 2) + 7 * k
      cmpTourGates w k ++ [
        .xor k w,
        .xor (w + 1 + k) (2 * w + 1),
        .not (base + 1),
        .xor base cWire,
        .xor (base + 2) cWire,
        .and (base + 3) (base + 4),
        .xor cWire (base + 5)
      ]

def mkCmpTourRipple (w : Nat) : Circuit :=
  { nIn := 2 * w + 2
    gates := (cmpTourGates w w).toArray
    outputs := #[if w = 0 then 0 else (2 * w + 2) + 7 * w - 1] }

private theorem absGtGates_length (w : Nat) : ∀ k, (absGtGates w k).length = 6 * k
  | 0 => rfl
  | k + 1 => by simp [absGtGates, absGtGates_length w k]; omega

private theorem cmpTourGates_length (w : Nat) : ∀ k, (cmpTourGates w k).length = 7 * k
  | 0 => rfl
  | k + 1 => by simp [cmpTourGates, cmpTourGates_length w k]; omega

private theorem absGtGates_andCount (w : Nat) :
    ∀ k, (absGtGates w k).foldl andCountStep 0 = k
  | 0 => rfl
  | k + 1 => by
      simp only [absGtGates, List.foldl_append, absGtGates_andCount w k]
      rfl

private theorem cmpTourGates_andCount (w : Nat) :
    ∀ k, (cmpTourGates w k).foldl andCountStep 0 = k
  | 0 => rfl
  | k + 1 => by
      simp only [cmpTourGates, List.foldl_append, cmpTourGates_andCount w k]
      rfl

private theorem getD_push_lt' {α : Type} (arr : Array α) (v d : α) {i : Nat} (hi : i < arr.size) :
    (arr.push v).getD i d = arr.getD i d := by
  have h2 : i < (arr.push v).size := by rw [Array.size_push]; omega
  unfold Array.getD
  simp only [hi, h2, dite_true]
  exact Array.getElem_push_lt hi

private theorem getD_push_eq' {α : Type} (arr : Array α) (v d : α) :
    (arr.push v).getD arr.size d = v := by
  have h2 : arr.size < (arr.push v).size := by rw [Array.size_push]; omega
  unfold Array.getD
  simp only [h2, dite_true]
  exact Array.getElem_push_eq

private theorem absGt_depths_aux (w : Nat) :
    ∀ k, k ≤ w →
      let arr := (absGtGates w k).foldl stepDepths (Array.replicate (2 * w + 1) 0)
      arr.size = (2 * w + 1) + 6 * k ∧
      (∀ i < 2 * w + 1, arr.getD i 0 = 0) ∧
      (if k = 0 then arr.getD w 0 = 0 else arr.getD ((2 * w + 1) + 6 * k - 1) 0 = k)
  | 0, _ => by
      refine ⟨by simp [absGtGates], ?_, ?_⟩
      · intro i hi; simp only [absGtGates, List.foldl_nil]; unfold Array.getD; simp [hi]
      · simp only [absGtGates, List.foldl_nil, ↓reduceIte]; unfold Array.getD; simp [show w < 2 * w + 1 by omega]
  | k + 1, hk => by
      have ⟨hsz, hin, hc⟩ := absGt_depths_aux w k (by omega)
      let prev := (absGtGates w k).foldl stepDepths (Array.replicate (2 * w + 1) 0)
      let cW := if k = 0 then w else (2 * w + 1) + 6 * k - 1
      let b0 := (2 * w + 1) + 6 * k
      have hb0 : b0 = prev.size := hsz.symm
      have hcval : prev.getD cW 0 = k := by
        cases k with
        | zero => simpa [prev, cW] using hc
        | succ k' => simpa [prev, cW] using hc
      have hclt : cW < prev.size := by dsimp only [cW, prev]; rw [hsz]; cases k <;> simp <;> omega
      simp only [absGtGates, List.foldl_append, List.foldl_cons, List.foldl_nil, stepDepths]
      change let a1 := prev.push (max (prev.getD k 0) (prev.getD w 0))
             let a2 := a1.push (a1.getD (w + 1 + k) 0)
             let a3 := a2.push (max (a2.getD b0 0) (a2.getD cW 0))
             let a4 := a3.push (max (a3.getD (b0 + 1) 0) (a3.getD cW 0))
             let a5 := a4.push (max (a4.getD (b0 + 2) 0) (a4.getD (b0 + 3) 0) + 1)
             let a6 := a5.push (max (a5.getD cW 0) (a5.getD (b0 + 4) 0))
             a6.size = 2 * w + 1 + 6 * (k + 1) ∧
             (∀ i < 2 * w + 1, a6.getD i 0 = 0) ∧
             (if k + 1 = 0 then a6.getD w 0 = 0 else a6.getD (2 * w + 1 + 6 * (k + 1) - 1) 0 = k + 1)
      intro a1 a2 a3 a4 a5 a6
      have h3 : w + 1 + k < prev.size := by omega
      have ha1_val : max (prev.getD k 0) (prev.getD w 0) = 0 := by
        rw [hin k (by omega), hin w (by omega)]; rfl
      have ha2_val : a1.getD (w + 1 + k) 0 = 0 := by
        rw [getD_push_lt' _ _ _ h3, hin (w + 1 + k) (by omega)]
      have ha2_b0 : a2.getD b0 0 = 0 := by
        rw [getD_push_lt' _ _ _ (by simp [a1, hb0]), hb0, getD_push_eq', ha1_val]
      have ha2_cW : a2.getD cW 0 = k := by
        rw [getD_push_lt' _ _ _ (by simp [a1]; omega), getD_push_lt' _ _ _ hclt, hcval]
      have ha3_val : max (a2.getD b0 0) (a2.getD cW 0) = k := by rw [ha2_b0, ha2_cW]; omega
      have ha3_b1 : a3.getD (b0 + 1) 0 = 0 := by
        rw [getD_push_lt' _ _ _ (by simp [a2, a1, hb0]),
            show b0 + 1 = a1.size by simp [a1, hb0], getD_push_eq', ha2_val]
      have ha3_cW : a3.getD cW 0 = k := by
        rw [getD_push_lt' _ _ _ (by simp [a2, a1]; omega), ha2_cW]
      have ha4_val : max (a3.getD (b0 + 1) 0) (a3.getD cW 0) = k := by rw [ha3_b1, ha3_cW]; omega
      have ha4_b2 : a4.getD (b0 + 2) 0 = k := by
        rw [getD_push_lt' _ _ _ (by simp [a3, a2, a1, hb0]),
            show b0 + 2 = a2.size by simp [a2, a1, hb0], getD_push_eq', ha3_val]
      have ha4_b3 : a4.getD (b0 + 3) 0 = k := by
        rw [show b0 + 3 = a3.size by simp [a3, a2, a1, hb0], getD_push_eq', ha4_val]
      have ha5_val : max (a4.getD (b0 + 2) 0) (a4.getD (b0 + 3) 0) + 1 = k + 1 := by
        rw [ha4_b2, ha4_b3]; omega
      have ha5_cW : a5.getD cW 0 = k := by
        rw [getD_push_lt' _ _ _ (by simp [a4, a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a3, a2, a1]; omega), ha3_cW]
      have ha5_b4 : a5.getD (b0 + 4) 0 = k + 1 := by
        rw [show b0 + 4 = a4.size by simp [a4, a3, a2, a1, hb0], getD_push_eq', ha5_val]
      have ha6_val : max (a5.getD cW 0) (a5.getD (b0 + 4) 0) = k + 1 := by
        rw [ha5_cW, ha5_b4]; omega
      refine ⟨by simp [a6, a5, a4, a3, a2, a1]; omega, ?_, ?_⟩
      · intro i hi
        have hil : i < prev.size := by omega
        rw [getD_push_lt' _ _ _ (by simp [a5, a4, a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a4, a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a1]; omega),
            getD_push_lt' _ _ _ hil]
        exact hin i hi
      · simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hidx : 2 * w + 1 + 6 * (k + 1) - 1 = a5.size := by simp [a5, a4, a3, a2, a1]; omega
        rw [hidx, getD_push_eq', ha6_val]

private theorem absGt_eval_aux (w : Nat) (x : Nat) :
    ∀ k, k ≤ w →
      let arr := (absGtGates w k).foldl stepBools
        (Array.ofFn (n := 2 * w + 1) (fun i => Nat.testBit x i.val))
      arr.size = (2 * w + 1) + 6 * k ∧
      (∀ i < 2 * w + 1, arr.getD i false = Nat.testBit x i) ∧
      (if k = 0 then arr.getD w false = Nat.testBit x w
       else arr.getD ((2 * w + 1) + 6 * k - 1) false =
         carryRipple (fun i => xor (Nat.testBit x i) (Nat.testBit x w))
                     (fun i => !(Nat.testBit x (w + 1 + i)))
                     (Nat.testBit x w) k)
  | 0, _ => by
      refine ⟨by simp [absGtGates], ?_, ?_⟩
      · intro i hi
        simp only [absGtGates, List.foldl_nil]
        unfold Array.getD
        have hs : i < (Array.ofFn (n := 2 * w + 1) (fun j => Nat.testBit x j.val)).size := by simpa using hi
        simp only [hs, dite_true]
        exact Array.getElem_ofFn hs
      · simp only [absGtGates, List.foldl_nil, ↓reduceIte]
        unfold Array.getD
        have hs : w < (Array.ofFn (n := 2 * w + 1) (fun j => Nat.testBit x j.val)).size := by simp; omega
        simp only [hs, dite_true]
        exact Array.getElem_ofFn hs
  | k + 1, hk => by
      have ⟨hsz, hin, hc⟩ := absGt_eval_aux w x k (by omega)
      let prev := (absGtGates w k).foldl stepBools
        (Array.ofFn (n := 2 * w + 1) (fun i => Nat.testBit x i.val))
      let cW := if k = 0 then w else (2 * w + 1) + 6 * k - 1
      let b0 := (2 * w + 1) + 6 * k
      have hb0 : b0 = prev.size := hsz.symm
      have hcval : prev.getD cW false =
          carryRipple (fun i => xor (Nat.testBit x i) (Nat.testBit x w))
                      (fun i => !(Nat.testBit x (w + 1 + i)))
                      (Nat.testBit x w) k := by
        cases k with
        | zero => simpa [prev, cW, carryRipple] using hc
        | succ k' => simpa [prev, cW] using hc
      have hclt : cW < prev.size := by dsimp only [cW, prev]; rw [hsz]; cases k <;> simp <;> omega
      simp only [absGtGates, List.foldl_append, List.foldl_cons, List.foldl_nil, stepBools]
      change let a1 := prev.push (xor (prev.getD k false) (prev.getD w false))
             let a2 := a1.push (!(a1.getD (w + 1 + k) false))
             let a3 := a2.push (xor (a2.getD b0 false) (a2.getD cW false))
             let a4 := a3.push (xor (a3.getD (b0 + 1) false) (a3.getD cW false))
             let a5 := a4.push (a4.getD (b0 + 2) false && a4.getD (b0 + 3) false)
             let a6 := a5.push (xor (a5.getD cW false) (a5.getD (b0 + 4) false))
             a6.size = 2 * w + 1 + 6 * (k + 1) ∧
             (∀ i < 2 * w + 1, a6.getD i false = Nat.testBit x i) ∧
             (if k + 1 = 0 then a6.getD w false = Nat.testBit x w
              else a6.getD (2 * w + 1 + 6 * (k + 1) - 1) false =
                carryRipple (fun i => xor (Nat.testBit x i) (Nat.testBit x w))
                            (fun i => !(Nat.testBit x (w + 1 + i)))
                            (Nat.testBit x w) (k + 1))
      intro a1 a2 a3 a4 a5 a6
      have h3 : w + 1 + k < prev.size := by omega
      have ha1_val : xor (prev.getD k false) (prev.getD w false) = xor (Nat.testBit x k) (Nat.testBit x w) := by
        rw [hin k (by omega), hin w (by omega)]
      have ha2_val : (!(a1.getD (w + 1 + k) false)) = (!(Nat.testBit x (w + 1 + k))) := by
        rw [getD_push_lt' _ _ _ h3, hin (w + 1 + k) (by omega)]
      have ha2_b0 : a2.getD b0 false = xor (Nat.testBit x k) (Nat.testBit x w) := by
        rw [getD_push_lt' _ _ _ (by simp [a1, hb0]), hb0, getD_push_eq', ha1_val]
      have ha2_cW : a2.getD cW false = prev.getD cW false := by
        rw [getD_push_lt' _ _ _ (by simp [a1]; omega), getD_push_lt' _ _ _ hclt]
      have ha3_b1 : a3.getD (b0 + 1) false = (!(Nat.testBit x (w + 1 + k))) := by
        rw [getD_push_lt' _ _ _ (by simp [a2, a1, hb0]),
            show b0 + 1 = a1.size by simp [a1, hb0], getD_push_eq']
        exact ha2_val
      have ha3_cW : a3.getD cW false = prev.getD cW false := by
        rw [getD_push_lt' _ _ _ (by simp [a2, a1]; omega), ha2_cW]
      have ha4_b2 : a4.getD (b0 + 2) false = xor (xor (Nat.testBit x k) (Nat.testBit x w)) (prev.getD cW false) := by
        rw [getD_push_lt' _ _ _ (by simp [a3, a2, a1, hb0]),
            show b0 + 2 = a2.size by simp [a2, a1, hb0], getD_push_eq']
        show xor (a2.getD b0 false) (a2.getD cW false) = _
        rw [ha2_b0, ha2_cW]
      have ha4_b3 : a4.getD (b0 + 3) false = xor (!(Nat.testBit x (w + 1 + k))) (prev.getD cW false) := by
        rw [show b0 + 3 = a3.size by simp [a3, a2, a1, hb0], getD_push_eq']
        show xor (a3.getD (b0 + 1) false) (a3.getD cW false) = _
        rw [ha3_b1, ha3_cW]
      have ha5_cW : a5.getD cW false = prev.getD cW false := by
        rw [getD_push_lt' _ _ _ (by simp [a4, a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a3, a2, a1]; omega), ha3_cW]
      have ha5_b4 : a5.getD (b0 + 4) false =
          ((xor (xor (Nat.testBit x k) (Nat.testBit x w)) (prev.getD cW false)) &&
           (xor (!(Nat.testBit x (w + 1 + k))) (prev.getD cW false))) := by
        rw [show b0 + 4 = a4.size by simp [a4, a3, a2, a1, hb0], getD_push_eq']
        show (a4.getD (b0 + 2) false && a4.getD (b0 + 3) false) = _
        rw [ha4_b2, ha4_b3]
      refine ⟨by simp [a6, a5, a4, a3, a2, a1]; omega, ?_, ?_⟩
      · intro i hi
        have hil : i < prev.size := by omega
        rw [getD_push_lt' _ _ _ (by simp [a5, a4, a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a4, a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a1]; omega),
            getD_push_lt' _ _ _ hil]
        exact hin i hi
      · simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hidx : 2 * w + 1 + 6 * (k + 1) - 1 = a5.size := by simp [a5, a4, a3, a2, a1]; omega
        rw [hidx, getD_push_eq']
        show xor (a5.getD cW false) (a5.getD (b0 + 4) false) = _
        rw [ha5_cW, ha5_b4, hcval]
        rfl

private def gateWf (wire : Nat) (g : Gate) : Bool :=
  match g with
  | .and a b => decide (a < wire) && decide (b < wire)
  | .xor a b => decide (a < wire) && decide (b < wire)
  | .not a   => decide (a < wire)
  | .const0  => true
  | .const1  => true

private theorem absGtGates_wf_aux (w : Nat) :
    ∀ k, k ≤ w → ∀ idx, idx < (absGtGates w k).length →
      gateWf ((2 * w + 1) + idx) ((absGtGates w k)[idx]!) = true
  | 0, _, idx, hlt => by simp [absGtGates] at hlt
  | k + 1, hk, idx, hlt => by
      simp only [absGtGates] at hlt ⊢
      have hlen : (absGtGates w k).length = 6 * k := absGtGates_length w k
      by_cases hpre : idx < (absGtGates w k).length
      · have hget : (absGtGates w k ++
            [.xor k w, .not (w + 1 + k),
             .xor (2 * w + 1 + 6 * k) (if k = 0 then w else 2 * w + 1 + 6 * k - 1),
             .xor (2 * w + 1 + 6 * k + 1) (if k = 0 then w else 2 * w + 1 + 6 * k - 1),
             .and (2 * w + 1 + 6 * k + 2) (2 * w + 1 + 6 * k + 3),
             .xor (if k = 0 then w else 2 * w + 1 + 6 * k - 1) (2 * w + 1 + 6 * k + 4)])[idx]! =
            (absGtGates w k)[idx]! := by
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hpre]
        rw [hget]
        exact absGtGates_wf_aux w k (by omega) idx hpre
      · have hrem : idx - 6 * k < 6 := by simp [hlen] at hlt; omega
        have hget : (absGtGates w k ++
            [.xor k w, .not (w + 1 + k),
             .xor (2 * w + 1 + 6 * k) (if k = 0 then w else 2 * w + 1 + 6 * k - 1),
             .xor (2 * w + 1 + 6 * k + 1) (if k = 0 then w else 2 * w + 1 + 6 * k - 1),
             .and (2 * w + 1 + 6 * k + 2) (2 * w + 1 + 6 * k + 3),
             .xor (if k = 0 then w else 2 * w + 1 + 6 * k - 1) (2 * w + 1 + 6 * k + 4)])[idx]! =
            [.xor k w, .not (w + 1 + k),
             .xor (2 * w + 1 + 6 * k) (if k = 0 then w else 2 * w + 1 + 6 * k - 1),
             .xor (2 * w + 1 + 6 * k + 1) (if k = 0 then w else 2 * w + 1 + 6 * k - 1),
             .and (2 * w + 1 + 6 * k + 2) (2 * w + 1 + 6 * k + 3),
             .xor (if k = 0 then w else 2 * w + 1 + 6 * k - 1) (2 * w + 1 + 6 * k + 4)][idx - 6 * k]! := by
          have hge : (absGtGates w k).length ≤ idx := by omega
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hge, hlen]
        rw [hget]
        have hidx_eq : idx = 6 * k + (idx - 6 * k) := by omega
        match hr : idx - 6 * k with
        | 0 => simp [gateWf]; omega
        | 1 => simp [gateWf]; omega
        | 2 => cases k <;> simp [gateWf] <;> omega
        | 3 => cases k <;> simp [gateWf] <;> omega
        | 4 => simp [gateWf]; omega
        | 5 => cases k <;> simp [gateWf] <;> omega
        | _ + 6 => omega

theorem mkAbsGtRipple_props (w : Nat) (hw : 1 ≤ w) :
    (mkAbsGtRipple w).wellFormed = true ∧
    (mkAbsGtRipple w).andCount = w ∧
    (mkAbsGtRipple w).andDepth = w ∧
    ∀ t < 2 ^ (w + 1), ∀ p < 2 ^ w,
      (mkAbsGtRipple w).evalBit (t + p * 2 ^ (w + 1)) 0 = signedAbsGt w t p := by
  have hne : w ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Circuit.wellFormed mkAbsGtRipple
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.size_toArray,
               absGtGates_length, hne, ↓reduceIte, List.mem_singleton]
    constructor
    · intro idx hidx
      have hwf := absGtGates_wf_aux w w (Nat.le_refl w) idx (by rw [absGtGates_length]; exact hidx)
      have hget : (absGtGates w w).toArray[idx]! = (absGtGates w w)[idx]! := by
        simp [hidx, absGtGates_length]
      rw [hget]; exact hwf
    · intro o ho; subst ho; simp only [decide_eq_true_eq]; omega
  · unfold Circuit.andCount mkAbsGtRipple
    rw [← Array.foldl_toList, List.toList_toArray]
    exact absGtGates_andCount w w
  · unfold Circuit.andDepth mkAbsGtRipple
    simp only [hne, ↓reduceIte]
    rw [← Array.foldl_toList, List.toList_toArray]
    have ⟨_, _, hlast⟩ := absGt_depths_aux w w (Nat.le_refl w)
    simp only [hne, ↓reduceIte] at hlast
    change List.foldl (fun acc o => max acc (((absGtGates w w).toArray.foldl stepDepths (Array.replicate (2 * w + 1) 0)).getD o 0))
      0 [2 * w + 1 + 6 * w - 1] = w
    rw [← Array.foldl_toList, List.toList_toArray]
    simp only [List.foldl_cons, List.foldl_nil, hlast]
    omega
  · intro t ht p hp
    unfold Circuit.evalBit mkAbsGtRipple
    simp only [hne, ↓reduceIte]
    have hout : (#[2 * w + 1 + 6 * w - 1]).getD 0 0 = 2 * w + 1 + 6 * w - 1 := rfl
    rw [hout]
    have hev : (mkAbsGtRipple w).evalWires (t + p * 2 ^ (w + 1)) =
        (absGtGates w w).foldl stepBools
          (Array.ofFn (n := 2 * w + 1) (fun i => Nat.testBit (t + p * 2 ^ (w + 1)) i.val)) := by
      unfold Circuit.evalWires mkAbsGtRipple
      rw [← Array.foldl_toList, List.toList_toArray]
      rfl
    change ((mkAbsGtRipple w).evalWires (t + p * 2 ^ (w + 1))).getD (2 * w + 1 + 6 * w - 1) false = _
    rw [hev]
    have ⟨_, _, hlast⟩ := absGt_eval_aux w (t + p * 2 ^ (w + 1)) w (Nat.le_refl w)
    simp only [hne, ↓reduceIte] at hlast
    rw [hlast, signedAbsGt_iff_carry w t p ht hp]
    let s := t / 2 ^ w
    let u := (t % 2 ^ w) ^^^ (if s == 1 then 2 ^ w - 1 else 0)
    have ⟨_, hult, hsle⟩ := signedAbs_eq_u_add_s w t ht
    have hnp : (2 ^ w - 1) ^^^ p < 2 ^ w := by rw [mask_xor_eq_sub w p hp]; omega
    have hcin : Nat.testBit (t + p * 2 ^ (w + 1)) w = (s == 1) := by
      rw [testBit_pack_lo ht (by omega), Nat.testBit_eq_decide_div_mod_eq]
      cases hd : t / 2 ^ w with
      | zero => simp [s, hd]
      | succ n => have : n = 0 := by omega
                  subst this; simp [s, hd]
    rw [carryRipple_congr _ (Nat.testBit u) _ (Nat.testBit ((2 ^ w - 1) ^^^ p)) (Nat.testBit (t + p * 2 ^ (w + 1)) w) w
      (fun i hi => by
        rw [testBit_pack_lo ht (by omega), testBit_pack_lo ht (by omega)]
        exact (testBit_uA ht hi).symm)
      (fun i hi => by
        rw [testBit_pack_hi ht, testBit_not_p hi])]
    rw [hcin, carryRipple_eq_decide u ((2 ^ w - 1) ^^^ p) (s == 1) w]
    rw [Nat.mod_eq_of_lt hult, Nat.mod_eq_of_lt hnp]
    have hs_if : (if (s == 1) = true then 1 else 0) = s := by
      cases hd : t / 2 ^ w with
      | zero => simp [s, hd]
      | succ n => have : n = 0 := by omega
                  subst this; simp [s, hd]
    rw [hs_if]

/-! Constructive `mkCmpTourRipple w` properties -/

private theorem cmpTour_depths_aux (w : Nat) :
    ∀ k, k ≤ w →
      let arr := (cmpTourGates w k).foldl stepDepths (Array.replicate (2 * w + 2) 0)
      arr.size = (2 * w + 2) + 7 * k ∧
      (∀ i < 2 * w + 2, arr.getD i 0 = 0) ∧
      (if k = 0 then arr.getD w 0 = 0 else arr.getD ((2 * w + 2) + 7 * k - 1) 0 = k)
  | 0, _ => by
      refine ⟨by simp [cmpTourGates], ?_, ?_⟩
      · intro i hi; simp only [cmpTourGates, List.foldl_nil]; unfold Array.getD; simp [hi]
      · simp only [cmpTourGates, List.foldl_nil, ↓reduceIte]; unfold Array.getD; simp [show w < 2 * w + 2 by omega]
  | k + 1, hk => by
      have ⟨hsz, hin, hc⟩ := cmpTour_depths_aux w k (by omega)
      let prev := (cmpTourGates w k).foldl stepDepths (Array.replicate (2 * w + 2) 0)
      let cW := if k = 0 then w else (2 * w + 2) + 7 * k - 1
      let b0 := (2 * w + 2) + 7 * k
      have hb0 : b0 = prev.size := hsz.symm
      have hcval : prev.getD cW 0 = k := by
        cases k with
        | zero => simpa [prev, cW] using hc
        | succ k' => simpa [prev, cW] using hc
      have hclt : cW < prev.size := by dsimp only [cW, prev]; rw [hsz]; cases k <;> simp <;> omega
      simp only [cmpTourGates, List.foldl_append, List.foldl_cons, List.foldl_nil, stepDepths]
      change let a1 := prev.push (max (prev.getD k 0) (prev.getD w 0))
             let a2 := a1.push (max (a1.getD (w + 1 + k) 0) (a1.getD (2 * w + 1) 0))
             let a3 := a2.push (a2.getD (b0 + 1) 0)
             let a4 := a3.push (max (a3.getD b0 0) (a3.getD cW 0))
             let a5 := a4.push (max (a4.getD (b0 + 2) 0) (a4.getD cW 0))
             let a6 := a5.push (max (a5.getD (b0 + 3) 0) (a5.getD (b0 + 4) 0) + 1)
             let a7 := a6.push (max (a6.getD cW 0) (a6.getD (b0 + 5) 0))
             a7.size = 2 * w + 2 + 7 * (k + 1) ∧
             (∀ i < 2 * w + 2, a7.getD i 0 = 0) ∧
             (if k + 1 = 0 then a7.getD w 0 = 0 else a7.getD (2 * w + 2 + 7 * (k + 1) - 1) 0 = k + 1)
      intro a1 a2 a3 a4 a5 a6 a7
      have h3 : w + 1 + k < prev.size := by omega
      have h4 : 2 * w + 1 < prev.size := by omega
      have ha1_v : max (prev.getD k 0) (prev.getD w 0) = 0 := by rw [hin k (by omega), hin w (by omega)]; rfl
      have ha2_v : max (a1.getD (w + 1 + k) 0) (a1.getD (2 * w + 1) 0) = 0 := by
        rw [getD_push_lt' _ _ _ h3, getD_push_lt' _ _ _ h4, hin (w + 1 + k) (by omega), hin (2 * w + 1) (by omega)]; rfl
      have ha3_v : a2.getD (b0 + 1) 0 = 0 := by
        rw [show b0 + 1 = a1.size by simp [a1, hb0]]
        exact (getD_push_eq' a1 _ 0).trans ha2_v
      have ha3_b0 : a3.getD b0 0 = 0 := by
        rw [getD_push_lt' _ _ _ (by simp [a2, a1, hb0]; omega),
            getD_push_lt' _ _ _ (by simp [a1, hb0]), hb0, getD_push_eq', ha1_v]
      have ha3_cW : a3.getD cW 0 = k := by
        rw [getD_push_lt' _ _ _ (by simp [a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a1]; omega), getD_push_lt' _ _ _ hclt, hcval]
      have ha4_v : max (a3.getD b0 0) (a3.getD cW 0) = k := by rw [ha3_b0, ha3_cW]; omega
      have ha4_b2 : a4.getD (b0 + 2) 0 = 0 := by
        rw [getD_push_lt' _ _ _ (by simp [a3, a2, a1, hb0]),
            show b0 + 2 = a2.size by simp [a2, a1, hb0], getD_push_eq', ha3_v]
      have ha4_cW : a4.getD cW 0 = k := by
        rw [getD_push_lt' _ _ _ (by simp [a3, a2, a1]; omega), ha3_cW]
      have ha5_v : max (a4.getD (b0 + 2) 0) (a4.getD cW 0) = k := by rw [ha4_b2, ha4_cW]; omega
      have ha5_b3 : a5.getD (b0 + 3) 0 = k := by
        rw [getD_push_lt' _ _ _ (by simp [a4, a3, a2, a1, hb0]),
            show b0 + 3 = a3.size by simp [a3, a2, a1, hb0], getD_push_eq', ha4_v]
      have ha5_b4 : a5.getD (b0 + 4) 0 = k := by
        rw [show b0 + 4 = a4.size by simp [a4, a3, a2, a1, hb0], getD_push_eq', ha5_v]
      have ha6_v : max (a5.getD (b0 + 3) 0) (a5.getD (b0 + 4) 0) + 1 = k + 1 := by
        rw [ha5_b3, ha5_b4]; omega
      have ha6_cW : a6.getD cW 0 = k := by
        rw [getD_push_lt' _ _ _ (by simp [a5, a4, a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a4, a3, a2, a1]; omega), ha4_cW]
      have ha6_b5 : a6.getD (b0 + 5) 0 = k + 1 := by
        rw [show b0 + 5 = a5.size by simp [a5, a4, a3, a2, a1, hb0], getD_push_eq', ha6_v]
      have ha7_v : max (a6.getD cW 0) (a6.getD (b0 + 5) 0) = k + 1 := by
        rw [ha6_cW, ha6_b5]; omega
      refine ⟨by simp [a7, a6, a5, a4, a3, a2, a1]; omega, ?_, ?_⟩
      · intro i hi
        have hil : i < prev.size := by omega
        rw [getD_push_lt' _ _ _ (by simp [a6, a5, a4, a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a5, a4, a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a4, a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a1]; omega),
            getD_push_lt' _ _ _ hil]
        exact hin i hi
      · simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hidx : 2 * w + 2 + 7 * (k + 1) - 1 = a6.size := by simp [a6, a5, a4, a3, a2, a1]; omega
        rw [hidx, getD_push_eq', ha7_v]

private theorem cmpTour_eval_aux (w : Nat) (x : Nat) :
    ∀ k, k ≤ w →
      let arr := (cmpTourGates w k).foldl stepBools
        (Array.ofFn (n := 2 * w + 2) (fun i => Nat.testBit x i.val))
      arr.size = (2 * w + 2) + 7 * k ∧
      (∀ i < 2 * w + 2, arr.getD i false = Nat.testBit x i) ∧
      (if k = 0 then arr.getD w false = Nat.testBit x w
       else arr.getD ((2 * w + 2) + 7 * k - 1) false =
         carryRipple (fun i => xor (Nat.testBit x i) (Nat.testBit x w))
                     (fun i => !(xor (Nat.testBit x (w + 1 + i)) (Nat.testBit x (2 * w + 1))))
                     (Nat.testBit x w) k)
  | 0, _ => by
      refine ⟨by simp [cmpTourGates], ?_, ?_⟩
      · intro i hi
        simp only [cmpTourGates, List.foldl_nil]
        unfold Array.getD
        have hs : i < (Array.ofFn (n := 2 * w + 2) (fun j => Nat.testBit x j.val)).size := by simpa using hi
        simp only [hs, dite_true]
        exact Array.getElem_ofFn hs
      · simp only [cmpTourGates, List.foldl_nil, ↓reduceIte]
        unfold Array.getD
        have hs : w < (Array.ofFn (n := 2 * w + 2) (fun j => Nat.testBit x j.val)).size := by simp; omega
        simp only [hs, dite_true]
        exact Array.getElem_ofFn hs
  | k + 1, hk => by
      have ⟨hsz, hin, hc⟩ := cmpTour_eval_aux w x k (by omega)
      let prev := (cmpTourGates w k).foldl stepBools
        (Array.ofFn (n := 2 * w + 2) (fun i => Nat.testBit x i.val))
      let cW := if k = 0 then w else (2 * w + 2) + 7 * k - 1
      let b0 := (2 * w + 2) + 7 * k
      have hb0 : b0 = prev.size := hsz.symm
      have hcval : prev.getD cW false =
          carryRipple (fun i => xor (Nat.testBit x i) (Nat.testBit x w))
                      (fun i => !(xor (Nat.testBit x (w + 1 + i)) (Nat.testBit x (2 * w + 1))))
                      (Nat.testBit x w) k := by
        cases k with
        | zero => simpa [prev, cW, carryRipple] using hc
        | succ k' => simpa [prev, cW] using hc
      have hclt : cW < prev.size := by dsimp only [cW, prev]; rw [hsz]; cases k <;> simp <;> omega
      simp only [cmpTourGates, List.foldl_append, List.foldl_cons, List.foldl_nil, stepBools]
      change let a1 := prev.push (xor (prev.getD k false) (prev.getD w false))
             let a2 := a1.push (xor (a1.getD (w + 1 + k) false) (a1.getD (2 * w + 1) false))
             let a3 := a2.push (!(a2.getD (b0 + 1) false))
             let a4 := a3.push (xor (a3.getD b0 false) (a3.getD cW false))
             let a5 := a4.push (xor (a4.getD (b0 + 2) false) (a4.getD cW false))
             let a6 := a5.push (a5.getD (b0 + 3) false && a5.getD (b0 + 4) false)
             let a7 := a6.push (xor (a6.getD cW false) (a6.getD (b0 + 5) false))
             a7.size = 2 * w + 2 + 7 * (k + 1) ∧
             (∀ i < 2 * w + 2, a7.getD i false = Nat.testBit x i) ∧
             (if k + 1 = 0 then a7.getD w false = Nat.testBit x w
              else a7.getD (2 * w + 2 + 7 * (k + 1) - 1) false =
                carryRipple (fun i => xor (Nat.testBit x i) (Nat.testBit x w))
                            (fun i => !(xor (Nat.testBit x (w + 1 + i)) (Nat.testBit x (2 * w + 1))))
                            (Nat.testBit x w) (k + 1))
      intro a1 a2 a3 a4 a5 a6 a7
      have h3 : w + 1 + k < prev.size := by omega
      have h4 : 2 * w + 1 < prev.size := by omega
      have ha1_v : xor (prev.getD k false) (prev.getD w false) = xor (Nat.testBit x k) (Nat.testBit x w) := by
        rw [hin k (by omega), hin w (by omega)]
      have ha2_v : xor (a1.getD (w + 1 + k) false) (a1.getD (2 * w + 1) false) =
          xor (Nat.testBit x (w + 1 + k)) (Nat.testBit x (2 * w + 1)) := by
        rw [getD_push_lt' _ _ _ h3, getD_push_lt' _ _ _ h4, hin (w + 1 + k) (by omega), hin (2 * w + 1) (by omega)]
      have ha3_v : (!(a2.getD (b0 + 1) false)) = (!(xor (Nat.testBit x (w + 1 + k)) (Nat.testBit x (2 * w + 1)))) := by
        rw [show b0 + 1 = a1.size by simp [a1, hb0], getD_push_eq']
        exact congrArg (!·) ha2_v
      have ha3_b0 : a3.getD b0 false = xor (Nat.testBit x k) (Nat.testBit x w) := by
        rw [getD_push_lt' _ _ _ (by simp [a2, a1, hb0]; omega),
            getD_push_lt' _ _ _ (by simp [a1, hb0]), hb0, getD_push_eq', ha1_v]
      have ha3_cW : a3.getD cW false = prev.getD cW false := by
        rw [getD_push_lt' _ _ _ (by simp [a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a1]; omega), getD_push_lt' _ _ _ hclt]
      have ha4_b2 : a4.getD (b0 + 2) false = (!(xor (Nat.testBit x (w + 1 + k)) (Nat.testBit x (2 * w + 1)))) := by
        rw [getD_push_lt' _ _ _ (by simp [a3, a2, a1, hb0]),
            show b0 + 2 = a2.size by simp [a2, a1, hb0], getD_push_eq']
        exact ha3_v
      have ha4_cW : a4.getD cW false = prev.getD cW false := by
        rw [getD_push_lt' _ _ _ (by simp [a3, a2, a1]; omega), ha3_cW]
      have ha5_b3 : a5.getD (b0 + 3) false =
          xor (xor (Nat.testBit x k) (Nat.testBit x w)) (prev.getD cW false) := by
        rw [getD_push_lt' _ _ _ (by simp [a4, a3, a2, a1, hb0]),
            show b0 + 3 = a3.size by simp [a3, a2, a1, hb0], getD_push_eq']
        show xor (a3.getD b0 false) (a3.getD cW false) = _
        rw [ha3_b0, ha3_cW]
      have ha5_b4 : a5.getD (b0 + 4) false =
          xor (!(xor (Nat.testBit x (w + 1 + k)) (Nat.testBit x (2 * w + 1)))) (prev.getD cW false) := by
        rw [show b0 + 4 = a4.size by simp [a4, a3, a2, a1, hb0], getD_push_eq']
        show xor (a4.getD (b0 + 2) false) (a4.getD cW false) = _
        rw [ha4_b2, ha4_cW]
      have ha6_cW : a6.getD cW false = prev.getD cW false := by
        rw [getD_push_lt' _ _ _ (by simp [a5, a4, a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a4, a3, a2, a1]; omega), ha4_cW]
      have ha6_b5 : a6.getD (b0 + 5) false =
          ((xor (xor (Nat.testBit x k) (Nat.testBit x w)) (prev.getD cW false)) &&
           (xor (!(xor (Nat.testBit x (w + 1 + k)) (Nat.testBit x (2 * w + 1)))) (prev.getD cW false))) := by
        rw [show b0 + 5 = a5.size by simp [a5, a4, a3, a2, a1, hb0], getD_push_eq']
        show (a5.getD (b0 + 3) false && a5.getD (b0 + 4) false) = _
        rw [ha5_b3, ha5_b4]
      refine ⟨by simp [a7, a6, a5, a4, a3, a2, a1]; omega, ?_, ?_⟩
      · intro i hi
        have hil : i < prev.size := by omega
        rw [getD_push_lt' _ _ _ (by simp [a6, a5, a4, a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a5, a4, a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a4, a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a3, a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a2, a1]; omega),
            getD_push_lt' _ _ _ (by simp [a1]; omega),
            getD_push_lt' _ _ _ hil]
        exact hin i hi
      · simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hidx : 2 * w + 2 + 7 * (k + 1) - 1 = a6.size := by simp [a6, a5, a4, a3, a2, a1]; omega
        rw [hidx, getD_push_eq']
        show xor (a6.getD cW false) (a6.getD (b0 + 5) false) = _
        rw [ha6_cW, ha6_b5, hcval]
        rfl

private theorem cmpTourGates_wf_aux (w : Nat) :
    ∀ k, k ≤ w → ∀ idx, idx < (cmpTourGates w k).length →
      gateWf ((2 * w + 2) + idx) ((cmpTourGates w k)[idx]!) = true
  | 0, _, idx, hlt => by simp [cmpTourGates] at hlt
  | k + 1, hk, idx, hlt => by
      simp only [cmpTourGates] at hlt ⊢
      have hlen : (cmpTourGates w k).length = 7 * k := cmpTourGates_length w k
      by_cases hpre : idx < (cmpTourGates w k).length
      · have hget : (cmpTourGates w k ++
            [.xor k w, .xor (w + 1 + k) (2 * w + 1), .not (2 * w + 2 + 7 * k + 1),
             .xor (2 * w + 2 + 7 * k) (if k = 0 then w else 2 * w + 2 + 7 * k - 1),
             .xor (2 * w + 2 + 7 * k + 2) (if k = 0 then w else 2 * w + 2 + 7 * k - 1),
             .and (2 * w + 2 + 7 * k + 3) (2 * w + 2 + 7 * k + 4),
             .xor (if k = 0 then w else 2 * w + 2 + 7 * k - 1) (2 * w + 2 + 7 * k + 5)])[idx]! =
            (cmpTourGates w k)[idx]! := by
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hpre]
        rw [hget]
        exact cmpTourGates_wf_aux w k (by omega) idx hpre
      · have hrem : idx - 7 * k < 7 := by simp [hlen] at hlt; omega
        have hget : (cmpTourGates w k ++
            [.xor k w, .xor (w + 1 + k) (2 * w + 1), .not (2 * w + 2 + 7 * k + 1),
             .xor (2 * w + 2 + 7 * k) (if k = 0 then w else 2 * w + 2 + 7 * k - 1),
             .xor (2 * w + 2 + 7 * k + 2) (if k = 0 then w else 2 * w + 2 + 7 * k - 1),
             .and (2 * w + 2 + 7 * k + 3) (2 * w + 2 + 7 * k + 4),
             .xor (if k = 0 then w else 2 * w + 2 + 7 * k - 1) (2 * w + 2 + 7 * k + 5)])[idx]! =
            [.xor k w, .xor (w + 1 + k) (2 * w + 1), .not (2 * w + 2 + 7 * k + 1),
             .xor (2 * w + 2 + 7 * k) (if k = 0 then w else 2 * w + 2 + 7 * k - 1),
             .xor (2 * w + 2 + 7 * k + 2) (if k = 0 then w else 2 * w + 2 + 7 * k - 1),
             .and (2 * w + 2 + 7 * k + 3) (2 * w + 2 + 7 * k + 4),
             .xor (if k = 0 then w else 2 * w + 2 + 7 * k - 1) (2 * w + 2 + 7 * k + 5)][idx - 7 * k]! := by
          have hge : (cmpTourGates w k).length ≤ idx := by omega
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hge, hlen]
        rw [hget]
        have hidx_eq : idx = 7 * k + (idx - 7 * k) := by omega
        match hr : idx - 7 * k with
        | 0 => simp [gateWf]; omega
        | 1 => simp [gateWf]; omega
        | 2 => simp [gateWf]; omega
        | 3 => cases k <;> simp [gateWf] <;> omega
        | 4 => cases k <;> simp [gateWf] <;> omega
        | 5 => simp [gateWf]; omega
        | 6 => cases k <;> simp [gateWf] <;> omega
        | _ + 7 => omega

theorem mkCmpTourRipple_props (w : Nat) (hw : 1 ≤ w) :
    (mkCmpTourRipple w).wellFormed = true ∧
    (mkCmpTourRipple w).andCount = w ∧
    (mkCmpTourRipple w).andDepth = w ∧
    ∀ a < 2 ^ (w + 1), ∀ b < 2 ^ (w + 1),
      (mkCmpTourRipple w).evalBit (a + b * 2 ^ (w + 1)) 0 = signedAbsCmpTour w a b := by
  have hne : w ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Circuit.wellFormed mkCmpTourRipple
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.size_toArray,
               cmpTourGates_length, hne, ↓reduceIte, List.mem_singleton]
    constructor
    · intro idx hidx
      have hwf := cmpTourGates_wf_aux w w (Nat.le_refl w) idx (by rw [cmpTourGates_length]; exact hidx)
      have hget : (cmpTourGates w w).toArray[idx]! = (cmpTourGates w w)[idx]! := by
        simp [hidx, cmpTourGates_length]
      rw [hget]; exact hwf
    · intro o ho; subst ho; simp only [decide_eq_true_eq]; omega
  · unfold Circuit.andCount mkCmpTourRipple
    rw [← Array.foldl_toList, List.toList_toArray]
    exact cmpTourGates_andCount w w
  · unfold Circuit.andDepth mkCmpTourRipple
    simp only [hne, ↓reduceIte]
    rw [← Array.foldl_toList, List.toList_toArray]
    have ⟨_, _, hlast⟩ := cmpTour_depths_aux w w (Nat.le_refl w)
    simp only [hne, ↓reduceIte] at hlast
    change List.foldl (fun acc o => max acc (((cmpTourGates w w).toArray.foldl stepDepths (Array.replicate (2 * w + 2) 0)).getD o 0))
      0 [2 * w + 2 + 7 * w - 1] = w
    rw [← Array.foldl_toList, List.toList_toArray]
    simp only [List.foldl_cons, List.foldl_nil, hlast]
    omega
  · intro a ha b hb
    unfold Circuit.evalBit mkCmpTourRipple
    simp only [hne, ↓reduceIte]
    have hout : (#[2 * w + 2 + 7 * w - 1]).getD 0 0 = 2 * w + 2 + 7 * w - 1 := rfl
    rw [hout]
    have hev : (mkCmpTourRipple w).evalWires (a + b * 2 ^ (w + 1)) =
        (cmpTourGates w w).foldl stepBools
          (Array.ofFn (n := 2 * w + 2) (fun i => Nat.testBit (a + b * 2 ^ (w + 1)) i.val)) := by
      unfold Circuit.evalWires mkCmpTourRipple
      rw [← Array.foldl_toList, List.toList_toArray]
      rfl
    change ((mkCmpTourRipple w).evalWires (a + b * 2 ^ (w + 1))).getD (2 * w + 2 + 7 * w - 1) false = _
    rw [hev]
    have ⟨_, _, hlast⟩ := cmpTour_eval_aux w (a + b * 2 ^ (w + 1)) w (Nat.le_refl w)
    simp only [hne, ↓reduceIte] at hlast
    rw [hlast]
    unfold signedAbsCmpTour
    dsimp only
    let sA := a / 2 ^ w
    let uA := (a % 2 ^ w) ^^^ (if sA == 1 then 2 ^ w - 1 else 0)
    let uB := (b % 2 ^ w) ^^^ (if b / 2 ^ w == 1 then 2 ^ w - 1 else 0)
    have ⟨_, huAlt, hsAle⟩ := signedAbs_eq_u_add_s w a ha
    have ⟨_, huBlt, _⟩ := signedAbs_eq_u_add_s w b hb
    have hnuB : (2 ^ w - 1) ^^^ uB < 2 ^ w := by rw [mask_xor_eq_sub w uB huBlt]; omega
    have hcin : Nat.testBit (a + b * 2 ^ (w + 1)) w = (sA == 1) := by
      rw [testBit_pack_lo ha (by omega), Nat.testBit_eq_decide_div_mod_eq]
      cases hd : a / 2 ^ w with
      | zero => simp [sA, hd]
      | succ n => have : n = 0 := by omega
                  subst this; simp [sA, hd]
    rw [carryRipple_congr _ (Nat.testBit uA) _ (Nat.testBit ((2 ^ w - 1) ^^^ uB)) (Nat.testBit (a + b * 2 ^ (w + 1)) w) w
      (fun i hi => by
        rw [testBit_pack_lo ha (by omega), testBit_pack_lo ha (by omega)]
        exact (testBit_uA ha hi).symm)
      (fun i hi => by
        have hw2 : 2 * w + 1 = (w + 1) + w := by omega
        rw [hw2, testBit_pack_hi ha, testBit_pack_hi ha]
        exact (testBit_not_uB hb hi).symm)]
    rw [hcin, carryRipple_eq_decide uA ((2 ^ w - 1) ^^^ uB) (sA == 1) w]
    rw [Nat.mod_eq_of_lt huAlt, Nat.mod_eq_of_lt hnuB]
    have hs_if : (if (sA == 1) = true then 1 else 0) = sA := by
      cases hd : a / 2 ^ w with
      | zero => simp [sA, hd]
      | succ n => have : n = 0 := by omega
                  subst this; simp [sA, hd]
    rw [hs_if]

theorem signed_abs_gt_exact_mc : Thm_signed_abs_gt_exact_mc :=
  fun w hw => ⟨⟨mkAbsGtRipple w, mkAbsGtRipple_props w hw⟩, signed_abs_gt_lower_bound w hw⟩

theorem signed_abs_cmp_tour_exact_mc : Thm_signed_abs_cmp_tour_exact_mc :=
  fun w hw => ⟨⟨mkCmpTourRipple w, mkCmpTourRipple_props w hw⟩, signed_abs_cmp_tour_lower_bound w hw⟩

/-! ### 6. O(1)-Per-Gate Opaque Wire Evaluator for Instant Concrete Circuit Proofs -/

theorem hqc128_cmp_tour_and9_wf : Thm_hqc128_cmp_tour_and9_wf := by decide
theorem hqc128_cmp_tour_ad4_wf : Thm_hqc128_cmp_tour_ad4_wf := by decide
theorem hqc192_cmp_tour_and10_wf : Thm_hqc192_cmp_tour_and10_wf := by decide
theorem hqc192_cmp_tour_ad4_wf : Thm_hqc192_cmp_tour_ad4_wf := by decide

private theorem evalNat_single_out (c : Circuit) (o : Nat) (ho : c.outputs = #[o]) (x : Nat) :
    (c.evalNat x == 1) = c.evalBit x 0 := by
  unfold Circuit.evalNat Circuit.evalBit
  rw [ho]
  simp only [List.size_toArray, List.length_singleton, List.range_succ, List.range_zero,
             List.nil_append, List.foldl_cons, List.foldl_nil]
  have hget : (#[o]).getD 0 0 = o := rfl
  rw [hget]
  cases (c.evalWires x).getD o false <;> rfl

private theorem foldl_stepBools_size (gs : List Gate) :
    ∀ (arr : Array Bool), (gs.foldl stepBools arr).size = arr.size + gs.length := by
  induction gs with
  | nil => intro arr; simp
  | cons g rest ih =>
      intro arr
      simp only [List.foldl_cons, List.length_cons, ih, stepBools, Array.size_push]
      omega

private theorem foldl_stepBools_lt (gs : List Gate) :
    ∀ (arr : Array Bool) (i : Nat), i < arr.size →
      (gs.foldl stepBools arr).getD i false = arr.getD i false := by
  induction gs with
  | nil => intro arr i _; rfl
  | cons g rest ih =>
      intro arr i hi
      simp only [List.foldl_cons]
      have h1 : i < (stepBools arr g).size := by simp [stepBools]; omega
      rw [ih (stepBools arr g) i h1]
      exact getD_push_lt' arr _ false hi

theorem evalWires_in (c : Circuit) (x i : Nat) (hi : i < c.nIn) :
    (c.evalWires x).getD i false = Nat.testBit x i := by
  have hfold : c.evalWires x =
      c.gates.toList.foldl stepBools (Array.ofFn (n := c.nIn) (fun j => Nat.testBit x j.val)) := by
    unfold Circuit.evalWires; rw [← Array.foldl_toList]; rfl
  rw [hfold]
  have hsz : i < (Array.ofFn (n := c.nIn) (fun j => Nat.testBit x j.val)).size := by simpa using hi
  rw [foldl_stepBools_lt _ _ i hsz]
  unfold Array.getD
  simp only [hsz, dite_true]
  exact Array.getElem_ofFn hsz

private theorem evalWires_gate_general (c : Circuit) (x idx : Nat) (hidx : idx < c.gates.size) :
    let w := c.nIn + idx
    let arr := c.evalWires x
    match c.gates[idx]! with
    | .and a b => a < w → b < w → arr.getD w false = (arr.getD a false && arr.getD b false)
    | .xor a b => a < w → b < w → arr.getD w false = xor (arr.getD a false) (arr.getD b false)
    | .not a   => a < w → arr.getD w false = !(arr.getD a false)
    | .const0  => arr.getD w false = false
    | .const1  => arr.getD w false = true := by
  let init := Array.ofFn (n := c.nIn) (fun j => Nat.testBit x j.val)
  have hinit_sz : init.size = c.nIn := by simp [init]
  have hsplit : c.gates.toList = c.gates.toList.take idx ++ [c.gates[idx]!] ++ c.gates.toList.drop (idx + 1) := by
    have hlt : idx < c.gates.toList.length := by simpa using hidx
    have hget : c.gates.toList[idx] = c.gates[idx]! := by simp [hidx]
    rw [← hget]
    have h1 := List.take_append_drop idx c.gates.toList
    have h2 : c.gates.toList.drop idx = c.gates.toList[idx] :: c.gates.toList.drop (idx + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [h2] at h1
    simpa [List.append_assoc] using h1.symm
  have hpre_len : (c.gates.toList.take idx).length = idx := by
    rw [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hidx)
  let preArr := (c.gates.toList.take idx).foldl stepBools init
  have hpre_sz : preArr.size = c.nIn + idx := by
    simp only [preArr, foldl_stepBools_size, hinit_sz, hpre_len]
  have hev : c.evalWires x =
      (c.gates.toList.drop (idx + 1)).foldl stepBools (stepBools preArr (c.gates[idx]!)) := by
    have hfold : c.evalWires x = c.gates.toList.foldl stepBools init := by
      unfold Circuit.evalWires; rw [← Array.foldl_toList]; rfl
    rw [hfold]
    conv => lhs; rw [hsplit]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, preArr]
  have hwire_eq : ∀ k < c.nIn + idx, (c.evalWires x).getD k false = preArr.getD k false := by
    intro k hk
    rw [hev]
    have h1 : k < (stepBools preArr (c.gates[idx]!)).size := by simp [stepBools, hpre_sz]; omega
    rw [foldl_stepBools_lt _ _ k h1]
    exact getD_push_lt' preArr _ false (by omega)
  have hthis : (c.evalWires x).getD (c.nIn + idx) false =
      (stepBools preArr (c.gates[idx]!)).getD preArr.size false := by
    rw [hev, ← hpre_sz]
    have h1 : preArr.size < (stepBools preArr (c.gates[idx]!)).size := by simp [stepBools]
    exact foldl_stepBools_lt _ _ preArr.size h1
  dsimp only
  cases hg : c.gates[idx]! with
  | and a b =>
      intro ha hb
      rw [hthis, hg]; simp only [stepBools]; rw [getD_push_eq', hwire_eq a ha, hwire_eq b hb]
  | xor a b =>
      intro ha hb
      rw [hthis, hg]; simp only [stepBools]; rw [getD_push_eq', hwire_eq a ha, hwire_eq b hb]
  | not a =>
      intro ha
      rw [hthis, hg]; simp only [stepBools]; rw [getD_push_eq', hwire_eq a ha]
  | const0 =>
      rw [hthis, hg]; simp only [stepBools]; rw [getD_push_eq']
  | const1 =>
      rw [hthis, hg]; simp only [stepBools]; rw [getD_push_eq']

theorem evalWires_and {c : Circuit} {x idx a b : Nat}
    (hg : c.gates[idx]? = some (.and a b)) (ha : a < c.nIn + idx) (hb : b < c.nIn + idx) :
    (c.evalWires x).getD (c.nIn + idx) false =
    ((c.evalWires x).getD a false && (c.evalWires x).getD b false) := by
  have hidx : idx < c.gates.size := by
    by_cases h : idx < c.gates.size
    · exact h
    · rw [Array.getElem?_eq_none (by omega)] at hg; cases hg
  have hget : c.gates[idx]! = .and a b := by
    simp only [hidx, getElem!_pos]
    have h2 : c.gates[idx]? = some c.gates[idx] := Array.getElem?_eq_getElem hidx
    rw [h2] at hg; injection hg
  have hgen := evalWires_gate_general c x idx hidx
  dsimp only at hgen
  rw [hget] at hgen
  exact hgen ha hb

theorem evalWires_xor {c : Circuit} {x idx a b : Nat}
    (hg : c.gates[idx]? = some (.xor a b)) (ha : a < c.nIn + idx) (hb : b < c.nIn + idx) :
    (c.evalWires x).getD (c.nIn + idx) false =
    xor ((c.evalWires x).getD a false) ((c.evalWires x).getD b false) := by
  have hidx : idx < c.gates.size := by
    by_cases h : idx < c.gates.size
    · exact h
    · rw [Array.getElem?_eq_none (by omega)] at hg; cases hg
  have hget : c.gates[idx]! = .xor a b := by
    simp only [hidx, getElem!_pos]
    have h2 : c.gates[idx]? = some c.gates[idx] := Array.getElem?_eq_getElem hidx
    rw [h2] at hg; injection hg
  have hgen := evalWires_gate_general c x idx hidx
  dsimp only at hgen
  rw [hget] at hgen
  exact hgen ha hb

theorem evalWires_not {c : Circuit} {x idx a : Nat}
    (hg : c.gates[idx]? = some (.not a)) (ha : a < c.nIn + idx) :
    (c.evalWires x).getD (c.nIn + idx) false = !((c.evalWires x).getD a false) := by
  have hidx : idx < c.gates.size := by
    by_cases h : idx < c.gates.size
    · exact h
    · rw [Array.getElem?_eq_none (by omega)] at hg; cases hg
  have hget : c.gates[idx]! = .not a := by
    simp only [hidx, getElem!_pos]
    have h2 : c.gates[idx]? = some c.gates[idx] := Array.getElem?_eq_getElem hidx
    rw [h2] at hg; injection hg
  have hgen := evalWires_gate_general c x idx hidx
  dsimp only at hgen
  rw [hget] at hgen
  exact hgen ha

private theorem carryRipple_cmpTour_spec (w a b : Nat)
    (ha : a < 2 ^ (w + 1)) (hb : b < 2 ^ (w + 1)) :
    carryRipple
      (fun i => xor (Nat.testBit a i) (Nat.testBit a w))
      (fun i => !(xor (Nat.testBit b i) (Nat.testBit b w)))
      (Nat.testBit a w) w = signedAbsCmpTour w a b := by
  unfold signedAbsCmpTour
  dsimp only
  let sA := a / 2 ^ w
  let uA := (a % 2 ^ w) ^^^ (if sA == 1 then 2 ^ w - 1 else 0)
  let uB := (b % 2 ^ w) ^^^ (if b / 2 ^ w == 1 then 2 ^ w - 1 else 0)
  have ⟨_, huAlt, hsAle⟩ := signedAbs_eq_u_add_s w a ha
  have ⟨_, huBlt, _⟩ := signedAbs_eq_u_add_s w b hb
  have hnuB : (2 ^ w - 1) ^^^ uB < 2 ^ w := by rw [mask_xor_eq_sub w uB huBlt]; omega
  have hcin : Nat.testBit a w = (sA == 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    cases hd : a / 2 ^ w with
    | zero => simp [sA, hd]
    | succ n => have : n = 0 := by omega
                subst this; simp [sA, hd]
  rw [carryRipple_congr _ (Nat.testBit uA) _ (Nat.testBit ((2 ^ w - 1) ^^^ uB)) (Nat.testBit a w) w
    (fun i hi => (testBit_uA ha hi).symm)
    (fun i hi => (testBit_not_uB hb hi).symm)]
  rw [hcin, carryRipple_eq_decide uA ((2 ^ w - 1) ^^^ uB) (sA == 1) w]
  rw [Nat.mod_eq_of_lt huAlt, Nat.mod_eq_of_lt hnuB]
  have hs_if : (if (sA == 1) = true then 1 else 0) = sA := by
    cases hd : a / 2 ^ w with
    | zero => simp [sA, hd]
    | succ n => have : n = 0 := by omega
                subst this; simp [sA, hd]
  rw [hs_if]

/-! Fast GP-associativity laws: collapse ANY balanced prefix tree to `carryRipple` in O(w) steps! -/

private theorem maj3_bit0_sym (a0 b0 sa sb : Bool) :
    xor sa (a0 && xor sa (!(xor b0 sb))) = maj3 (xor a0 sa) (!(xor b0 sb)) sa := by
  cases a0 <;> cases b0 <;> cases sa <;> cases sb <;> rfl

private theorem gp_assoc (gh ph gl pl c : Bool) :
    xor (xor gh (ph && gl)) ((ph && pl) && c) = xor gh (ph && (xor gl (pl && c))) := by
  cases gh <;> cases ph <;> cases gl <;> cases pl <;> cases c <;> rfl

private def IsGP (g p : Bool) (f : Bool → Bool) : Prop :=
  ∀ c : Bool, xor g (p && c) = f c

private theorem isGP_bit (u v : Bool) : IsGP (u && v) (xor u v) (maj3 u v) := by
  intro c; cases u <;> cases v <;> cases c <;> rfl

private theorem isGP_comb {gh ph gl pl : Bool} {fh fl : Bool → Bool}
    (hh : IsGP gh ph fh) (hl : IsGP gl pl fl) :
    IsGP (xor gh (ph && gl)) (ph && pl) (fun c => fh (fl c)) := by
  intro c; rw [gp_assoc, hl c, hh (fl c)]

private theorem isGP_comb_lr {gh ph gl pl : Bool} {fh fl : Bool → Bool}
    (hh : IsGP gh ph fh) (hl : IsGP gl pl fl) :
    IsGP (xor gh (gl && ph)) (pl && ph) (fun c => fh (fl c)) := by
  rw [Bool.and_comm gl ph, Bool.and_comm pl ph]; exact isGP_comb hh hl

private theorem isGP_apply_comm {g p c : Bool} {f : Bool → Bool}
    (h : IsGP g p f) : xor g (c && p) = f c := by
  rw [Bool.and_comm c p]; exact h c

private theorem eval_hqc128_and9_core (x : Nat) :
    (hqc128CmpTourAnd9.evalWires x).getD 80 false =
    carryRipple (fun i => xor (Nat.testBit x i) (Nat.testBit x 9))
                (fun i => !(xor (Nat.testBit x (10 + i)) (Nat.testBit x 19)))
                (Nat.testBit x 9) 9 := by
  let w := fun k => (hqc128CmpTourAnd9.evalWires x).getD k false
  let b := fun k => Nat.testBit x k
  let uA := fun i => xor (b i) (b 9)
  let nuB := fun i => !(xor (b (10 + i)) (b 19))
  have hin : ∀ k < 20, w k = b k := fun k hk => evalWires_in hqc128CmpTourAnd9 x k hk
  have hX : ∀ idx a b, hqc128CmpTourAnd9.gates[idx]? = some (.xor a b) → a < 20 + idx → b < 20 + idx → w (20 + idx) = xor (w a) (w b) :=
    fun _ _ _ hg ha hb => evalWires_xor (c := hqc128CmpTourAnd9) (x := x) hg ha hb
  have hA : ∀ idx a b, hqc128CmpTourAnd9.gates[idx]? = some (.and a b) → a < 20 + idx → b < 20 + idx → w (20 + idx) = (w a && w b) :=
    fun _ _ _ hg ha hb => evalWires_and (c := hqc128CmpTourAnd9) (x := x) hg ha hb
  have hN : ∀ idx a, hqc128CmpTourAnd9.gates[idx]? = some (.not a) → a < 20 + idx → w (20 + idx) = !(w a) :=
    fun _ _ hg ha => evalWires_not (c := hqc128CmpTourAnd9) (x := x) hg ha
  have hw20 : w 20 = uA 1 := by rw [hX 0 1 9 rfl (by decide) (by decide), hin 1 (by decide), hin 9 (by decide)]
  have hw21 : w 21 = uA 2 := by rw [hX 1 2 9 rfl (by decide) (by decide), hin 2 (by decide), hin 9 (by decide)]
  have hw22 : w 22 = uA 3 := by rw [hX 2 3 9 rfl (by decide) (by decide), hin 3 (by decide), hin 9 (by decide)]
  have hw23 : w 23 = uA 4 := by rw [hX 3 4 9 rfl (by decide) (by decide), hin 4 (by decide), hin 9 (by decide)]
  have hw24 : w 24 = uA 5 := by rw [hX 4 5 9 rfl (by decide) (by decide), hin 5 (by decide), hin 9 (by decide)]
  have hw25 : w 25 = uA 6 := by rw [hX 5 6 9 rfl (by decide) (by decide), hin 6 (by decide), hin 9 (by decide)]
  have hw26 : w 26 = uA 7 := by rw [hX 6 7 9 rfl (by decide) (by decide), hin 7 (by decide), hin 9 (by decide)]
  have hw27 : w 27 = uA 8 := by rw [hX 7 8 9 rfl (by decide) (by decide), hin 8 (by decide), hin 9 (by decide)]
  have hw29 : w 29 = nuB 0 := by rw [hN 9 28 rfl (by decide), hX 8 10 19 rfl (by decide) (by decide), hin 10 (by decide), hin 19 (by decide)]
  have hw31 : w 31 = nuB 1 := by rw [hN 11 30 rfl (by decide), hX 10 11 19 rfl (by decide) (by decide), hin 11 (by decide), hin 19 (by decide)]
  have hw33 : w 33 = nuB 2 := by rw [hN 13 32 rfl (by decide), hX 12 12 19 rfl (by decide) (by decide), hin 12 (by decide), hin 19 (by decide)]
  have hw35 : w 35 = nuB 3 := by rw [hN 15 34 rfl (by decide), hX 14 13 19 rfl (by decide) (by decide), hin 13 (by decide), hin 19 (by decide)]
  have hw37 : w 37 = nuB 4 := by rw [hN 17 36 rfl (by decide), hX 16 14 19 rfl (by decide) (by decide), hin 14 (by decide), hin 19 (by decide)]
  have hw39 : w 39 = nuB 5 := by rw [hN 19 38 rfl (by decide), hX 18 15 19 rfl (by decide) (by decide), hin 15 (by decide), hin 19 (by decide)]
  have hw41 : w 41 = nuB 6 := by rw [hN 21 40 rfl (by decide), hX 20 16 19 rfl (by decide) (by decide), hin 16 (by decide), hin 19 (by decide)]
  have hw43 : w 43 = nuB 7 := by rw [hN 23 42 rfl (by decide), hX 22 17 19 rfl (by decide) (by decide), hin 17 (by decide), hin 19 (by decide)]
  have hw45 : w 45 = nuB 8 := by rw [hN 25 44 rfl (by decide), hX 24 18 19 rfl (by decide) (by decide), hin 18 (by decide), hin 19 (by decide)]
  have hc1 : w 48 = carryRipple uA nuB (b 9) 1 := by
    rw [hX 28 9 47 rfl (by decide) (by decide), hA 27 0 46 rfl (by decide) (by decide), hX 26 9 29 rfl (by decide) (by decide), hin 0 (by decide), hin 9 (by decide), hw29]
    exact maj3_bit0_sym (b 0) (b 10) (b 9) (b 19)
  have hc2 : w 52 = carryRipple uA nuB (b 9) 2 := by
    rw [hX 32 48 51 rfl (by decide) (by decide), hA 31 49 50 rfl (by decide) (by decide), hX 29 20 48 rfl (by decide) (by decide), hX 30 31 48 rfl (by decide) (by decide), hw20, hw31, hc1]; rfl
  have hc3 : w 56 = carryRipple uA nuB (b 9) 3 := by
    rw [hX 36 52 55 rfl (by decide) (by decide), hA 35 53 54 rfl (by decide) (by decide), hX 33 21 52 rfl (by decide) (by decide), hX 34 33 52 rfl (by decide) (by decide), hw21, hw33, hc2]; rfl
  have hc4 : w 60 = carryRipple uA nuB (b 9) 4 := by
    rw [hX 40 56 59 rfl (by decide) (by decide), hA 39 57 58 rfl (by decide) (by decide), hX 37 22 56 rfl (by decide) (by decide), hX 38 35 56 rfl (by decide) (by decide), hw22, hw35, hc3]; rfl
  have hc5 : w 64 = carryRipple uA nuB (b 9) 5 := by
    rw [hX 44 60 63 rfl (by decide) (by decide), hA 43 61 62 rfl (by decide) (by decide), hX 41 23 60 rfl (by decide) (by decide), hX 42 37 60 rfl (by decide) (by decide), hw23, hw37, hc4]; rfl
  have hc6 : w 68 = carryRipple uA nuB (b 9) 6 := by
    rw [hX 48 64 67 rfl (by decide) (by decide), hA 47 65 66 rfl (by decide) (by decide), hX 45 24 64 rfl (by decide) (by decide), hX 46 39 64 rfl (by decide) (by decide), hw24, hw39, hc5]; rfl
  have hc7 : w 72 = carryRipple uA nuB (b 9) 7 := by
    rw [hX 52 68 71 rfl (by decide) (by decide), hA 51 69 70 rfl (by decide) (by decide), hX 49 25 68 rfl (by decide) (by decide), hX 50 41 68 rfl (by decide) (by decide), hw25, hw41, hc6]; rfl
  have hc8 : w 76 = carryRipple uA nuB (b 9) 8 := by
    rw [hX 56 72 75 rfl (by decide) (by decide), hA 55 73 74 rfl (by decide) (by decide), hX 53 26 72 rfl (by decide) (by decide), hX 54 43 72 rfl (by decide) (by decide), hw26, hw43, hc7]; rfl
  show w 80 = _
  rw [hX 60 76 79 rfl (by decide) (by decide), hA 59 77 78 rfl (by decide) (by decide), hX 57 27 76 rfl (by decide) (by decide), hX 58 45 76 rfl (by decide) (by decide), hw27, hw45, hc8]; rfl

theorem hqc128_cmp_tour_and9_exact : Thm_hqc128_cmp_tour_and9_exact := by
  intro a ha b hb
  rw [evalNat_single_out hqc128CmpTourAnd9 80 rfl]
  change (hqc128CmpTourAnd9.evalWires (a + 1024 * b)).getD 80 false = signedAbsCmpTour 9 a b
  rw [eval_hqc128_and9_core]
  have hsh : a + 1024 * b = a + b * 2 ^ 10 := by omega
  rw [hsh]
  rw [carryRipple_congr
        (fun i => xor (Nat.testBit (a + b * 2 ^ 10) i) (Nat.testBit (a + b * 2 ^ 10) 9))
        (fun i => xor (Nat.testBit a i) (Nat.testBit a 9))
        (fun i => !(xor (Nat.testBit (a + b * 2 ^ 10) (10 + i)) (Nat.testBit (a + b * 2 ^ 10) 19)))
        (fun i => !(xor (Nat.testBit b i) (Nat.testBit b 9)))
        (Nat.testBit (a + b * 2 ^ 10) 9) 9
        (fun i hi => by rw [testBit_pack_lo ha (by omega), testBit_pack_lo ha (by omega)])
        (fun i hi => by rw [testBit_pack_hi ha, show (19 : Nat) = 10 + 9 by omega, testBit_pack_hi ha])]
  rw [testBit_pack_lo ha (by omega)]
  exact carryRipple_cmpTour_spec 9 a b ha hb

private theorem eval_hqc128_ad4_core (x : Nat) :
    (hqc128CmpTourAd4.evalWires x).getD 85 false =
    carryRipple (fun i => xor (Nat.testBit x i) (Nat.testBit x 9))
                (fun i => !(xor (Nat.testBit x (10 + i)) (Nat.testBit x 19)))
                (Nat.testBit x 9) 9 := by
  let w := fun k => (hqc128CmpTourAd4.evalWires x).getD k false
  let b := fun k => Nat.testBit x k
  let uA := fun i => xor (b i) (b 9)
  let nuB := fun i => !(xor (b (10 + i)) (b 19))
  have hin : ∀ k < 20, w k = b k := fun k hk => evalWires_in hqc128CmpTourAd4 x k hk
  have hX : ∀ idx a b, hqc128CmpTourAd4.gates[idx]? = some (.xor a b) → a < 20 + idx → b < 20 + idx → w (20 + idx) = xor (w a) (w b) :=
    fun _ _ _ hg ha hb => evalWires_xor (c := hqc128CmpTourAd4) (x := x) hg ha hb
  have hA : ∀ idx a b, hqc128CmpTourAd4.gates[idx]? = some (.and a b) → a < 20 + idx → b < 20 + idx → w (20 + idx) = (w a && w b) :=
    fun _ _ _ hg ha hb => evalWires_and (c := hqc128CmpTourAd4) (x := x) hg ha hb
  have hN : ∀ idx a, hqc128CmpTourAd4.gates[idx]? = some (.not a) → a < 20 + idx → w (20 + idx) = !(w a) :=
    fun _ _ hg ha => evalWires_not (c := hqc128CmpTourAd4) (x := x) hg ha
  have hw20 : w 20 = uA 1 := by rw [hX 0 1 9 rfl (by decide) (by decide), hin 1 (by decide), hin 9 (by decide)]
  have hw21 : w 21 = uA 2 := by rw [hX 1 2 9 rfl (by decide) (by decide), hin 2 (by decide), hin 9 (by decide)]
  have hw22 : w 22 = uA 3 := by rw [hX 2 3 9 rfl (by decide) (by decide), hin 3 (by decide), hin 9 (by decide)]
  have hw23 : w 23 = uA 4 := by rw [hX 3 4 9 rfl (by decide) (by decide), hin 4 (by decide), hin 9 (by decide)]
  have hw24 : w 24 = uA 5 := by rw [hX 4 5 9 rfl (by decide) (by decide), hin 5 (by decide), hin 9 (by decide)]
  have hw25 : w 25 = uA 6 := by rw [hX 5 6 9 rfl (by decide) (by decide), hin 6 (by decide), hin 9 (by decide)]
  have hw26 : w 26 = uA 7 := by rw [hX 6 7 9 rfl (by decide) (by decide), hin 7 (by decide), hin 9 (by decide)]
  have hw27 : w 27 = uA 8 := by rw [hX 7 8 9 rfl (by decide) (by decide), hin 8 (by decide), hin 9 (by decide)]
  have hw29 : w 29 = nuB 0 := by rw [hN 9 28 rfl (by decide), hX 8 10 19 rfl (by decide) (by decide), hin 10 (by decide), hin 19 (by decide)]
  have hw31 : w 31 = nuB 1 := by rw [hN 11 30 rfl (by decide), hX 10 11 19 rfl (by decide) (by decide), hin 11 (by decide), hin 19 (by decide)]
  have hw33 : w 33 = nuB 2 := by rw [hN 13 32 rfl (by decide), hX 12 12 19 rfl (by decide) (by decide), hin 12 (by decide), hin 19 (by decide)]
  have hw35 : w 35 = nuB 3 := by rw [hN 15 34 rfl (by decide), hX 14 13 19 rfl (by decide) (by decide), hin 13 (by decide), hin 19 (by decide)]
  have hw37 : w 37 = nuB 4 := by rw [hN 17 36 rfl (by decide), hX 16 14 19 rfl (by decide) (by decide), hin 14 (by decide), hin 19 (by decide)]
  have hw39 : w 39 = nuB 5 := by rw [hN 19 38 rfl (by decide), hX 18 15 19 rfl (by decide) (by decide), hin 15 (by decide), hin 19 (by decide)]
  have hw41 : w 41 = nuB 6 := by rw [hN 21 40 rfl (by decide), hX 20 16 19 rfl (by decide) (by decide), hin 16 (by decide), hin 19 (by decide)]
  have hw43 : w 43 = nuB 7 := by rw [hN 23 42 rfl (by decide), hX 22 17 19 rfl (by decide) (by decide), hin 17 (by decide), hin 19 (by decide)]
  have hw45 : w 45 = nuB 8 := by rw [hN 25 44 rfl (by decide), hX 24 18 19 rfl (by decide) (by decide), hin 18 (by decide), hin 19 (by decide)]
  have hc1 : w 48 = carryRipple uA nuB (b 9) 1 := by
    rw [hX 28 9 47 rfl (by decide) (by decide), hA 27 0 46 rfl (by decide) (by decide), hX 26 9 29 rfl (by decide) (by decide), hin 0 (by decide), hin 9 (by decide), hw29]
    exact maj3_bit0_sym (b 0) (b 10) (b 9) (b 19)
  have hgp1 : IsGP (w 49) (w 50) (maj3 (uA 1) (nuB 1)) := by
    rw [hA 29 20 31 rfl (by decide) (by decide), hX 30 20 31 rfl (by decide) (by decide), hw20, hw31]; exact isGP_bit _ _
  have hgp2 : IsGP (w 51) (w 52) (maj3 (uA 2) (nuB 2)) := by
    rw [hA 31 21 33 rfl (by decide) (by decide), hX 32 21 33 rfl (by decide) (by decide), hw21, hw33]; exact isGP_bit _ _
  have hgp3 : IsGP (w 53) (w 54) (maj3 (uA 3) (nuB 3)) := by
    rw [hA 33 22 35 rfl (by decide) (by decide), hX 34 22 35 rfl (by decide) (by decide), hw22, hw35]; exact isGP_bit _ _
  have hgp4 : IsGP (w 55) (w 56) (maj3 (uA 4) (nuB 4)) := by
    rw [hA 35 23 37 rfl (by decide) (by decide), hX 36 23 37 rfl (by decide) (by decide), hw23, hw37]; exact isGP_bit _ _
  have hgp5 : IsGP (w 57) (w 58) (maj3 (uA 5) (nuB 5)) := by
    rw [hA 37 24 39 rfl (by decide) (by decide), hX 38 24 39 rfl (by decide) (by decide), hw24, hw39]; exact isGP_bit _ _
  have hgp6 : IsGP (w 59) (w 60) (maj3 (uA 6) (nuB 6)) := by
    rw [hA 39 25 41 rfl (by decide) (by decide), hX 40 25 41 rfl (by decide) (by decide), hw25, hw41]; exact isGP_bit _ _
  have hgp7 : IsGP (w 61) (w 62) (maj3 (uA 7) (nuB 7)) := by
    rw [hA 41 26 43 rfl (by decide) (by decide), hX 42 26 43 rfl (by decide) (by decide), hw26, hw43]; exact isGP_bit _ _
  have hgp8 : IsGP (w 63) (w 64) (maj3 (uA 8) (nuB 8)) := by
    rw [hA 43 27 45 rfl (by decide) (by decide), hX 44 27 45 rfl (by decide) (by decide), hw27, hw45]; exact isGP_bit _ _
  have hg10 : w 66 = carryRipple uA nuB (b 9) 2 := by
    rw [hX 46 49 65 rfl (by decide) (by decide), hA 45 48 50 rfl (by decide) (by decide), isGP_apply_comm hgp1, hc1]; rfl
  have hgp32 : IsGP (w 68) (w 69) (fun c => maj3 (uA 3) (nuB 3) (maj3 (uA 2) (nuB 2) c)) := by
    rw [hX 48 53 67 rfl (by decide) (by decide), hA 47 51 54 rfl (by decide) (by decide), hA 49 52 54 rfl (by decide) (by decide)]; exact isGP_comb_lr hgp3 hgp2
  have hg30 : w 71 = carryRipple uA nuB (b 9) 4 := by
    rw [hX 51 68 70 rfl (by decide) (by decide), hA 50 66 69 rfl (by decide) (by decide), isGP_apply_comm hgp32, hg10]; rfl
  have hgp87 : IsGP (w 73) (w 74) (fun c => maj3 (uA 8) (nuB 8) (maj3 (uA 7) (nuB 7) c)) := by
    rw [hX 53 63 72 rfl (by decide) (by decide), hA 52 61 64 rfl (by decide) (by decide), hA 54 62 64 rfl (by decide) (by decide)]; exact isGP_comb_lr hgp8 hgp7
  have hgp65 : IsGP (w 76) (w 77) (fun c => maj3 (uA 6) (nuB 6) (maj3 (uA 5) (nuB 5) c)) := by
    rw [hX 56 59 75 rfl (by decide) (by decide), hA 55 57 60 rfl (by decide) (by decide), hA 57 58 60 rfl (by decide) (by decide)]; exact isGP_comb_lr hgp6 hgp5
  have hgp85 : IsGP (w 79) (w 80) (fun c => maj3 (uA 8) (nuB 8) (maj3 (uA 7) (nuB 7) (maj3 (uA 6) (nuB 6) (maj3 (uA 5) (nuB 5) c)))) := by
    rw [hX 59 73 78 rfl (by decide) (by decide), hA 58 74 76 rfl (by decide) (by decide), hA 60 74 77 rfl (by decide) (by decide)]
    exact isGP_comb (fh := fun c => maj3 (uA 8) (nuB 8) (maj3 (uA 7) (nuB 7) c)) hgp87 hgp65
  have hgp84 : IsGP (w 82) (w 83) (fun c => maj3 (uA 8) (nuB 8) (maj3 (uA 7) (nuB 7) (maj3 (uA 6) (nuB 6) (maj3 (uA 5) (nuB 5) (maj3 (uA 4) (nuB 4) c))))) := by
    rw [hX 62 79 81 rfl (by decide) (by decide), hA 61 55 80 rfl (by decide) (by decide), hA 63 56 80 rfl (by decide) (by decide)]
    exact isGP_comb_lr (fh := fun c => maj3 (uA 8) (nuB 8) (maj3 (uA 7) (nuB 7) (maj3 (uA 6) (nuB 6) (maj3 (uA 5) (nuB 5) c)))) hgp85 hgp4
  show w 85 = _
  rw [hX 65 82 84 rfl (by decide) (by decide), hA 64 71 83 rfl (by decide) (by decide), isGP_apply_comm hgp84, hg30]; rfl

theorem hqc128_cmp_tour_ad4_exact : Thm_hqc128_cmp_tour_ad4_exact := by
  intro a ha b hb
  rw [evalNat_single_out hqc128CmpTourAd4 85 rfl]
  change (hqc128CmpTourAd4.evalWires (a + 1024 * b)).getD 85 false = signedAbsCmpTour 9 a b
  rw [eval_hqc128_ad4_core]
  have hsh : a + 1024 * b = a + b * 2 ^ 10 := by omega
  rw [hsh]
  rw [carryRipple_congr
        (fun i => xor (Nat.testBit (a + b * 2 ^ 10) i) (Nat.testBit (a + b * 2 ^ 10) 9))
        (fun i => xor (Nat.testBit a i) (Nat.testBit a 9))
        (fun i => !(xor (Nat.testBit (a + b * 2 ^ 10) (10 + i)) (Nat.testBit (a + b * 2 ^ 10) 19)))
        (fun i => !(xor (Nat.testBit b i) (Nat.testBit b 9)))
        (Nat.testBit (a + b * 2 ^ 10) 9) 9
        (fun i hi => by rw [testBit_pack_lo ha (by omega), testBit_pack_lo ha (by omega)])
        (fun i hi => by rw [testBit_pack_hi ha, show (19 : Nat) = 10 + 9 by omega, testBit_pack_hi ha])]
  rw [testBit_pack_lo ha (by omega)]
  exact carryRipple_cmpTour_spec 9 a b ha hb

private theorem eval_hqc192_and10_core (x : Nat) :
    (hqc192CmpTourAnd10.evalWires x).getD 89 false =
    carryRipple (fun i => xor (Nat.testBit x i) (Nat.testBit x 10))
                (fun i => !(xor (Nat.testBit x (11 + i)) (Nat.testBit x 21)))
                (Nat.testBit x 10) 10 := by
  let w := fun k => (hqc192CmpTourAnd10.evalWires x).getD k false
  let b := fun k => Nat.testBit x k
  let uA := fun i => xor (b i) (b 10)
  let nuB := fun i => !(xor (b (11 + i)) (b 21))
  have hin : ∀ k < 22, w k = b k := fun k hk => evalWires_in hqc192CmpTourAnd10 x k hk
  have hX : ∀ idx a b, hqc192CmpTourAnd10.gates[idx]? = some (.xor a b) → a < 22 + idx → b < 22 + idx → w (22 + idx) = xor (w a) (w b) :=
    fun _ _ _ hg ha hb => evalWires_xor (c := hqc192CmpTourAnd10) (x := x) hg ha hb
  have hA : ∀ idx a b, hqc192CmpTourAnd10.gates[idx]? = some (.and a b) → a < 22 + idx → b < 22 + idx → w (22 + idx) = (w a && w b) :=
    fun _ _ _ hg ha hb => evalWires_and (c := hqc192CmpTourAnd10) (x := x) hg ha hb
  have hN : ∀ idx a, hqc192CmpTourAnd10.gates[idx]? = some (.not a) → a < 22 + idx → w (22 + idx) = !(w a) :=
    fun _ _ hg ha => evalWires_not (c := hqc192CmpTourAnd10) (x := x) hg ha
  have hw22 : w 22 = uA 1 := by rw [hX 0 1 10 rfl (by decide) (by decide), hin 1 (by decide), hin 10 (by decide)]
  have hw23 : w 23 = uA 2 := by rw [hX 1 2 10 rfl (by decide) (by decide), hin 2 (by decide), hin 10 (by decide)]
  have hw24 : w 24 = uA 3 := by rw [hX 2 3 10 rfl (by decide) (by decide), hin 3 (by decide), hin 10 (by decide)]
  have hw25 : w 25 = uA 4 := by rw [hX 3 4 10 rfl (by decide) (by decide), hin 4 (by decide), hin 10 (by decide)]
  have hw26 : w 26 = uA 5 := by rw [hX 4 5 10 rfl (by decide) (by decide), hin 5 (by decide), hin 10 (by decide)]
  have hw27 : w 27 = uA 6 := by rw [hX 5 6 10 rfl (by decide) (by decide), hin 6 (by decide), hin 10 (by decide)]
  have hw28 : w 28 = uA 7 := by rw [hX 6 7 10 rfl (by decide) (by decide), hin 7 (by decide), hin 10 (by decide)]
  have hw29 : w 29 = uA 8 := by rw [hX 7 8 10 rfl (by decide) (by decide), hin 8 (by decide), hin 10 (by decide)]
  have hw30 : w 30 = uA 9 := by rw [hX 8 9 10 rfl (by decide) (by decide), hin 9 (by decide), hin 10 (by decide)]
  have hw32 : w 32 = nuB 0 := by rw [hN 10 31 rfl (by decide), hX 9 11 21 rfl (by decide) (by decide), hin 11 (by decide), hin 21 (by decide)]
  have hw34 : w 34 = nuB 1 := by rw [hN 12 33 rfl (by decide), hX 11 12 21 rfl (by decide) (by decide), hin 12 (by decide), hin 21 (by decide)]
  have hw36 : w 36 = nuB 2 := by rw [hN 14 35 rfl (by decide), hX 13 13 21 rfl (by decide) (by decide), hin 13 (by decide), hin 21 (by decide)]
  have hw38 : w 38 = nuB 3 := by rw [hN 16 37 rfl (by decide), hX 15 14 21 rfl (by decide) (by decide), hin 14 (by decide), hin 21 (by decide)]
  have hw40 : w 40 = nuB 4 := by rw [hN 18 39 rfl (by decide), hX 17 15 21 rfl (by decide) (by decide), hin 15 (by decide), hin 21 (by decide)]
  have hw42 : w 42 = nuB 5 := by rw [hN 20 41 rfl (by decide), hX 19 16 21 rfl (by decide) (by decide), hin 16 (by decide), hin 21 (by decide)]
  have hw44 : w 44 = nuB 6 := by rw [hN 22 43 rfl (by decide), hX 21 17 21 rfl (by decide) (by decide), hin 17 (by decide), hin 21 (by decide)]
  have hw46 : w 46 = nuB 7 := by rw [hN 24 45 rfl (by decide), hX 23 18 21 rfl (by decide) (by decide), hin 18 (by decide), hin 21 (by decide)]
  have hw48 : w 48 = nuB 8 := by rw [hN 26 47 rfl (by decide), hX 25 19 21 rfl (by decide) (by decide), hin 19 (by decide), hin 21 (by decide)]
  have hw50 : w 50 = nuB 9 := by rw [hN 28 49 rfl (by decide), hX 27 20 21 rfl (by decide) (by decide), hin 20 (by decide), hin 21 (by decide)]
  have hc1 : w 53 = carryRipple uA nuB (b 10) 1 := by
    rw [hX 31 10 52 rfl (by decide) (by decide), hA 30 0 51 rfl (by decide) (by decide), hX 29 10 32 rfl (by decide) (by decide), hin 0 (by decide), hin 10 (by decide), hw32]
    exact maj3_bit0_sym (b 0) (b 11) (b 10) (b 21)
  have hc2 : w 57 = carryRipple uA nuB (b 10) 2 := by
    rw [hX 35 53 56 rfl (by decide) (by decide), hA 34 54 55 rfl (by decide) (by decide), hX 32 22 53 rfl (by decide) (by decide), hX 33 34 53 rfl (by decide) (by decide), hw22, hw34, hc1]; rfl
  have hc3 : w 61 = carryRipple uA nuB (b 10) 3 := by
    rw [hX 39 57 60 rfl (by decide) (by decide), hA 38 58 59 rfl (by decide) (by decide), hX 36 23 57 rfl (by decide) (by decide), hX 37 36 57 rfl (by decide) (by decide), hw23, hw36, hc2]; rfl
  have hc4 : w 65 = carryRipple uA nuB (b 10) 4 := by
    rw [hX 43 61 64 rfl (by decide) (by decide), hA 42 62 63 rfl (by decide) (by decide), hX 40 24 61 rfl (by decide) (by decide), hX 41 38 61 rfl (by decide) (by decide), hw24, hw38, hc3]; rfl
  have hc5 : w 69 = carryRipple uA nuB (b 10) 5 := by
    rw [hX 47 65 68 rfl (by decide) (by decide), hA 46 66 67 rfl (by decide) (by decide), hX 44 25 65 rfl (by decide) (by decide), hX 45 40 65 rfl (by decide) (by decide), hw25, hw40, hc4]; rfl
  have hc6 : w 73 = carryRipple uA nuB (b 10) 6 := by
    rw [hX 51 69 72 rfl (by decide) (by decide), hA 50 70 71 rfl (by decide) (by decide), hX 48 26 69 rfl (by decide) (by decide), hX 49 42 69 rfl (by decide) (by decide), hw26, hw42, hc5]; rfl
  have hc7 : w 77 = carryRipple uA nuB (b 10) 7 := by
    rw [hX 55 73 76 rfl (by decide) (by decide), hA 54 74 75 rfl (by decide) (by decide), hX 52 27 73 rfl (by decide) (by decide), hX 53 44 73 rfl (by decide) (by decide), hw27, hw44, hc6]; rfl
  have hc8 : w 81 = carryRipple uA nuB (b 10) 8 := by
    rw [hX 59 77 80 rfl (by decide) (by decide), hA 58 78 79 rfl (by decide) (by decide), hX 56 28 77 rfl (by decide) (by decide), hX 57 46 77 rfl (by decide) (by decide), hw28, hw46, hc7]; rfl
  have hc9 : w 85 = carryRipple uA nuB (b 10) 9 := by
    rw [hX 63 81 84 rfl (by decide) (by decide), hA 62 82 83 rfl (by decide) (by decide), hX 60 29 81 rfl (by decide) (by decide), hX 61 48 81 rfl (by decide) (by decide), hw29, hw48, hc8]; rfl
  show w 89 = _
  rw [hX 67 85 88 rfl (by decide) (by decide), hA 66 86 87 rfl (by decide) (by decide), hX 64 30 85 rfl (by decide) (by decide), hX 65 50 85 rfl (by decide) (by decide), hw30, hw50, hc9]; rfl

theorem hqc192_cmp_tour_and10_exact : Thm_hqc192_cmp_tour_and10_exact := by
  intro a ha b hb
  rw [evalNat_single_out hqc192CmpTourAnd10 89 rfl]
  change (hqc192CmpTourAnd10.evalWires (a + 2048 * b)).getD 89 false = signedAbsCmpTour 10 a b
  rw [eval_hqc192_and10_core]
  have hsh : a + 2048 * b = a + b * 2 ^ 11 := by omega
  rw [hsh]
  rw [carryRipple_congr
        (fun i => xor (Nat.testBit (a + b * 2 ^ 11) i) (Nat.testBit (a + b * 2 ^ 11) 10))
        (fun i => xor (Nat.testBit a i) (Nat.testBit a 10))
        (fun i => !(xor (Nat.testBit (a + b * 2 ^ 11) (11 + i)) (Nat.testBit (a + b * 2 ^ 11) 21)))
        (fun i => !(xor (Nat.testBit b i) (Nat.testBit b 10)))
        (Nat.testBit (a + b * 2 ^ 11) 10) 10
        (fun i hi => by rw [testBit_pack_lo ha (by omega), testBit_pack_lo ha (by omega)])
        (fun i hi => by rw [testBit_pack_hi ha, show (21 : Nat) = 11 + 10 by omega, testBit_pack_hi ha])]
  rw [testBit_pack_lo ha (by omega)]
  exact carryRipple_cmpTour_spec 10 a b ha hb

private theorem eval_hqc192_ad4_core (x : Nat) :
    (hqc192CmpTourAd4.evalWires x).getD 95 false =
    carryRipple (fun i => xor (Nat.testBit x i) (Nat.testBit x 10))
                (fun i => !(xor (Nat.testBit x (11 + i)) (Nat.testBit x 21)))
                (Nat.testBit x 10) 10 := by
  let w := fun k => (hqc192CmpTourAd4.evalWires x).getD k false
  let b := fun k => Nat.testBit x k
  let uA := fun i => xor (b i) (b 10)
  let nuB := fun i => !(xor (b (11 + i)) (b 21))
  have hin : ∀ k < 22, w k = b k := fun k hk => evalWires_in hqc192CmpTourAd4 x k hk
  have hX : ∀ idx a b, hqc192CmpTourAd4.gates[idx]? = some (.xor a b) → a < 22 + idx → b < 22 + idx → w (22 + idx) = xor (w a) (w b) :=
    fun _ _ _ hg ha hb => evalWires_xor (c := hqc192CmpTourAd4) (x := x) hg ha hb
  have hA : ∀ idx a b, hqc192CmpTourAd4.gates[idx]? = some (.and a b) → a < 22 + idx → b < 22 + idx → w (22 + idx) = (w a && w b) :=
    fun _ _ _ hg ha hb => evalWires_and (c := hqc192CmpTourAd4) (x := x) hg ha hb
  have hN : ∀ idx a, hqc192CmpTourAd4.gates[idx]? = some (.not a) → a < 22 + idx → w (22 + idx) = !(w a) :=
    fun _ _ hg ha => evalWires_not (c := hqc192CmpTourAd4) (x := x) hg ha
  have hw22 : w 22 = uA 1 := by rw [hX 0 1 10 rfl (by decide) (by decide), hin 1 (by decide), hin 10 (by decide)]
  have hw23 : w 23 = uA 2 := by rw [hX 1 2 10 rfl (by decide) (by decide), hin 2 (by decide), hin 10 (by decide)]
  have hw24 : w 24 = uA 3 := by rw [hX 2 3 10 rfl (by decide) (by decide), hin 3 (by decide), hin 10 (by decide)]
  have hw25 : w 25 = uA 4 := by rw [hX 3 4 10 rfl (by decide) (by decide), hin 4 (by decide), hin 10 (by decide)]
  have hw26 : w 26 = uA 5 := by rw [hX 4 5 10 rfl (by decide) (by decide), hin 5 (by decide), hin 10 (by decide)]
  have hw27 : w 27 = uA 6 := by rw [hX 5 6 10 rfl (by decide) (by decide), hin 6 (by decide), hin 10 (by decide)]
  have hw28 : w 28 = uA 7 := by rw [hX 6 7 10 rfl (by decide) (by decide), hin 7 (by decide), hin 10 (by decide)]
  have hw29 : w 29 = uA 8 := by rw [hX 7 8 10 rfl (by decide) (by decide), hin 8 (by decide), hin 10 (by decide)]
  have hw30 : w 30 = uA 9 := by rw [hX 8 9 10 rfl (by decide) (by decide), hin 9 (by decide), hin 10 (by decide)]
  have hw32 : w 32 = nuB 0 := by rw [hN 10 31 rfl (by decide), hX 9 11 21 rfl (by decide) (by decide), hin 11 (by decide), hin 21 (by decide)]
  have hw34 : w 34 = nuB 1 := by rw [hN 12 33 rfl (by decide), hX 11 12 21 rfl (by decide) (by decide), hin 12 (by decide), hin 21 (by decide)]
  have hw36 : w 36 = nuB 2 := by rw [hN 14 35 rfl (by decide), hX 13 13 21 rfl (by decide) (by decide), hin 13 (by decide), hin 21 (by decide)]
  have hw38 : w 38 = nuB 3 := by rw [hN 16 37 rfl (by decide), hX 15 14 21 rfl (by decide) (by decide), hin 14 (by decide), hin 21 (by decide)]
  have hw40 : w 40 = nuB 4 := by rw [hN 18 39 rfl (by decide), hX 17 15 21 rfl (by decide) (by decide), hin 15 (by decide), hin 21 (by decide)]
  have hw42 : w 42 = nuB 5 := by rw [hN 20 41 rfl (by decide), hX 19 16 21 rfl (by decide) (by decide), hin 16 (by decide), hin 21 (by decide)]
  have hw44 : w 44 = nuB 6 := by rw [hN 22 43 rfl (by decide), hX 21 17 21 rfl (by decide) (by decide), hin 17 (by decide), hin 21 (by decide)]
  have hw46 : w 46 = nuB 7 := by rw [hN 24 45 rfl (by decide), hX 23 18 21 rfl (by decide) (by decide), hin 18 (by decide), hin 21 (by decide)]
  have hw48 : w 48 = nuB 8 := by rw [hN 26 47 rfl (by decide), hX 25 19 21 rfl (by decide) (by decide), hin 19 (by decide), hin 21 (by decide)]
  have hw50 : w 50 = nuB 9 := by rw [hN 28 49 rfl (by decide), hX 27 20 21 rfl (by decide) (by decide), hin 20 (by decide), hin 21 (by decide)]
  have hc1 : w 53 = carryRipple uA nuB (b 10) 1 := by
    rw [hX 31 10 52 rfl (by decide) (by decide), hA 30 0 51 rfl (by decide) (by decide), hX 29 10 32 rfl (by decide) (by decide), hin 0 (by decide), hin 10 (by decide), hw32]
    exact maj3_bit0_sym (b 0) (b 11) (b 10) (b 21)
  have hgp1 : IsGP (w 54) (w 55) (maj3 (uA 1) (nuB 1)) := by
    rw [hA 32 22 34 rfl (by decide) (by decide), hX 33 22 34 rfl (by decide) (by decide), hw22, hw34]; exact isGP_bit _ _
  have hgp2 : IsGP (w 56) (w 57) (maj3 (uA 2) (nuB 2)) := by
    rw [hA 34 23 36 rfl (by decide) (by decide), hX 35 23 36 rfl (by decide) (by decide), hw23, hw36]; exact isGP_bit _ _
  have hgp3 : IsGP (w 58) (w 59) (maj3 (uA 3) (nuB 3)) := by
    rw [hA 36 24 38 rfl (by decide) (by decide), hX 37 24 38 rfl (by decide) (by decide), hw24, hw38]; exact isGP_bit _ _
  have hgp4 : IsGP (w 60) (w 61) (maj3 (uA 4) (nuB 4)) := by
    rw [hA 38 25 40 rfl (by decide) (by decide), hX 39 25 40 rfl (by decide) (by decide), hw25, hw40]; exact isGP_bit _ _
  have hgp5 : IsGP (w 62) (w 63) (maj3 (uA 5) (nuB 5)) := by
    rw [hA 40 26 42 rfl (by decide) (by decide), hX 41 26 42 rfl (by decide) (by decide), hw26, hw42]; exact isGP_bit _ _
  have hgp6 : IsGP (w 64) (w 65) (maj3 (uA 6) (nuB 6)) := by
    rw [hA 42 27 44 rfl (by decide) (by decide), hX 43 27 44 rfl (by decide) (by decide), hw27, hw44]; exact isGP_bit _ _
  have hgp7 : IsGP (w 66) (w 67) (maj3 (uA 7) (nuB 7)) := by
    rw [hA 44 28 46 rfl (by decide) (by decide), hX 45 28 46 rfl (by decide) (by decide), hw28, hw46]; exact isGP_bit _ _
  have hgp8 : IsGP (w 68) (w 69) (maj3 (uA 8) (nuB 8)) := by
    rw [hA 46 29 48 rfl (by decide) (by decide), hX 47 29 48 rfl (by decide) (by decide), hw29, hw48]; exact isGP_bit _ _
  have hgp9 : IsGP (w 70) (w 71) (maj3 (uA 9) (nuB 9)) := by
    rw [hA 48 30 50 rfl (by decide) (by decide), hX 49 30 50 rfl (by decide) (by decide), hw30, hw50]; exact isGP_bit _ _
  have hg10 : w 73 = carryRipple uA nuB (b 10) 2 := by
    rw [hX 51 54 72 rfl (by decide) (by decide), hA 50 53 55 rfl (by decide) (by decide), isGP_apply_comm hgp1, hc1]; rfl
  have hgp32 : IsGP (w 75) (w 76) (fun c => maj3 (uA 3) (nuB 3) (maj3 (uA 2) (nuB 2) c)) := by
    rw [hX 53 58 74 rfl (by decide) (by decide), hA 52 56 59 rfl (by decide) (by decide), hA 54 57 59 rfl (by decide) (by decide)]; exact isGP_comb_lr hgp3 hgp2
  have hg30 : w 78 = carryRipple uA nuB (b 10) 4 := by
    rw [hX 56 75 77 rfl (by decide) (by decide), hA 55 73 76 rfl (by decide) (by decide), isGP_apply_comm hgp32, hg10]; rfl
  have hgp98 : IsGP (w 80) (w 81) (fun c => maj3 (uA 9) (nuB 9) (maj3 (uA 8) (nuB 8) c)) := by
    rw [hX 58 70 79 rfl (by decide) (by decide), hA 57 68 71 rfl (by decide) (by decide), hA 59 69 71 rfl (by decide) (by decide)]; exact isGP_comb_lr hgp9 hgp8
  have hgp76 : IsGP (w 83) (w 84) (fun c => maj3 (uA 7) (nuB 7) (maj3 (uA 6) (nuB 6) c)) := by
    rw [hX 61 66 82 rfl (by decide) (by decide), hA 60 64 67 rfl (by decide) (by decide), hA 62 65 67 rfl (by decide) (by decide)]; exact isGP_comb_lr hgp7 hgp6
  have hgp54 : IsGP (w 86) (w 87) (fun c => maj3 (uA 5) (nuB 5) (maj3 (uA 4) (nuB 4) c)) := by
    rw [hX 64 62 85 rfl (by decide) (by decide), hA 63 60 63 rfl (by decide) (by decide), hA 65 61 63 rfl (by decide) (by decide)]; exact isGP_comb_lr hgp5 hgp4
  have hgp96 : IsGP (w 89) (w 90) (fun c => maj3 (uA 9) (nuB 9) (maj3 (uA 8) (nuB 8) (maj3 (uA 7) (nuB 7) (maj3 (uA 6) (nuB 6) c)))) := by
    rw [hX 67 80 88 rfl (by decide) (by decide), hA 66 81 83 rfl (by decide) (by decide), hA 68 81 84 rfl (by decide) (by decide)]
    exact isGP_comb (fh := fun c => maj3 (uA 9) (nuB 9) (maj3 (uA 8) (nuB 8) c)) hgp98 hgp76
  have hgp94 : IsGP (w 92) (w 93) (fun c => maj3 (uA 9) (nuB 9) (maj3 (uA 8) (nuB 8) (maj3 (uA 7) (nuB 7) (maj3 (uA 6) (nuB 6) (maj3 (uA 5) (nuB 5) (maj3 (uA 4) (nuB 4) c)))))) := by
    rw [hX 70 89 91 rfl (by decide) (by decide), hA 69 86 90 rfl (by decide) (by decide), hA 71 87 90 rfl (by decide) (by decide)]
    exact isGP_comb_lr (fh := fun c => maj3 (uA 9) (nuB 9) (maj3 (uA 8) (nuB 8) (maj3 (uA 7) (nuB 7) (maj3 (uA 6) (nuB 6) c)))) hgp96 hgp54
  show w 95 = _
  rw [hX 73 92 94 rfl (by decide) (by decide), hA 72 78 93 rfl (by decide) (by decide), isGP_apply_comm hgp94, hg30]; rfl

theorem hqc192_cmp_tour_ad4_exact : Thm_hqc192_cmp_tour_ad4_exact := by
  intro a ha b hb
  rw [evalNat_single_out hqc192CmpTourAd4 95 rfl]
  change (hqc192CmpTourAd4.evalWires (a + 2048 * b)).getD 95 false = signedAbsCmpTour 10 a b
  rw [eval_hqc192_ad4_core]
  have hsh : a + 2048 * b = a + b * 2 ^ 11 := by omega
  rw [hsh]
  rw [carryRipple_congr
        (fun i => xor (Nat.testBit (a + b * 2 ^ 11) i) (Nat.testBit (a + b * 2 ^ 11) 10))
        (fun i => xor (Nat.testBit a i) (Nat.testBit a 10))
        (fun i => !(xor (Nat.testBit (a + b * 2 ^ 11) (11 + i)) (Nat.testBit (a + b * 2 ^ 11) 21)))
        (fun i => !(xor (Nat.testBit b i) (Nat.testBit b 10)))
        (Nat.testBit (a + b * 2 ^ 11) 10) 10
        (fun i hi => by rw [testBit_pack_lo ha (by omega), testBit_pack_lo ha (by omega)])
        (fun i hi => by rw [testBit_pack_hi ha, show (21 : Nat) = 11 + 10 by omega, testBit_pack_hi ha])]
  rw [testBit_pack_lo ha (by omega)]
  exact carryRipple_cmpTour_spec 10 a b ha hb

end PqcCircuits.Dichotomy
