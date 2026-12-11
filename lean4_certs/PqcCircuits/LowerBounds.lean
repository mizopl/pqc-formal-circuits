/-
  PqcCircuits/LowerBounds.lean — Pure-Kernel Machine-Checked Universal Lower-Bound Engine
  Proves (with 0 Mathlib, 0 sorryAx, 0 native_decide, 0 ofReduceBool, 0 custom axioms):
    1. Universal parity-to-complexity engine (for ALL n >= 2, ALL c : Circuit):
         xorRange (fun x => c.evalBit x 0) 0 n = true →
           n - 1 ≤ c.andCount ∧ n ≤ 2 ^ c.andDepth
       via Schnorr's multiplicative complexity degree bound (deg(wire) ≤ andCount + 1)
       and algebraic depth bound (deg(wire) ≤ 2^andDepth) on [0, 2^n).
    2. Corollary for NIST FIPS 203 ML-KEM Compress_1 (n = 11):
         ∀ c : Circuit, (∀ x < 3329, c.evalNat x = fips203Compress 1 x) →
           10 ≤ c.andCount ∧ 4 ≤ c.andDepth.
-/
import PqcCircuits.Statements

namespace PqcCircuits.LowerBounds

open PqcCircuits.Statements

/-! ### 1. Dyadic XOR-sum over [lo, lo + 2^k) and bit-independence cancellation -/

def xorRange (f : Nat → Bool) : Nat → Nat → Bool
  | lo, 0     => f lo
  | lo, k + 1 => xor (xorRange f lo k) (xorRange f (lo + (1 <<< k)) k)

theorem xorRange_xor (f g : Nat → Bool) :
    ∀ k lo, xorRange (fun x => xor (f x) (g x)) lo k = xor (xorRange f lo k) (xorRange g lo k)
  | 0, _ => rfl
  | k + 1, lo => by
      simp only [xorRange]
      rw [xorRange_xor f g k lo, xorRange_xor f g k (lo + (1 <<< k))]
      cases xorRange f lo k <;> cases xorRange g lo k <;>
        cases xorRange f (lo + (1 <<< k)) k <;> cases xorRange g (lo + (1 <<< k)) k <;> rfl

theorem xorRange_congr (f g : Nat → Bool) :
    ∀ k lo, (∀ x, lo ≤ x → x < lo + (1 <<< k) → f x = g x) → xorRange f lo k = xorRange g lo k
  | 0, lo, h => h lo (Nat.le_refl _) (by omega)
  | k + 1, lo, h => by
      have hpow : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two]
      simp only [xorRange]
      rw [xorRange_congr f g k lo (fun x h1 h2 => h x h1 (by omega)),
          xorRange_congr f g k (lo + (1 <<< k)) (fun x h1 h2 => h x (by omega) (by omega))]

theorem xorRange_shift (f : Nat → Bool) (c : Nat) :
    ∀ m lo, xorRange f (lo + c) m = xorRange (fun x => f (x + c)) lo m
  | 0, _ => rfl
  | m + 1, lo => by
      simp only [xorRange]
      rw [xorRange_shift f c m lo]
      have hcomm : lo + c + (1 <<< m) = lo + (1 <<< m) + c := Nat.add_right_comm lo c (1 <<< m)
      rw [hcomm, xorRange_shift f c m (lo + (1 <<< m))]

private theorem list_all_congr {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ a ∈ l, p a = q a) → l.all p = l.all q
  | [], _ => rfl
  | a :: rest, h => by
      simp only [List.all_cons]
      rw [h a List.mem_cons_self, list_all_congr rest (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem shiftLeft_one_eq_pow (k : Nat) : 1 <<< k = 2 ^ k := by
  simp [Nat.shiftLeft_eq]

private theorem testBit_add_pow_of_lt {i k : Nat} (hik : i < k) (m : Nat) :
    Nat.testBit (m + 2 ^ k) i = Nat.testBit m i := by
  have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hik)]
  have heven : 2 ^ (k - i) % 2 = 0 := by
    have hpos : 0 < k - i := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [ht, Nat.pow_succ]
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow]
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
  have hmod : (m / 2 ^ i + 2 ^ (k - i)) % 2 = (m / 2 ^ i) % 2 := by omega
  rw [hmod]

private theorem testBit_add_pow_of_gt {i k q r : Nat} (hki : k < i) (hr : r < 2 ^ k) :
    Nat.testBit (q * 2 ^ (k + 1) + r + 2 ^ k) i = Nat.testBit (q * 2 ^ (k + 1) + r) i := by
  have hlt1 : r < 2 ^ (k + 1) := by
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    omega
  have hlt2 : r + 2 ^ k < 2 ^ (k + 1) := by
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    omega
  have hpow : 2 ^ i = 2 ^ (i - (k + 1)) * 2 ^ (k + 1) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hdiv1 : (q * 2 ^ (k + 1) + r) / 2 ^ i = q / 2 ^ (i - (k + 1)) := by
    rw [hpow, Nat.mul_comm (2 ^ (i - (k + 1))) (2 ^ (k + 1)), ← Nat.div_div_eq_div_mul]
    rw [Nat.mul_comm q (2 ^ (k + 1)), Nat.mul_add_div (Nat.two_pow_pos (k + 1)),
        Nat.div_eq_of_lt hlt1, Nat.add_zero]
  have hdiv2 : (q * 2 ^ (k + 1) + r + 2 ^ k) / 2 ^ i = q / 2 ^ (i - (k + 1)) := by
    rw [Nat.add_assoc, hpow, Nat.mul_comm (2 ^ (i - (k + 1))) (2 ^ (k + 1)),
        ← Nat.div_div_eq_div_mul]
    rw [Nat.mul_comm q (2 ^ (k + 1)), Nat.mul_add_div (Nat.two_pow_pos (k + 1)),
        Nat.div_eq_of_lt hlt2, Nat.add_zero]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv1, hdiv2]

private theorem testBit_add_pow_ne {i k q r : Nat} (hne : i ≠ k) (hr : r < 2 ^ k) :
    Nat.testBit (q * 2 ^ (k + 1) + r + 2 ^ k) i = Nat.testBit (q * 2 ^ (k + 1) + r) i := by
  by_cases hlt : i < k
  · exact testBit_add_pow_of_lt hlt _
  · exact testBit_add_pow_of_gt (by omega) hr

theorem xorRange_monom_false (vars : List Nat) :
    ∀ k q j, j < k → j ∉ vars →
      xorRange (fun x => vars.all (fun i => Nat.testBit x i)) (q * 2 ^ k) k = false
  | 0, _, _, hj, _ => by omega
  | k + 1, q, j, hj, hnotmem => by
      simp only [xorRange, shiftLeft_one_eq_pow]
      by_cases hjk : j < k
      · have h1 : q * 2 ^ (k + 1) = (2 * q) * 2 ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
        have h2 : q * 2 ^ (k + 1) + 2 ^ k = (2 * q + 1) * 2 ^ k := by
          rw [h1, Nat.add_mul, Nat.one_mul]
        rw [h2, xorRange_monom_false vars k (2 * q + 1) j hjk hnotmem]
        rw [h1, xorRange_monom_false vars k (2 * q) j hjk hnotmem]
        rfl
      · have hjeq : j = k := by omega
        subst hjeq
        rw [xorRange_shift (fun x => vars.all (fun i => Nat.testBit x i)) (2 ^ j) j (q * 2 ^ (j + 1))]
        have heq :
            xorRange (fun x => vars.all (fun i => Nat.testBit (x + 2 ^ j) i)) (q * 2 ^ (j + 1)) j =
            xorRange (fun x => vars.all (fun i => Nat.testBit x i)) (q * 2 ^ (j + 1)) j := by
          apply xorRange_congr
          intro x hlo hhi
          rw [shiftLeft_one_eq_pow] at hhi
          have hx : x = q * 2 ^ (j + 1) + (x - q * 2 ^ (j + 1)) := by omega
          have hr : x - q * 2 ^ (j + 1) < 2 ^ j := by omega
          apply list_all_congr vars
          intro i hi
          have hne : i ≠ j := fun h => hnotmem (h ▸ hi)
          rw [hx]
          exact testBit_add_pow_ne hne hr
        rw [heq]
        cases xorRange (fun x => vars.all (fun i => Nat.testBit x i)) (q * 2 ^ (j + 1)) j <;> rfl

/-! ### 2. Pigeonhole missing variable & Parametric GF(2) Degree Predicate on [0, 2^n) -/

theorem exists_missing_lt : ∀ (n : Nat) (l : List Nat), l.length < n → ∃ j, j < n ∧ j ∉ l
  | 0, _, h => by omega
  | n + 1, l, h => by
      by_cases hmem : n ∈ l
      · have hpos : 0 < l.length := List.length_pos_of_mem hmem
        have hlen : (l.erase n).length < n := by
          have := List.length_erase_of_mem hmem
          omega
        obtain ⟨j, hjn, hjnot⟩ := exists_missing_lt n (l.erase n) hlen
        refine ⟨j, by omega, fun hj => hjnot ?_⟩
        exact (List.mem_erase_of_ne (by omega)).mpr hj
      · exact ⟨n, by omega, hmem⟩

/-- `HasDeg n d f` means `f` agrees on `[0, 2^n)` with a GF(2) polynomial of algebraic degree ≤ d. -/
inductive HasDeg (n : Nat) : Nat → (Nat → Bool) → Prop where
  | monom (vars : List Nat) (d : Nat) (hlen : vars.length ≤ d) :
      HasDeg n d (fun x => vars.all (fun i => Nat.testBit x i))
  | xor {d : Nat} {f g : Nat → Bool} :
      HasDeg n d f → HasDeg n d g → HasDeg n d (fun x => xor (f x) (g x))
  | congr {d : Nat} {f g : Nat → Bool} :
      (∀ x < 2 ^ n, f x = g x) → HasDeg n d f → HasDeg n d g

theorem HasDeg.mono {n d1 d2 : Nat} {f : Nat → Bool} (hle : d1 ≤ d2) (hf : HasDeg n d1 f) :
    HasDeg n d2 f := by
  induction hf generalizing d2 with
  | monom vars d hlen => exact .monom vars d2 (Nat.le_trans hlen hle)
  | xor _ _ ih1 ih2 => exact .xor (ih1 hle) (ih2 hle)
  | congr h _ ih => exact .congr h (ih hle)

theorem HasDeg.constTrue (n d : Nat) : HasDeg n d (fun _ => true) :=
  .monom [] d (Nat.zero_le d)

theorem HasDeg.constFalse (n d : Nat) : HasDeg n d (fun _ => false) :=
  .congr (fun _ _ => rfl) (.xor (.constTrue n d) (.constTrue n d))

theorem HasDeg.var (n i : Nat) : HasDeg n 1 (fun x => Nat.testBit x i) := by
  have h : HasDeg n 1 (fun x => [i].all (fun k => Nat.testBit x k)) :=
    .monom [i] 1 (Nat.le_refl 1)
  exact .congr (fun x _ => by simp) h

theorem HasDeg.not {n d : Nat} {f : Nat → Bool} (hf : HasDeg n d f) :
    HasDeg n d (fun x => !(f x)) :=
  .congr (fun x _ => by cases f x <;> rfl) (.xor hf (.constTrue n d))

theorem HasDeg.mul {n d1 d2 : Nat} {f g : Nat → Bool}
    (hf : HasDeg n d1 f) (hg : HasDeg n d2 g) :
    HasDeg n (d1 + d2) (fun x => f x && g x) := by
  induction hf with
  | monom v1 d1' hlen1 =>
      induction hg with
      | monom v2 d2' hlen2 =>
          have h : HasDeg n (d1' + d2') (fun x => (v1 ++ v2).all (fun i => Nat.testBit x i)) :=
            .monom (v1 ++ v2) (d1' + d2') (by simp; omega)
          exact .congr (fun x _ => by simp) h
      | @xor d2' g1 g2 _ _ ih1 ih2 =>
          exact .congr (fun x _ => by
            dsimp only
            cases v1.all (fun i => Nat.testBit x i) <;> cases g1 x <;> cases g2 x <;> rfl)
            (.xor ih1 ih2)
      | congr h _ ih =>
          exact .congr (fun x hx => by rw [h x hx]) ih
  | @xor d1' f1 f2 _ _ ih1 ih2 =>
      exact .congr (fun x _ => by
        dsimp only
        cases f1 x <;> cases f2 x <;> cases g x <;> rfl) (.xor ih1 ih2)
  | congr h _ ih =>
      exact .congr (fun x hx => by rw [h x hx]) ih

theorem HasDeg.xorRange_false {n d : Nat} {f : Nat → Bool}
    (hf : HasDeg n d f) (hd : d < n) : xorRange f 0 n = false := by
  induction hf with
  | monom vars _ hlen =>
      obtain ⟨j, hjlt, hjnot⟩ := exists_missing_lt n vars (by omega)
      have h0 : (0 : Nat) = 0 * 2 ^ n := by simp
      rw [h0]
      exact xorRange_monom_false vars n 0 j hjlt hjnot
  | xor _ _ ih1 ih2 =>
      rw [xorRange_xor, ih1 hd, ih2 hd]
      rfl
  | congr h _ ih =>
      rw [← xorRange_congr _ _ n 0 (fun x _ hx => h x (by simpa [shiftLeft_one_eq_pow] using hx))]
      exact ih hd

/-! ### 3. Wire-Function Semantics & Schnorr / Depth Inductions -/

def stepWireFns (arr : Array (Nat → Bool)) (g : Gate) : Array (Nat → Bool) :=
  let f : Nat → Bool := match g with
    | .and a b => fun x => arr.getD a (fun _ => false) x && arr.getD b (fun _ => false) x
    | .xor a b => fun x => xor (arr.getD a (fun _ => false) x) (arr.getD b (fun _ => false) x)
    | .not a   => fun x => !(arr.getD a (fun _ => false) x)
    | .const0  => fun _ => false
    | .const1  => fun _ => true
  arr.push f

def stepBools (arr : Array Bool) (g : Gate) : Array Bool :=
  let v := match g with
    | .and a b => arr.getD a false && arr.getD b false
    | .xor a b => xor (arr.getD a false) (arr.getD b false)
    | .not a   => !(arr.getD a false)
    | .const0  => false
    | .const1  => true
  arr.push v

def stepDepths (arr : Array Nat) (g : Gate) : Array Nat :=
  let d := match g with
    | .and a b => max (arr.getD a 0) (arr.getD b 0) + 1
    | .xor a b => max (arr.getD a 0) (arr.getD b 0)
    | .not a   => arr.getD a 0
    | .const0  => 0
    | .const1  => 0
  arr.push d

def initWireFns (nIn : Nat) : Array (Nat → Bool) :=
  Array.ofFn (n := nIn) (fun i x => Nat.testBit x i.val)

private theorem getD_push_gen {α : Type} (arr : Array α) (v d : α) (i : Nat) :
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

private theorem getD_ofFn_lt {α : Type} {n : Nat} (f : Fin n → α) (d : α) {k : Nat} (hk : k < n) :
    (Array.ofFn f).getD k d = f ⟨k, hk⟩ := by
  unfold Array.getD
  have hsz : k < (Array.ofFn f).size := by simpa using hk
  simp only [hsz, dite_true]
  exact Array.getElem_ofFn hsz

private theorem getD_ofFn_ge {α : Type} {n : Nat} (f : Fin n → α) (d : α) {k : Nat} (hk : ¬ k < n) :
    (Array.ofFn f).getD k d = d := by
  unfold Array.getD
  have hsz : ¬ k < (Array.ofFn f).size := by simpa using hk
  simp only [hsz, dite_false]

private theorem evalWireFns_eq_aux (gs : List Gate) (x : Nat) :
    ∀ (fArr : Array (Nat → Bool)) (bArr : Array Bool),
      fArr.size = bArr.size →
      (∀ i, fArr.getD i (fun _ => false) x = bArr.getD i false) →
      (gs.foldl stepWireFns fArr).size = (gs.foldl stepBools bArr).size ∧
      (∀ i, (gs.foldl stepWireFns fArr).getD i (fun _ => false) x =
            (gs.foldl stepBools bArr).getD i false) := by
  induction gs with
  | nil => intro fArr bArr hs h; exact ⟨hs, h⟩
  | cons g rest ih =>
      intro fArr bArr hs h
      simp only [List.foldl_cons]
      apply ih
      · simp [stepWireFns, stepBools, hs]
      · intro i
        simp only [stepWireFns, stepBools]
        rw [getD_push_gen, getD_push_gen, hs]
        by_cases h1 : i < bArr.size
        · simp only [h1, ite_true]; exact h i
        · simp only [h1, ite_false]
          by_cases h2 : i = bArr.size
          · simp only [h2, ite_true]
            cases g <;> simp [h]
          · simp only [h2, ite_false]

theorem evalWireFns_eq (c : Circuit) (x i : Nat) :
    (c.gates.toList.foldl stepWireFns (initWireFns c.nIn)).getD i (fun _ => false) x =
    (c.evalWires x).getD i false := by
  have hfold : c.evalWires x =
      c.gates.toList.foldl stepBools (Array.ofFn (n := c.nIn) (fun j => Nat.testBit x j.val)) := by
    unfold Circuit.evalWires
    rw [← Array.foldl_toList]
    rfl
  rw [hfold]
  refine (evalWireFns_eq_aux c.gates.toList x (initWireFns c.nIn) _ ?_ ?_).2 i
  · simp [initWireFns]
  · intro k
    unfold initWireFns
    by_cases hk : k < c.nIn
    · rw [getD_ofFn_lt _ _ hk, getD_ofFn_lt _ _ hk]
    · rw [getD_ofFn_ge _ _ hk, getD_ofFn_ge _ _ hk]

/-! ### 4. Depth Degree Bound: Every wire with AND-depth D has HasDeg n (2^D) -/

private theorem depth_deg_aux (n : Nat) (gs : List Gate) :
    ∀ (fArr : Array (Nat → Bool)) (dArr : Array Nat),
      fArr.size = dArr.size →
      (∀ i, HasDeg n (2 ^ (dArr.getD i 0)) (fArr.getD i (fun _ => false))) →
      (∀ i, HasDeg n (2 ^ ((gs.foldl stepDepths dArr).getD i 0))
                     ((gs.foldl stepWireFns fArr).getD i (fun _ => false))) := by
  induction gs with
  | nil => intro fArr dArr _ h; exact h
  | cons g rest ih =>
      intro fArr dArr hs h
      simp only [List.foldl_cons]
      apply ih
      · simp [stepWireFns, stepDepths, hs]
      · intro i
        simp only [stepWireFns, stepDepths]
        rw [getD_push_gen, getD_push_gen, hs]
        by_cases h1 : i < dArr.size
        · simp only [h1, ite_true]; exact h i
        · simp only [h1, ite_false]
          by_cases h2 : i = dArr.size
          · simp only [h2, ite_true]
            cases g with
            | and a b =>
                have ha := h a
                have hb := h b
                have hle : 2 ^ (dArr.getD a 0) + 2 ^ (dArr.getD b 0) ≤
                           2 ^ (max (dArr.getD a 0) (dArr.getD b 0) + 1) := by
                  have h1' : 2 ^ (dArr.getD a 0) ≤ 2 ^ max (dArr.getD a 0) (dArr.getD b 0) :=
                    Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
                  have h2' : 2 ^ (dArr.getD b 0) ≤ 2 ^ max (dArr.getD a 0) (dArr.getD b 0) :=
                    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
                  rw [Nat.pow_succ]
                  omega
                exact HasDeg.mono hle (HasDeg.mul ha hb)
            | xor a b =>
                have ha := HasDeg.mono
                  (Nat.pow_le_pow_right (by omega) (Nat.le_max_left (dArr.getD a 0) (dArr.getD b 0))) (h a)
                have hb := HasDeg.mono
                  (Nat.pow_le_pow_right (by omega) (Nat.le_max_right (dArr.getD a 0) (dArr.getD b 0))) (h b)
                exact HasDeg.xor ha hb
            | not a =>
                exact HasDeg.not (h a)
            | const0 =>
                exact HasDeg.constFalse n 1
            | const1 =>
                exact HasDeg.constTrue n 1
          · simp only [h2, ite_false]
            exact HasDeg.constFalse n 1

theorem wire_hasDeg_depth (n : Nat) (c : Circuit) (i : Nat) :
    HasDeg n (2 ^ ((c.gates.toList.foldl stepDepths (Array.replicate c.nIn 0)).getD i 0))
             ((c.gates.toList.foldl stepWireFns (initWireFns c.nIn)).getD i (fun _ => false)) := by
  apply depth_deg_aux n c.gates.toList (initWireFns c.nIn) (Array.replicate c.nIn 0)
  · simp [initWireFns]
  · intro k
    unfold initWireFns
    have hdk : (Array.replicate c.nIn 0).getD k 0 = 0 := by
      unfold Array.getD
      by_cases hk : k < c.nIn
      · simp [hk]
      · simp [hk]
    rw [hdk, Nat.pow_zero]
    by_cases hk : k < c.nIn
    · rw [getD_ofFn_lt _ _ hk]
      exact HasDeg.var n k
    · rw [getD_ofFn_ge _ _ hk]
      exact HasDeg.constFalse n 1

/-! ### 5. Schnorr Multiplicative Complexity Degree Bound: deg(wire) ≤ andCount + 1 -/

/-- `InAffSpan n gs f` means `f` is an XOR-combination of affine (deg ≤ 1) functions and gates in `gs`. -/
inductive InAffSpan (n : Nat) (gs : List (Nat → Bool)) : (Nat → Bool) → Prop where
  | base {f : Nat → Bool} : HasDeg n 1 f → InAffSpan n gs f
  | gate (k : Nat) (hk : k < gs.length) : InAffSpan n gs (gs.getD k (fun _ => false))
  | xor {f h : Nat → Bool} : InAffSpan n gs f → InAffSpan n gs h → InAffSpan n gs (fun x => xor (f x) (h x))
  | congr {f h : Nat → Bool} : (∀ x < 2 ^ n, f x = h x) → InAffSpan n gs f → InAffSpan n gs h

private theorem getD_append_lt {α : Type} (l1 l2 : List α) (d : α) {k : Nat} (hk : k < l1.length) :
    (l1 ++ l2).getD k d = l1.getD k d := by
  simp only [List.getD, List.getElem?_append_left hk]

private theorem getD_append_eq {α : Type} (l : List α) (v d : α) :
    (l ++ [v]).getD l.length d = v := by
  simp [List.getD]

theorem InAffSpan.weaken {n : Nat} {gs : List (Nat → Bool)} (gnew : Nat → Bool) {f : Nat → Bool}
    (hf : InAffSpan n gs f) : InAffSpan n (gs ++ [gnew]) f := by
  induction hf with
  | base h => exact .base h
  | gate k hk =>
      have hk' : k < (gs ++ [gnew]).length := by simp; omega
      have h := InAffSpan.gate (n := n) (gs := gs ++ [gnew]) k hk'
      rw [getD_append_lt gs [gnew] (fun _ => false) hk] at h
      exact h
  | xor _ _ ih1 ih2 => exact .xor ih1 ih2
  | congr h _ ih => exact .congr h ih

def prodIdx (gs : List (Nat → Bool)) (S : List Nat) (x : Nat) : Bool :=
  S.all (fun i => gs.getD i (fun _ => false) x)

def SchnorrProd (n : Nat) (gs : List (Nat → Bool)) : Prop :=
  ∀ S : List Nat, (∀ i ∈ S, i < gs.length) →
    HasDeg n (gs.length + S.length) (prodIdx gs S)

private theorem schnorr_mul_aff {n : Nat} {gs : List (Nat → Bool)} (hS : SchnorrProd n gs)
    {A B : Nat → Bool} (hA : InAffSpan n gs A) (hB : InAffSpan n gs B) :
    ∀ T : List Nat, (∀ i ∈ T, i < gs.length) →
      HasDeg n (gs.length + T.length + 2) (fun x => prodIdx gs T x && (A x && B x)) := by
  intro T hT
  induction hA with
  | @base LA hLA =>
      induction hB with
      | @base LB hLB =>
          have h1 : HasDeg n (gs.length + T.length + 1) (fun x => prodIdx gs T x && LA x) :=
            HasDeg.mul (hS T hT) hLA
          have h2 : HasDeg n (gs.length + T.length + 1 + 1)
              (fun x => (prodIdx gs T x && LA x) && LB x) :=
            HasDeg.mul h1 hLB
          exact HasDeg.congr (fun x _ => by
            cases prodIdx gs T x <;> cases LA x <;> cases LB x <;> rfl) h2
      | gate j hj =>
          have hTj : ∀ i ∈ (j :: T), i < gs.length := by
            intro i hi; rcases List.mem_cons.mp hi with rfl | hi'
            · exact hj
            · exact hT i hi'
          have hp := hS (j :: T) hTj
          have hmul := HasDeg.mul hp hLA
          have hdeg : gs.length + (j :: T).length + 1 = gs.length + T.length + 2 := by simp; omega
          rw [hdeg] at hmul
          exact HasDeg.congr (fun x _ => by
            simp only [prodIdx, List.all_cons]
            cases gs.getD j (fun _ => false) x <;> cases T.all (fun i => gs.getD i (fun _ => false) x) <;>
              cases LA x <;> rfl) hmul
      | @xor B1 B2 _ _ ih1 ih2 =>
          exact HasDeg.congr (fun x _ => by
            dsimp only
            cases prodIdx gs T x <;> cases LA x <;> cases B1 x <;> cases B2 x <;> rfl)
            (HasDeg.xor ih1 ih2)
      | congr h _ ih =>
          exact HasDeg.congr (fun x hx => by rw [h x hx]) ih
  | gate i hi =>
      induction hB with
      | @base LB hLB =>
          have hTi : ∀ k ∈ (i :: T), k < gs.length := by
            intro k hk; rcases List.mem_cons.mp hk with rfl | hk'
            · exact hi
            · exact hT k hk'
          have hp := hS (i :: T) hTi
          have hmul := HasDeg.mul hp hLB
          have hdeg : gs.length + (i :: T).length + 1 = gs.length + T.length + 2 := by simp; omega
          rw [hdeg] at hmul
          exact HasDeg.congr (fun x _ => by
            simp only [prodIdx, List.all_cons]
            cases gs.getD i (fun _ => false) x <;> cases T.all (fun k => gs.getD k (fun _ => false) x) <;>
              cases LB x <;> rfl) hmul
      | gate j hj =>
          have hTij : ∀ k ∈ (i :: j :: T), k < gs.length := by
            intro k hk
            rcases List.mem_cons.mp hk with rfl | hk1
            · exact hi
            · rcases List.mem_cons.mp hk1 with rfl | hk2
              · exact hj
              · exact hT k hk2
          have hp := hS (i :: j :: T) hTij
          have hdeg : gs.length + (i :: j :: T).length = gs.length + T.length + 2 := by simp; omega
          rw [hdeg] at hp
          exact HasDeg.congr (fun x _ => by
            simp only [prodIdx, List.all_cons]
            cases gs.getD i (fun _ => false) x <;> cases gs.getD j (fun _ => false) x <;>
              cases T.all (fun k => gs.getD k (fun _ => false) x) <;> rfl) hp
      | @xor B1 B2 _ _ ih1 ih2 =>
          exact HasDeg.congr (fun x _ => by
            dsimp only
            cases prodIdx gs T x <;> cases gs.getD i (fun _ => false) x <;>
              cases B1 x <;> cases B2 x <;> rfl)
            (HasDeg.xor ih1 ih2)
      | congr h _ ih =>
          exact HasDeg.congr (fun x hx => by rw [h x hx]) ih
  | @xor A1 A2 _ _ ih1 ih2 =>
      exact HasDeg.congr (fun x _ => by
        dsimp only
        cases prodIdx gs T x <;> cases A1 x <;> cases A2 x <;> cases B x <;> rfl)
        (HasDeg.xor ih1 ih2)
  | congr h _ ih =>
      exact HasDeg.congr (fun x hx => by rw [h x hx]) ih

private theorem filter_ne_length_lt {m : Nat} :
    ∀ (S : List Nat), m ∈ S → (S.filter (fun i => i != m)).length + 1 ≤ S.length
  | [], h => by cases h
  | a :: rest, h => by
      simp only [List.filter_cons]
      by_cases ham : a = m
      · subst ham
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hle := List.length_filter_le (fun i => i != a) rest
        omega
      · have hbne : (a != m) = true := bne_iff_ne.mpr ham
        simp only [hbne, ↓reduceIte, List.length_cons]
        have hmem : m ∈ rest := by
          rcases List.mem_cons.mp h with rfl | h'
          · exact absurd rfl ham
          · exact h'
        have ih := filter_ne_length_lt rest hmem
        omega

private theorem prodIdx_append_mem (gs : List (Nat → Bool)) (gnew : Nat → Bool) :
    ∀ (S : List Nat) (x : Nat),
      (∀ i ∈ S, i < gs.length + 1) →
      gs.length ∈ S →
      prodIdx (gs ++ [gnew]) S x =
        (prodIdx gs (S.filter (fun i => i != gs.length)) x && gnew x)
  | [], _, _, hmem => by cases hmem
  | a :: rest, x, hbound, hmem => by
      have ha_lt : a < gs.length + 1 := hbound a List.mem_cons_self
      have hrest_lt : ∀ i ∈ rest, i < gs.length + 1 := fun i hi => hbound i (List.mem_cons_of_mem a hi)
      simp only [prodIdx, List.all_cons, List.filter_cons]
      by_cases ham : a = gs.length
      · subst ham
        rw [getD_append_eq]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hmr : gs.length ∈ rest
        · have ih := prodIdx_append_mem gs gnew rest x hrest_lt hmr
          simp only [prodIdx] at ih
          rw [ih]
          cases gnew x <;> cases (rest.filter (fun i => i != gs.length)).all (fun i => gs.getD i (fun _ => false) x) <;> rfl
        · have hall_lt : ∀ i ∈ rest, i < gs.length := by
            intro i hi
            have h1 := hrest_lt i hi
            have hne : i ≠ gs.length := fun h => hmr (h ▸ hi)
            omega
          have hfilt : rest.filter (fun i => i != gs.length) = rest := by
            apply List.filter_eq_self.mpr
            intro i hi
            exact bne_iff_ne.mpr (Nat.ne_of_lt (hall_lt i hi))
          have hcongr : rest.all (fun i => (gs ++ [gnew]).getD i (fun _ => false) x) =
                        rest.all (fun i => gs.getD i (fun _ => false) x) := by
            apply list_all_congr rest
            intro i hi
            rw [getD_append_lt gs [gnew] (fun _ => false) (hall_lt i hi)]
          rw [hfilt, hcongr]
          cases gnew x <;> cases rest.all (fun i => gs.getD i (fun _ => false) x) <;> rfl
      · have hbne : (a != gs.length) = true := bne_iff_ne.mpr ham
        have hlt : a < gs.length := by omega
        have hmr : gs.length ∈ rest := by
          rcases List.mem_cons.mp hmem with rfl | h'
          · exact absurd rfl ham
          · exact h'
        rw [getD_append_lt gs [gnew] (fun _ => false) hlt]
        simp only [hbne, ↓reduceIte, List.all_cons]
        have ih := prodIdx_append_mem gs gnew rest x hrest_lt hmr
        simp only [prodIdx] at ih
        rw [ih, Bool.and_assoc]

theorem schnorr_step {n : Nat} {gs : List (Nat → Bool)} (hS : SchnorrProd n gs)
    {A B : Nat → Bool} (hA : InAffSpan n gs A) (hB : InAffSpan n gs B) :
    SchnorrProd n (gs ++ [fun x => A x && B x]) := by
  intro S hbound
  have hlen : (gs ++ [fun x => A x && B x]).length = gs.length + 1 := by simp
  rw [hlen] at hbound ⊢
  by_cases hmem : gs.length ∈ S
  · let T := S.filter (fun i => i != gs.length)
    have hT : ∀ i ∈ T, i < gs.length := by
      intro i hi
      obtain ⟨hiS, hine⟩ := List.mem_filter.mp hi
      have h1 := hbound i hiS
      have h2 : i ≠ gs.length := bne_iff_ne.mp hine
      omega
    have hTlen : T.length + 1 ≤ S.length := filter_ne_length_lt S hmem
    have hmul := schnorr_mul_aff hS hA hB T hT
    have hmono : HasDeg n (gs.length + 1 + S.length)
        (fun x => prodIdx gs T x && (A x && B x)) :=
      HasDeg.mono (by omega) hmul
    exact HasDeg.congr (fun x _ => (prodIdx_append_mem gs (fun y => A y && B y) S x hbound hmem).symm) hmono
  · have hall_lt : ∀ i ∈ S, i < gs.length := by
      intro i hi
      have h1 := hbound i hi
      have hne : i ≠ gs.length := fun h => hmem (h ▸ hi)
      omega
    have hp := HasDeg.mono (by omega : gs.length + S.length ≤ gs.length + 1 + S.length) (hS S hall_lt)
    exact HasDeg.congr (fun x _ => by
      simp only [prodIdx]
      apply list_all_congr S
      intro i hi
      exact congrFun (getD_append_lt gs [fun x => A x && B x] (fun _ => false) (hall_lt i hi)).symm x) hp

def andCountStep (acc : Nat) (g : Gate) : Nat :=
  match g with | .and _ _ => acc + 1 | _ => acc

private theorem schnorr_fold_aux (n : Nat) (gates : List Gate) :
    ∀ (fArr : Array (Nat → Bool)) (gs : List (Nat → Bool)) (cnt : Nat),
      gs.length = cnt →
      SchnorrProd n gs →
      (∀ i, InAffSpan n gs (fArr.getD i (fun _ => false))) →
      ∃ gs' : List (Nat → Bool),
        gs'.length = gates.foldl andCountStep cnt ∧
        SchnorrProd n gs' ∧
        (∀ i, InAffSpan n gs' ((gates.foldl stepWireFns fArr).getD i (fun _ => false))) := by
  induction gates with
  | nil => intro fArr gs cnt hlen hS hAff; exact ⟨gs, hlen, hS, hAff⟩
  | cons g rest ih =>
      intro fArr gs cnt hlen hS hAff
      simp only [List.foldl_cons]
      cases g with
      | and a b =>
          let fnew : Nat → Bool := fun x =>
            fArr.getD a (fun _ => false) x && fArr.getD b (fun _ => false) x
          apply ih (stepWireFns fArr (.and a b)) (gs ++ [fnew]) (cnt + 1)
          · simp [hlen]
          · exact schnorr_step hS (hAff a) (hAff b)
          · intro i
            simp only [stepWireFns]
            rw [getD_push_gen]
            by_cases h1 : i < fArr.size
            · simp only [h1, ite_true]; exact (hAff i).weaken fnew
            · simp only [h1, ite_false]
              by_cases h2 : i = fArr.size
              · simp only [h2, ite_true]
                have hk : gs.length < (gs ++ [fnew]).length := by simp
                have hg := InAffSpan.gate (n := n) (gs := gs ++ [fnew]) gs.length hk
                rw [getD_append_eq] at hg
                exact hg
              · simp only [h2, ite_false]
                exact .base (HasDeg.constFalse n 1)
      | xor a b =>
          apply ih (stepWireFns fArr (.xor a b)) gs cnt hlen hS
          intro i
          simp only [stepWireFns]
          rw [getD_push_gen]
          by_cases h1 : i < fArr.size
          · simp only [h1, ite_true]; exact hAff i
          · simp only [h1, ite_false]
            by_cases h2 : i = fArr.size
            · simp only [h2, ite_true]; exact .xor (hAff a) (hAff b)
            · simp only [h2, ite_false]; exact .base (HasDeg.constFalse n 1)
      | not a =>
          apply ih (stepWireFns fArr (.not a)) gs cnt hlen hS
          intro i
          simp only [stepWireFns]
          rw [getD_push_gen]
          by_cases h1 : i < fArr.size
          · simp only [h1, ite_true]; exact hAff i
          · simp only [h1, ite_false]
            by_cases h2 : i = fArr.size
            · simp only [h2, ite_true]
              exact .congr (fun x _ => by cases fArr.getD a (fun _ => false) x <;> rfl)
                (.xor (hAff a) (.base (HasDeg.constTrue n 1)))
            · simp only [h2, ite_false]; exact .base (HasDeg.constFalse n 1)
      | const0 =>
          apply ih (stepWireFns fArr .const0) gs cnt hlen hS
          intro i
          simp only [stepWireFns]
          rw [getD_push_gen]
          by_cases h1 : i < fArr.size
          · simp only [h1, ite_true]; exact hAff i
          · simp only [h1, ite_false]
            by_cases h2 : i = fArr.size
            · simp only [h2, ite_true]; exact .base (HasDeg.constFalse n 1)
            · simp only [h2, ite_false]; exact .base (HasDeg.constFalse n 1)
      | const1 =>
          apply ih (stepWireFns fArr .const1) gs cnt hlen hS
          intro i
          simp only [stepWireFns]
          rw [getD_push_gen]
          by_cases h1 : i < fArr.size
          · simp only [h1, ite_true]; exact hAff i
          · simp only [h1, ite_false]
            by_cases h2 : i = fArr.size
            · simp only [h2, ite_true]; exact .base (HasDeg.constTrue n 1)
            · simp only [h2, ite_false]; exact .base (HasDeg.constFalse n 1)

private theorem inAffSpan_hasDeg {n : Nat} {gs : List (Nat → Bool)} (hS : SchnorrProd n gs)
    {f : Nat → Bool} (hf : InAffSpan n gs f) : HasDeg n (gs.length + 1) f := by
  induction hf with
  | base h => exact HasDeg.mono (by omega) h
  | gate k hk =>
      have hp := hS [k] (fun i hi => by
        rcases List.mem_singleton.mp hi with rfl; exact hk)
      exact HasDeg.congr (fun x _ => by simp [prodIdx]) hp
  | xor _ _ ih1 ih2 => exact .xor ih1 ih2
  | congr h _ ih => exact .congr h ih

theorem wire_hasDeg_andCount (n : Nat) (c : Circuit) (i : Nat) :
    HasDeg n (c.andCount + 1)
             ((c.gates.toList.foldl stepWireFns (initWireFns c.nIn)).getD i (fun _ => false)) := by
  have hcnt : c.andCount = c.gates.toList.foldl andCountStep 0 := by
    unfold Circuit.andCount
    rw [← Array.foldl_toList]
    rfl
  rw [hcnt]
  have hS0 : SchnorrProd n [] := by
    intro S hS
    cases S with
    | nil => exact HasDeg.constTrue n 0
    | cons a _ =>
        have := hS a List.mem_cons_self
        simp at this
  have hAff0 : ∀ k, InAffSpan n [] ((initWireFns c.nIn).getD k (fun _ => false)) := by
    intro k
    unfold initWireFns
    by_cases hk : k < c.nIn
    · rw [getD_ofFn_lt _ _ hk]
      exact .base (HasDeg.var n k)
    · rw [getD_ofFn_ge _ _ hk]
      exact .base (HasDeg.constFalse n 1)
  obtain ⟨gs', hlen, hS', hAff'⟩ := schnorr_fold_aux n c.gates.toList (initWireFns c.nIn) [] 0 rfl hS0 hAff0
  rw [← hlen]
  exact inAffSpan_hasDeg hS' (hAff' i)

/-! ### 6. Connecting `evalNat` / `evalBit` / `andDepth` to Universal Parity Lower Bound -/

private theorem foldl_even_add_mod2 (wires : Array Bool) (outs : Array Nat) :
    ∀ (l : List Nat) (acc : Nat),
      (∀ i ∈ l, 1 ≤ i) →
      (l.foldl (fun a i => if wires.getD (outs.getD i 0) false then a + (1 <<< i) else a) acc) % 2 =
      acc % 2
  | [], _, _ => rfl
  | i :: rest, acc, hge => by
      simp only [List.foldl_cons]
      have hi1 : 1 ≤ i := hge i List.mem_cons_self
      have hrest : ∀ k ∈ rest, 1 ≤ k := fun k hk => hge k (List.mem_cons_of_mem i hk)
      rw [foldl_even_add_mod2 wires outs rest _ hrest]
      split
      · have heven : (1 <<< i) % 2 = 0 := by
          rw [shiftLeft_one_eq_pow]
          obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
          rw [Nat.pow_succ]
          omega
        omega
      · rfl

private theorem list_range_succ_eq (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      conv => lhs; rw [List.range_succ, ih]
      conv => rhs; rw [List.range_succ]
      simp [List.map_append]

theorem evalNat_mod2_eq (c : Circuit) (x : Nat) (hsz : 0 < c.outputs.size) :
    (c.evalNat x) % 2 = if c.evalBit x 0 then 1 else 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsz)
  unfold Circuit.evalNat Circuit.evalBit
  rw [hn, list_range_succ_eq, List.foldl_cons]
  have hge : ∀ i ∈ (List.range n).map (· + 1), 1 ≤ i := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
    omega
  rw [foldl_even_add_mod2 _ _ _ _ hge]
  cases (c.evalWires x).getD (c.outputs.getD 0 0) false <;> rfl

private theorem foldl_max_ge_init (f : Nat → Nat) :
    ∀ (l : List Nat) (init : Nat), init ≤ l.foldl (fun acc o => max acc (f o)) init
  | [], _ => Nat.le_refl _
  | a :: rest, init =>
      Nat.le_trans (Nat.le_max_left init (f a)) (foldl_max_ge_init f rest (max init (f a)))

private theorem foldl_max_ge_mem (f : Nat → Nat) :
    ∀ (l : List Nat) (init : Nat) (o : Nat), o ∈ l → f o ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], _, _, h => by cases h
  | a :: rest, init, o, h => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_trans (Nat.le_max_right init (f o)) (foldl_max_ge_init f rest _)
      · exact foldl_max_ge_mem f rest _ o h'

theorem depth_out0_le_andDepth (c : Circuit) (hsz : 0 < c.outputs.size) :
    (c.gates.toList.foldl stepDepths (Array.replicate c.nIn 0)).getD (c.outputs.getD 0 0) 0 ≤
    c.andDepth := by
  have hdef : c.andDepth =
      c.outputs.toList.foldl
        (fun acc o => max acc ((c.gates.toList.foldl stepDepths (Array.replicate c.nIn 0)).getD o 0)) 0 := by
    unfold Circuit.andDepth
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    rfl
  rw [hdef]
  have hmem : c.outputs.getD 0 0 ∈ c.outputs.toList := by
    unfold Array.getD
    simp only [hsz, dite_true]
    exact Array.getElem_mem_toList hsz
  exact foldl_max_ge_mem
    (fun o => (c.gates.toList.foldl stepDepths (Array.replicate c.nIn 0)).getD o 0)
    c.outputs.toList 0 (c.outputs.getD 0 0) hmem

private theorem const_wires_deg0 (n : Nat) (gs : List Gate) :
    ∀ (fArr : Array (Nat → Bool)),
      (∀ i, HasDeg n 0 (fArr.getD i (fun _ => false))) →
      (∀ i, HasDeg n 0 ((gs.foldl stepWireFns fArr).getD i (fun _ => false))) := by
  induction gs with
  | nil => intro fArr h; exact h
  | cons g rest ih =>
      intro fArr h
      simp only [List.foldl_cons]
      apply ih
      intro i
      simp only [stepWireFns]
      rw [getD_push_gen]
      by_cases h1 : i < fArr.size
      · simp only [h1, ite_true]; exact h i
      · simp only [h1, ite_false]
        by_cases h2 : i = fArr.size
        · simp only [h2, ite_true]
          cases g with
          | and a b => exact HasDeg.mul (h a) (h b)
          | xor a b => exact HasDeg.xor (h a) (h b)
          | not a => exact HasDeg.not (h a)
          | const0 => exact HasDeg.constFalse n 0
          | const1 => exact HasDeg.constTrue n 0
        · simp only [h2, ite_false]
          exact HasDeg.constFalse n 0

private theorem stepDepths_zero_preserved (gs : List Gate) :
    ∀ (dArr : Array Nat),
      0 < dArr.size → dArr.getD 0 0 = 0 →
      (gs.foldl stepDepths dArr).getD 0 0 = 0 := by
  induction gs with
  | nil => intro dArr _ h0; exact h0
  | cons g rest ih =>
      intro dArr hsz h0
      simp only [List.foldl_cons]
      apply ih
      · simp [stepDepths]
      · simp only [stepDepths]
        rw [getD_push_gen]
        simp only [hsz, ite_true]
        exact h0

/--
  Universal Parity-to-Complexity Lower-Bound Engine:
  For ANY n >= 2 and ANY XAG circuit c whose output bit 0 has odd Hamming weight on [0, 2^n)
  (i.e. xorRange (fun x => c.evalBit x 0) 0 n = true):
    - n - 1 ≤ c.andCount    (Schnorr's multiplicative complexity degree bound), AND
    - n ≤ 2 ^ c.andDepth    (algebraic depth bound).
-/
theorem circuit_lower_bounds_of_xorRange_true (c : Circuit) (n : Nat) (hn : 2 ≤ n)
    (hodd : xorRange (fun x => c.evalBit x 0) 0 n = true) :
    n - 1 ≤ c.andCount ∧ n ≤ 2 ^ c.andDepth := by
  let out0 := c.outputs.getD 0 0
  let fOut := (c.gates.toList.foldl stepWireFns (initWireFns c.nIn)).getD out0 (fun _ => false)
  have hxor_true : xorRange fOut 0 n = true := by
    rw [xorRange_congr fOut (fun x => c.evalBit x 0) n 0 (fun x _ _ => evalWireFns_eq c x out0)]
    exact hodd
  have hsz : 0 < c.outputs.size := by
    by_cases h0 : c.outputs.size = 0
    · have hout0 : out0 = 0 := by
        show c.outputs.getD 0 0 = 0
        unfold Array.getD
        simp [h0]
      by_cases hnin : c.nIn = 0
      · have hdeg0 : HasDeg n 0 fOut := by
          apply const_wires_deg0 n c.gates.toList (initWireFns c.nIn)
          intro k
          unfold initWireFns
          rw [getD_ofFn_ge _ _ (by omega)]
          exact HasDeg.constFalse n 0
        have hfalse := hdeg0.xorRange_false (by omega)
        rw [hxor_true] at hfalse
        cases hfalse
      · have hposIn : 0 < c.nIn := by omega
        have hd0 : (c.gates.toList.foldl stepDepths (Array.replicate c.nIn 0)).getD out0 0 = 0 := by
          rw [hout0]
          apply stepDepths_zero_preserved
          · simp [hposIn]
          · unfold Array.getD; simp [hposIn]
        have hdeg1 := wire_hasDeg_depth n c out0
        rw [hd0, Nat.pow_zero] at hdeg1
        have hfalse := hdeg1.xorRange_false (by omega)
        rw [hxor_true] at hfalse
        cases hfalse
    · omega
  constructor
  · by_cases hlt : c.andCount < n - 1
    · have hdeg := wire_hasDeg_andCount n c out0
      have hfalse := hdeg.xorRange_false (by omega)
      rw [hxor_true] at hfalse
      cases hfalse
    · omega
  · by_cases hlt : 2 ^ c.andDepth < n
    · have hdeg := wire_hasDeg_depth n c out0
      have hdle := depth_out0_le_andDepth c hsz
      have hpowle : 2 ^ ((c.gates.toList.foldl stepDepths (Array.replicate c.nIn 0)).getD out0 0) ≤
                    2 ^ c.andDepth :=
        Nat.pow_le_pow_right (by omega) hdle
      have hfalse := hdeg.xorRange_false (by omega)
      rw [hxor_true] at hfalse
      cases hfalse
    · omega

theorem compress1_half_cube_xorRange :
    xorRange (fun x => fips203Compress 1 x == 1) 0 11 = true := by
  rfl

/--
  Machine-checked exact complexity lower bounds for NIST FIPS 203 ML-KEM Compress_1:
  EVERY XAG circuit (arbitrary nIn, arbitrary topology, any don't-care completion on [3329, 4095])
  computing fips203Compress 1 on [0, 3328] MUST have:
    - at least 10 AND gates (matching compress1OptAnd10: MC = 10 exact), AND
    - AND-depth at least 4 (matching compress1Ad4: AD = 4 exact).
-/
theorem compress1_exact_lower_bounds (c : Circuit)
    (heval : ∀ x : Nat, x < qMLKEM → c.evalNat x = fips203Compress 1 x) :
    10 ≤ c.andCount ∧ 4 ≤ c.andDepth := by
  have hsz : 0 < c.outputs.size := by
    by_cases h : c.outputs.size = 0
    · have h833 := heval 833 (by decide)
      have hev0 : c.evalNat 833 = 0 := by
        unfold Circuit.evalNat
        rw [h]
        rfl
      have hspec : fips203Compress 1 833 = 1 := by decide
      omega
    · omega
  have hagree : ∀ x < 2048, c.evalBit x 0 = (fips203Compress 1 x == 1) := by
    intro x hx
    have hq : x < qMLKEM := by unfold qMLKEM; omega
    have hmod := evalNat_mod2_eq c x hsz
    rw [heval x hq] at hmod
    have hlt2 : fips203Compress 1 x < 2 := by
      unfold fips203Compress
      exact Nat.mod_lt _ (by decide)
    cases hfx : c.evalBit x 0
    · rw [hfx] at hmod
      simp only [Bool.false_eq_true, ↓reduceIte] at hmod
      have h0 : fips203Compress 1 x = 0 := by omega
      rw [h0]; rfl
    · rw [hfx] at hmod
      simp only [↓reduceIte] at hmod
      have h1' : fips203Compress 1 x = 1 := by omega
      rw [h1']; rfl
  have hodd : xorRange (fun x => c.evalBit x 0) 0 11 = true := by
    rw [xorRange_congr (fun x => c.evalBit x 0) (fun x => fips203Compress 1 x == 1) 11 0
          (fun x _ hx => hagree x (by simpa [shiftLeft_one_eq_pow] using hx))]
    exact compress1_half_cube_xorRange
  obtain ⟨hmc, hpow⟩ := circuit_lower_bounds_of_xorRange_true c 11 (by omega) hodd
  refine ⟨hmc, ?_⟩
  by_cases hd : c.andDepth < 4
  · have h8 : 2 ^ c.andDepth ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · omega

end PqcCircuits.LowerBounds
