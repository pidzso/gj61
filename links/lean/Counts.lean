import Mathlib

/-!
The arithmetic of the paper: the counts and the final inequalities in the proofs of
Theorems A, C and D, of Theorem 5.2 and of Corollary 4.3. Drawings are not objects of this
file. Each theorem is a statement on numbers; the comment says which step of the paper it is.
-/

namespace GJ61

/-- The even one of the numbers `c + 1` and `c + 2`. -/
def ev (c : ℕ) : ℕ := if c % 2 = 0 then c + 2 else c + 1

theorem ev_even (c : ℕ) : Even (ev c) := by
  unfold ev
  split_ifs with h <;> rw [Nat.even_iff] <;> omega

theorem ev_of_even {c : ℕ} (h : c % 2 = 0) : ev c = c + 2 := by
  unfold ev
  split_ifs
  omega

theorem ev_of_odd {c : ℕ} (h : c % 2 = 1) : ev c = c + 1 := by
  unfold ev
  split_ifs <;> omega

/-- The values of Theorem A. -/
def Lval (n : ℕ) : ℕ :=
  if n = 1 then 3 else if n = 3 then 6 else if n % 2 = 1 then n + 1 else n + 2

/-- After Theorem A: the value is `ev n` except for `n = 1` and `n = 3`, and it is at most
`n + 3`, with equality only for `n = 3`. -/
theorem Lval_spec (n : ℕ) :
    (n ≠ 1 → n ≠ 3 → Lval n = ev n) ∧ Lval 1 = ev 1 + 1 ∧ Lval 3 = ev 3 + 2 ∧
      Lval n ≤ n + 3 ∧ (Lval n = n + 3 ↔ n = 3) := by
  refine ⟨?_, by decide, by decide, ?_, ?_⟩
  · intro h1 h3
    unfold Lval ev
    split_ifs <;> omega
  · unfold Lval
    split_ifs <;> omega
  · unfold Lval
    split_ifs <;> omega

/-- Proof of Theorem A, upper bounds: a layout with 6 items glued with `j - 1` layouts of 4
further items has `n + 1` items if `n = 4 j + 1`; a layout with 8 items glued with `j`
layouts of 4 further items has `n + 1` items if `n = 4 j + 7`. Every odd `n ≥ 5` is of one of
these forms. -/
theorem chain_items (n : ℕ) (hn : 5 ≤ n) (ho : n % 2 = 1) :
    (n % 4 = 1 ∧ ∃ j, 1 ≤ j ∧ 6 + 4 * (j - 1) = n + 1) ∨
      (n % 4 = 3 ∧ ∃ j, 8 + 4 * j = n + 1) := by
  rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with h | h
  · exact Or.inl ⟨h, (n - 1) / 4, by omega, by omega⟩
  · exact Or.inr ⟨h, (n - 7) / 4, by omega⟩

/-- Corollary 4.3: the condition on `m` and `n`, namely that an `m`-gon can have `n - 1`
crossings by the theorem of Steinitz, written without division and subtraction. -/
def crossOK (m n : ℕ) : Prop :=
  if m % 2 = 0 then 2 * n ≤ m * (m - 4) + 4
  else 2 * n ≤ m * (m - 3) + 2 ∧ 2 * n ≠ m * (m - 3)

/-- Corollary 4.3: the least `m ≥ 3` with the condition is 6 for `n = 5` and 5 for `n = 6`. -/
theorem min_links_five_six :
    (crossOK 6 5 ∧ ∀ m, 3 ≤ m → m < 6 → ¬ crossOK m 5) ∧
      (crossOK 5 6 ∧ ∀ m, 3 ≤ m → m < 5 → ¬ crossOK m 6) := by
  refine ⟨⟨by norm_num [crossOK], ?_⟩, ⟨by norm_num [crossOK], ?_⟩⟩
  · intro m h1 h2
    interval_cases m <;> norm_num [crossOK]
  · intro m h1 h2
    interval_cases m <;> norm_num [crossOK]

/-- Proof of Theorem 5.2: every even number other than 2 is `4 r + 6 s` with `s ≤ 1`. -/
theorem even_four_six (e : ℕ) (he : e % 2 = 0) (h2 : e ≠ 2) :
    ∃ r s, s ≤ 1 ∧ e = 4 * r + 6 * s := by
  by_cases h : e % 4 = 0
  · exact ⟨e / 4, 0, by omega, by omega⟩
  · exact ⟨(e - 6) / 4, 1, by omega, by omega⟩

/-- Proof of Theorem 5.2: under the hypothesis on `c` and `d` there are numbers `r` and
`s ≤ 1` such that the number `K` of items, `K - 2 = 6 d + 4 r + 6 s` for odd `c` and
`K - 2 = 2 + 6 d + 4 r + 6 s` for even `c`, is `ev c`; and the chain is not empty. -/
theorem near_items (c d : ℕ)
    (h : 6 * d + 5 ≤ c ∨ (1 ≤ d ∧ (c = 6 * d + 1 ∨ c = 6 * d + 2))) :
    ∃ r s, s ≤ 1 ∧ 1 ≤ d + r + s ∧ (c % 2 = 1 → 2 + (6 * d + 4 * r + 6 * s) = ev c) ∧
      (c % 2 = 0 → 2 + (2 + 6 * d + 4 * r + 6 * s) = ev c) := by
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc
  · obtain ⟨r, s, hs, hr⟩ := even_four_six (c - 2 - 6 * d) (by omega) (by omega)
    refine ⟨r, s, hs, by omega, fun h' => by omega, fun _ => ?_⟩
    rw [ev_of_even hc]
    omega
  · obtain ⟨r, s, hs, hr⟩ := even_four_six (c - 1 - 6 * d) (by omega) (by omega)
    refine ⟨r, s, hs, by omega, fun _ => ?_, fun h' => by omega⟩
    rw [ev_of_odd hc]
    omega

/-- Proof of Theorem C, first statement, `n ≤ 16`. -/
theorem thmC_small (n : ℝ) (hn : n ≤ 16) : n + 3 ≤ 4 / 5 * n + 24 := by linarith

/-- Proof of Theorem C: if the blocks begin at the third point, each of the `N` blocks uses
at most ten points and at most 14 points are left, then `N ≥ (n - 16) / 10`. -/
theorem thmC_blocks (n N used left : ℕ) (h : n = 2 + used + left) (hu : used ≤ 10 * N)
    (hl : left ≤ 14) : ((n : ℝ) - 16) / 10 ≤ N := by
  have h1 : n ≤ 10 * N + 16 := by omega
  have h2 : (n : ℝ) ≤ 10 * N + 16 := by exact_mod_cast h1
  linarith

/-- Proof of Theorem C, the last display of the first statement. -/
theorem thmC_count (n N : ℝ) (hN : (n - 16) / 10 ≤ N) :
    n + 5 - 2 * N + 12 + 3 ≤ n + 20 - (n - 16) / 5 ∧
      n + 20 - (n - 16) / 5 < 4 / 5 * n + 24 := by
  constructor <;> linarith

/-- Proof of Theorem C, second statement. -/
theorem thmC_second (n r : ℝ) :
    n + 5 - 2 * (r - 2) + 15 = n - 2 * r + 24 ∧ (r ≤ 2 → n + 3 ≤ n - 2 * r + 24) := by
  constructor
  · ring
  · intro h
    linarith

/-- After Theorem D: for `c = 6 d + 4` points on a line and `d` other points,
`ev c = 6/7 n + 18/7`. -/
theorem thmD_remark (d : ℕ) :
    ((ev (6 * d + 4) : ℕ) : ℝ) = 6 / 7 * ((6 * d + 4 + d : ℕ) : ℝ) + 18 / 7 := by
  rw [ev_of_even (c := 6 * d + 4) (by omega)]
  push_cast
  ring

/-- Theorem D, last statement: `c ≥ 6 (n - c) + 5` gives `c > 6/7 n`. -/
theorem thmD_last (n c : ℕ) (hc : c ≤ n) (h : 6 * (n - c) + 5 ≤ c) :
    (6 : ℝ) / 7 * n < c := by
  have h1 : 6 * n + 5 ≤ 7 * c := by omega
  have h2 : (6 : ℝ) * n + 5 ≤ 7 * c := by exact_mod_cast h1
  linarith

/-- Proof of Theorem D(ii), Case 1, `c ≤ 10`. -/
theorem thmD_case1_small (n c : ℝ) (hc : c ≤ 10) : n + 3 ≤ n - c / 6 + 18 := by linarith

/-- Proof of Theorem D(ii), Case 1: for `11 ≤ c < 6 d + 5` and `d' = ⌊(c - 5) / 6⌋` we have
`1 ≤ d' < d`, `c ≥ 6 d' + 5`, and the display. -/
theorem thmD_case1 (n c d d' : ℕ) (hn : n = c + d) (hc : 11 ≤ c) (hcd : c < 6 * d + 5)
    (hd' : d' = (c - 5) / 6) :
    1 ≤ d' ∧ d' < d ∧ 6 * d' + 5 ≤ c ∧ (c + 2) + (d - d' + 6) + 8 = n - d' + 16 ∧
      ((n : ℝ) - d' + 16 ≤ n - ((c : ℝ) - 10) / 6 + 16) ∧
      ((n : ℝ) - ((c : ℝ) - 10) / 6 + 16 < n - (c : ℝ) / 6 + 18) := by
  have h1 : c ≤ 6 * d' + 10 := by omega
  have h2 : (c : ℝ) ≤ 6 * d' + 10 := by exact_mod_cast h1
  refine ⟨by omega, by omega, by omega, by omega, by linarith, by linarith⟩

/-- Proof of Theorem D(ii), end of Case 1. -/
theorem thmD_case1_final (n c L : ℝ) (hc : 6 * n / 119 ≤ c) (hL : L ≤ n - c / 6 + 18) :
    L ≤ 118 / 119 * n + 18 := by linarith

/-- Proof of Theorem D(ii), loose groups: with `T = 107`, if `112 k ≤ a + 3`, then the
place `T - 2 + (k - 1) (T + 5)` is at most `a - 4`. -/
theorem loose_places (a k : ℕ) (hk : 1 ≤ k) (h : 112 * k ≤ a + 3) :
    107 - 2 + (k - 1) * (107 + 5) + 4 ≤ a := by
  omega

/-- Proof of Theorem D(ii), loose groups with `f = ⌊(a + 3) / 112⌋ ≥ 2` windows. -/
theorem loose_many (a f : ℕ) (hf : f = (a + 3) / 112) :
    ((a : ℝ) + 2 - f ≤ a + 2 - ((a : ℝ) - 108) / 112) ∧
      ((a : ℝ) + 2 - ((a : ℝ) - 108) / 112 < a - (a : ℝ) / 112 + 3) := by
  have h1 : a + 3 ≤ 112 * f + 111 := by omega
  have h2 : (a : ℝ) + 3 ≤ 112 * f + 111 := by exact_mod_cast h1
  constructor <;> linarith

/-- Proof of Theorem D(ii), loose groups with at most one window. -/
theorem loose_few (a : ℕ) (hf : (a + 3) / 112 ≤ 1) :
    a ≤ 220 ∧ ((a : ℝ) + 3 ≤ a - (a : ℝ) / 112 + 5) := by
  have h1 : a ≤ 220 := by omega
  have h2 : (a : ℝ) ≤ 220 := by exact_mod_cast h1
  exact ⟨h1, by linarith⟩

/-- Proof of Theorem D(ii), blocks: a block satisfies `c' ≥ 6 d' + 5`, and the next point,
which is off the line, violates this. So `c' ≤ 6 d' + 10`. -/
theorem block_end (c' d' : ℕ) (hnext : ¬ (6 * (d' + 1) + 5 ≤ c')) : c' ≤ 6 * d' + 10 := by
  omega

/-- Proof of Theorem D(ii), blocks: `107 ≤ c' ≤ 6 d' + 10` gives `d' ≥ 17`, `|B| ≥ 124`,
`d' ≥ (|B| - 10) / 7` and the display. -/
theorem block_size (c' d' : ℕ) (h1 : 107 ≤ c') (h2 : c' ≤ 6 * d' + 10) :
    17 ≤ d' ∧ 124 ≤ c' + d' ∧ (((c' + d' : ℕ) : ℝ) - 10) / 7 ≤ d' ∧
      ((c' : ℝ) + 2 = ((c' + d' : ℕ) : ℝ) - d' + 2) ∧
      (((c' + d' : ℕ) : ℝ) - d' + 2 ≤
        ((c' + d' : ℕ) : ℝ) - ((c' + d' : ℕ) : ℝ) / 7 + 24 / 7) := by
  have h3 : (c' : ℝ) ≤ 6 * d' + 10 := by exact_mod_cast h2
  push_cast
  refine ⟨by omega, by omega, by linarith, by ring, by linarith⟩

/-- Proof of Theorem D(ii), a loose group and the block behind it. -/
theorem pair_cost (A B : ℝ) (hB : 124 ≤ B) :
    (124 : ℝ) * (15 / 112) > 115 / 7 ∧ (115 : ℝ) / 7 = 5 + 24 / 7 + 8 ∧
      A - A / 112 + 5 + B - B / 7 + 24 / 7 + 8 ≤ (1 - 1 / 112) * (A + B) := by
  refine ⟨by norm_num, by norm_num, by linarith⟩

/-- Proof of Theorem D(ii), the choice `T = 107`: for a block that begins with `T` points on
a line, the least size is `T + ⌈(T - 10) / 6⌉`, and the estimate for a loose group and a
block asks for `|B| (1/7 - 1/(T + 5)) ≥ 115/7`, that is `|B| (T - 2) ≥ 115 (T + 5)`. This
holds for the least size with `T = 107` and fails for every smaller `T`. -/
theorem T_least :
    115 * (107 + 5) ≤ (107 + (107 - 10 + 5) / 6) * (107 - 2) ∧
      ∀ T : ℕ, T < 107 → (T + (T - 10 + 5) / 6) * (T - 2) < 115 * (T + 5) := by
  refine ⟨by norm_num, ?_⟩
  intro T hT
  interval_cases T <;> norm_num

/-- Proof of Theorem D(ii), the end: the rest has fewer than `n / 17` points. -/
theorem rest_small (n c c' d' : ℕ) (h : 6 * d' + 5 ≤ c') (hc : c' ≤ c)
    (hcn : (c : ℝ) < 6 * n / 119) :
    (((c' + d' : ℕ) : ℝ) ≤ 7 / 6 * c') ∧ ((7 : ℝ) / 6 * c' ≤ 7 / 6 * c) ∧
      ((7 : ℝ) / 6 * c < n / 17) := by
  have h1 : (6 : ℝ) * d' + 5 ≤ c' := by exact_mod_cast h
  have h2 : (c' : ℝ) ≤ c := by exact_mod_cast hc
  push_cast
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Proof of Theorem D(ii), the last display, and the bound of (ii). -/
theorem thmD_case2_final (n R : ℝ) (hR : R < n / 17) :
    n - (n - R) / 112 + 5 + 4 + 2 ≤ n - 16 / (17 * 112) * n + 11 ∧
      n - 16 / (17 * 112) * n + 11 = n - n / 119 + 11 ∧
      n - n / 119 + 11 ≤ 118 / 119 * n + 18 := by
  refine ⟨by linarith, by ring, by linarith⟩

end GJ61

#print axioms GJ61.ev_even
#print axioms GJ61.Lval_spec
#print axioms GJ61.chain_items
#print axioms GJ61.min_links_five_six
#print axioms GJ61.even_four_six
#print axioms GJ61.near_items
#print axioms GJ61.thmC_small
#print axioms GJ61.thmC_blocks
#print axioms GJ61.thmC_count
#print axioms GJ61.thmC_second
#print axioms GJ61.thmD_remark
#print axioms GJ61.thmD_last
#print axioms GJ61.thmD_case1_small
#print axioms GJ61.thmD_case1
#print axioms GJ61.thmD_case1_final
#print axioms GJ61.loose_places
#print axioms GJ61.loose_many
#print axioms GJ61.loose_few
#print axioms GJ61.block_end
#print axioms GJ61.block_size
#print axioms GJ61.pair_cost
#print axioms GJ61.T_least
#print axioms GJ61.rest_small
#print axioms GJ61.thmD_case2_final
