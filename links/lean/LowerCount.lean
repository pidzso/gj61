import Mathlib

/-!
The count behind the lower bound for points on a line. The line is the first coordinate
axis, the closed polygon is given by its vertices in cyclic order, and no vertex is on the
line. That the polygon meets every gap between the points is a hypothesis.
-/

namespace GJ61

/-- Link `i` of the closed polygon with the vertices `v` joins vertex `i` to the next one. -/
def link {m : ℕ} (v : ZMod m → ℝ × ℝ) (i : ZMod m) : Set (ℝ × ℝ) :=
  segment ℝ (v i) (v (i + 1))

/-- The gap number `j` that the numbers `x 0, x 1, ...` leave on the axis: right of the
first `j` of them and left of the others. The first and the last gap are rays. -/
def gap {c : ℕ} (x : Fin c → ℝ) (j : Fin (c + 1)) : Set ℝ :=
  {t | ∀ i : Fin c, (i.castSucc < j → x i < t) ∧ (j ≤ i.castSucc → t < x i)}

/-- The links with ends on different sides of the axis. -/
noncomputable def crossing {m : ℕ} [NeZero m] (v : ZMod m → ℝ × ℝ) : Finset (ZMod m) :=
  Finset.univ.filter fun i => (v i).2 * (v (i + 1)).2 < 0

/-- A cyclic sequence of nonzero real numbers changes its sign an even number of times. -/
theorem even_sign_changes {m : ℕ} [NeZero m] (h : ZMod m → ℝ) (h0 : ∀ i, h i ≠ 0) :
    Even (Finset.univ.filter fun i : ZMod m => h i * h (i + 1) < 0).card := by
  have e1 : ∏ i : ZMod m, (h i * h (i + 1)) = (∏ i, h i) * ∏ i, h i := by
    rw [Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp (Equiv.addRight (1 : ZMod m)) h
  have e2 : ∏ i : ZMod m, (h i * h (i + 1)) =
      (∏ i : ZMod m, |h i * h (i + 1)|) *
        (-1) ^ (Finset.univ.filter fun i : ZMod m => h i * h (i + 1) < 0).card := by
    have e3 : ((-1 : ℝ)) ^ (Finset.univ.filter fun i : ZMod m => h i * h (i + 1) < 0).card =
        ∏ i : ZMod m, if h i * h (i + 1) < 0 then (-1 : ℝ) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [e3, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [abs_of_neg hi]; ring
    · rw [abs_of_nonneg (not_lt.mp hi), mul_one]
  have p1 : 0 < (∏ i, h i) * ∏ i, h i :=
    mul_self_pos.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => h0 i)
  have p2 : 0 < ∏ i : ZMod m, |h i * h (i + 1)| :=
    Finset.prod_pos fun i _ => abs_pos.mpr (mul_ne_zero (h0 i) (h0 _))
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at e2
  linarith

/-- A link whose ends are not on the axis and that meets the axis has its ends on different
sides, and it meets the axis in one point. -/
lemma meets_once {a b : ℝ × ℝ} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) {t : ℝ}
    (ht : ((t, 0) : ℝ × ℝ) ∈ segment ℝ a b) :
    a.2 * b.2 < 0 ∧ t * (b.2 - a.2) = a.1 * b.2 - b.1 * a.2 := by
  obtain ⟨u, w, hu, hw, huw, he⟩ := ht
  have h1 : u * a.1 + w * b.1 = t := by simpa using congrArg Prod.fst he
  have h2 : u * a.2 + w * b.2 = 0 := by simpa using congrArg Prod.snd he
  obtain rfl : u = 1 - w := by linarith
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact ha (by linarith)
  have hwp : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
  constructor
  · by_contra h
    push Not at h
    have hpos : 0 < b.2 * b.2 := mul_self_pos.mpr hb
    have h3 : (1 - w) * (a.2 * b.2) + w * (b.2 * b.2) = 0 := by
      linear_combination b.2 * h2
    nlinarith [mul_nonneg hu h, mul_pos hwp hpos]
  · rw [← h1]
    linear_combination (b.1 - a.1) * h2

/-- A closed polygon with `m` links and no vertex on the axis that meets each of the `c + 1`
gaps of `c` points on the axis: the number of links that cross the axis is even and at least
`c + 1`. -/
theorem crossing_count {m c : ℕ} [NeZero m] (v : ZMod m → ℝ × ℝ) (hv : ∀ i, (v i).2 ≠ 0)
    (x : Fin c → ℝ) (hgap : ∀ j, ∃ t ∈ gap x j, ∃ i, ((t, 0) : ℝ × ℝ) ∈ link v i) :
    Even (crossing v).card ∧ c + 1 ≤ (crossing v).card := by
  refine ⟨even_sign_changes (fun i => (v i).2) hv, ?_⟩
  choose t ht i hi using hgap
  have hmem : ∀ j, i j ∈ crossing v := by
    intro j
    simp only [crossing, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (meets_once (hv _) (hv _) (hi j)).1
  have hlt : ∀ j l, j < l → t j < t l := by
    intro j l hjl
    have hj : (j : ℕ) < c := by have := l.isLt; have : (j : ℕ) < l := hjl; omega
    have h1 := (ht j ⟨j, hj⟩).2 (le_of_eq (Fin.ext rfl))
    have h2 := (ht l ⟨j, hj⟩).1 (Fin.lt_def.mpr hjl)
    linarith
  have hinj : Function.Injective i := by
    intro j l hjl
    have h1 := meets_once (hv _) (hv _) (hi j)
    have h2 := meets_once (hv _) (hv _) (hi l)
    rw [hjl] at h1
    have h3 : (v (i l + 1)).2 - (v (i l)).2 ≠ 0 := by
      intro h
      have h4 : (v (i l + 1)).2 = (v (i l)).2 := by linarith
      have h5 := h1.1
      rw [h4] at h5
      nlinarith [mul_self_nonneg (v (i l)).2]
    have h4 : t j = t l := mul_right_cancel₀ h3 (h1.2.trans h2.2.symm)
    rcases lt_trichotomy j l with h | h | h
    · exact absurd h4 (hlt j l h).ne
    · exact h
    · exact absurd h4 (hlt l j h).ne'
  calc c + 1 = (Finset.univ : Finset (Fin (c + 1))).card := by simp
    _ = (Finset.univ.image i).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (crossing v).card := Finset.card_le_card (by
        intro l hl
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hl
        exact hmem j)

/-- So such a polygon has at least `c + 1` links, and at least `c + 2` links for even `c`. -/
theorem parity_lower {m c : ℕ} [NeZero m] (v : ZMod m → ℝ × ℝ) (hv : ∀ i, (v i).2 ≠ 0)
    (x : Fin c → ℝ) (hgap : ∀ j, ∃ t ∈ gap x j, ∃ i, ((t, 0) : ℝ × ℝ) ∈ link v i) :
    c + 1 ≤ m ∧ (Even c → c + 2 ≤ m) := by
  obtain ⟨h1, h2⟩ := crossing_count v hv x hgap
  have h3 : (crossing v).card ≤ m := by
    simpa [ZMod.card] using Finset.card_le_univ (crossing v)
  refine ⟨h2.trans h3, fun hc => ?_⟩
  have h4 : (crossing v).card ≠ c + 1 := by
    intro h
    rw [h] at h1
    exact (Nat.not_even_iff_odd.mpr hc.add_one) h1
  omega

/-- The even one of the numbers `c + 1` and `c + 2`. -/
def ev (c : ℕ) : ℕ := if c % 2 = 0 then c + 2 else c + 1

theorem ev_even (c : ℕ) : Even (ev c) := by
  unfold ev
  split_ifs with h <;> rw [Nat.even_iff] <;> omega

/-- So such a polygon has at least `ev c` links. -/
theorem links_ge_ev {m c : ℕ} [NeZero m] (v : ZMod m → ℝ × ℝ) (hv : ∀ i, (v i).2 ≠ 0)
    (x : Fin c → ℝ) (hgap : ∀ j, ∃ t ∈ gap x j, ∃ i, ((t, 0) : ℝ × ℝ) ∈ link v i) :
    ev c ≤ m := by
  obtain ⟨h1, h2⟩ := parity_lower v hv x hgap
  unfold ev
  split_ifs with h
  · exact h2 (Nat.even_iff.mpr h)
  · exact h1

/-- If such a polygon has exactly `c + 1` links, then every link has its ends on different
sides of the axis. -/
theorem all_links_cross {m c : ℕ} [NeZero m] (v : ZMod m → ℝ × ℝ) (hv : ∀ i, (v i).2 ≠ 0)
    (x : Fin c → ℝ) (hgap : ∀ j, ∃ t ∈ gap x j, ∃ i, ((t, 0) : ℝ × ℝ) ∈ link v i)
    (hm : m = c + 1) : ∀ i, (v i).2 * (v (i + 1)).2 < 0 := by
  obtain ⟨-, h2⟩ := crossing_count v hv x hgap
  have h3 : (crossing v).card ≤ m := by
    simpa [ZMod.card] using Finset.card_le_univ (crossing v)
  have h4 : crossing v = Finset.univ :=
    Finset.eq_univ_of_card (crossing v) (by rw [ZMod.card]; omega)
  intro i
  have hi : i ∈ crossing v := by rw [h4]; exact Finset.mem_univ i
  simp only [crossing, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hi

/-- Three points on the axis and a polygon with at most five links as above: exactly four
links cross the axis. -/
theorem four_crossings {m : ℕ} [NeZero m] (v : ZMod m → ℝ × ℝ) (hv : ∀ i, (v i).2 ≠ 0)
    (x : Fin 3 → ℝ) (hgap : ∀ j, ∃ t ∈ gap x j, ∃ i, ((t, 0) : ℝ × ℝ) ∈ link v i)
    (hm : m ≤ 5) : (crossing v).card = 4 := by
  obtain ⟨⟨k, hk⟩, h2⟩ := crossing_count v hv x hgap
  have h3 : (crossing v).card ≤ m := by
    simpa [ZMod.card] using Finset.card_le_univ (crossing v)
  omega

/-! ### An instance: the polygon of Figure 1 -/

/-- The six vertices of the polygon of Figure 1, in cyclic order. -/
noncomputable def fig1 : Fin 6 → ℝ × ℝ :=
  ![(8 / 9, 10 / 9), (24 / 7, -10 / 7), (10, 15), (-11, -20), (13, 10), (-12, -15)]

/-- The abscissa at which link `i` of this polygon meets the axis. -/
noncomputable def fig1t : Fin 6 → ℝ := ![2, 4, 1, 5, 3, 0]

/-- The weight of the second end of link `i` at this point. -/
noncomputable def fig1w : Fin 6 → ℝ := ![7 / 16, 2 / 23, 3 / 7, 2 / 3, 2 / 5, 27 / 29]

/-- The link that meets the axis at the abscissa `j`. -/
def fig1link : Fin 6 → Fin 6 := ![5, 2, 0, 4, 1, 3]

lemma fig1_off : ∀ i : Fin 6, (fig1 i).2 ≠ 0 := by
  intro i
  fin_cases i <;> norm_num [fig1]

lemma fig1_point : ∀ i : Fin 6,
    (1 - fig1w i) • fig1 i + fig1w i • fig1 (i + 1) = ((fig1t i, 0) : ℝ × ℝ) := by
  intro i
  fin_cases i <;> ext <;> norm_num [fig1, fig1w, fig1t]

lemma fig1_weight : ∀ i : Fin 6, 0 ≤ fig1w i ∧ fig1w i ≤ 1 := by
  intro i
  fin_cases i <;> norm_num [fig1w]

lemma fig1_link : ∀ j : Fin 6, fig1t (fig1link j) = ((j : ℕ) : ℝ) := by
  intro j
  fin_cases j <;> norm_num [fig1t, fig1link]

/-- The polygon of Figure 1 and the five points `(1/2, 0), ..., (9/2, 0)` satisfy the
hypotheses of `crossing_count` and `parity_lower` with `m = 6` and `c = 5`: no vertex is on
the axis, and for `j = 0, ..., 5` a link meets the axis at the abscissa `j`, which lies in
gap `j`. So the hypotheses can hold, and the bound `c + 1` is attained. -/
theorem fig1_spec :
    (∀ i : ZMod 6, ((fig1 : ZMod 6 → ℝ × ℝ) i).2 ≠ 0) ∧
    ∀ j : Fin 6, ∃ t ∈ gap (fun i : Fin 5 => ((i : ℕ) : ℝ) + 1 / 2) j,
      ∃ i : ZMod 6, ((t, 0) : ℝ × ℝ) ∈ link (fig1 : ZMod 6 → ℝ × ℝ) i := by
  refine ⟨fig1_off, fun j => ⟨((j : ℕ) : ℝ), ?_, fig1link j, ?_⟩⟩
  · intro i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : (i : ℕ) < (j : ℕ) := h
      have h'' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h'
      show ((i : ℕ) : ℝ) + 1 / 2 < ((j : ℕ) : ℝ)
      linarith
    · have h' : (j : ℕ) ≤ (i : ℕ) := h
      have h'' : ((j : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h'
      show ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) + 1 / 2
      linarith
  · have hw := fig1_weight (fig1link j)
    have hp := fig1_point (fig1link j)
    rw [fig1_link j] at hp
    exact ⟨1 - fig1w (fig1link j), fig1w (fig1link j), by linarith [hw.2], hw.1, by ring, hp⟩

end GJ61

#print axioms GJ61.even_sign_changes
#print axioms GJ61.crossing_count
#print axioms GJ61.parity_lower
#print axioms GJ61.links_ge_ev
#print axioms GJ61.all_links_cross
#print axioms GJ61.four_crossings
#print axioms GJ61.fig1_spec
