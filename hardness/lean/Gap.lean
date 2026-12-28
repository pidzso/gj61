import Mathlib

/-!
Arithmetic and plane geometry of Section 9 (Proposition 9.1 and the proof of Theorem B).

* The discs of the copies: no line meets three of the discs `D'_k`, and for `2 r < t` lines there is a disc that none of them
  meets.
* The exponent `1/74`: the choice of `a`, the inequality `|S|^c ≤ t/2`, and the step from the gap to the approximation.
* The order of `1/ε` in `t` and `m`.

Nothing here refers to drawings; the statements are about real numbers and points of the plane.
-/

namespace GJ61Hardness

open Finset

/-! ### The discs -/

/-- The first coordinate `x_k = (2k - t - 1)/(8t)` of the centre `γ_k = (x_k, 2 - x_k^2)` of the disc of copy `k`, for
`k = 1, ..., t`. -/
noncomputable def cx (t k : ℕ) : ℝ := (2 * (k : ℝ) - t - 1) / (8 * t)

/-- The line `a x + b y = c` meets the closed disc `D'_k` of radius `1/(49 t^2)` around `γ_k`. -/
def Meets (a b c : ℝ) (t k : ℕ) : Prop :=
  ∃ u v : ℝ, a * u + b * v = c ∧ (u - cx t k) ^ 2 + (v - (2 - cx t k ^ 2)) ^ 2 ≤ (1 / (49 * (t : ℝ) ^ 2)) ^ 2

/-- A point within distance `ρ` of a point of the line `a x + b y = c`, `a^2 + b^2 = 1`, has `|a x + b y - c| ≤ ρ`. -/
lemma dist_line {a b c x y u v ρ : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hl : a * u + b * v = c) (hρ : 0 ≤ ρ)
    (hd : (u - x) ^ 2 + (v - y) ^ 2 ≤ ρ ^ 2) : |a * x + b * y - c| ≤ ρ := by
  have e : (a * (u - x) + b * (v - y)) ^ 2 + (a * (v - y) - b * (u - x)) ^ 2 =
      (a ^ 2 + b ^ 2) * ((u - x) ^ 2 + (v - y) ^ 2) := by ring
  rw [hab, one_mul] at e
  have e' : a * x + b * y - c = -(a * (u - x) + b * (v - y)) := by rw [← hl]; ring
  have h1 : (a * x + b * y - c) ^ 2 ≤ ρ ^ 2 := by
    rw [e', neg_sq]
    linarith [sq_nonneg (a * (v - y) - b * (u - x))]
  rw [abs_le]
  constructor <;> nlinarith [h1, hρ]

/-- If `|e u| ≤ 2ρ ≤ B d` and `e ≥ d > 0`, then `|u| ≤ B`. -/
lemma slope_bound {e u ρ d B : ℝ} (hd : 0 < d) (he : d ≤ e) (h1 : e * u ≤ 2 * ρ) (h2 : -(2 * ρ) ≤ e * u)
    (hρ : 2 * ρ ≤ B * d) (hB : 0 ≤ B) : |u| ≤ B := by
  rw [abs_le]
  constructor
  · by_contra h
    have h' : 0 < -u - B := by linarith [not_le.1 h]
    have q1 := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ -u)
    have q2 := mul_pos hd h'
    linarith
  · by_contra h
    have h' : 0 < u - B := by linarith [not_le.1 h]
    have q1 := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ u)
    have q2 := mul_pos hd h'
    linarith

/-- If `|b| ≤ 32/49`, `|a - b s| ≤ 8/49` and `|s| ≤ 1/4`, then `a^2 + b^2 < 1`. -/
lemma norm_lt_one {a b s : ℝ} (hb : |b| ≤ 32 / 49) (hu : |a - b * s| ≤ 8 / 49) (hs : |s| ≤ 1 / 4) :
    a ^ 2 + b ^ 2 < 1 := by
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have m1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 32 / 49 - b) (by linarith : (0 : ℝ) ≤ 1 / 4 + s)
  have m2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 32 / 49 + b) (by linarith : (0 : ℝ) ≤ 1 / 4 - s)
  have m3 := mul_nonneg (by linarith : (0 : ℝ) ≤ 32 / 49 - b) (by linarith : (0 : ℝ) ≤ 1 / 4 - s)
  have m4 := mul_nonneg (by linarith : (0 : ℝ) ≤ 32 / 49 + b) (by linarith : (0 : ℝ) ≤ 1 / 4 + s)
  have ha1 : a ≤ 16 / 49 := by linarith
  have ha2 : -(16 / 49) ≤ a := by linarith
  have sa := mul_nonneg (by linarith : (0 : ℝ) ≤ 16 / 49 - a) (by linarith : (0 : ℝ) ≤ 16 / 49 + a)
  have sb := mul_nonneg (by linarith : (0 : ℝ) ≤ 32 / 49 - b) (by linarith : (0 : ℝ) ≤ 32 / 49 + b)
  linarith

/-- The differences of the values of `a x + b (2 - x^2) - c` at three points: bounds for the products with `b` and with
`a - b (x1 + x2)`. -/
lemma diff_bounds {a b c x1 x2 x3 ρ : ℝ} (e1 : 0 < x2 - x1) (e2 : 0 < x3 - x2)
    (g1 : |a * x1 + b * (2 - x1 ^ 2) - c| ≤ ρ) (g2 : |a * x2 + b * (2 - x2 ^ 2) - c| ≤ ρ)
    (g3 : |a * x3 + b * (2 - x3 ^ 2) - c| ≤ ρ) :
    ((x2 - x1) * (a - b * (x1 + x2)) ≤ 2 * ρ ∧ -(2 * ρ) ≤ (x2 - x1) * (a - b * (x1 + x2))) ∧
      ((x2 - x1) * (x3 - x2) * b ≤ 2 * ρ ∧ -(2 * ρ) ≤ (x2 - x1) * (x3 - x2) * b) := by
  obtain ⟨g1l, g1u⟩ := abs_le.1 g1
  obtain ⟨g2l, g2u⟩ := abs_le.1 g2
  obtain ⟨g3l, g3u⟩ := abs_le.1 g3
  have e3 : 0 < x3 - x1 := by linarith
  have i1 : (a * x2 + b * (2 - x2 ^ 2) - c) - (a * x1 + b * (2 - x1 ^ 2) - c) =
      (x2 - x1) * (a - b * (x1 + x2)) := by ring
  have i2 : (a * x3 + b * (2 - x3 ^ 2) - c) - (a * x2 + b * (2 - x2 ^ 2) - c) =
      (x3 - x2) * (a - b * (x2 + x3)) := by ring
  have u1 : (x2 - x1) * (a - b * (x1 + x2)) ≤ 2 * ρ := by linarith
  have u2 : -(2 * ρ) ≤ (x2 - x1) * (a - b * (x1 + x2)) := by linarith
  have w1 : (x3 - x2) * (a - b * (x2 + x3)) ≤ 2 * ρ := by linarith
  have w2 : -(2 * ρ) ≤ (x3 - x2) * (a - b * (x2 + x3)) := by linarith
  have id : (x2 - x1) * (x3 - x2) * b * (x3 - x1) =
      (x2 - x1) * (a - b * (x1 + x2)) * (x3 - x2) - (x3 - x2) * (a - b * (x2 + x3)) * (x2 - x1) := by ring
  have p1 := mul_le_mul_of_nonneg_right u1 e2.le
  have p2 := mul_le_mul_of_nonneg_right w2 e1.le
  have p3 := mul_le_mul_of_nonneg_right w1 e1.le
  have p4 := mul_le_mul_of_nonneg_right u2 e2.le
  have k1 : (x2 - x1) * (x3 - x2) * b * (x3 - x1) ≤ 2 * ρ * (x3 - x1) := by
    rw [id]
    linarith
  have k2 : -(2 * ρ) * (x3 - x1) ≤ (x2 - x1) * (x3 - x2) * b * (x3 - x1) := by
    rw [id]
    linarith
  exact ⟨⟨u1, u2⟩, le_of_mul_le_mul_right k1 e3, le_of_mul_le_mul_right k2 e3⟩

/-- Three points of the parabola `y = 2 - x^2` with `|x| ≤ 1/8` whose first coordinates differ by at least `d`: no line passes
within `ρ` of all three, if `2ρ ≤ (32/49) d^2` and `2ρ ≤ (8/49) d`. -/
lemma three_discs_core {a b c x1 x2 x3 ρ d : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hd : 0 < d)
    (hρ1 : 2 * ρ ≤ 32 / 49 * d ^ 2) (hρ2 : 2 * ρ ≤ 8 / 49 * d)
    (h12 : x1 + d ≤ x2) (h23 : x2 + d ≤ x3) (hx1 : -(1 / 8) ≤ x1) (hx3 : x3 ≤ 1 / 8)
    (g1 : |a * x1 + b * (2 - x1 ^ 2) - c| ≤ ρ) (g2 : |a * x2 + b * (2 - x2 ^ 2) - c| ≤ ρ)
    (g3 : |a * x3 + b * (2 - x3 ^ 2) - c| ≤ ρ) : False := by
  have e1 : 0 < x2 - x1 := by linarith
  have e2 : 0 < x3 - x2 := by linarith
  obtain ⟨⟨u1, u2⟩, v1, v2⟩ := diff_bounds e1 e2 g1 g2 g3
  have q1 := mul_nonneg (sub_nonneg.2 (by linarith : d ≤ x2 - x1)) hd.le
  have q2 := mul_nonneg e1.le (sub_nonneg.2 (by linarith : d ≤ x3 - x2))
  have hdd : d ^ 2 ≤ (x2 - x1) * (x3 - x2) := by linarith
  have hb : |b| ≤ 32 / 49 := slope_bound (pow_pos hd 2) hdd v1 v2 hρ1 (by norm_num)
  have hu : |a - b * (x1 + x2)| ≤ 8 / 49 := slope_bound hd (by linarith) u1 u2 hρ2 (by norm_num)
  have hs : |x1 + x2| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have := norm_lt_one hb hu hs
  linarith

/-- Consecutive centres have first coordinates at distance `1/(4t)`. -/
lemma cx_step {t j k : ℕ} (h : j < k) : cx t j + 1 / (4 * (t : ℝ)) ≤ cx t k := by
  have hk : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
  have e : cx t k - (cx t j + 1 / (4 * (t : ℝ))) = ((k : ℝ) - j - 1) * ((t : ℝ)⁻¹ / 4) := by
    unfold cx
    ring
  have h0 : 0 ≤ ((k : ℝ) - j - 1) * ((t : ℝ)⁻¹ / 4) := mul_nonneg (by linarith) (by positivity)
  linarith

/-- Proposition 9.1, "No line meets three of the discs `D'_k`": a line `a x + b y = c` with `a^2 + b^2 = 1` does not meet
the discs of radius `1/(49 t^2)` around three of the centres `γ_1, ..., γ_t`. -/
theorem no_line_three_discs {t k1 k2 k3 : ℕ} (h1 : 1 ≤ k1) (h12 : k1 < k2) (h23 : k2 < k3) (h3 : k3 ≤ t)
    {a b c : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (m1 : Meets a b c t k1) (m2 : Meets a b c t k2) (m3 : Meets a b c t k3) :
    False := by
  have tpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have t1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have ipos : (0 : ℝ) < (t : ℝ)⁻¹ := inv_pos.2 tpos
  have it : (t : ℝ)⁻¹ * t = 1 := inv_mul_cancel₀ tpos.ne'
  have i1 : (t : ℝ)⁻¹ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left t1 ipos.le]
  have hρ0 : (0 : ℝ) ≤ 1 / (49 * (t : ℝ) ^ 2) := by positivity
  have g : ∀ k, Meets a b c t k → |a * cx t k + b * (2 - cx t k ^ 2) - c| ≤ 1 / (49 * (t : ℝ) ^ 2) := by
    rintro k ⟨u, v, hl, hd⟩
    exact dist_line hab hl hρ0 hd
  have r1 : 2 * (1 / (49 * (t : ℝ) ^ 2)) ≤ 32 / 49 * (1 / (4 * (t : ℝ))) ^ 2 := le_of_eq (by ring)
  have r2 : 2 * (1 / (49 * (t : ℝ) ^ 2)) ≤ 8 / 49 * (1 / (4 * (t : ℝ))) := by
    have e1 : 2 * (1 / (49 * (t : ℝ) ^ 2)) = 2 / 49 * ((t : ℝ)⁻¹) ^ 2 := by ring
    have e2 : 8 / 49 * (1 / (4 * (t : ℝ))) = 2 / 49 * (t : ℝ)⁻¹ := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left i1 ipos.le]
  have c1 : (1 : ℝ) ≤ k1 := by exact_mod_cast h1
  have c3 : (k3 : ℝ) ≤ t := by exact_mod_cast h3
  have b1 : -(1 / 8) ≤ cx t k1 := by
    have e : cx t k1 = (2 * (k1 : ℝ) - t - 1) * ((t : ℝ)⁻¹ / 8) := by
      unfold cx
      ring
    rw [e]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (k1 : ℝ) - 1) ipos.le]
  have b3 : cx t k3 ≤ 1 / 8 := by
    have e : cx t k3 = (2 * (k3 : ℝ) - t - 1) * ((t : ℝ)⁻¹ / 8) := by
      unfold cx
      ring
    rw [e]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (t : ℝ) - 2 * k3 + 1) ipos.le]
  exact three_discs_core hab (by positivity) r1 r2 (cx_step h12) (cx_step h23) b1 b3 (g _ m1) (g _ m2) (g _ m3)

/-- The same for any line `a x + b y = c`, `(a, b) ≠ (0, 0)`. -/
theorem no_line_three_discs' {t k1 k2 k3 : ℕ} (h1 : 1 ≤ k1) (h12 : k1 < k2) (h23 : k2 < k3) (h3 : k3 ≤ t)
    {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (m1 : Meets a b c t k1) (m2 : Meets a b c t k2) (m3 : Meets a b c t k3) :
    False := by
  have hn : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := mul_self_pos.2 h
      nlinarith [sq_nonneg b]
    · have := mul_self_pos.2 h
      nlinarith [sq_nonneg a]
  obtain ⟨n, hnd⟩ : ∃ n : ℝ, n = Real.sqrt (a ^ 2 + b ^ 2) := ⟨_, rfl⟩
  have npos : 0 < n := by rw [hnd]; exact Real.sqrt_pos.2 hn
  have nsq : n ^ 2 = a ^ 2 + b ^ 2 := by rw [hnd]; exact Real.sq_sqrt hn.le
  have hab' : (a / n) ^ 2 + (b / n) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, nsq, div_self hn.ne']
  have tr : ∀ k, Meets a b c t k → Meets (a / n) (b / n) (c / n) t k := by
    rintro k ⟨u, v, hl, hd⟩
    refine ⟨u, v, ?_, hd⟩
    rw [← hl]
    ring
  exact no_line_three_discs h1 h12 h23 h3 hab' (tr _ m1) (tr _ m2) (tr _ m3)

/-- Proposition 9.1, Step 3: each line meets at most two of the discs `D'_1, ..., D'_t`. -/
theorem card_meets_le_two (t : ℕ) {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (s : Finset ℕ)
    (hs : ∀ k ∈ s, 1 ≤ k ∧ k ≤ t ∧ Meets a b c t k) : s.card ≤ 2 := by
  by_contra h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.1 (not_le.1 h)
  have key : ∀ p q r : ℕ, p ∈ s → q ∈ s → r ∈ s → p < q → q < r → False := fun p q r hp hq hr hpq hqr =>
    no_line_three_discs' (hs p hp).1 hpq hqr (hs r hr).2.1 hab (hs p hp).2.2 (hs q hq).2.2 (hs r hr).2.2
  rcases lt_or_gt_of_ne hxy with a1 | a1 <;> rcases lt_or_gt_of_ne hxz with a2 | a2 <;>
    rcases lt_or_gt_of_ne hyz with a3 | a3
  · exact key x y z hx hy hz a1 a3
  · exact key x z y hx hz hy a2 a3
  · omega
  · exact key z x y hz hx hy a2 a1
  · exact key y x z hy hx hz a1 a2
  · omega
  · exact key y z x hy hz hx a3 a2
  · exact key z y x hz hy hx a3 a1

/-- Proposition 9.1, Step 3: if `2 r < t`, then for any `r` lines there is a disc `D'_k`, `1 ≤ k ≤ t`, that none of them
meets. -/
theorem exists_clean_disc {r t : ℕ} (hr : 2 * r < t) (a b c : Fin r → ℝ) (hab : ∀ i, a i ≠ 0 ∨ b i ≠ 0) :
    ∃ k, 1 ≤ k ∧ k ≤ t ∧ ∀ i, ¬ Meets (a i) (b i) (c i) t k := by
  classical
  by_contra hno
  have hall : ∀ k ∈ Finset.Icc 1 t, k ∈ (univ : Finset (Fin r)).biUnion
      fun i => (Finset.Icc 1 t).filter fun k => Meets (a i) (b i) (c i) t k := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
    by_contra hk'
    refine hno ⟨k, hk1, hk2, fun i hi => hk' ?_⟩
    exact Finset.mem_biUnion.2 ⟨i, mem_univ i, Finset.mem_filter.2 ⟨hk, hi⟩⟩
  have h1 := Finset.card_le_card hall
  have h2 : ((univ : Finset (Fin r)).biUnion
      fun i => (Finset.Icc 1 t).filter fun k => Meets (a i) (b i) (c i) t k).card ≤ ∑ _i : Fin r, 2 :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun i _ => card_meets_le_two t (hab i) _ fun k hk =>
      ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1, (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).2,
        (Finset.mem_filter.1 hk).2⟩)
  rw [Nat.card_Icc] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-! ### The exponent of Theorem B -/

/-- Proof of Theorem B: for `0 < c < 1/74` there is an integer `a ≥ 1` with `a (1 - 74 c) > 24 c`. -/
theorem exists_exponent {c : ℝ} (hc0 : 0 < c) (hc : c < 1 / 74) : ∃ a : ℕ, 1 ≤ a ∧ 24 * c < a * (1 - 74 * c) := by
  have h : 0 < 1 - 74 * c := by linarith
  obtain ⟨a, ha⟩ := exists_nat_gt (24 * c / (1 - 74 * c))
  have hpos : (0 : ℝ) < a := lt_trans (div_pos (by linarith) h) ha
  have h0 : 0 < a := by exact_mod_cast hpos
  refine ⟨a, by omega, ?_⟩
  rwa [div_lt_iff₀ h] at ha

/-- Proof of Theorem B: if `|S| ≤ C m^E` and `E c < a`, then `|S|^c ≤ m^a / 2` and `m^a ≥ 3` for all large `m`. In the
paper `E = 74 a + 24` and `t = m^a`. -/
theorem gap_exponent {C c : ℝ} {a E : ℕ} (hC : 0 < C) (hc : 0 < c) (ha : 1 ≤ a) (hE : (E : ℝ) * c < a) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∀ s : ℝ, 0 ≤ s → s ≤ C * (m : ℝ) ^ E →
      s ^ c ≤ (m : ℝ) ^ a / 2 ∧ (3 : ℝ) ≤ (m : ℝ) ^ a := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (a : ℝ) - E * c := ⟨_, rfl⟩
  have δpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * C ^ c := ⟨_, rfl⟩
  have Cc : 0 < C ^ c := Real.rpow_pos_of_pos hC c
  have Bpos : 0 < B := by rw [hB]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (B ^ (1 / δ))
  refine ⟨max n 3, fun m hm s hs hsm => ?_⟩
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_right n 3) hm
  have hnm : (n : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_left n 3) hm
  have hmn : B ^ (1 / δ) ≤ m := by linarith
  have mpos : (0 : ℝ) < m := by linarith
  have k1 : B ≤ (m : ℝ) ^ δ := by
    have h1 : (B ^ (1 / δ)) ^ δ ≤ (m : ℝ) ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg Bpos.le _) hmn δpos.le
    rwa [← Real.rpow_mul Bpos.le, one_div_mul_cancel δpos.ne', Real.rpow_one] at h1
  have e : (a : ℝ) = δ + E * c := by rw [hδ]; ring
  have k2 : (m : ℝ) ^ a = (m : ℝ) ^ δ * (m : ℝ) ^ ((E : ℝ) * c) := by
    rw [← Real.rpow_natCast, e, Real.rpow_add mpos]
  have k3 : s ^ c ≤ C ^ c * (m : ℝ) ^ ((E : ℝ) * c) := by
    have h1 : s ^ c ≤ (C * (m : ℝ) ^ E) ^ c := Real.rpow_le_rpow hs hsm hc.le
    rwa [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul mpos.le] at h1
  have k4 : (0 : ℝ) < (m : ℝ) ^ ((E : ℝ) * c) := Real.rpow_pos_of_pos mpos _
  constructor
  · rw [k2]
    have h5 : B * (m : ℝ) ^ ((E : ℝ) * c) ≤ (m : ℝ) ^ δ * (m : ℝ) ^ ((E : ℝ) * c) :=
      mul_le_mul_of_nonneg_right k1 k4.le
    rw [hB] at h5
    linarith
  · have h6 : (m : ℝ) ^ 1 ≤ (m : ℝ) ^ a := pow_le_pow_right₀ (by linarith) ha
    rw [pow_one] at h6
    linarith

/-- Proof of Theorem B with the exponents of the paper: `|S| ≤ C m^(74a+24)`, `a (1 - 74c) > 24c`. -/
theorem gap_exponent_74 {C c : ℝ} {a : ℕ} (hC : 0 < C) (hc : 0 < c) (ha : 1 ≤ a) (hac : 24 * c < a * (1 - 74 * c)) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∀ s : ℝ, 0 ≤ s → s ≤ C * (m : ℝ) ^ (74 * a + 24) →
      s ^ c ≤ (m : ℝ) ^ a / 2 ∧ (3 : ℝ) ≤ (m : ℝ) ^ a := by
  refine gap_exponent hC hc ha ?_
  push_cast
  linarith

/-- Proof of Theorem B, second statement: let `c < c'`. For all large `s = |S|`, a number `v` with `|v - L| ≤ s^c` tells
`L = K` from `L ≥ K + s^c'`: in the first case `v ≤ K + s^c`, in the second `v > K + s^c`. -/
theorem approx_decides {c c' : ℝ} (hcc : c < c') :
    ∃ s0 : ℝ, ∀ s : ℝ, s0 < s → ∀ K L v : ℝ, |v - L| ≤ s ^ c →
      (L = K → v ≤ K + s ^ c) ∧ (K + s ^ c' ≤ L → K + s ^ c < v) := by
  have η : 0 < c' - c := by linarith
  refine ⟨(2 : ℝ) ^ (1 / (c' - c)), fun s hs K L v hv => ?_⟩
  have s0pos : (0 : ℝ) < (2 : ℝ) ^ (1 / (c' - c)) := Real.rpow_pos_of_pos (by norm_num) _
  have spos : 0 < s := lt_trans s0pos hs
  have hbig : 2 < s ^ (c' - c) := by
    have h1 : ((2 : ℝ) ^ (1 / (c' - c))) ^ (c' - c) < s ^ (c' - c) := Real.rpow_lt_rpow s0pos.le hs η
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel η.ne', Real.rpow_one] at h1
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have e : s ^ c' = s ^ (c' - c) * s ^ c := by
    rw [← Real.rpow_add spos]
    congr 1
    ring
  have p : 0 < s ^ c := Real.rpow_pos_of_pos spos c
  have h3 := mul_lt_mul_of_pos_right hbig p
  rw [← e] at h3
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h] at h2
    linarith
  · linarith

/-! ### The scales -/

/-- Proof of Theorem B: with `N = t m`, `Q = 832000 t^2 N`, `1/κ = 144 Q^4` and `1/ε = 1000 t / κ^3`, the number `1/ε` is a
constant times `t^37 m^12`. -/
theorem scale_eps (t m : ℝ) :
    1000 * t * (144 * (832000 * t ^ 2 * (t * m)) ^ 4) ^ 3 = 1000 * 144 ^ 3 * 832000 ^ 12 * (t ^ 37 * m ^ 12) := by
  ring

end GJ61Hardness

#print axioms GJ61Hardness.no_line_three_discs
#print axioms GJ61Hardness.no_line_three_discs'
#print axioms GJ61Hardness.card_meets_le_two
#print axioms GJ61Hardness.exists_clean_disc
#print axioms GJ61Hardness.exists_exponent
#print axioms GJ61Hardness.gap_exponent
#print axioms GJ61Hardness.gap_exponent_74
#print axioms GJ61Hardness.approx_decides
#print axioms GJ61Hardness.scale_eps
