import Mathlib

/-!
Eight points of the plane with increasing abscissae, no three on a line: one line
separates three consecutive pairs, or a path with two links separates four pairs.
The points are `q 0, ..., q 7`, so `q i` is the point with number `i + 1` of the paper.
-/

namespace GJ61

/-- The line `y = m x + k` contains none of the eight points. -/
def Avoids (m k : ℝ) (q : Fin 8 → ℝ × ℝ) : Prop :=
  ∀ i, (q i).2 ≠ m * (q i).1 + k

/-- The points `p` and `r` lie on different sides of the line `y = m x + k`. -/
def Separates (m k : ℝ) (p r : ℝ × ℝ) : Prop :=
  (p.2 < m * p.1 + k ∧ m * r.1 + k < r.2) ∨ (m * p.1 + k < p.2 ∧ r.2 < m * r.1 + k)

/-- No three of the eight points lie on a line (vertical lines included). -/
def NoThreeOnLine (q : Fin 8 → ℝ × ℝ) : Prop :=
  ∀ i j l : Fin 8, i ≠ j → i ≠ l → j ≠ l → ¬ Collinear ℝ {q i, q j, q l}

/-- One line that contains none of the eight points separates `q a` from `q b`,
`q c` from `q d`, and `q e` from `q f`. -/
def OneLine (q : Fin 8 → ℝ × ℝ) (a b c d e f : Fin 8) : Prop :=
  ∃ m k : ℝ, Avoids m k q ∧ Separates m k (q a) (q b) ∧ Separates m k (q c) (q d) ∧
    Separates m k (q e) (q f)

/-- Two different lines that contain none of the eight points meet at an abscissa `X`
strictly between those of the fourth and the fifth point; the first separates the first two
of the four consecutive pairs, the second the last two. -/
def TwoLinks (q : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ m k m' k' X : ℝ, Avoids m k q ∧ Avoids m' k' q ∧ m ≠ m' ∧
    (q 3).1 < X ∧ X < (q 4).1 ∧ m * X + k = m' * X + k' ∧
    Separates m k (q 0) (q 1) ∧ Separates m k (q 2) (q 3) ∧
    Separates m' k' (q 4) (q 5) ∧ Separates m' k' (q 6) (q 7)

/-- Height of the point `p` above the line `y = m x + k`. -/
def ht (m k : ℝ) (p : ℝ × ℝ) : ℝ := p.2 - (m * p.1 + k)

/-- Twice the signed area of the triangle `p r s`. -/
def area (p r s : ℝ × ℝ) : ℝ := (r.1 - p.1) * (s.2 - p.2) - (s.1 - p.1) * (r.2 - p.2)

lemma separates_of_ht {m k : ℝ} {p r : ℝ × ℝ} (h : ht m k p * ht m k r < 0) :
    Separates m k p r := by
  unfold ht at h
  rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩

lemma avoids_of_ht {m k : ℝ} {q : Fin 8 → ℝ × ℝ} (h : ∀ i, ht m k (q i) ≠ 0) :
    Avoids m k q := by
  intro i hi
  exact h i (by unfold ht; linarith)

/-- The line through two points with different abscissae. -/
lemma line_through {p r : ℝ × ℝ} (h : p.1 < r.1) :
    ∃ m k : ℝ, ht m k p = 0 ∧ ht m k r = 0 ∧
      ∀ s : ℝ × ℝ, ht m k s * (r.1 - p.1) = area p r s := by
  have h0 : r.1 - p.1 ≠ 0 := by linarith
  refine ⟨(r.2 - p.2) / (r.1 - p.1), p.2 - (r.2 - p.2) / (r.1 - p.1) * p.1, ?_, ?_, ?_⟩
  · unfold ht; ring
  · unfold ht; field_simp; ring
  · intro s; unfold ht area; field_simp; ring

/-- Three points on a line that is not vertical are collinear. -/
lemma collinear_of_ht {m k : ℝ} {p r s : ℝ × ℝ} (hp : ht m k p = 0) (hr : ht m k r = 0)
    (hs : ht m k s = 0) : Collinear ℝ {p, r, s} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(0, k), (1, m), ?_⟩
  have key : ∀ u : ℝ × ℝ, ht m k u = 0 → ∃ t : ℝ, u = t • ((1, m) : ℝ × ℝ) +ᵥ ((0, k) : ℝ × ℝ) := by
    intro u hu
    refine ⟨u.1, ?_⟩
    unfold ht at hu
    ext
    · simp
    · simp; linarith
  intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · exact key _ hp
  · exact key _ hr
  · exact key _ hs

/-- A line through two of the points can be moved by an arbitrarily small amount such that
the heights of the other points keep their signs and the heights of the two points get
prescribed signs. -/
lemma perturb (q : Fin 8 → ℝ × ℝ) {a b : Fin 8} (hab : (q a).1 < (q b).1) {m k : ℝ}
    (ha : ht m k (q a) = 0) (hb : ht m k (q b) = 0)
    (hne : ∀ i, i ≠ a → i ≠ b → ht m k (q i) ≠ 0)
    {sa sb : ℝ} (hsa : sa ≠ 0) (hsb : sb ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m' k' : ℝ, (∀ i, i ≠ a → i ≠ b → 0 < ht m k (q i) * ht m' k' (q i)) ∧
      0 < sa * ht m' k' (q a) ∧ 0 < sb * ht m' k' (q b) ∧
      ∀ i, |ht m' k' (q i) - ht m k (q i)| < ε := by
  have h0 : (q b).1 - (q a).1 ≠ 0 := by linarith
  obtain ⟨u, v, hua, hub⟩ : ∃ u v : ℝ, u * (q a).1 + v = sa ∧ u * (q b).1 + v = sb := by
    refine ⟨(sb - sa) / ((q b).1 - (q a).1),
      sa - (sb - sa) / ((q b).1 - (q a).1) * (q a).1, by ring, ?_⟩
    field_simp
    ring
  have hsmall : ∀ (g η : ℝ), 0 < η → ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), |t * g| < η := by
    intro g η hη
    have hc : Filter.Tendsto (fun t : ℝ => |t * g|) (nhds 0) (nhds 0) := by
      have : Continuous (fun t : ℝ => |t * g|) := by fun_prop
      simpa using this.tendsto 0
    exact (hc.eventually (gt_mem_nhds hη)).filter_mono nhdsWithin_le_nhds
  have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, |t * (u * (q i).1 + v)| < ε :=
    Filter.eventually_all.mpr fun i => hsmall _ _ hε
  have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, i ≠ a → i ≠ b →
      |t * (u * (q i).1 + v)| < |ht m k (q i)| := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases hia : i = a
    · exact Filter.Eventually.of_forall fun t h => absurd hia h
    by_cases hib : i = b
    · exact Filter.Eventually.of_forall fun t _ h => absurd hib h
    exact (hsmall _ _ (abs_pos.mpr (hne i hia hib))).mono fun t ht _ _ => ht
  have h3 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((h1.and h2).and h3).exists
  have hh : ∀ i, ht (m - t * u) (k - t * v) (q i) = ht m k (q i) + t * (u * (q i).1 + v) := by
    intro i; unfold ht; ring
  refine ⟨m - t * u, k - t * v, ?_, ?_, ?_, ?_⟩
  · intro i hia hib
    rw [hh]
    have h4 := ht2 i hia hib
    rcases lt_or_gt_of_ne (hne i hia hib) with h5 | h5
    · rw [abs_of_neg h5] at h4
      have := (abs_lt.mp h4).2
      exact mul_pos_of_neg_of_neg h5 (by linarith)
    · rw [abs_of_pos h5] at h4
      have := (abs_lt.mp h4).1
      exact mul_pos h5 (by linarith)
  · rw [hh, ha, hua]
    have : 0 < sa * sa := mul_self_pos.mpr hsa
    nlinarith [mul_pos ht3 this]
  · rw [hh, hb, hub]
    have : 0 < sb * sb := mul_self_pos.mpr hsb
    nlinarith [mul_pos ht3 this]
  · intro i
    rw [hh]
    simpa using ht1 i

lemma opposite {u p r : ℝ} (h1 : 0 < -u * p) (h2 : 0 < u * r) : p * r < 0 := by
  by_contra h
  push Not at h
  have h3 : 0 < (-u * p) * (u * r) := mul_pos h1 h2
  nlinarith [mul_nonneg (mul_self_nonneg u) h]

lemma pos_trans {u v w : ℝ} (h1 : 0 < u * v) (h2 : 0 < v * w) : 0 < u * w := by
  by_contra h
  push Not at h
  have h3 : 0 < (u * v) * (v * w) := mul_pos h1 h2
  nlinarith [mul_nonneg (mul_self_nonneg v) (neg_nonneg.mpr h)]

section
variable {q : Fin 8 → ℝ × ℝ}

lemma area_ne (hx : StrictMono fun i => (q i).1) (hq : NoThreeOnLine q) {a b c : Fin 8}
    (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) : area (q a) (q b) (q c) ≠ 0 := by
  intro h
  have hlt : (q a).1 < (q b).1 := hx hab
  obtain ⟨m, k, h1, h2, h3⟩ := line_through hlt
  have h4 := h3 (q c)
  rw [h] at h4
  have h5 : ht m k (q c) = 0 := by
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact h5
    · linarith
  exact hq a b c hab.ne hca.symm hcb.symm (collinear_of_ht h1 h2 h5)

/-- If the line through `q p` and `q r` has `q c` and `q d` on different sides, then a line
close to it separates `q p` from `q p'`, `q r` from `q r'`, and `q c` from `q d`. -/
lemma three_of_area (hx : StrictMono fun i => (q i).1) (hq : NoThreeOnLine q)
    {p p' r r' c d : Fin 8} (hpr : p < r) (h1 : p' ≠ p) (h2 : p' ≠ r) (h3 : r' ≠ p)
    (h4 : r' ≠ r) (h5 : c ≠ p) (h6 : c ≠ r) (h7 : d ≠ p) (h8 : d ≠ r)
    (hD : area (q p) (q r) (q c) * area (q p) (q r) (q d) < 0) :
    ∃ m k : ℝ, Avoids m k q ∧ ht m k (q p) * ht m k (q p') < 0 ∧
      ht m k (q r) * ht m k (q r') < 0 ∧ ht m k (q c) * ht m k (q d) < 0 := by
  have hlt : (q p).1 < (q r).1 := hx hpr
  obtain ⟨m, k, hp, hr, hA⟩ := line_through hlt
  have hne : ∀ i, i ≠ p → i ≠ r → ht m k (q i) ≠ 0 := by
    intro i hip hir h0
    apply area_ne hx hq hpr hip hir
    rw [← hA, h0, zero_mul]
  obtain ⟨m', k', g1, g2, g3, -⟩ := perturb q hlt hp hr hne
    (neg_ne_zero.mpr (hne p' h1 h2)) (neg_ne_zero.mpr (hne r' h3 h4)) one_pos
  refine ⟨m', k', avoids_of_ht ?_, opposite g2 (g1 p' h1 h2), opposite g3 (g1 r' h3 h4), ?_⟩
  · intro i h0
    by_cases hip : i = p
    · subst hip; rw [h0, mul_zero] at g2; exact lt_irrefl _ g2
    by_cases hir : i = r
    · subst hir; rw [h0, mul_zero] at g3; exact lt_irrefl _ g3
    have := g1 i hip hir
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  · have hcd : ht m k (q c) * ht m k (q d) < 0 := by
      rw [← hA, ← hA] at hD
      by_contra h
      push Not at h
      nlinarith [mul_nonneg h (mul_self_nonneg ((q r).1 - (q p).1))]
    have hc := g1 c h5 h6
    have hd := g1 d h7 h8
    by_contra h
    push Not at h
    nlinarith [mul_pos hc hd, mul_nonneg (neg_nonneg.mpr hcd.le) h]

/-- If no line separates the three pairs, then the line through a point of one pair and a
point of another has the two points of the third pair on the same side. -/
lemma same_side (hx : StrictMono fun i => (q i).1) (hq : NoThreeOnLine q)
    {p p' r r' c d : Fin 8} (hpr : p < r) (h1 : p' ≠ p) (h2 : p' ≠ r) (h3 : r' ≠ p)
    (h4 : r' ≠ r) (h5 : c ≠ p) (h6 : c ≠ r) (h7 : d ≠ p) (h8 : d ≠ r)
    (hno : ¬ ∃ m k : ℝ, Avoids m k q ∧ ht m k (q p) * ht m k (q p') < 0 ∧
      ht m k (q r) * ht m k (q r') < 0 ∧ ht m k (q c) * ht m k (q d) < 0) :
    0 < area (q p) (q r) (q c) * area (q p) (q r) (q d) := by
  have hn := mul_ne_zero (area_ne hx hq hpr h5 h6) (area_ne hx hq hpr h7 h8)
  rcases lt_or_gt_of_ne hn with h | h
  · exact absurd (three_of_area hx hq hpr h1 h2 h3 h4 h5 h6 h7 h8 h) hno
  · exact h

end

/-- Two lines whose order changes between two abscissae meet strictly between them. -/
lemma meet {m k m' k' x z : ℝ} (hxz : x < z)
    (h : ((m * x + k) - (m' * x + k')) * ((m * z + k) - (m' * z + k')) < 0) :
    m ≠ m' ∧ ∃ X, x < X ∧ X < z ∧ m * X + k = m' * X + k' := by
  have hm : m ≠ m' := by
    rintro rfl
    nlinarith [mul_self_nonneg (k - k')]
  have hm0 : m - m' ≠ 0 := sub_ne_zero.mpr hm
  obtain ⟨X, hX⟩ : ∃ X, (m - m') * X = k' - k := ⟨(k' - k) / (m - m'), by field_simp⟩
  have h1 : (m - m') * (m - m') * ((x - X) * (z - X)) < 0 := by
    have e : ((m * x + k) - (m' * x + k')) * ((m * z + k) - (m' * z + k')) =
        ((m - m') * x - (k' - k)) * ((m - m') * z - (k' - k)) := by ring
    rw [e, ← hX] at h
    linarith [h, show ((m - m') * x - (m - m') * X) * ((m - m') * z - (m - m') * X) =
      (m - m') * (m - m') * ((x - X) * (z - X)) by ring]
  have h2 : (x - X) * (z - X) < 0 := by
    by_contra h3
    push Not at h3
    nlinarith [mul_nonneg (mul_self_nonneg (m - m')) h3]
  refine ⟨hm, X, ?_, ?_, by linarith⟩
  · rcases mul_neg_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  · rcases mul_neg_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith

/-- The case in which the three middle segments are all high or all low. -/
lemma twoLinks_of_area {q : Fin 8 → ℝ × ℝ} (hx : StrictMono fun i => (q i).1)
    (hq : NoThreeOnLine q)
    (hD : 0 < area (q 0) (q 3) (q 4) * area (q 4) (q 6) (q 3)) : TwoLinks q := by
  have l1 : (q 0).1 < (q 3).1 := hx (by decide)
  have l2 : (q 4).1 < (q 6).1 := hx (by decide)
  have l3 : (q 3).1 < (q 4).1 := hx (by decide)
  obtain ⟨m, k, a0, a3, hA⟩ := line_through l1
  obtain ⟨n, j, b4, b6, hB⟩ := line_through l2
  have hne : ∀ i, i ≠ 0 → i ≠ 3 → ht m k (q i) ≠ 0 := by
    intro i hip hir h0
    apply area_ne hx hq (show (0 : Fin 8) < 3 by decide) hip hir
    rw [← hA, h0, zero_mul]
  have hne' : ∀ i, i ≠ 4 → i ≠ 6 → ht n j (q i) ≠ 0 := by
    intro i hip hir h0
    apply area_ne hx hq (show (4 : Fin 8) < 6 by decide) hip hir
    rw [← hB, h0, zero_mul]
  have n4 := hne 4 (by decide) (by decide)
  have n3 := hne' 3 (by decide) (by decide)
  have hs : 0 < ht m k (q 4) * ht n j (q 3) := by
    rw [← hA, ← hB] at hD
    by_contra h
    push Not at h
    have hp : 0 < ((q 3).1 - (q 0).1) * ((q 6).1 - (q 4).1) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [mul_nonneg hp.le (neg_nonneg.mpr h)]
  obtain ⟨ε, hε, e4, e3⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ |ht m k (q 4)| ∧ 2 * ε ≤ |ht n j (q 3)| := by
    refine ⟨min |ht m k (q 4)| |ht n j (q 3)| / 2,
      half_pos (lt_min (abs_pos.mpr n4) (abs_pos.mpr n3)), ?_, ?_⟩
    · linarith [min_le_left |ht m k (q 4)| |ht n j (q 3)|]
    · linarith [min_le_right |ht m k (q 4)| |ht n j (q 3)|]
  obtain ⟨m', k', f1, f2, f3, f4⟩ := perturb q l1 a0 a3 hne
    (neg_ne_zero.mpr (hne 1 (by decide) (by decide)))
    (neg_ne_zero.mpr (hne 2 (by decide) (by decide))) hε
  obtain ⟨n', j', g1, g2, g3, g4⟩ := perturb q l2 b4 b6 hne'
    (neg_ne_zero.mpr (hne' 5 (by decide) (by decide)))
    (neg_ne_zero.mpr (hne' 7 (by decide) (by decide))) hε
  have hav : Avoids m' k' q := by
    refine avoids_of_ht fun i h0 => ?_
    by_cases hip : i = 0
    · subst hip; rw [h0, mul_zero] at f2; exact lt_irrefl _ f2
    by_cases hir : i = 3
    · subst hir; rw [h0, mul_zero] at f3; exact lt_irrefl _ f3
    have := f1 i hip hir
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  have hav' : Avoids n' j' q := by
    refine avoids_of_ht fun i h0 => ?_
    by_cases hip : i = 4
    · subst hip; rw [h0, mul_zero] at g2; exact lt_irrefl _ g2
    by_cases hir : i = 6
    · subst hir; rw [h0, mul_zero] at g3; exact lt_irrefl _ g3
    have := g1 i hip hir
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  have hcross : ((m' * (q 3).1 + k') - (n' * (q 3).1 + j')) *
      ((m' * (q 4).1 + k') - (n' * (q 4).1 + j')) < 0 := by
    have r1 : (m' * (q 3).1 + k') - (n' * (q 3).1 + j') =
        ht n' j' (q 3) - ht m' k' (q 3) := by unfold ht; ring
    have r2 : (m' * (q 4).1 + k') - (n' * (q 4).1 + j') =
        ht n' j' (q 4) - ht m' k' (q 4) := by unfold ht; ring
    rw [r1, r2]
    have s1 := abs_lt.mp (f4 3)
    have s2 := abs_lt.mp (f4 4)
    have s3 := abs_lt.mp (g4 3)
    have s4 := abs_lt.mp (g4 4)
    rw [a3] at s1
    rw [b4] at s4
    rcases mul_pos_iff.mp hs with ⟨p4, p3⟩ | ⟨p4, p3⟩
    · rw [abs_of_pos p4] at e4
      rw [abs_of_pos p3] at e3
      exact mul_neg_of_pos_of_neg (by linarith [s1.1, s1.2, s3.1, s3.2])
        (by linarith [s2.1, s2.2, s4.1, s4.2])
    · rw [abs_of_neg p4] at e4
      rw [abs_of_neg p3] at e3
      exact mul_neg_of_neg_of_pos (by linarith [s1.1, s1.2, s3.1, s3.2])
        (by linarith [s2.1, s2.2, s4.1, s4.2])
  obtain ⟨hm, X, X1, X2, X3⟩ := meet l3 hcross
  refine ⟨m', k', n', j', X, hav, hav', hm, X1, X2, X3, separates_of_ht ?_,
    separates_of_ht ?_, separates_of_ht ?_, separates_of_ht ?_⟩
  · exact opposite f2 (f1 1 (by decide) (by decide))
  · rw [mul_comm]; exact opposite f3 (f1 2 (by decide) (by decide))
  · exact opposite g2 (g1 5 (by decide) (by decide))
  · exact opposite g3 (g1 7 (by decide) (by decide))

/-- Eight points with increasing abscissae, no three on a line: one line separates three
consecutive pairs that begin with the first, the second or the third point, or a path with
two links that bends between the fourth and the fifth point separates the four pairs. -/
theorem eight_points (q : Fin 8 → ℝ × ℝ) (hx : StrictMono fun i => (q i).1)
    (hq : NoThreeOnLine q) :
    (OneLine q 0 1 2 3 4 5 ∨ OneLine q 1 2 3 4 5 6 ∨ OneLine q 2 3 4 5 6 7) ∨ TwoLinks q := by
  by_cases h1 : OneLine q 0 1 2 3 4 5
  · exact Or.inl (Or.inl h1)
  by_cases h2 : OneLine q 1 2 3 4 5 6
  · exact Or.inl (Or.inr (Or.inl h2))
  by_cases h3 : OneLine q 2 3 4 5 6 7
  · exact Or.inl (Or.inr (Or.inr h3))
  refine Or.inr (twoLinks_of_area hx hq ?_)
  -- first three pairs: the line through 3, 5 has 0, 1 on one side
  have t1 : 0 < area (q 3) (q 5) (q 0) * area (q 3) (q 5) (q 1) :=
    same_side hx hq (p := 3) (p' := 2) (r := 5) (r' := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun ⟨m, k, ha, s1, s2, s3⟩ => h1 ⟨m, k, ha, separates_of_ht s3,
        separates_of_ht (by rwa [mul_comm]), separates_of_ht (by rwa [mul_comm])⟩
  -- the line through 0, 3 has 4, 5 on one side
  have t2 : 0 < area (q 0) (q 3) (q 4) * area (q 0) (q 3) (q 5) :=
    same_side hx hq (p := 0) (p' := 1) (r := 3) (r' := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun ⟨m, k, ha, s1, s2, s3⟩ => h1 ⟨m, k, ha, separates_of_ht s1,
        separates_of_ht (by rwa [mul_comm]), separates_of_ht s3⟩
  -- second three pairs: from the triple 1, 3, 5 to the triple 2, 4, 6
  have t3 : 0 < area (q 3) (q 5) (q 1) * area (q 3) (q 5) (q 2) :=
    same_side hx hq (p := 3) (p' := 4) (r := 5) (r' := 6) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun ⟨m, k, ha, s1, s2, s3⟩ => h2 ⟨m, k, ha, separates_of_ht s3, separates_of_ht s1,
        separates_of_ht s2⟩
  have t4 : 0 < area (q 2) (q 5) (q 3) * area (q 2) (q 5) (q 4) :=
    same_side hx hq (p := 2) (p' := 1) (r := 5) (r' := 6) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun ⟨m, k, ha, s1, s2, s3⟩ => h2 ⟨m, k, ha, separates_of_ht (by rwa [mul_comm]),
        separates_of_ht s3, separates_of_ht s2⟩
  have t5 : 0 < area (q 2) (q 4) (q 5) * area (q 2) (q 4) (q 6) :=
    same_side hx hq (p := 2) (p' := 1) (r := 4) (r' := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun ⟨m, k, ha, s1, s2, s3⟩ => h2 ⟨m, k, ha, separates_of_ht (by rwa [mul_comm]),
        separates_of_ht (by rwa [mul_comm]), separates_of_ht s3⟩
  -- last three pairs: the line through 4, 6 has 2, 3 on one side
  have t6 : 0 < area (q 4) (q 6) (q 2) * area (q 4) (q 6) (q 3) :=
    same_side hx hq (p := 4) (p' := 5) (r := 6) (r' := 7) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun ⟨m, k, ha, s1, s2, s3⟩ => h3 ⟨m, k, ha, separates_of_ht s3, separates_of_ht s1,
        separates_of_ht s2⟩
  have cyc : ∀ p r s : ℝ × ℝ, area r s p = area p r s := by
    intro p r s; unfold area; ring
  have swp : ∀ p r s : ℝ × ℝ, area p s r = -area p r s := by
    intro p r s; unfold area; ring
  rw [cyc (q 0) (q 3) (q 5), cyc (q 1) (q 3) (q 5)] at t1
  rw [cyc (q 1) (q 3) (q 5), cyc (q 2) (q 3) (q 5)] at t3
  rw [cyc (q 2) (q 4) (q 6), cyc (q 3) (q 4) (q 6)] at t6
  rw [swp (q 2) (q 3) (q 5), swp (q 2) (q 4) (q 5), neg_mul_neg] at t4
  rw [cyc (q 3) (q 4) (q 6)]
  exact pos_trans t2 (pos_trans t1 (pos_trans t3 (pos_trans t4 (pos_trans t5 t6))))

/-- Collinear points span a triangle of area 0. -/
lemma area_of_collinear {p r s : ℝ × ℝ} (h : Collinear ℝ {p, r, s}) : area p r s = 0 := by
  obtain ⟨u, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  obtain ⟨a, rfl⟩ := hv p (by simp)
  obtain ⟨b, rfl⟩ := hv r (by simp)
  obtain ⟨c, rfl⟩ := hv s (by simp)
  simp [area]
  ring

/-- Eight points with integer coordinates. -/
def pts : Fin 8 → ℤ × ℤ :=
  ![(0, 3), (2, 4), (4, 12), (6, 12), (8, 11), (10, 9), (12, 1), (14, 3)]

/-- The same points in the real plane. -/
def example8 (i : Fin 8) : ℝ × ℝ := ((pts i).1, (pts i).2)

/-- The eight points `example8` satisfy the hypotheses of `eight_points`, and no single line
separates three consecutive pairs of them. So the second alternative cannot be left out. -/
theorem example8_spec : (StrictMono fun i => (example8 i).1) ∧ NoThreeOnLine example8 ∧
    ¬ OneLine example8 0 1 2 3 4 5 ∧ ¬ OneLine example8 1 2 3 4 5 6 ∧
    ¬ OneLine example8 2 3 4 5 6 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : ∀ i j : Fin 8, i < j → (pts i).1 < (pts j).1 := by decide +kernel
    intro i j hij
    exact Int.cast_lt.mpr (h i j hij)
  · have h : ∀ i j l : Fin 8, i ≠ j → i ≠ l → j ≠ l →
        ((pts j).1 - (pts i).1) * ((pts l).2 - (pts i).2) -
          ((pts l).1 - (pts i).1) * ((pts j).2 - (pts i).2) ≠ 0 := by decide +kernel
    intro i j l hij hil hjl hc
    have h1 := area_of_collinear hc
    simp only [area, example8] at h1
    exact h i j l hij hil hjl (by exact_mod_cast h1)
  all_goals
    rintro ⟨m, k, -, h1, h2, h3⟩
    simp [Separates, example8, pts] at h1 h2 h3
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rcases h3 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> linarith

end GJ61

#print axioms GJ61.three_of_area
#print axioms GJ61.twoLinks_of_area
#print axioms GJ61.eight_points
#print axioms GJ61.example8_spec
