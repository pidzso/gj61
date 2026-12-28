import Mathlib

/-!
The switch: twelve rays with integer base points and directions, and the pairings of the rays for which the crossing graph of
the six wedges is a tree. Exactly two of the 10395 pairings have this property.
-/

namespace GJ61Hardness

open Finset

/-! ### Definitions -/

/-- The base points. -/
def base : Fin 12 → ℤ × ℤ :=
  ![(1, 2), (-3, -3), (1, 1), (4, -4), (2, -5), (1, 5), (-1, 4), (-2, -4), (-1, -6), (3, -3), (3, 1), (2, 3)]

/-- The outward directions. -/
def dir : Fin 12 → ℤ × ℤ :=
  ![(1, 4), (-6, -1), (-1, 1), (-3, 1), (-2, 5), (-3, -5), (-3, -1), (1, 2), (-5, -3), (-2, -1), (3, 4), (2, -3)]

/-- The point with parameter `s` on the line of the ray `i`; the ray comes from infinity with decreasing `s`. -/
def pt (i : Fin 12) (s : ℝ) : ℝ × ℝ := ((base i).1 + s * (dir i).1, (base i).2 + s * (dir i).2)

/-- The determinant of two vectors. -/
def det (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1

/-- The parameter, on the line of `i`, of the common point of the lines of `i` and `j` (see `common_point`). -/
def par (i j : Fin 12) : ℚ := (det (base j - base i) (dir j) : ℚ) / (det (dir i) (dir j) : ℚ)

/-- A pairing of the twelve rays, given by the partner of every ray. -/
def IsPairing (f : Fin 12 → Fin 12) : Prop := (∀ i, f (f i) = i) ∧ ∀ i, f i ≠ i

/-- The ray `i`, cut at the common point with the line of its partner, and the ray `j`, cut in the same way, have a common
point behind the cuts. -/
def Cross (f : Fin 12 → Fin 12) (i j : Fin 12) : Prop :=
  ∃ s t : ℝ, (par i (f i) : ℝ) < s ∧ (par j (f j) : ℝ) < t ∧ pt i s = pt j t

/-- The graph on the twelve rays in which partners are joined, and rays that cross. If every pair of partners is contracted
to one vertex, this becomes the crossing graph of the six wedges, with one edge for every crossing. -/
def endGraph (f : Fin 12 → Fin 12) : SimpleGraph (Fin 12) where
  Adj i j := i ≠ j ∧ (f i = j ∨ f j = i ∨ Cross f i j)
  symm := ⟨by
    rintro i j ⟨h, h'⟩
    refine ⟨h.symm, ?_⟩
    rcases h' with h' | h' | ⟨s, t, hs, ht, h'⟩
    · exact Or.inr (Or.inl h')
    · exact Or.inl h'
    · exact Or.inr (Or.inr ⟨t, s, ht, hs, h'.symm⟩)⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- 0-2, 6-3, 1-10, 9-5, 4-8, 11-7. -/
def off : Fin 12 → Fin 12 := ![2, 10, 0, 6, 8, 9, 3, 11, 4, 5, 1, 7]

/-- 0-3, 6-2, 1-5, 9-10, 4-7, 11-8. -/
def on : Fin 12 → Fin 12 := ![3, 5, 6, 0, 7, 1, 2, 4, 11, 10, 9, 8]

/-! ### The lines -/

lemma det_ne {i j : Fin 12} (h : i ≠ j) : det (dir i) (dir j) ≠ 0 := by
  revert i j
  decide +kernel

/-- No two of the twelve lines are parallel, and `par` gives their common point. -/
theorem common_point {i j : Fin 12} (h : i ≠ j) (s t : ℝ) :
    pt i s = pt j t ↔ s = par i j ∧ t = par j i := by
  have hij : ((det (dir i) (dir j) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast det_ne h
  have hji : ((det (dir j) (dir i) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast det_ne h.symm
  have e1 : ((par i j : ℚ) : ℝ) = ((det (base j - base i) (dir j) : ℤ) : ℝ) / ((det (dir i) (dir j) : ℤ) : ℝ) := by
    simp [par]
  have e2 : ((par j i : ℚ) : ℝ) = ((det (base i - base j) (dir i) : ℤ) : ℝ) / ((det (dir j) (dir i) : ℤ) : ℝ) := by
    simp [par]
  rw [e1, e2, eq_div_iff hij, eq_div_iff hji]
  simp only [det, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_mul] at hij ⊢
  simp only [pt, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination ((dir j).2 : ℝ) * h1 - ((dir j).1 : ℝ) * h2
    · linear_combination ((dir i).1 : ℝ) * h2 - ((dir i).2 : ℝ) * h1
  · rintro ⟨h1, h2⟩
    constructor
    · refine mul_left_cancel₀ hij ?_
      linear_combination ((dir i).1 : ℝ) * h1 + ((dir j).1 : ℝ) * h2
    · refine mul_left_cancel₀ hij ?_
      linear_combination ((dir i).2 : ℝ) * h1 + ((dir j).2 : ℝ) * h2

/-- No three of the twelve lines have a common point. -/
theorem no_three (i j k : Fin 12) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : par i j ≠ par i k := by
  revert i j k
  decide +kernel

lemma cross_iff {f : Fin 12 → Fin 12} {i j : Fin 12} (h : i ≠ j) :
    Cross f i j ↔ par i (f i) < par i j ∧ par j (f j) < par j i := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    obtain ⟨rfl, rfl⟩ := (common_point h s t).1 hp
    exact ⟨by exact_mod_cast hs, by exact_mod_cast ht⟩
  · rintro ⟨h1, h2⟩
    exact ⟨par i j, par j i, by exact_mod_cast h1, by exact_mod_cast h2, (common_point h _ _).2 ⟨rfl, rfl⟩⟩

/-! ### Tables as numbers -/

/-- Bit `256 i + 16 a + j` says that on the ray `i` the line of `j` is met farther out than the line of `a`. -/
def farTable : ℕ :=
  0x30e010c000c070e078f07cf07ef00040000030c078e000000000000000000400000085f0a5f0b5f00000bdf0844085608400854085e000000000000000004bd00a000000cbf00200dbf000004a104b104b90cbd04a0000000000000000004bd00a00cbf000000200ebf000004a104b104b90cbd04a0000000000000000000600b7f087f0a7f000000200000086508750861087d08600000000000000000003e08bf0dbf0cbf083f0000001e000e0002000a0000083e0000000000000000075e0000050004000f5f071e0000070a0702071a07000f5e0000000000000000000008e50cef0eef08640800084400000ce708400ce508e4000000000000000007f700e304f306f300600000004004e3000007f300e000e2000000000000000007fb00f104f306f3007000000050004007f3000004f100f0000000000000000004fd00e90cfd0efd00600000004004e900e004f9000000e80000000000000000006008fe0cfe0efe08600020000008e408f608e008f40000

/-- Bit number `n` of `S`. -/
def bit (S n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight S n) 1) 1

/-- The bits of the table that belong to `i` and `a`. -/
def row (i a : ℕ) : ℕ := Nat.land (Nat.shiftRight farTable (Nat.mul (Nat.add (Nat.mul i 16) a) 16)) 0xfff

def farB (i a j : ℕ) : Bool := bit (row i a) j

/-- A partial pairing is a number: its digit `k` in base 16 is the partner of `k`, or 12 if `k` has no partner yet. -/
def dig (G k : ℕ) : ℕ := Nat.land (Nat.shiftRight G (Nat.mul 4 k)) 15

lemma farB_iff (i a j : Fin 12) (ha : a ≠ i) (hj : j ≠ i) : farB i a j = true ↔ par i a < par i j := by
  revert i a j
  decide +kernel

lemma farB_twelve (i j : Fin 12) : farB i 12 j = false := by
  revert i j
  decide +kernel

def crossB (G i j : ℕ) : Bool := farB i (dig G i) j && farB j (dig G j) i

/-- The rays. -/
def ends : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- The pairs `(i, j)` with `i < j`. -/
def allPairs : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11),
   (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11),
   (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11),
   (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11),
   (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11),
   (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11),
   (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 8), (7, 9), (7, 10), (7, 11),
   (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11)]

lemma mem_ends {k : ℕ} : k ∈ ends ↔ k < 12 := by
  constructor
  · intro h
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · intro h
    interval_cases k <;> decide

lemma mem_allPairs {p : ℕ × ℕ} : p ∈ allPairs ↔ p.1 < p.2 ∧ p.2 < 12 := by
  constructor
  · have : ∀ p ∈ allPairs, p.1 < p.2 ∧ p.2 < 12 := by decide +kernel
    exact this p
  · have : ∀ j : Fin 12, ∀ i : Fin j.1, ((i : ℕ), (j : ℕ)) ∈ allPairs := by decide +kernel
    rintro ⟨h1, h2⟩
    exact this ⟨p.2, h2⟩ ⟨p.1, h1⟩

/-- The crossings between rays that have a partner. -/
def crossings (G : ℕ) : List (ℕ × ℕ) := allPairs.filter fun p => crossB G p.1 p.2

/-- 1 if the rays `i` and `j` have partners and cross, 0 otherwise. -/
def cross01 (G i j : ℕ) : ℕ :=
  Nat.land (Nat.land (Nat.shiftRight (row i (dig G i)) j) (Nat.shiftRight (row j (dig G j)) i)) 1

/-- The sum over the pairs `(i, j)` with `i < j`, written out. -/
def sumPairs (c : ℕ → ℕ → ℕ) : ℕ :=
  Nat.add (c 0 1) (Nat.add (c 0 2) (Nat.add (c 0 3) (Nat.add (c 0 4)
    (Nat.add (c 0 5) (Nat.add (c 0 6) (Nat.add (c 0 7) (Nat.add (c 0 8)
    (Nat.add (c 0 9) (Nat.add (c 0 10) (Nat.add (c 0 11) (Nat.add (c 1 2)
    (Nat.add (c 1 3) (Nat.add (c 1 4) (Nat.add (c 1 5) (Nat.add (c 1 6)
    (Nat.add (c 1 7) (Nat.add (c 1 8) (Nat.add (c 1 9) (Nat.add (c 1 10)
    (Nat.add (c 1 11) (Nat.add (c 2 3) (Nat.add (c 2 4) (Nat.add (c 2 5)
    (Nat.add (c 2 6) (Nat.add (c 2 7) (Nat.add (c 2 8) (Nat.add (c 2 9)
    (Nat.add (c 2 10) (Nat.add (c 2 11) (Nat.add (c 3 4) (Nat.add (c 3 5)
    (Nat.add (c 3 6) (Nat.add (c 3 7) (Nat.add (c 3 8) (Nat.add (c 3 9)
    (Nat.add (c 3 10) (Nat.add (c 3 11) (Nat.add (c 4 5) (Nat.add (c 4 6)
    (Nat.add (c 4 7) (Nat.add (c 4 8) (Nat.add (c 4 9) (Nat.add (c 4 10)
    (Nat.add (c 4 11) (Nat.add (c 5 6) (Nat.add (c 5 7) (Nat.add (c 5 8)
    (Nat.add (c 5 9) (Nat.add (c 5 10) (Nat.add (c 5 11) (Nat.add (c 6 7)
    (Nat.add (c 6 8) (Nat.add (c 6 9) (Nat.add (c 6 10) (Nat.add (c 6 11)
    (Nat.add (c 7 8) (Nat.add (c 7 9) (Nat.add (c 7 10) (Nat.add (c 7 11)
    (Nat.add (c 8 9) (Nat.add (c 8 10) (Nat.add (c 8 11) (Nat.add (c 9 10)
    (Nat.add (c 9 11)
    (Nat.add (c 10 11) 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- The number of crossings between rays that have a partner. -/
def numCross (G : ℕ) : ℕ := sumPairs (cross01 G)

lemma sumPairs_eq (c : ℕ → ℕ → ℕ) : sumPairs c = (allPairs.map fun p => c p.1 p.2).sum := by
  unfold sumPairs allPairs
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rfl

lemma cross01_eq (G i j : ℕ) : cross01 G i j = if crossB G i j then 1 else 0 := by
  unfold cross01 crossB farB bit
  generalize Nat.shiftRight (row i (dig G i)) j = a
  generalize Nat.shiftRight (row j (dig G j)) i = b
  have h1 : ∀ n, Nat.land n 1 = n % 2 := Nat.and_one_is_mod
  have h2 : Nat.land a b % 2 = Nat.land (a % 2) (b % 2) := Nat.and_mod_two_pow (n := 1)
  rw [h1, h1, h1, h2]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rw [ha, hb] <;> decide

lemma numCross_eq (G : ℕ) : numCross G = (crossings G).length := by
  have h1 : numCross G = (allPairs.map fun p => cross01 G p.1 p.2).sum := sumPairs_eq (cross01 G)
  have h2 : ∀ L : List (ℕ × ℕ), (L.map fun p => cross01 G p.1 p.2).sum = (L.filter fun p => crossB G p.1 p.2).length := by
    intro L
    induction L with
    | nil => rfl
    | cons p L ih =>
      rw [List.map_cons, List.sum_cons, ih, cross01_eq, List.filter_cons]
      split_ifs <;> simp [Nat.add_comm]
  rw [h1, h2]
  rfl

/-! ### The search -/

/-- Evaluates `n` before it is passed on. -/
def force (n : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun m _ => k (m + 1)) n

lemma force_eq (n : ℕ) (k : ℕ → Bool) : force n k = k n := by cases n <;> rfl

/-- One round over the list of edges: if one end of an edge is in the set `S`, the other one is added. -/
def grow (L : List (ℕ × ℕ)) (S : ℕ) : ℕ :=
  L.foldl (fun S e => bif bit S e.1 || bit S e.2 then
    Nat.lor S (Nat.lor (Nat.shiftLeft 1 e.1) (Nat.shiftLeft 1 e.2)) else S) S

/-- The edges of a complete pairing: the crossings and the pairs. -/
def edgesOf (G : ℕ) : List (ℕ × ℕ) := crossings G ++ ends.map fun i => (i, dig G i)

/-- There is a set of rays that contains 0 and not every ray, and no edge leaves it. -/
def separated (G : ℕ) : Bool :=
  force (grow (edgesOf G) (grow (edgesOf G) (grow (edgesOf G) (grow (edgesOf G) (grow (edgesOf G) (grow (edgesOf G) 1))))))
    fun S => bit S 0 && !(ends.all fun k => bit S k) && (edgesOf G).all fun e => bit S e.1 == bit S e.2

/-- The digits `i` and `j`, both 12, are replaced by `j` and `i`. -/
def upd (G i j : ℕ) : ℕ :=
  Nat.xor (Nat.xor G (Nat.shiftLeft (Nat.xor 12 j) (Nat.mul 4 i))) (Nat.shiftLeft (Nat.xor 12 i) (Nat.mul 4 j))

lemma dig_upd {G i j k : ℕ} (hi : i < 12) (hj : j < 12) (hk : k < 12) (hij : i ≠ j) (h1 : dig G i = 12)
    (h2 : dig G j = 12) : dig (upd G i j) k = if k = i then j else if k = j then i else dig G k := by
  have hx : ∀ a b, dig (Nat.xor a b) k = Nat.xor (dig a k) (dig b k) := by
    intro a b
    change ((a ^^^ b) >>> (4 * k)) &&& 15 = ((a >>> (4 * k)) &&& 15) ^^^ ((b >>> (4 * k)) &&& 15)
    rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
  have ht : ∀ c : Fin 16, ∀ i k : Fin 12, dig (Nat.shiftLeft c (Nat.mul 4 i)) k = if k = i then (c : ℕ) else 0 := by
    decide +kernel
  have hc : ∀ j : Fin 12, Nat.xor 12 j < 16 ∧ Nat.xor 12 (Nat.xor 12 j) = j := by decide +kernel
  have h3 := ht ⟨_, (hc ⟨j, hj⟩).1⟩ ⟨i, hi⟩ ⟨k, hk⟩
  have h4 := ht ⟨_, (hc ⟨i, hi⟩).1⟩ ⟨j, hj⟩ ⟨k, hk⟩
  have h0 : ∀ a, Nat.xor a 0 = a := Nat.xor_zero
  simp only [Fin.mk.injEq] at h3 h4
  rw [upd, hx, hx, h3, h4]
  by_cases e1 : k = i
  · subst e1
    rw [ite_eq_left rfl, ite_eq_right hij, ite_eq_left rfl, h1, h0]
    exact (hc ⟨j, hj⟩).2
  · by_cases e2 : k = j
    · subst e2
      rw [ite_eq_right e1, ite_eq_left rfl, ite_eq_right e1, ite_eq_left rfl, h2, h0]
      exact (hc ⟨i, hi⟩).2
    · rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e1, ite_eq_right e2, h0, h0]

def offCode : ℕ := 0x7154b39860a2

def onCode : ℕ := 0x89ab42170653

/-- Goes through all pairings that extend the partial pairing `G`: a branch ends if there are more than five crossings; a
complete pairing must have fewer than five crossings, or be OFF or ON, or be separated. -/
def search : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, G =>
    bif Nat.blt 5 (numCross G) then true else
      match ends.find? (fun i => Nat.beq (dig G i) 12) with
      | none => Nat.blt (numCross G) 5 || Nat.beq G offCode || Nat.beq G onCode || separated G
      | some i => ends.all fun j =>
          !(Nat.beq (dig G j) 12) || Nat.beq j i || force (upd G i j) fun G' => search n G'

/-! The search through all pairings, evaluated by the kernel, one theorem for every partner of the ray 0. -/

theorem search_1 : search 6 (upd 0xcccccccccccc 0 1) = true := by decide +kernel

theorem search_2 : search 6 (upd 0xcccccccccccc 0 2) = true := by decide +kernel

theorem search_3 : search 6 (upd 0xcccccccccccc 0 3) = true := by decide +kernel

theorem search_4 : search 6 (upd 0xcccccccccccc 0 4) = true := by decide +kernel

theorem search_5 : search 6 (upd 0xcccccccccccc 0 5) = true := by decide +kernel

theorem search_6 : search 6 (upd 0xcccccccccccc 0 6) = true := by decide +kernel

theorem search_7 : search 6 (upd 0xcccccccccccc 0 7) = true := by decide +kernel

theorem search_8 : search 6 (upd 0xcccccccccccc 0 8) = true := by decide +kernel

theorem search_9 : search 6 (upd 0xcccccccccccc 0 9) = true := by decide +kernel

theorem search_10 : search 6 (upd 0xcccccccccccc 0 10) = true := by decide +kernel

theorem search_11 : search 6 (upd 0xcccccccccccc 0 11) = true := by decide +kernel


/-! ### Trees -/

/-- The crossings, as pairs `(i, j)` with `i < j`. -/
noncomputable def crossSet (f : Fin 12 → Fin 12) : Finset (ℕ × ℕ) := by
  classical
  exact (univ.filter fun p : Fin 12 × Fin 12 => p.1 < p.2 ∧ Cross f p.1 p.2).image fun p => ((p.1 : ℕ), (p.2 : ℕ))

lemma mem_crossSet {f : Fin 12 → Fin 12} {i j : Fin 12} : ((i : ℕ), (j : ℕ)) ∈ crossSet f ↔ i < j ∧ Cross f i j := by
  classical
  simp only [crossSet, mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a, b, h, h1, h2⟩
    rwa [Fin.ext h1, Fin.ext h2] at h
  · exact fun h => ⟨i, j, h, rfl, rfl⟩

/-- `G` is a partial pairing that `f` extends. -/
def Agree (G : ℕ) (f : Fin 12 → Fin 12) : Prop :=
  ∀ k : Fin 12, (dig G k = 12 ∧ dig G (f k) = 12) ∨ dig G k = f k

lemma far_agree {G : ℕ} {f : Fin 12 → Fin 12} (hf : IsPairing f) (h : Agree G f) {i j : Fin 12} (hij : j ≠ i)
    (hb : farB i (dig G i) j = true) : par i (f i) < par i j := by
  rcases h i with ⟨h1, -⟩ | h1
  · rw [h1, farB_twelve] at hb
    cases hb
  · rw [h1] at hb
    exact (farB_iff i (f i) j (hf.2 i) hij).1 hb

lemma crossings_subset {G : ℕ} {f : Fin 12 → Fin 12} (hf : IsPairing f) (h : Agree G f) :
    (crossings G).toFinset ⊆ crossSet f := by
  rintro ⟨i, j⟩ hp
  simp only [crossings, List.mem_toFinset, List.mem_filter, mem_allPairs, crossB, Bool.and_eq_true] at hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have hne : (⟨i, by omega⟩ : Fin 12) ≠ ⟨j, h2⟩ := fun e => by
    have := congrArg Fin.val e
    simp only at this
    omega
  exact (mem_crossSet (i := ⟨i, by omega⟩) (j := ⟨j, h2⟩)).2 ⟨h1, (cross_iff hne).2
    ⟨far_agree (i := ⟨i, by omega⟩) (j := ⟨j, h2⟩) hf h hne.symm h3,
      far_agree (i := ⟨j, h2⟩) (j := ⟨i, by omega⟩) hf h hne h4⟩⟩

lemma crossings_eq {G : ℕ} {f : Fin 12 → Fin 12} (hf : IsPairing f) (h : ∀ k : Fin 12, dig G k = f k) :
    (crossings G).toFinset = crossSet f := by
  classical
  refine Finset.Subset.antisymm (crossings_subset hf fun k => Or.inr (h k)) fun p hp => ?_
  simp only [crossSet, mem_image, mem_filter, mem_univ, true_and, Prod.exists] at hp
  obtain ⟨i, j, ⟨h1, h2⟩, rfl⟩ := hp
  have h3 := (cross_iff h1.ne).1 h2
  simp only [crossings, List.mem_toFinset, List.mem_filter, mem_allPairs, crossB, Bool.and_eq_true]
  refine ⟨⟨h1, j.2⟩, ?_, ?_⟩
  · rw [h i]
    exact (farB_iff i (f i) j (hf.2 i) h1.ne').2 h3.1
  · rw [h j]
    exact (farB_iff j (f j) i (hf.2 j) h1.ne).2 h3.2

lemma length_crossings (G : ℕ) : (crossings G).length = (crossings G).toFinset.card := by
  have h : allPairs.Nodup := by decide +kernel
  exact (List.toFinset_card_of_nodup (h.filter _)).symm

lemma no_cross_partner {f : Fin 12 → Fin 12} (hf : IsPairing f) (i : Fin 12) : ¬ Cross f i (f i) := fun h =>
  lt_irrefl _ ((cross_iff (hf.2 i).symm).1 h).1

/-- The graph has six edges for the pairs and one for every crossing. -/
lemma card_edges {f : Fin 12 → Fin 12} (hf : IsPairing f) :
    Nat.card (endGraph f).edgeSet = 6 + (crossSet f).card := by
  classical
  have h1 : Nat.card (endGraph f).edgeSet =
      (univ.filter fun p : Fin 12 × Fin 12 => p.1 < p.2 ∧ (endGraph f).Adj p.1 p.2).card := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    symm
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simpa using (mem_filter.1 h).2.2
    · rintro ⟨a, b⟩ h ⟨c, d⟩ h' e
      have h2 : a < b := (mem_filter.1 h).2.1
      have h3 : c < d := (mem_filter.1 h').2.1
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd h2 (not_lt.2 h3.le)
    · intro e
      induction e using Sym2.ind with
      | _ a b =>
        intro h
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h
        rcases lt_or_gt_of_ne h.ne with hab | hab
        · exact ⟨(a, b), mem_filter.2 ⟨mem_univ _, hab, h⟩, rfl⟩
        · exact ⟨(b, a), mem_filter.2 ⟨mem_univ _, hab, h.symm⟩, Sym2.eq_swap⟩
  have h2 : (univ.filter fun p : Fin 12 × Fin 12 => p.1 < p.2 ∧ (endGraph f).Adj p.1 p.2) =
      (univ.filter fun p : Fin 12 × Fin 12 => p.1 < p.2 ∧ f p.1 = p.2) ∪
        univ.filter fun p : Fin 12 × Fin 12 => p.1 < p.2 ∧ Cross f p.1 p.2 := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨h, -, h' | h' | h'⟩
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inl ⟨h, by rw [← h', hf.1]⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨h, h.ne, Or.inl h'⟩
      · exact ⟨h, h.ne, Or.inr (Or.inr h')⟩
  have h3 : Disjoint (univ.filter fun p : Fin 12 × Fin 12 => p.1 < p.2 ∧ f p.1 = p.2)
      (univ.filter fun p : Fin 12 × Fin 12 => p.1 < p.2 ∧ Cross f p.1 p.2) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h h'
    have h4 : f a = b := (mem_filter.1 h).2.2
    have h5 : Cross f a b := (mem_filter.1 h').2.2
    rw [← h4] at h5
    exact no_cross_partner hf a h5
  have h4 : (univ.filter fun p : Fin 12 × Fin 12 => p.1 < p.2 ∧ f p.1 = p.2).card =
      (univ.filter fun i : Fin 12 => i < f i).card := by
    symm
    refine Finset.card_bij (fun i _ => (i, f i)) ?_ ?_ ?_
    · intro i h
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2, rfl⟩
    · intro i _ j _ e
      exact (Prod.mk.inj e).1
    · rintro ⟨a, b⟩ h
      have h4 : a < b := (mem_filter.1 h).2.1
      have h5 : f a = b := (mem_filter.1 h).2.2
      subst h5
      exact ⟨a, mem_filter.2 ⟨mem_univ _, h4⟩, rfl⟩
  have h5 : (univ.filter fun i : Fin 12 => i < f i).card = (univ.filter fun i : Fin 12 => ¬ i < f i).card := by
    refine Finset.card_bij (fun i _ => f i) ?_ ?_ ?_
    · intro i h
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [hf.1]
      exact not_lt.2 (mem_filter.1 h).2.le
    · intro i _ j _ e
      have := congrArg f e
      rwa [hf.1, hf.1] at this
    · intro i h
      refine ⟨f i, mem_filter.2 ⟨mem_univ _, ?_⟩, hf.1 i⟩
      rw [hf.1]
      exact lt_of_le_of_ne (not_lt.1 (mem_filter.1 h).2) (hf.2 i)
  have h6 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 12))) (fun i => i < f i)
  have h7 : (crossSet f).card = (univ.filter fun p : Fin 12 × Fin 12 => p.1 < p.2 ∧ Cross f p.1 p.2).card := by
    unfold crossSet
    refine Finset.card_image_of_injective _ ?_
    rintro ⟨a, b⟩ ⟨c, d⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  rw [Finset.card_univ, Fintype.card_fin] at h6
  rw [h1, h2, Finset.card_union_of_disjoint h3, h4, h7]
  omega

/-- The crossing graph of the wedges is a tree if and only if the union of the wedges is connected and has five crossings. -/
theorem isTree_iff {f : Fin 12 → Fin 12} (hf : IsPairing f) :
    (endGraph f).IsTree ↔ (endGraph f).Connected ∧ (crossSet f).card = 5 := by
  rw [SimpleGraph.isTree_iff_connected_and_card, card_edges hf, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine and_congr_right fun _ => ?_
  omega

/-! ### The search finds every tree -/

lemma separated_sound {G : ℕ} {f : Fin 12 → Fin 12} (hf : IsPairing f) (h : ∀ k : Fin 12, dig G k = f k)
    (hs : separated G = true) : ¬ (endGraph f).Connected := by
  rw [separated, force_eq] at hs
  generalize grow (edgesOf G) _ = S at hs
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨h0, hn⟩, hc⟩ := hs
  have hadj : ∀ i j : Fin 12, (endGraph f).Adj i j → bit S i = bit S j := by
    have hp : ∀ i : Fin 12, bit S i = bit S (f i) := fun i => by
      have := hc ((i : ℕ), dig G i) (List.mem_append_right _ (List.mem_map.2 ⟨i, mem_ends.2 i.2, rfl⟩))
      simpa only [h i] using this
    have hx : ∀ i j : Fin 12, i < j → Cross f i j → bit S i = bit S j := fun i j hij hcr => by
      have h1 : ((i : ℕ), (j : ℕ)) ∈ (crossings G).toFinset := by
        rw [crossings_eq hf h]
        exact mem_crossSet.2 ⟨hij, hcr⟩
      exact hc _ (List.mem_append_left _ (List.mem_toFinset.1 h1))
    rintro i j ⟨hne, h1 | h1 | h1⟩
    · rw [hp i, h1]
    · rw [hp j, h1]
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hx i j hlt h1
      · obtain ⟨s, t, a, b, c⟩ := h1
        exact (hx j i hlt ⟨t, s, b, a, c.symm⟩).symm
  intro hcon
  have hall : ∀ j : Fin 12, bit S j = true := by
    intro j
    obtain ⟨w⟩ := hcon.preconnected 0 j
    have : ∀ {a b : Fin 12}, (endGraph f).Walk a b → bit S a = bit S b := by
      intro a b w
      induction w with
      | nil => rfl
      | cons h _ ih => exact (hadj _ _ h).trans ih
    rw [← this w]
    exact h0
  have : (ends.all fun k => bit S k) = true := List.all_eq_true.2 fun k hk => hall ⟨k, mem_ends.1 hk⟩
  rw [this] at hn
  cases hn

theorem search_sound (n G : ℕ) (hs : search n G = true) (f : Fin 12 → Fin 12) (hf : IsPairing f) (hG : Agree G f)
    (hcon : (endGraph f).Connected) (h5 : (crossSet f).card = 5) : f = off ∨ f = on := by
  induction n generalizing G with
  | zero => cases hs
  | succ n ih =>
    rw [search, numCross_eq] at hs
    have hle : (crossings G).length ≤ 5 := by
      rw [length_crossings, ← h5]
      exact Finset.card_le_card (crossings_subset hf hG)
    have hblt : Nat.blt 5 (crossings G).length = false := by
      rw [Bool.eq_false_iff]
      intro h
      have := Nat.le_of_ble_eq_true h
      omega
    rw [hblt, Bool.cond_false] at hs
    cases hfind : ends.find? (fun i => Nat.beq (dig G i) 12) with
    | none =>
      rw [hfind] at hs
      have hd : ∀ k : Fin 12, dig G k = f k := by
        intro k
        rcases hG k with ⟨h, -⟩ | h
        · have := List.find?_eq_none.1 hfind k (mem_ends.2 k.2)
          rw [h] at this
          exact absurd rfl this
        · exact h
      have hlen : (crossings G).length = 5 := by rw [length_crossings, crossings_eq hf hd, h5]
      simp only [hlen, Bool.or_eq_true] at hs
      rcases hs with ((hs | hs) | hs) | hs
      · exact absurd hs (by decide)
      · left
        have e : G = offCode := Nat.eq_of_beq_eq_true hs
        have t : ∀ k : Fin 12, dig offCode k = off k := by decide +kernel
        funext k
        exact Fin.ext (by rw [← hd, e, t])
      · right
        have e : G = onCode := Nat.eq_of_beq_eq_true hs
        have t : ∀ k : Fin 12, dig onCode k = on k := by decide +kernel
        funext k
        exact Fin.ext (by rw [← hd, e, t])
      · exact absurd hcon (separated_sound hf hd hs)
    | some i =>
      rw [hfind] at hs
      have hi : i < 12 := mem_ends.1 (List.mem_of_find?_eq_some hfind)
      have h1 := List.all_eq_true.1 hs (f ⟨i, hi⟩) (mem_ends.2 (f ⟨i, hi⟩).2)
      rw [force_eq] at h1
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
      have hi12 : dig G i = 12 := by
        have := List.find?_some hfind
        exact Nat.eq_of_beq_eq_true this
      have hne := hf.2 ⟨i, hi⟩
      have hj12 : dig G (f ⟨i, hi⟩) = 12 := by
        rcases hG ⟨i, hi⟩ with h | h
        · exact h.2
        · have := (f ⟨i, hi⟩).2
          simp only at h
          omega
      rcases h1 with (h1 | h1) | h1
      · rw [hj12] at h1
        exact absurd h1 (by decide)
      · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true h1)) hne
      · refine ih _ h1 fun k => ?_
        have hd : ∀ k : Fin 12, _ := fun k => dig_upd hi (f ⟨i, hi⟩).2 k.2 (fun e => hne (Fin.ext e.symm)) hi12 hj12
        by_cases h3 : k = ⟨i, hi⟩
        · right
          rw [hd, h3]
          simp
        · by_cases h4 : k = f ⟨i, hi⟩
          · right
            rw [hd, h4, hf.1, ite_eq_right fun e => hne (Fin.ext e), ite_eq_left rfl]
          · have h5 : ∀ k : Fin 12, k ≠ ⟨i, hi⟩ → k ≠ f ⟨i, hi⟩ → dig (upd G i (f ⟨i, hi⟩)) k = dig G k := by
              intro k h6 h7
              rw [hd, ite_eq_right fun e => h6 (Fin.ext e), ite_eq_right fun e => h7 (Fin.ext e)]
            have h8 : f k ≠ ⟨i, hi⟩ := fun e => h4 (by rw [← e, hf.1])
            have h9 : f k ≠ f ⟨i, hi⟩ := fun e => h3 (by rw [← hf.1 k, e, hf.1])
            rw [h5 k h3 h4, h5 (f k) h8 h9]
            exact hG k

/-! ### The two pairings are trees -/

lemma connected_of_parent (G : SimpleGraph (Fin 12)) (up : Fin 12 → Fin 12) (d : Fin 12 → ℕ)
    (h : ∀ v, v ≠ 0 → G.Adj v (up v) ∧ d (up v) < d v) : G.Connected := by
  have h1 : ∀ n, ∀ v, d v = n → G.Reachable v 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases h0 : v = 0
      · rw [h0]
      · obtain ⟨ha, hd⟩ := h v h0
        exact ha.reachable.trans (ih _ (hv ▸ hd) _ rfl)
  exact ⟨fun u v => (h1 _ u rfl).trans (h1 _ v rfl).symm⟩

/-- Joined by a pair or by a crossing, read from the tables. -/
def adjB (G : ℕ) (i j : Fin 12) : Bool := (i != j) && (Nat.beq (dig G i) j || crossB G i j)

lemma adj_of_adjB {G : ℕ} {f : Fin 12 → Fin 12} (hf : IsPairing f) (h : ∀ k : Fin 12, dig G k = f k) {i j : Fin 12}
    (hb : adjB G i j = true) : (endGraph f).Adj i j := by
  simp only [adjB, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, crossB] at hb
  obtain ⟨hne, hb | ⟨h1, h2⟩⟩ := hb
  · exact ⟨hne, Or.inl (Fin.ext (by rw [← h i]; exact Nat.eq_of_beq_eq_true hb))⟩
  · have hA : Agree G f := fun k => Or.inr (h k)
    exact ⟨hne, Or.inr (Or.inr ((cross_iff hne).2 ⟨far_agree hf hA hne.symm h1, far_agree hf hA hne h2⟩))⟩

lemma isPairing_off : IsPairing off := by unfold IsPairing; decide +kernel

lemma isPairing_on : IsPairing on := by unfold IsPairing; decide +kernel

lemma tree_off : (endGraph off).IsTree := by
  have h : ∀ k : Fin 12, dig offCode k = off k := by decide +kernel
  have ht : ∀ v : Fin 12, v ≠ 0 → adjB offCode v ((![0, 10, 0, 6, 2, 8, 1, 11, 4, 5, 4, 10] : Fin 12 → Fin 12) v) = true ∧
      (![0, 4, 1, 6, 2, 4, 5, 5, 3, 5, 3, 4] : Fin 12 → ℕ) ((![0, 10, 0, 6, 2, 8, 1, 11, 4, 5, 4, 10] : Fin 12 → Fin 12) v) <
        (![0, 4, 1, 6, 2, 4, 5, 5, 3, 5, 3, 4] : Fin 12 → ℕ) v := by decide +kernel
  refine (isTree_iff isPairing_off).2 ⟨connected_of_parent _ _ _ fun v hv =>
    ⟨adj_of_adjB isPairing_off h (ht v hv).1, (ht v hv).2⟩, ?_⟩
  rw [← crossings_eq isPairing_off h, ← length_crossings]
  decide +kernel

lemma tree_on : (endGraph on).IsTree := by
  have h : ∀ k : Fin 12, dig onCode k = on k := by decide +kernel
  have ht : ∀ v : Fin 12, v ≠ 0 → adjB onCode v ((![0, 6, 6, 0, 7, 1, 3, 0, 5, 5, 9, 8] : Fin 12 → Fin 12) v) = true ∧
      (![0, 3, 3, 1, 2, 4, 2, 1, 5, 5, 6, 6] : Fin 12 → ℕ) ((![0, 6, 6, 0, 7, 1, 3, 0, 5, 5, 9, 8] : Fin 12 → Fin 12) v) <
        (![0, 3, 3, 1, 2, 4, 2, 1, 5, 5, 6, 6] : Fin 12 → ℕ) v := by decide +kernel
  refine (isTree_iff isPairing_on).2 ⟨connected_of_parent _ _ _ fun v hv =>
    ⟨adj_of_adjB isPairing_on h (ht v hv).1, (ht v hv).2⟩, ?_⟩
  rw [← crossings_eq isPairing_on h, ← length_crossings]
  decide +kernel

/-! ### Main theorems -/

/-- Among the pairings of the twelve rays exactly OFF and ON have a tree as crossing graph. -/
theorem switch_table (f : Fin 12 → Fin 12) (hf : IsPairing f) : (endGraph f).IsTree ↔ f = off ∨ f = on := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (isTree_iff hf).1 h
    have h0 : ∀ j k : Fin 12, j ≠ 0 → dig (upd 0xcccccccccccc 0 j) k = if k = 0 then (j : ℕ) else if k = j then 0 else 12 := by
      decide +kernel
    have hA : Agree (upd 0xcccccccccccc 0 (f 0)) f := by
      intro k
      by_cases h3 : k = 0
      · exact Or.inr (by rw [h0 (f 0) k (hf.2 0), h3, ite_eq_left rfl])
      · by_cases h4 : k = f 0
        · exact Or.inr (by rw [h0 (f 0) k (hf.2 0), ite_eq_right h3, ite_eq_left h4, h4, hf.1]; rfl)
        · have h8 : f k ≠ 0 := fun e => h4 (by rw [← e, hf.1])
          have h9 : f k ≠ f 0 := fun e => h3 (by rw [← hf.1 k, e, hf.1])
          exact Or.inl ⟨by rw [h0 (f 0) k (hf.2 0), ite_eq_right h3, ite_eq_right h4],
            by rw [h0 (f 0) (f k) (hf.2 0), ite_eq_right h8, ite_eq_right h9]⟩
    refine search_sound 6 _ ?_ f hf hA h1 h2
    have hj := hf.2 0
    generalize f 0 = j at hj
    fin_cases j
    · exact absurd rfl hj
    · exact search_1
    · exact search_2
    · exact search_3
    · exact search_4
    · exact search_5
    · exact search_6
    · exact search_7
    · exact search_8
    · exact search_9
    · exact search_10
    · exact search_11
  · rintro (rfl | rfl)
    · exact tree_off
    · exact tree_on

/-- The set of these pairings is `{off, on}`, and it has two elements. -/
theorem switch_two : {f | IsPairing f ∧ (endGraph f).IsTree} = {off, on} ∧ off ≠ on := by
  refine ⟨Set.ext fun f => ⟨fun h => (switch_table f h.1).1 h.2, ?_⟩, by decide +kernel⟩
  rintro (rfl | rfl)
  · exact ⟨isPairing_off, tree_off⟩
  · exact ⟨isPairing_on, tree_on⟩

/-- There are 10395 pairings. -/
theorem card_pairings : Nat.card {f : Fin 12 → Fin 12 // IsPairing f} = 10395 := by
  classical
  have key : ∀ σ : Equiv.Perm (Fin 12), IsPairing σ ↔ σ.cycleType = Multiset.replicate 6 2 := by
    intro σ
    constructor
    · intro h
      have h2 : σ ^ 2 = 1 := by
        ext i
        simp [pow_two, h.1 i]
      have h3 := Equiv.Perm.cycleType_of_pow_prime_eq_one (p := 2) h2
      have h4 : σ.support = univ := Finset.eq_univ_of_forall fun i => Equiv.Perm.mem_support.2 (h.2 i)
      have h5 := σ.sum_cycleType
      rw [h4, Finset.card_univ, Fintype.card_fin, h3, Multiset.sum_replicate, smul_eq_mul] at h5
      rw [h3]
      congr 1
      omega
    · intro h
      have h5 := σ.sum_cycleType
      rw [h] at h5
      have h4 : σ.support = univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [← h5]
        decide
      have h2 : σ ^ 2 = 1 := by
        have h6 : orderOf σ ∣ 2 := by
          rw [← σ.lcm_cycleType, h]
          exact Multiset.lcm_dvd.2 fun b hb => by rw [Multiset.eq_of_mem_replicate hb]
        exact orderOf_dvd_iff_pow_eq_one.1 h6
      refine ⟨fun i => ?_, fun i => Equiv.Perm.mem_support.1 (h4 ▸ mem_univ i)⟩
      have := Equiv.ext_iff.1 h2 i
      simpa [pow_two] using this
  have e : {f : Fin 12 → Fin 12 // IsPairing f} ≃ {σ : Equiv.Perm (Fin 12) // σ.cycleType = Multiset.replicate 6 2} :=
    { toFun := fun f => ⟨⟨f.1, f.1, f.2.1, f.2.1⟩, (key _).1 f.2⟩
      invFun := fun σ => ⟨σ.1, (key _).2 σ.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Equiv.ext fun _ => rfl) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Equiv.Perm.card_of_cycleType]
  decide +kernel

/-! ### The crossings of the two pairings, and the step from valid pairings to trees -/

/-- Proof of Lemma 5.1: in the pairing OFF the five crossings are those of the rays 2,4; 4,10; 1,6; 5,8; 10,11. -/
theorem crossSet_off : crossSet off = {(2, 4), (4, 10), (1, 6), (5, 8), (10, 11)} := by
  have h : ∀ k : Fin 12, dig offCode k = off k := by decide +kernel
  have hl : crossings offCode = [(1, 6), (2, 4), (4, 10), (5, 8), (10, 11)] := by decide +kernel
  rw [← crossings_eq isPairing_off h, hl]
  decide +kernel

/-- Proof of Lemma 5.1: in the pairing ON the five crossings are those of the rays 1,6; 3,6; 0,7; 5,8; 5,9. -/
theorem crossSet_on : crossSet on = {(1, 6), (3, 6), (0, 7), (5, 8), (5, 9)} := by
  have h : ∀ k : Fin 12, dig onCode k = on k := by decide +kernel
  have hl : crossings onCode = [(0, 7), (1, 6), (3, 6), (5, 8), (5, 9)] := by decide +kernel
  rw [← crossings_eq isPairing_on h, hl]
  decide +kernel

/-- The counting step in the proof of Lemma 5.1. `F` is the set of the faces of the union of the six wedges, and `sector k`
is the face that contains the far sector number `k`. The two geometric facts are hypotheses: `euler`, there are `7 + χ`
faces if there are `χ` crossings; and `conn`, the graph is connected if and only if no face contains two far sectors. Then
every face contains exactly one far sector if and only if the graph is a tree. -/
theorem valid_iff_isTree {F : Type*} [Fintype F] {f : Fin 12 → Fin 12} (hf : IsPairing f) (sector : Fin 12 → F)
    (euler : Fintype.card F = 7 + (crossSet f).card)
    (conn : (endGraph f).Connected ↔ Function.Injective sector) :
    (∀ φ : F, ∃! k, sector k = φ) ↔ (endGraph f).IsTree := by
  rw [← Function.bijective_iff_existsUnique, isTree_iff hf]
  constructor
  · intro h
    have hc : Fintype.card (Fin 12) = Fintype.card F := Fintype.card_of_bijective h
    rw [Fintype.card_fin] at hc
    exact ⟨conn.2 h.1, by omega⟩
  · rintro ⟨h1, h2⟩
    have hc : Fintype.card (Fin 12) = Fintype.card F := by rw [Fintype.card_fin]; omega
    exact (Fintype.bijective_iff_injective_and_card sector).2 ⟨conn.1 h1, hc⟩

/-- Lemma 5.1 under the two geometric hypotheses of `valid_iff_isTree`: a pairing is valid if and only if it is OFF or ON. -/
theorem switch_valid {F : Type*} [Fintype F] {f : Fin 12 → Fin 12} (hf : IsPairing f) (sector : Fin 12 → F)
    (euler : Fintype.card F = 7 + (crossSet f).card)
    (conn : (endGraph f).Connected ↔ Function.Injective sector) :
    (∀ φ : F, ∃! k, sector k = φ) ↔ f = off ∨ f = on := by
  rw [valid_iff_isTree hf sector euler conn, switch_table f hf]

/-! ### The crossing graph of the wedges -/

/-- The six wedges: one for every pair, named by the smaller of its two rays. -/
abbrev Wedge (f : Fin 12 → Fin 12) : Type := {i : Fin 12 // i < f i}

/-- The wedge of a ray. -/
def wedgeOf {f : Fin 12 → Fin 12} (hf : IsPairing f) (i : Fin 12) : Wedge f :=
  if h : i < f i then ⟨i, h⟩ else ⟨f i, by rw [hf.1]; exact lt_of_le_of_ne (not_lt.1 h) (hf.2 i)⟩

/-- The crossing graph: two different wedges are joined if a ray of one crosses a ray of the other. -/
def wedgeGraph (f : Fin 12 → Fin 12) : SimpleGraph (Wedge f) where
  Adj w w' := w ≠ w' ∧ ∃ i j : Fin 12, (i = w.1 ∨ i = f w.1) ∧ (j = w'.1 ∨ j = f w'.1) ∧ i ≠ j ∧ Cross f i j
  symm := ⟨by
    rintro w w' ⟨h, i, j, hi, hj, hne, s, t, hs, ht, hp⟩
    exact ⟨h.symm, j, i, hj, hi, hne.symm, t, s, ht, hs, hp.symm⟩⟩
  loopless := ⟨fun w h => h.1 rfl⟩

lemma wedgeOf_val {f : Fin 12 → Fin 12} (hf : IsPairing f) (i : Fin 12) :
    (wedgeOf hf i).1 = i ∨ (wedgeOf hf i).1 = f i := by
  by_cases h : i < f i
  · left
    unfold wedgeOf
    rw [dite_eq_left h]
  · right
    unfold wedgeOf
    rw [dite_eq_right h]

lemma wedgeOf_self {f : Fin 12 → Fin 12} (hf : IsPairing f) (w : Wedge f) : wedgeOf hf w.1 = w := by
  unfold wedgeOf
  rw [dite_eq_left w.2]

lemma wedgeOf_partner {f : Fin 12 → Fin 12} (hf : IsPairing f) (i : Fin 12) : wedgeOf hf (f i) = wedgeOf hf i := by
  refine Subtype.ext ?_
  by_cases h : i < f i
  · have h' : ¬ f i < f (f i) := by rw [hf.1]; exact not_lt.2 h.le
    have e1 : (wedgeOf hf (f i)).1 = f (f i) := by unfold wedgeOf; rw [dite_eq_right h']
    have e2 : (wedgeOf hf i).1 = i := by unfold wedgeOf; rw [dite_eq_left h]
    rw [e1, e2, hf.1]
  · have h' : f i < f (f i) := by rw [hf.1]; exact lt_of_le_of_ne (not_lt.1 h) (hf.2 i)
    have e1 : (wedgeOf hf (f i)).1 = f i := by unfold wedgeOf; rw [dite_eq_left h']
    have e2 : (wedgeOf hf i).1 = f i := by unfold wedgeOf; rw [dite_eq_right h]
    rw [e1, e2]

lemma wedge_reach_of_adj {f : Fin 12 → Fin 12} (hf : IsPairing f) {i j : Fin 12} (h : (endGraph f).Adj i j) :
    (wedgeGraph f).Reachable (wedgeOf hf i) (wedgeOf hf j) := by
  obtain ⟨hne, h1 | h1 | h1⟩ := h
  · have e : wedgeOf hf j = wedgeOf hf i := by rw [← h1, wedgeOf_partner]
    rw [e]
  · have e : wedgeOf hf i = wedgeOf hf j := by rw [← h1, wedgeOf_partner]
    rw [e]
  · by_cases e : wedgeOf hf i = wedgeOf hf j
    · rw [e]
    · have mem : ∀ k : Fin 12, k = (wedgeOf hf k).1 ∨ k = f (wedgeOf hf k).1 := fun k => by
        rcases wedgeOf_val hf k with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, hf.1])
      exact SimpleGraph.Adj.reachable ⟨e, i, j, mem i, mem j, hne, h1⟩

lemma end_reach_wedge {f : Fin 12 → Fin 12} (hf : IsPairing f) (i : Fin 12) :
    (endGraph f).Reachable i (wedgeOf hf i).1 := by
  rcases wedgeOf_val hf i with h | h
  · rw [h]
  · rw [h]
    exact SimpleGraph.Adj.reachable ⟨(hf.2 i).symm, Or.inl rfl⟩

lemma end_reach_of_adj {f : Fin 12 → Fin 12} (hf : IsPairing f) {w w' : Wedge f} (h : (wedgeGraph f).Adj w w') :
    (endGraph f).Reachable w.1 w'.1 := by
  obtain ⟨-, i, j, hi, hj, hne, hc⟩ := h
  have p : ∀ k : Fin 12, (endGraph f).Reachable k (f k) := fun k =>
    SimpleGraph.Adj.reachable ⟨(hf.2 k).symm, Or.inl rfl⟩
  have a1 : (endGraph f).Reachable w.1 i := by
    rcases hi with hi | hi
    · rw [hi]
    · rw [hi]
      exact p _
  have a2 : (endGraph f).Reachable j w'.1 := by
    rcases hj with hj | hj
    · rw [hj]
    · rw [hj]
      exact (p _).symm
  have a3 : (endGraph f).Reachable i j := SimpleGraph.Adj.reachable ⟨hne, Or.inr (Or.inr hc)⟩
  exact a1.trans (a3.trans a2)

/-- Uniting the two rays of every pair to one vertex does not change whether the graph is connected. -/
theorem connected_iff_wedges {f : Fin 12 → Fin 12} (hf : IsPairing f) :
    (endGraph f).Connected ↔ (wedgeGraph f).Connected := by
  have up : ∀ {a b : Fin 12}, (endGraph f).Walk a b → (wedgeGraph f).Reachable (wedgeOf hf a) (wedgeOf hf b) := by
    intro a b w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih => exact (wedge_reach_of_adj hf h).trans ih
  have down : ∀ {a b : Wedge f}, (wedgeGraph f).Walk a b → (endGraph f).Reachable a.1 b.1 := by
    intro a b w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih => exact (end_reach_of_adj hf h).trans ih
  constructor
  · intro hc
    have hne : Nonempty (Wedge f) := ⟨wedgeOf hf 0⟩
    refine ⟨fun w w' => ?_⟩
    obtain ⟨p⟩ := hc.preconnected w.1 w'.1
    have h := up p
    rwa [wedgeOf_self, wedgeOf_self] at h
  · intro hc
    refine ⟨fun i j => ?_⟩
    obtain ⟨p⟩ := hc.preconnected (wedgeOf hf i) (wedgeOf hf j)
    exact (end_reach_wedge hf i).trans ((down p).trans (end_reach_wedge hf j).symm)

/-- Lemma 5.1 in terms of the crossing graph of the six wedges: it is connected and there are five crossings (so it is a
tree, the crossings being its edges) if and only if the pairing is OFF or ON. -/
theorem switch_table_wedges (f : Fin 12 → Fin 12) (hf : IsPairing f) :
    ((wedgeGraph f).Connected ∧ (crossSet f).card = 5) ↔ f = off ∨ f = on := by
  rw [← connected_iff_wedges hf, ← isTree_iff hf, switch_table f hf]

/-! ### In-ends and out-ends -/

/-- The strands: for the positions 1, 2, 3 (here 0, 1, 2) the in-ends and the out-ends, in the state OFF, of the root strand and
of the loop strand. In the state OFF the switch leads from every in-end to its own out-end, in the state ON to the out-end
of the other strand of the same position. -/
theorem switch_strands (p : Fin 3) :
    let rootIn : Fin 3 → Fin 12 := ![0, 1, 4]
    let loopIn : Fin 3 → Fin 12 := ![6, 9, 11]
    let rootOut : Fin 3 → Fin 12 := ![2, 10, 8]
    let loopOut : Fin 3 → Fin 12 := ![3, 5, 7]
    (off (rootIn p) = rootOut p ∧ off (loopIn p) = loopOut p) ∧
      (on (rootIn p) = loopOut p ∧ on (loopIn p) = rootOut p) := by
  revert p
  decide +kernel

end GJ61Hardness

#print axioms GJ61Hardness.common_point
#print axioms GJ61Hardness.no_three
#print axioms GJ61Hardness.isTree_iff
#print axioms GJ61Hardness.search_sound
#print axioms GJ61Hardness.switch_table
#print axioms GJ61Hardness.switch_two
#print axioms GJ61Hardness.card_pairings
#print axioms GJ61Hardness.switch_strands
#print axioms GJ61Hardness.crossSet_off
#print axioms GJ61Hardness.crossSet_on
#print axioms GJ61Hardness.valid_iff_isTree
#print axioms GJ61Hardness.switch_valid
#print axioms GJ61Hardness.connected_iff_wedges
#print axioms GJ61Hardness.switch_table_wedges
