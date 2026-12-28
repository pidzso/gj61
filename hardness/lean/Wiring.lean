import Mathlib

/-!
The wiring of the switches and the number of closed curves of the template.

There are finitely many elements, in a linear order, and finitely many sets of elements ("triples"), numbered by a linear
order as well. There is one switch per triple. For an element `x` the pairs `(x, t)` with `x` in the triple `t`, in the order
of the triples, are the positions of the block of `x`. Each pair has a root strand and a loop strand. A strand has an in-end
and an out-end, both taken in the state OFF. A switch that is ON exchanges the two out-ends of each of its pairs. Connections
lead from out-ends to in-ends and do not depend on the states.
-/

namespace GJ61Hardness

open Finset Equiv

set_option linter.unusedSectionVars false

/-! ### Definitions -/

/-- The two strands of a pair `(x, t)`. -/
inductive Kind
  | root
  | loop
  deriving DecidableEq

instance : Fintype Kind := ⟨{.root, .loop}, by rintro (_ | _) <;> simp⟩

/-- The other strand. -/
def Kind.swap : Kind → Kind
  | .root => .loop
  | .loop => .root

/-- The cyclic successor in a finite linear order: every element goes to the next one, the greatest one to the least one. -/
noncomputable def cyc (α : Type*) [Fintype α] [LinearOrder α] : Perm α :=
  (monoEquivOfFin α rfl).toEquiv.symm.trans
    ((finRotate (Fintype.card α)).trans (monoEquivOfFin α rfl).toEquiv)

section Defs

variable {X τ : Type*} [Fintype X] [LinearOrder X] [Fintype τ] [LinearOrder τ]

/-- The triples that contain `x`, in the order of the triples: the positions `I_1, ..., I_n` of the block of `x`. -/
abbrev At (T : τ → Finset X) (x : X) : Type _ := {t : τ // x ∈ T t}

/-- All pairs `(x, t)` with `x` in `T t`, ordered by the element first and by the triple second. -/
abbrev Inc (T : τ → Finset X) : Type _ := Σₗ x : X, At T x

/-- A strand; it stands for its in-end as well as for its out-end (in the state OFF). -/
abbrev Strand (T : τ → Finset X) : Type _ := Inc T × Kind

/-- The pair `(x, t)`. -/
def pair {T : τ → Finset X} (x : X) (t : At T x) : Inc T := toLex ⟨x, t⟩

/-- The connections, from out-ends to in-ends. The root strand of a pair is connected to the root strand of the next pair in the
order of all pairs, that of the last pair to that of the first pair. The loop strand of a pair `(x, t)` is connected to the
loop strand of the pair of `x` before it, that of the first pair of `x` to that of the last pair of `x`. -/
noncomputable def connect (T : τ → Finset X) : Perm (Strand T) where
  toFun
    | (i, .root) => (cyc (Inc T) i, .root)
    | (i, .loop) => (pair (ofLex i).1 ((cyc (At T (ofLex i).1)).symm (ofLex i).2), .loop)
  invFun
    | (i, .root) => ((cyc (Inc T)).symm i, .root)
    | (i, .loop) => (pair (ofLex i).1 (cyc (At T (ofLex i).1) (ofLex i).2), .loop)
  left_inv := by
    rintro ⟨i, _ | _⟩
    · simp
    · exact Prod.ext (congrArg (pair (T := T) (ofLex i).1) ((cyc (At T (ofLex i).1)).apply_symm_apply (ofLex i).2)) rfl
  right_inv := by
    rintro ⟨i, _ | _⟩
    · simp
    · exact Prod.ext (congrArg (pair (T := T) (ofLex i).1) ((cyc (At T (ofLex i).1)).symm_apply_apply (ofLex i).2)) rfl

/-- The switches, from in-ends to out-ends: in the state OFF a strand leads from its in-end to its own out-end, in the state
ON to the out-end of the other strand of the same pair. -/
noncomputable def switch (T : τ → Finset X) (on : τ → Prop) : Perm (Strand T) := by
  classical
  exact
    { toFun := fun s => (s.1, if on (ofLex s.1).2.1 then s.2.swap else s.2)
      invFun := fun s => (s.1, if on (ofLex s.1).2.1 then s.2.swap else s.2)
      left_inv := by rintro ⟨i, k⟩; by_cases h : on (ofLex i).2.1 <;> cases k <;> simp [h, Kind.swap]
      right_inv := by rintro ⟨i, k⟩; by_cases h : on (ofLex i).2.1 <;> cases k <;> simp [h, Kind.swap] }

/-- From an in-end through the switch and along the connection to the next in-end. -/
noncomputable def next (T : τ → Finset X) (on : τ → Prop) : Perm (Strand T) := (switch T on).trans (connect T)

/-- The number of closed curves: the number of cycles of `next`, fixed points included. -/
noncomputable def numCurves (T : τ → Finset X) (on : τ → Prop) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid (next T on)))

open Classical in
/-- The number of ON triples that contain `x`. -/
noncomputable def numOn (T : τ → Finset X) (on : τ → Prop) (x : X) : ℕ := #{t : τ | x ∈ T t ∧ on t}

end Defs

/-! ### The position of an element in a finite linear order -/

section Idx

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The number of elements before `a`. -/
noncomputable def idx (a : α) : ℕ := ((monoEquivOfFin α rfl).symm a : ℕ)

lemma idx_lt (a : α) : idx a < Fintype.card α := ((monoEquivOfFin α rfl).symm a).2

lemma idx_lt_idx {a b : α} : idx a < idx b ↔ a < b := by
  unfold idx
  rw [Fin.val_fin_lt, OrderIso.lt_iff_lt]

lemma idx_inj {a b : α} (h : idx a = idx b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd (idx_lt_idx.2 hab) (by omega)
  · exact hab
  · exact absurd (idx_lt_idx.2 hab) (by omega)

lemma exists_idx {k : ℕ} (h : k < Fintype.card α) : ∃ a : α, idx a = k :=
  ⟨monoEquivOfFin α rfl ⟨k, h⟩, by simp [idx]⟩

lemma val_finRotate {n : ℕ} (i : Fin n) : (finRotate n i : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · simp [h]
    · have : (i : ℕ) ≠ n := fun h' => h (Fin.ext h')
      rw [ite_eq_right h, ite_eq_right (by omega)]

/-- `cyc` goes to the next element, and from the last one to the first one. -/
lemma idx_cyc (a : α) : idx (cyc α a) = if idx a + 1 = Fintype.card α then 0 else idx a + 1 := by
  have : idx (cyc α a) = (finRotate (Fintype.card α) ((monoEquivOfFin α rfl).symm a) : ℕ) := by
    simp [idx, cyc]
  rw [this, val_finRotate]
  rfl

lemma idx_cyc_symm (a : α) :
    idx ((cyc α).symm a) = if idx a = 0 then Fintype.card α - 1 else idx a - 1 := by
  have h := idx_cyc ((cyc α).symm a)
  rw [Equiv.apply_symm_apply] at h
  have := idx_lt ((cyc α).symm a)
  split_ifs at h ⊢ <;> omega

/-- All elements lie in one cycle of `cyc`. -/
lemma cyc_pow (a b : α) : ∃ k : ℕ, ((cyc α) ^ k) a = b := by
  have h0 : ∀ m : ℕ, ∀ a b : α, idx a + m = idx b → ∃ k : ℕ, ((cyc α) ^ k) a = b := by
    intro m
    induction m with
    | zero => exact fun a b h => ⟨0, idx_inj (by simpa using h)⟩
    | succ m ih =>
      intro a b h
      have hb := idx_lt b
      obtain ⟨k, hk⟩ := ih (cyc α a) b (by rw [idx_cyc, ite_eq_right (by omega)]; omega)
      exact ⟨k + 1, by rw [pow_succ, Perm.mul_apply, hk]⟩
  have ha := idx_lt a
  obtain ⟨l, hl⟩ := exists_idx (α := α) (k := Fintype.card α - 1) (by omega)
  obtain ⟨k1, h1⟩ := h0 (idx l - idx a) a l (by omega)
  obtain ⟨k2, h2⟩ := h0 (idx b) (cyc α l) b (by rw [idx_cyc, ite_eq_left (by omega)]; omega)
  exact ⟨k2 + (k1 + 1), by rw [pow_add, pow_succ', Perm.mul_apply, Perm.mul_apply, h1, h2]⟩

end Idx

/-! ### One block, with its connections numbered by natural numbers -/

/-- `A 0, ..., A n` are the root connections and `B 0, ..., B n` the loop connections of a block with `n` positions, and `on p`
says that the switch at the position between `A p` and `A (p + 1)` is ON. -/
structure Block {S : Type*} (r : Setoid S) (n : ℕ) (on : ℕ → Prop) (A B : ℕ → S) : Prop where
  offA : ∀ p < n, ¬ on p → r (A p) (A (p + 1))
  offB : ∀ p < n, ¬ on p → r (B p) (B (p + 1))
  onA : ∀ p < n, on p → r (A p) (B p)
  onB : ∀ p < n, on p → r (A (p + 1)) (B (p + 1))
  ends : r (B 0) (B n)

namespace Block

open Classical

variable {S : Type*} {r : Setoid S} {n : ℕ} {on : ℕ → Prop} {A B : ℕ → S}

/-- Between two ON switches the root connections are on one curve, and so are the loop connections. -/
lemma same (h : Block r n on A B) {p : ℕ} (q : ℕ) (hpq : p ≤ q) (hq : q ≤ n)
    (hc : Nat.count on p = Nat.count on q) : r (A p) (A q) ∧ r (B p) (B q) := by
  induction q, hpq using Nat.le_induction with
  | base => exact ⟨r.refl _, r.refl _⟩
  | succ q hpq ih =>
    have h1 := Nat.count_monotone on hpq
    have h2 := Nat.count_succ on q
    have hoff : ¬ on q := by
      intro hon
      rw [ite_eq_left hon] at h2
      omega
    rw [ite_eq_right hoff] at h2
    obtain ⟨ia, ib⟩ := ih (by omega) (by omega)
    exact ⟨r.trans ia (h.offA q (by omega) hoff), r.trans ib (h.offB q (by omega) hoff)⟩

/-- After an ON switch the root and the loop connections are on one curve. -/
lemma left (h : Block r n on A B) (p : ℕ) (hp : p ≤ n) (hc : 0 < Nat.count on p) : r (A p) (B p) := by
  induction p with
  | zero => simp at hc
  | succ p ih =>
    by_cases hon : on p
    · exact h.onB p (by omega) hon
    · rw [Nat.count_succ, ite_eq_right hon] at hc
      exact r.trans (r.symm (h.offA p (by omega) hon)) (r.trans (ih (by omega) (by omega)) (h.offB p (by omega) hon))

/-- Before an ON switch the root and the loop connections are on one curve. -/
lemma right (h : Block r n on A B) (p : ℕ) (hp : p ≤ n) (hc : Nat.count on p < Nat.count on n) : r (A p) (B p) := by
  induction hp using Nat.decreasingInduction with
  | self => omega
  | of_succ p hp ih =>
    by_cases hon : on p
    · exact h.onA p hp hon
    · have := ih (by rw [Nat.count_succ, ite_eq_right hon]; omega)
      exact r.trans (h.offA p hp hon) (r.trans this (r.symm (h.offB p hp hon)))

/-- The path that enters the block leaves it. -/
lemma through (h : Block r n on A B) : r (A 0) (A n) := by
  rcases Nat.eq_zero_or_pos (Nat.count on n) with h0 | h0
  · exact (h.same n (Nat.zero_le _) le_rfl (by simp [h0])).1
  · exact r.trans (h.right 0 (Nat.zero_le _) (by simpa using h0)) (r.trans h.ends (r.symm (h.left n le_rfl h0)))

end Block

/-! ### The template -/

section Template

open Classical

variable {X τ : Type*} [Fintype X] [LinearOrder X] [Fintype τ] [LinearOrder τ] {T : τ → Finset X} {on : τ → Prop}

lemma pair_lt {x y : X} {t : At T x} {s : At T y} (h : x < y) : pair x t < pair y s :=
  Sigma.Lex.left _ _ h

lemma pair_lt_same {x : X} {t s : At T x} (h : t < s) : pair x t < pair x s :=
  Sigma.Lex.right _ _ h

lemma pair_surj (i : Inc T) : ∃ x t, i = pair x t := ⟨(ofLex i).1, (ofLex i).2, rfl⟩

/-- The next pair is the next one in the same block, or the first one of a block if the pair is the last one of its block. -/
lemma cyc_pair (x : X) (t : At T x) :
    (∃ t' : At T x, idx t' = idx t + 1 ∧ cyc (Inc T) (pair x t) = pair x t') ∨
    (idx t + 1 = Fintype.card (At T x) ∧
      ∃ (y : X) (t' : At T y), idx t' = 0 ∧ cyc (Inc T) (pair x t) = pair y t') := by
  obtain ⟨y, s, hs⟩ := pair_surj (cyc (Inc T) (pair x t))
  have hi := idx_cyc (pair x t)
  have hlt := idx_lt (pair x t)
  have htl := idx_lt t
  rw [hs] at hi ⊢
  -- the last pair of the block of `x`, and the first one of the block of `y`
  have hlast : (∀ t' : At T x, ¬ pair x t < pair x t') → idx t + 1 = Fintype.card (At T x) := by
    intro h
    by_contra hne
    obtain ⟨t', ht'⟩ := exists_idx (α := At T x) (k := idx t + 1) (by omega)
    have h1 : t < t' := idx_lt_idx.1 (by omega)
    exact h t' (pair_lt_same h1)
  have hfirst : (∀ s' : At T y, ¬ pair y s' < pair y s) → idx s = 0 := by
    intro h
    by_contra hne
    have hsl := idx_lt s
    obtain ⟨s', hs'⟩ := exists_idx (α := At T y) (k := 0) (by omega)
    have h1 : s' < s := idx_lt_idx.1 (by omega)
    exact h s' (pair_lt_same h1)
  split_ifs at hi with hm
  · refine Or.inr ⟨hlast fun t' ht' => ?_, y, s, hfirst fun s' hs' => ?_, rfl⟩
    · have := idx_lt_idx.2 ht'
      have := idx_lt (pair x t')
      omega
    · have := idx_lt_idx.2 hs'
      omega
  · have hbetween : ∀ i : Inc T, pair x t < i → ¬ i < pair y s := by
      intro i h1 h2
      have := idx_lt_idx.2 h1
      have := idx_lt_idx.2 h2
      omega
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact Or.inr ⟨hlast fun t' ht' => hbetween _ ht' (pair_lt hxy), y, s,
        hfirst fun s' hs' => hbetween _ (pair_lt hxy) hs', rfl⟩
    · refine Or.inl ⟨s, ?_, rfl⟩
      have hts : idx t < idx s := by
        by_contra hne
        rcases Nat.lt_or_ge (idx s) (idx t) with h | h
        · have h1 : s < t := idx_lt_idx.1 h
          have := idx_lt_idx.2 (pair_lt_same h1)
          omega
        · have : t = s := idx_inj (by omega)
          subst this
          omega
      by_contra hne
      have hsl := idx_lt s
      obtain ⟨t', ht'⟩ := exists_idx (α := At T x) (k := idx t + 1) (by omega)
      have h1 : t < t' := idx_lt_idx.1 (by omega)
      have h2 : t' < s := idx_lt_idx.1 (by omega)
      exact hbetween (pair x t') (pair_lt_same h1) (pair_lt_same h2)
    · have h1 : pair y s < pair x t := pair_lt hxy
      have := idx_lt_idx.2 h1
      omega

lemma next_root_off {x : X} {t : At T x} (h : ¬ on t.1) :
    next T on (pair x t, .root) = (cyc (Inc T) (pair x t), .root) := by
  simp [next, switch, connect, pair, h]

lemma next_root_on {x : X} {t : At T x} (h : on t.1) :
    next T on (pair x t, .root) = (pair x ((cyc (At T x)).symm t), .loop) := by
  simp [next, switch, connect, pair, h, Kind.swap]
  rfl

lemma next_loop_off {x : X} {t : At T x} (h : ¬ on t.1) :
    next T on (pair x t, .loop) = (pair x ((cyc (At T x)).symm t), .loop) := by
  simp [next, switch, connect, pair, h]
  rfl

lemma next_loop_on {x : X} {t : At T x} (h : on t.1) :
    next T on (pair x t, .loop) = (cyc (Inc T) (pair x t), .root) := by
  simp [next, switch, connect, pair, h, Kind.swap]

/-- The switch at the position with number `k` in the block of `x` is ON. -/
def onAt (T : τ → Finset X) (on : τ → Prop) (x : X) (k : ℕ) : Prop := ∃ t : At T x, idx t = k ∧ on t.1

lemma onAt_idx {x : X} (t : At T x) : onAt T on x (idx t) ↔ on t.1 :=
  ⟨fun ⟨_, hs, h⟩ => idx_inj hs ▸ h, fun h => ⟨t, rfl, h⟩⟩

lemma count_eq (x : X) : Nat.count (onAt T on x) (Fintype.card (At T x)) = numOn T on x := by
  rw [Nat.count_eq_card_filter_range, numOn]
  symm
  refine Finset.card_bij' (fun t ht => idx (⟨t, (mem_filter.1 ht).2.1⟩ : At T x))
    (fun k hk => ((mem_filter.1 hk).2.choose : At T x).1) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' := (mem_filter.1 ht).2
    exact mem_filter.2 ⟨mem_range.2 (idx_lt _), ⟨t, ht'.1⟩, rfl, ht'.2⟩
  · intro k hk
    have := (mem_filter.1 hk).2.choose_spec
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2.choose.2, this.2⟩
  · intro t ht
    have h : onAt T on x (idx (⟨t, (mem_filter.1 ht).2.1⟩ : At T x)) :=
      ⟨_, rfl, (mem_filter.1 ht).2.2⟩
    have := h.choose_spec.1
    exact congrArg Subtype.val (idx_inj this)
  · intro k hk
    exact (mem_filter.1 hk).2.choose_spec.1

/-- The number of ON switches before the connection by which a strand is entered, in the direction of the root path. -/
noncomputable def cnt (T : τ → Finset X) (on : τ → Prop) (x : X) (t : At T x) : Kind → ℕ
  | .root => Nat.count (onAt T on x) (idx t)
  | .loop => Nat.count (onAt T on x) (idx t + 1)

/-- The label of a strand: `none` for the path through the blocks, `some (x, v)` for the closed curve number `v` of the block
of `x`. -/
noncomputable def label (T : τ → Finset X) (on : τ → Prop) (x : X) (t : At T x) (k : Kind) : Option (Σ _ : X, ℕ) :=
  if (0 < cnt T on x t k ∧ cnt T on x t k < numOn T on x) ∨ (k = .loop ∧ numOn T on x = 0) then
    some ⟨x, cnt T on x t k⟩ else none

noncomputable def lab (T : τ → Finset X) (on : τ → Prop) (s : Strand T) : Option (Σ _ : X, ℕ) :=
  label T on (ofLex s.1).1 (ofLex s.1).2 s.2

lemma lab_pair (x : X) (t : At T x) (k : Kind) : lab T on (pair x t, k) = label T on x t k := rfl

lemma cnt_le (x : X) (t : At T x) (k : Kind) : cnt T on x t k ≤ numOn T on x := by
  rw [← count_eq]
  have := idx_lt t
  cases k <;> exact Nat.count_monotone _ (by omega)

lemma count_off {x : X} {t : At T x} (h : ¬ on t.1) :
    Nat.count (onAt T on x) (idx t + 1) = Nat.count (onAt T on x) (idx t) := by
  rw [Nat.count_succ, ite_eq_right (by rwa [onAt_idx])]
  rfl

lemma numOn_pos {x : X} {t : At T x} (h : on t.1) : 0 < numOn T on x := by
  have h1 : Nat.count (onAt T on x) (idx t + 1) = Nat.count (onAt T on x) (idx t) + 1 := by
    rw [Nat.count_succ, ite_eq_left (by rwa [onAt_idx])]
  have h2 : Nat.count (onAt T on x) (idx t + 1) ≤ numOn T on x := cnt_le x t .loop
  omega

/-- The label of the strand entered by the root connection behind `(x, t)`. -/
lemma lab_cyc (x : X) (t : At T x) :
    lab T on (cyc (Inc T) (pair x t), .root) =
      if 0 < cnt T on x t .loop ∧ cnt T on x t .loop < numOn T on x then some ⟨x, cnt T on x t .loop⟩ else none := by
  rcases cyc_pair x t with ⟨t', h1, h2⟩ | ⟨h1, y, t', h2, h3⟩
  · rw [h2, lab_pair]
    have hc : cnt T on x t' .root = cnt T on x t .loop := by simp only [cnt]; rw [h1]
    simp [label, hc]
  · rw [h3, lab_pair]
    have : cnt T on x t .loop = numOn T on x := by simp only [cnt]; rw [h1, count_eq]
    simp [label, this]
    simp [cnt, h2]

/-- The label of the strand entered by the loop connection in front of `(x, t)`. -/
lemma lab_cyc_symm (x : X) (t : At T x) :
    lab T on (pair x ((cyc (At T x)).symm t), .loop) =
      if (0 < cnt T on x t .root ∧ cnt T on x t .root < numOn T on x) ∨ numOn T on x = 0 then
        some ⟨x, cnt T on x t .root⟩ else none := by
  have h := idx_cyc_symm t
  have hc := idx_lt t
  rw [lab_pair]
  split_ifs at h with h0
  · have h1 : cnt T on x ((cyc (At T x)).symm t) .loop = numOn T on x := by
      simp only [cnt]; rw [h, Nat.sub_add_cancel (by omega), count_eq]
    have h2 : cnt T on x t .root = 0 := by simp [cnt, h0]
    by_cases h3 : numOn T on x = 0 <;> simp [label, h1, h2, h3]
  · have h1 : cnt T on x ((cyc (At T x)).symm t) .loop = cnt T on x t .root := by
      simp only [cnt]; rw [h, Nat.sub_add_cancel (by omega)]
    simp [label, h1]

/-- The label does not change along a curve. -/
lemma lab_next (s : Strand T) : lab T on (next T on s) = lab T on s := by
  obtain ⟨i, k⟩ := s
  obtain ⟨x, t, rfl⟩ := pair_surj i
  by_cases h : on t.1
  · have hp := numOn_pos h
    cases k
    · rw [next_root_on h, lab_cyc_symm, lab_pair]
      simp [label, hp.ne']
    · rw [next_loop_on h, lab_cyc, lab_pair]
      simp [label, hp.ne']
  · have hc : cnt T on x t .loop = cnt T on x t .root := count_off h
    cases k
    · rw [next_root_off h, lab_cyc, lab_pair]
      simp [label, hc]
    · rw [next_loop_off h, lab_cyc_symm, lab_pair]
      simp [label, hc]

lemma lab_sameCycle {s s' : Strand T} (h : (next T on).SameCycle s s') : lab T on s = lab T on s' := by
  have hz : ∀ m : ℕ, ∀ s, lab T on (((next T on) ^ m) s) = lab T on s := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro s; rw [pow_succ', Perm.mul_apply, lab_next, ih]
  obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
  rw [← hm, hz]

/-- Being on one curve. -/
noncomputable abbrev Sim (T : τ → Finset X) (on : τ → Prop) : Setoid (Strand T) := Perm.SameCycle.setoid (next T on)

lemma sim_next {s s' : Strand T} (h : next T on s = s') : Sim T on s s' := ⟨1, by simpa using h⟩

/-- The strand entered by the root connection number `p` of the block of `x`; the last one enters the next block. -/
noncomputable def conA (x : X) (t0 : At T x) (p : ℕ) : Strand T :=
  if h : ∃ t : At T x, idx t = p then (pair x h.choose, .root) else
    if h : ∃ t : At T x, idx t + 1 = p then (cyc (Inc T) (pair x h.choose), .root) else (pair x t0, .root)

/-- The strand entered by the loop connection number `p` of the block of `x`. -/
noncomputable def conB (x : X) (t0 : At T x) (p : ℕ) : Strand T :=
  if h : ∃ t : At T x, idx t + 1 = p then (pair x h.choose, .loop) else
    (pair x ((cyc (At T x)).symm t0), .loop)

lemma conA_idx (x : X) (t0 t : At T x) : conA x t0 (idx t) = (pair x t, .root) := by
  have h : ∃ s : At T x, idx s = idx t := ⟨t, rfl⟩
  rw [conA, dite_eq_left h, idx_inj h.choose_spec]

lemma conA_succ (x : X) (t0 t : At T x) : conA x t0 (idx t + 1) = (cyc (Inc T) (pair x t), .root) := by
  by_cases h : ∃ s : At T x, idx s = idx t + 1
  · obtain ⟨s, hs⟩ := h
    rw [← hs, conA_idx]
    rcases cyc_pair x t with ⟨t', h1, h2⟩ | ⟨h1, -⟩
    · rw [h2, idx_inj (h1.trans hs.symm)]
    · have := idx_lt s
      omega
  · have h' : ∃ s : At T x, idx s + 1 = idx t + 1 := ⟨t, rfl⟩
    rw [conA, dite_eq_right h, dite_eq_left h', idx_inj (Nat.succ_injective h'.choose_spec)]

lemma conB_succ (x : X) (t0 t : At T x) : conB x t0 (idx t + 1) = (pair x t, .loop) := by
  have h' : ∃ s : At T x, idx s + 1 = idx t + 1 := ⟨t, rfl⟩
  rw [conB, dite_eq_left h', idx_inj (Nat.succ_injective h'.choose_spec)]

lemma conB_idx (x : X) (t0 t : At T x) (h0 : idx t0 = 0) :
    conB x t0 (idx t) = (pair x ((cyc (At T x)).symm t), .loop) := by
  have h := idx_cyc_symm t
  split_ifs at h with h1
  · have : t = t0 := idx_inj (h1.trans h0.symm)
    subst this
    rw [conB, dite_eq_right]
    rintro ⟨s, hs⟩
    omega
  · have : idx t = idx ((cyc (At T x)).symm t) + 1 := by omega
    rw [this, conB_succ]

lemma block (x : X) (t0 : At T x) (h0 : idx t0 = 0) :
    Block (Sim T on) (Fintype.card (At T x)) (onAt T on x) (conA x t0) (conB x t0) where
  offA p hp hoff := by
    obtain ⟨t, rfl⟩ := exists_idx hp
    rw [onAt_idx] at hoff
    rw [conA_idx, conA_succ]
    exact sim_next (next_root_off hoff)
  offB p hp hoff := by
    obtain ⟨t, rfl⟩ := exists_idx hp
    rw [onAt_idx] at hoff
    rw [conB_idx x t0 t h0, conB_succ]
    exact (Sim T on).symm (sim_next (next_loop_off hoff))
  onA p hp hon := by
    obtain ⟨t, rfl⟩ := exists_idx hp
    rw [onAt_idx] at hon
    rw [conA_idx, conB_idx x t0 t h0]
    exact sim_next (next_root_on hon)
  onB p hp hon := by
    obtain ⟨t, rfl⟩ := exists_idx hp
    rw [onAt_idx] at hon
    rw [conA_succ, conB_succ]
    exact (Sim T on).symm (sim_next (next_loop_on hon))
  ends := by
    have hc := idx_lt t0
    have h := idx_cyc_symm t0
    rw [ite_eq_left h0] at h
    have e1 : conB x t0 0 = (pair x ((cyc (At T x)).symm t0), .loop) := by
      rw [← conB_idx x t0 t0 h0, h0]
    have e2 : conB x t0 (Fintype.card (At T x)) = (pair x ((cyc (At T x)).symm t0), .loop) := by
      rw [← conB_succ x t0, h, Nat.sub_add_cancel (by omega)]
    rw [e1, e2]

/-- The root connections that enter the blocks are all on one curve. -/
lemma entries {x y : X} (t : At T x) (s : At T y) (ht : idx t = 0) (hs : idx s = 0) :
    Sim T on (pair x t, .root) (pair y s, .root) := by
  have key : ∀ k : ℕ, ∀ (z : X) (u u0 : At T z), idx u0 = 0 → ((cyc (Inc T)) ^ k) (pair x t) = pair z u →
      Sim T on (pair x t, .root) (pair z u0, .root) := by
    intro k
    induction k with
    | zero =>
      intro z u u0 hu0 h
      simp only [pow_zero, Perm.coe_one, id] at h
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (toLex.injective h)
      rw [idx_inj (ht.trans hu0.symm)]
    | succ k ih =>
      intro z u u0 hu0 h
      rw [pow_succ', Perm.mul_apply] at h
      obtain ⟨w, v, hv⟩ := pair_surj (((cyc (Inc T)) ^ k) (pair x t))
      rw [hv] at h
      have hvl := idx_lt v
      obtain ⟨v0, hv0⟩ := exists_idx (α := At T w) (k := 0) (by omega)
      have hw := ih w v v0 hv0 hv
      rcases cyc_pair w v with ⟨v', h1, h2⟩ | ⟨h1, y', v', h2, h3⟩
      · obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (toLex.injective (h2.symm.trans h))
        rwa [idx_inj (hu0.trans hv0.symm)]
      · obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (toLex.injective (h3.symm.trans h))
        have := (block (on := on) w v0 hv0).through
        rw [← h1, conA_succ, h3, ← hv0, conA_idx, idx_inj (h2.trans hu0.symm)] at this
        exact (Sim T on).trans hw this
  obtain ⟨k, hk⟩ := cyc_pow (pair x t) (pair y s)
  exact key k y s s hs hk

/-- The representative of the connection that enters a strand, as a root or a loop connection of its block. -/
lemma strand_eq (x : X) (t0 t : At T x) (k : Kind) :
    (k = .root ∧ (pair x t, k) = conA x t0 (idx t) ∧ cnt T on x t k = Nat.count (onAt T on x) (idx t)) ∨
    (k = .loop ∧ (pair x t, k) = conB x t0 (idx t + 1) ∧ cnt T on x t k = Nat.count (onAt T on x) (idx t + 1)) := by
  cases k
  · exact Or.inl ⟨rfl, (conA_idx x t0 t).symm, rfl⟩
  · exact Or.inr ⟨rfl, (conB_succ x t0 t).symm, rfl⟩

/-- A strand without a label is on the curve that enters its block. -/
lemma sim_entry (x : X) (t0 t : At T x) (h0 : idx t0 = 0) (k : Kind) (h : label T on x t k = none) :
    Sim T on (pair x t0, .root) (pair x t, k) := by
  have hb := block (on := on) x t0 h0
  have e0 : (pair x t0, Kind.root) = conA x t0 0 := by rw [← h0, conA_idx]
  have hc := count_eq (T := T) (on := on) x
  have hle := cnt_le (T := T) (on := on) x t k
  have hl : idx t + 1 ≤ Fintype.card (At T x) := idx_lt t
  have hs : ∀ p q : ℕ, p ≤ q → q ≤ Fintype.card (At T x) → Nat.count (onAt T on x) p = Nat.count (onAt T on x) q →
      Sim T on (conA x t0 p) (conA x t0 q) ∧ Sim T on (conB x t0 p) (conB x t0 q) :=
    fun p q h1 h2 h3 => hb.same q h1 h2 h3
  unfold label at h
  have hn : ¬ ((0 < cnt T on x t k ∧ cnt T on x t k < numOn T on x) ∨ (k = .loop ∧ numOn T on x = 0)) := by
    intro h'
    rw [ite_eq_left h'] at h
    cases h
  push Not at hn
  obtain ⟨hn1, hn2⟩ := hn
  have z : Nat.count (onAt T on x) 0 = 0 := Nat.count_zero _
  rw [e0]
  rcases strand_eq (on := on) x t0 t k with ⟨-, h1, h2⟩ | ⟨h3, h1, h2⟩
  · rw [h1]
    rcases Nat.eq_zero_or_pos (cnt T on x t k) with hv | hv
    · exact (hs 0 (idx t) (Nat.zero_le _) (by omega) (by omega)).1
    · have := hn1 hv
      exact (Sim T on).trans hb.through ((Sim T on).symm (hs (idx t) _ (by omega) le_rfl (by omega)).1)
  · rw [h1]
    have hj := hn2 h3
    rcases Nat.eq_zero_or_pos (cnt T on x t k) with hv | hv
    · exact (Sim T on).trans (hb.right 0 (Nat.zero_le _) (by omega)) (hs 0 (idx t + 1) (Nat.zero_le _) hl (by omega)).2
    · have := hn1 hv
      exact (Sim T on).trans hb.through
        ((Sim T on).trans (hb.left _ le_rfl (by omega)) ((Sim T on).symm (hs (idx t + 1) _ hl le_rfl (by omega)).2))

/-- Two strands of a block with the same label `some _` are on one curve. -/
lemma sim_inner (x : X) (t s : At T x) (k l : Kind) {c : Σ _ : X, ℕ} (h : label T on x t k = some c)
    (h' : label T on x s l = some c) : Sim T on (pair x t, k) (pair x s, l) := by
  have hl : idx t + 1 ≤ Fintype.card (At T x) := idx_lt t
  have hl' : idx s + 1 ≤ Fintype.card (At T x) := idx_lt s
  obtain ⟨t0, h0⟩ := exists_idx (α := At T x) (k := 0) (by omega)
  have hb := block (on := on) x t0 h0
  have hc := count_eq (T := T) (on := on) x
  unfold label at h h'
  split_ifs at h with h1
  split_ifs at h' with h2
  have hcc : cnt T on x t k = cnt T on x s l := by
    have := (Option.some.inj h).trans (Option.some.inj h').symm
    simpa using this
  -- two connections with the same count
  have same : ∀ p q : ℕ, p ≤ Fintype.card (At T x) → q ≤ Fintype.card (At T x) →
      Nat.count (onAt T on x) p = Nat.count (onAt T on x) q →
      Sim T on (conA x t0 p) (conA x t0 q) ∧ Sim T on (conB x t0 p) (conB x t0 q) := by
    intro p q hp hq hpq
    rcases le_total p q with hle | hle
    · exact hb.same q hle hq hpq
    · have := hb.same p hle hp hpq.symm
      exact ⟨(Sim T on).symm this.1, (Sim T on).symm this.2⟩
  rcases strand_eq (on := on) x t0 t k with ⟨rfl, e1, e2⟩ | ⟨rfl, e1, e2⟩ <;>
    rcases strand_eq (on := on) x t0 s l with ⟨rfl, f1, f2⟩ | ⟨rfl, f1, f2⟩ <;> rw [e1, f1]
  · exact (same (idx t) (idx s) (by omega) (by omega) (by omega)).1
  · have hr := hb.right (idx t) (by omega) (by simp at h1; omega)
    exact (Sim T on).trans hr (same (idx t) (idx s + 1) (by omega) hl' (by omega)).2
  · have hr := hb.right (idx s) (by omega) (by simp at h2; omega)
    exact (Sim T on).trans (same (idx t + 1) (idx s) hl (by omega) (by omega)).2 ((Sim T on).symm hr)
  · exact (same (idx t + 1) (idx s + 1) hl hl' (by omega)).2

lemma label_fst {x : X} {t : At T x} {k : Kind} {c : Σ _ : X, ℕ} (h : label T on x t k = some c) : c.1 = x := by
  unfold label at h
  split_ifs at h
  cases h
  rfl

/-- Two strands are on one closed curve if and only if they have the same label. -/
theorem sameCycle_iff (s s' : Strand T) : (next T on).SameCycle s s' ↔ lab T on s = lab T on s' := by
  refine ⟨lab_sameCycle, fun h => ?_⟩
  obtain ⟨i, k⟩ := s
  obtain ⟨i', k'⟩ := s'
  obtain ⟨x, t, rfl⟩ := pair_surj i
  obtain ⟨y, s, rfl⟩ := pair_surj i'
  rw [lab_pair, lab_pair] at h
  have hl := idx_lt t
  have hl' := idx_lt s
  cases hc : label T on x t k with
  | none =>
    obtain ⟨t0, h0⟩ := exists_idx (α := At T x) (k := 0) (by omega)
    obtain ⟨s0, h0'⟩ := exists_idx (α := At T y) (k := 0) (by omega)
    exact (Sim T on).trans ((Sim T on).symm (sim_entry x t0 t h0 k hc))
      ((Sim T on).trans (entries t0 s0 h0 h0') (sim_entry y s0 s h0' k' (h ▸ hc)))
  | some c =>
    have hc' := h ▸ hc
    obtain rfl : x = y := (label_fst hc).symm.trans (label_fst hc')
    exact sim_inner x t s k k' hc hc'

/-- The numbers of the closed curves that stay in a block with `j` ON switches. -/
def inner (j : ℕ) : Finset ℕ := if j = 0 then {0} else Finset.Ioo 0 j

lemma card_inner (j : ℕ) : ((inner j).card : ℤ) = |(j : ℤ) - 1| := by
  unfold inner
  split_ifs with h
  · simp [h]
  · rw [Nat.card_Ioo, abs_of_nonneg (by omega)]
    omega

/-- All labels. -/
noncomputable def labels (T : τ → Finset X) (on : τ → Prop) : Finset (Option (Σ _ : X, ℕ)) :=
  insertNone (univ.sigma fun x => inner (numOn T on x))

lemma count_hits (p : ℕ → Prop) (n v : ℕ) (hv : v ≤ Nat.count p n) : ∃ k ≤ n, Nat.count p k = v := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp at hv ⊢; omega⟩
  | succ n ih =>
    rcases Nat.lt_or_ge (Nat.count p n) v with h | h
    · refine ⟨n + 1, le_rfl, ?_⟩
      rw [Nat.count_succ] at hv ⊢
      split_ifs at hv ⊢ <;> omega
    · obtain ⟨k, hk, h'⟩ := ih h
      exact ⟨k, by omega, h'⟩

lemma lab_mem (s : Strand T) : lab T on s ∈ labels T on := by
  obtain ⟨i, k⟩ := s
  obtain ⟨x, t, rfl⟩ := pair_surj i
  rw [lab_pair, label]
  split_ifs with h
  · have hle := cnt_le (T := T) (on := on) x t k
    simp only [labels, some_mem_insertNone, mem_sigma, mem_univ, true_and, inner]
    rcases h with h | h
    · rw [ite_eq_right (by omega)]
      exact mem_Ioo.2 h
    · rw [ite_eq_left h.2, mem_singleton]
      omega
  · simp [labels]

lemma lab_surj [Nonempty X] (hT : ∀ x, ∃ t, x ∈ T t) (c : Option (Σ _ : X, ℕ)) (hc : c ∈ labels T on) :
    ∃ s : Strand T, lab T on s = c := by
  have hcard : ∀ x, 0 < Fintype.card (At T x) := fun x => by
    obtain ⟨t, ht⟩ := hT x
    exact Fintype.card_pos_iff.2 ⟨⟨t, ht⟩⟩
  cases c with
  | none =>
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨t0, h0⟩ := exists_idx (hcard x)
    exact ⟨(pair x t0, .root), by rw [lab_pair]; simp [label, cnt, h0]⟩
  | some c =>
    obtain ⟨x, v⟩ := c
    simp only [labels, some_mem_insertNone, mem_sigma, mem_univ, true_and, inner] at hc
    split_ifs at hc with h
    · obtain ⟨t0, -⟩ := exists_idx (hcard x)
      have hle := cnt_le (T := T) (on := on) x t0 .loop
      rw [mem_singleton] at hc
      subst hc
      have : cnt T on x t0 .loop = 0 := by omega
      exact ⟨(pair x t0, .loop), by rw [lab_pair]; simp [label, this, h]⟩
    · rw [mem_Ioo] at hc
      have hce := count_eq (T := T) (on := on) x
      obtain ⟨k, hk, hkv⟩ := count_hits (onAt T on x) (Fintype.card (At T x)) v (by omega)
      have hkn : k ≠ Fintype.card (At T x) := by
        rintro rfl
        omega
      obtain ⟨t, rfl⟩ := exists_idx (α := At T x) (k := k) (by omega)
      have : cnt T on x t .root = v := hkv
      exact ⟨(pair x t, .root), by rw [lab_pair]; simp [label, this, hc]⟩

/-! ### The number of closed curves -/

/-- The template has `1 + ∑ x, |j_x - 1|` closed curves, `j_x` the number of ON triples that contain `x`. -/
theorem wiring_count [Nonempty X] (T : τ → Finset X) (hT : ∀ x, ∃ t, x ∈ T t) (on : τ → Prop) :
    (numCurves T on : ℤ) = 1 + ∑ x, |(numOn T on x : ℤ) - 1| := by
  have h : numCurves T on = (labels T on).card := by
    have hcard : Nat.card (labels T on) = (labels T on).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [numCurves, ← hcard]
    refine Nat.card_congr (Equiv.ofBijective
      (Quotient.lift (fun s => (⟨lab T on s, lab_mem s⟩ : labels T on))
        fun a b hab => Subtype.ext (lab_sameCycle hab)) ⟨?_, ?_⟩)
    · intro a b
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      intro hab
      exact Quotient.sound ((sameCycle_iff _ _).2 (congrArg Subtype.val hab))
    · rintro ⟨c, hc⟩
      obtain ⟨s, hs⟩ := lab_surj hT c hc
      exact ⟨Quotient.mk _ s, Subtype.ext hs⟩
  rw [h, labels, card_insertNone, card_sigma]
  push_cast
  rw [add_comm]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => card_inner _)

/-- The template is one closed curve if and only if every element is in exactly one ON triple. -/
theorem wiring_single_iff [Nonempty X] (T : τ → Finset X) (hT : ∀ x, ∃ t, x ∈ T t) (on : τ → Prop) :
    numCurves T on = 1 ↔ ∀ x, ∃! t, x ∈ T t ∧ on t := by
  have h := wiring_count T hT on
  have h1 : numCurves T on = 1 ↔ ∑ x, |(numOn T on x : ℤ) - 1| = 0 := by
    constructor <;> intro h' <;> omega
  rw [h1, Finset.sum_eq_zero_iff_of_nonneg fun x _ => abs_nonneg _]
  refine ⟨fun h2 x => ?_, fun h2 x _ => ?_⟩
  · have h3 : numOn T on x = 1 := by have := h2 x (mem_univ x); rw [abs_eq_zero] at this; omega
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h3
    refine ⟨t, by simpa using (Finset.ext_iff.1 ht t).2 (mem_singleton_self t), fun s hs => ?_⟩
    exact mem_singleton.1 ((Finset.ext_iff.1 ht s).1 (by simpa using hs))
  · obtain ⟨t, ht, hu⟩ := h2 x
    have h3 : numOn T on x = 1 :=
      Finset.card_eq_one.2 ⟨t, Finset.ext fun s => by
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨hu s, fun e => e ▸ ht⟩⟩
    rw [h3]
    simp

/-- The same with the words of the exact cover problem: the ON triples are pairwise disjoint and their union is everything. -/
theorem wiring_single_iff_exactCover [Nonempty X] (T : τ → Finset X) (hT : ∀ x, ∃ t, x ∈ T t) (on : τ → Prop) :
    numCurves T on = 1 ↔ (∀ s t, on s → on t → s ≠ t → Disjoint (T s) (T t)) ∧ ∀ x, ∃ t, on t ∧ x ∈ T t := by
  rw [wiring_single_iff T hT on]
  constructor
  · intro h
    refine ⟨fun s t hs ht hst => Finset.disjoint_left.2 fun x hx hx' => ?_, fun x => ?_⟩
    · exact hst ((h x).unique ⟨hx, hs⟩ ⟨hx', ht⟩)
    · obtain ⟨t, ht, -⟩ := h x
      exact ⟨t, ht.2, ht.1⟩
  · rintro ⟨h1, h2⟩ x
    obtain ⟨t, ht, hx⟩ := h2 x
    refine ⟨t, ⟨hx, ht⟩, fun s hs => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.1 (h1 s t hs.2 ht hne) hs.1 hx

/-! ### Consequences used in Sections 8 and 9 -/

/-- Every element that is not in exactly one ON triple adds at least one closed curve. -/
theorem wiring_lower [Nonempty X] (T : τ → Finset X) (hT : ∀ x, ∃ t, x ∈ T t) (on : τ → Prop) :
    1 + #{x : X | numOn T on x ≠ 1} ≤ numCurves T on := by
  have h := wiring_count T hT on
  have h1 : ((#{x : X | numOn T on x ≠ 1} : ℕ) : ℤ) ≤ ∑ x, |(numOn T on x : ℤ) - 1| := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx <;> first | exact abs_nonneg _ | exact Int.one_le_abs (by omega)
  omega

/-- There are at least two closed curves if and only if some element is not in exactly one ON triple. -/
theorem wiring_two_le_iff [Nonempty X] (T : τ → Finset X) (hT : ∀ x, ∃ t, x ∈ T t) (on : τ → Prop) :
    2 ≤ numCurves T on ↔ ∃ x, ¬ ∃! t, x ∈ T t ∧ on t := by
  have h := wiring_single_iff T hT on
  have h1 := wiring_lower T hT on
  constructor
  · intro h2
    by_contra hc
    have h3 : numCurves T on = 1 := h.2 fun x => by_contra fun hx => hc ⟨x, hx⟩
    omega
  · rintro ⟨x, hx⟩
    have h3 : numCurves T on ≠ 1 := fun e => hx (h.1 e x)
    omega

/-- If all switches are OFF, there are `1 + |X|` closed curves. -/
theorem wiring_all_off [Nonempty X] (T : τ → Finset X) (hT : ∀ x, ∃ t, x ∈ T t) (on : τ → Prop) (hoff : ∀ t, ¬ on t) :
    numCurves T on = 1 + Fintype.card X := by
  have h := wiring_count T hT on
  have h0 : ∀ x, numOn T on x = 0 := fun x => by
    rw [numOn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ ht
    exact hoff t ht.2
  have h1 : ∑ x : X, |(numOn T on x : ℤ) - 1| = Fintype.card X := by simp [h0]
  omega

/-- Example 8.1: one triple with three elements. In the state OFF there are four closed curves, in the state ON one. -/
theorem wiring_one_triple :
    numCurves (fun _ : Fin 1 => (univ : Finset (Fin 3))) (fun _ => False) = 4 ∧
      numCurves (fun _ : Fin 1 => (univ : Finset (Fin 3))) (fun _ => True) = 1 := by
  have hT : ∀ x : Fin 3, ∃ t : Fin 1, x ∈ (fun _ : Fin 1 => (univ : Finset (Fin 3))) t := fun x => ⟨0, mem_univ x⟩
  refine ⟨?_, ?_⟩
  · rw [wiring_all_off (fun _ : Fin 1 => (univ : Finset (Fin 3))) hT (fun _ => False) (fun _ h => h)]
    simp
  · rw [wiring_single_iff (fun _ : Fin 1 => (univ : Finset (Fin 3))) hT (fun _ => True)]
    intro x
    exact ⟨0, ⟨mem_univ x, trivial⟩, fun t _ => Subsingleton.elim _ _⟩

/-- Step 5 of the proof of Proposition 9.1: if `x` is not in exactly one ON triple, there is a closed curve all of whose
strands belong to the block of `x`, and some strand is not on it. -/
theorem inner_curve (T : τ → Finset X) (hT : ∀ x, ∃ t, x ∈ T t) (on : τ → Prop) (x : X) (hx : numOn T on x ≠ 1) :
    ∃ s : Strand T, (∀ s' : Strand T, (next T on).SameCycle s s' → (ofLex s'.1).1 = x) ∧
      ∃ s'' : Strand T, ¬ (next T on).SameCycle s s'' := by
  have : Nonempty X := ⟨x⟩
  have hmem : ∃ v : ℕ, (some ⟨x, v⟩ : Option (Σ _ : X, ℕ)) ∈ labels T on := by
    by_cases h0 : numOn T on x = 0
    · refine ⟨0, ?_⟩
      simp only [labels, some_mem_insertNone, mem_sigma, mem_univ, true_and, inner]
      rw [ite_eq_left h0, mem_singleton]
    · refine ⟨1, ?_⟩
      simp only [labels, some_mem_insertNone, mem_sigma, mem_univ, true_and, inner]
      rw [ite_eq_right h0, mem_Ioo]
      omega
  obtain ⟨v, hv⟩ := hmem
  have hn : (none : Option (Σ _ : X, ℕ)) ∈ labels T on := by simp [labels]
  obtain ⟨s, hs⟩ := lab_surj hT _ hv
  obtain ⟨s0, hs0⟩ := lab_surj hT _ hn
  refine ⟨s, fun s' h => ?_, s0, fun h => ?_⟩
  · have h1 : label T on (ofLex s'.1).1 (ofLex s'.1).2 s'.2 = some ⟨x, v⟩ := (lab_sameCycle h).symm.trans hs
    exact (label_fst h1).symm
  · have h1 := lab_sameCycle h
    rw [hs, hs0] at h1
    cases h1

end Template

end GJ61Hardness

#print axioms GJ61Hardness.idx_cyc
#print axioms GJ61Hardness.cyc_pair
#print axioms GJ61Hardness.sameCycle_iff
#print axioms GJ61Hardness.wiring_count
#print axioms GJ61Hardness.wiring_single_iff
#print axioms GJ61Hardness.wiring_single_iff_exactCover
#print axioms GJ61Hardness.wiring_lower
#print axioms GJ61Hardness.wiring_two_le_iff
#print axioms GJ61Hardness.wiring_all_off
#print axioms GJ61Hardness.wiring_one_triple
#print axioms GJ61Hardness.inner_curve
