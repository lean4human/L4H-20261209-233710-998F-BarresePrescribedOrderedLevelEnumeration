import Mathlib

open scoped BigOperators

/-- Source column heights from left to right, with all ambient zero columns retained. -/
abbrev BarreseOrderedLevelCount.Board (U H : ℕ) :=
  {b : Fin U → Fin (H + 1) // Monotone b}

/-- The cell count in a zero-based level indexed from the bottom. -/
noncomputable def BarreseOrderedLevelCount.levelTotal {m U t : ℕ}
    (b : BarreseOrderedLevelCount.Board U (m * t)) (p : Fin t) : ℕ :=
  ∑ j : Fin m, Fintype.card {i : Fin U // m * p.val + j.val < (b.val i).val}

/-- A normalized board of arbitrary width has positive weakly increasing column heights. -/
abbrev BarreseOrderedLevelCount.PositiveColumns :=
  {b : List ℕ // b.SortedLE ∧ ∀ x ∈ b, 0 < x}

/-- Literal occupied cells of an arbitrary normalized board at level p. -/
noncomputable def BarreseOrderedLevelCount.columnLevel (m : ℕ)
    (b : BarreseOrderedLevelCount.PositiveColumns) (p : ℕ) : ℕ :=
  ∑ j : Fin m, Fintype.card {i : Fin b.val.length // m * p + j.val < b.val[i.val]}

private theorem BarreseOrderedLevelCount.zero_exists (m : ℕ)
    (b : BarreseOrderedLevelCount.PositiveColumns) :
    ∃ p, BarreseOrderedLevelCount.columnLevel m b p = 0 := by
  by_cases hm : m = 0
  · subst m
    exact ⟨0, by simp [BarreseOrderedLevelCount.columnLevel]⟩
  refine ⟨b.val.sum, ?_⟩
  unfold BarreseOrderedLevelCount.columnLevel
  apply Finset.sum_eq_zero
  intro j _
  apply Nat.eq_zero_of_not_pos
  intro hj
  obtain ⟨⟨i, hi⟩⟩ := Fintype.card_pos_iff.mp hj
  have hheight : b.val[i.val] ≤ b.val.sum := List.le_sum_of_mem (List.getElem_mem i.isLt)
  have hscale : b.val.sum ≤ m * b.val.sum := by
    simpa using Nat.mul_le_mul_right b.val.sum (show 1 ≤ m by omega)
  omega

noncomputable def BarreseOrderedLevelCount.firstZero (m : ℕ)
    (b : BarreseOrderedLevelCount.PositiveColumns) : ℕ :=
  Nat.find (BarreseOrderedLevelCount.zero_exists m b)

/-- List of nonempty level totals in top-to-bottom order, extended to the empty board. -/
noncomputable def BarreseOrderedLevelCount.lOperator (m : ℕ)
    (b : BarreseOrderedLevelCount.PositiveColumns) : List ℕ :=
  (List.ofFn (fun p : Fin (BarreseOrderedLevelCount.firstZero m b) =>
    BarreseOrderedLevelCount.columnLevel m b p.val)).reverse

/-- Gaussian polynomials via the q-Pascal recurrence. -/
noncomputable def BarreseOrderedLevelCount.gauss : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | a + 1, b + 1 =>
    BarreseOrderedLevelCount.gauss a (b + 1) +
      Polynomial.X ^ (a - b) * BarreseOrderedLevelCount.gauss a b

/-- Transfer weight for a level with r + 1 rows. -/
noncomputable def BarreseOrderedLevelCount.transition (r U a : ℕ)
    (u v : Fin (U + 1)) : ℤ :=
  if v.val ≤ u.val ∧ (r + 1) * v.val ≤ a then
    (BarreseOrderedLevelCount.gauss (u.val - v.val + r) r).coeff (a - (r + 1) * v.val)
  else 0

/-- The finite recurrence acts on level totals read from the bottom. -/
noncomputable def BarreseOrderedLevelCount.count (r U : ℕ) : List ℕ → Fin (U + 1) → ℤ
  | [], _ => 1
  | a :: as, u => ∑ v : Fin (U + 1),
      BarreseOrderedLevelCount.transition r U a u v *
        BarreseOrderedLevelCount.count r U as v

/-- Prescribed ordered level totals in both the fixed ambient and normalized all-width conventions. -/
def wishpool_target_prop : Prop :=
  (∀ (m n : ℕ), 0 < m → 0 < n → ∀ (l : Fin n → ℕ),
    (Fintype.card {b : BarreseOrderedLevelCount.Board n (m * n) //
      ∀ p : Fin n, BarreseOrderedLevelCount.levelTotal b p = l p.rev} : ℤ) =
      BarreseOrderedLevelCount.count (m - 1) n (List.ofFn (fun p => l p.rev))
        ⟨n, Nat.lt_succ_self n⟩) ∧
  (∀ (m : ℕ), 0 < m → ∀ (c : List ℕ),
    (Nat.card {b : BarreseOrderedLevelCount.PositiveColumns //
      BarreseOrderedLevelCount.lOperator m b = c} : ℤ) =
      if (∀ x ∈ c, 0 < x) then
        BarreseOrderedLevelCount.count (m - 1) (c.reverse.getD 0 0) c.reverse
          ⟨c.reverse.getD 0 0, Nat.lt_succ_self _⟩
      else 0)
