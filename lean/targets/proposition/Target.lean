import Mathlib

/-- The forbidden Fishburn pattern uses adjacent positions (i,i+1) and a
later position (j). Positions in this list are zero-based. -/
def EggeFishburnTenEight.isFishburn (p : List ℕ) : Prop :=
  ∀ i j, i + 1 < j → j < p.length →
    ¬ (p.getD i 0 = p.getD j 0 + 1 ∧ p.getD j 0 + 1 < p.getD (i + 1) 0)

/-- A pattern occurs when its ranks, replaced by increasing values, form a
subsequence of the permutation in the order prescribed by the pattern. -/
def EggeFishburnTenEight.occurs (pattern p : List ℕ) : Prop :=
  let ranks := pattern.foldr max 0
  ∃ value : ℕ → ℕ,
    (∀ r, 1 ≤ r → r < ranks → value r < value (r + 1)) ∧
    (∀ r, 1 ≤ r → r ≤ ranks → value r ∈ p) ∧
    (pattern.map value).Sublist p

/-- Fishburn permutations of (1,\ldots,n) avoiding every listed classical pattern. -/
def EggeFishburnTenEight.avoiders (n : ℕ) (patterns : List (List ℕ)) : Set (List ℕ) :=
  {p | p.Perm (List.range' 1 n) ∧ EggeFishburnTenEight.isFishburn p ∧
    ∀ pattern ∈ patterns, ¬ EggeFishburnTenEight.occurs pattern p}

/-- Eric S. Egge, arXiv:2208.01484v1, Conjecture 10.8. The denominator 6 is
cleared in the integers. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let count := (EggeFishburnTenEight.avoiders n
      [[1, 3, 2, 4], [2, 1, 4, 3], [1, 4, 2, 3], [3, 1, 2, 4]]).ncard
    (6 : ℤ) * (count : ℤ) = ((n : ℤ) + 2) * ((n : ℤ)^2 - 2 * (n : ℤ) + 3)
