module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
Canonical problem statement for the upper bound `C_45a < 4894 / 10000 = 0.4894`
on Romanoff's constant (`teorth/optimizationproblems` `constants/45a.md`).
-/

namespace RomanoffC45aUB

/-- An odd natural number expressible as the sum of a prime and a power of two. -/
def IsRomanoff (n : ℕ) : Prop :=
  Odd n ∧ ∃ p k : ℕ, p.Prime ∧ n = p + 2 ^ k

/-- Counting function `|{n ∈ [1, N] : IsRomanoff n}|` for the Romanoff set. -/
noncomputable def romanoffCount (N : ℕ) : ℕ :=
  letI := Classical.decPred IsRomanoff
  ((Finset.Icc 1 N).filter IsRomanoff).card

/-- Asymptotic upper density `limsup_{N → ∞} |{1 ≤ n ≤ N : IsRomanoff n}| / N`. -/
noncomputable def romanoffUpperDensity : ℝ :=
  Filter.limsup (fun N : ℕ => (romanoffCount N : ℝ) / (N : ℝ)) Filter.atTop

end RomanoffC45aUB

/-- Certified upper bound `C_45a < 4894 / 10000 = 0.4894` on Romanoff's constant. -/
theorem solution : RomanoffC45aUB.romanoffUpperDensity < (4894 : ℝ) / 10000 := by
  sorry
