module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import RomanoffUpperBound.JensenZDP

@[expose] public section

namespace RomanoffC45aUB

def IsRomanoff (n : ℕ) : Prop :=
  Odd n ∧ ∃ p k : ℕ, p.Prime ∧ n = p + 2 ^ k

noncomputable def romanoffCount (N : ℕ) : ℕ :=
  letI := Classical.decPred IsRomanoff
  ((Finset.Icc 1 N).filter IsRomanoff).card

noncomputable def romanoffUpperDensity : ℝ :=
  Filter.limsup (fun N : ℕ => (romanoffCount N : ℝ) / (N : ℝ)) Filter.atTop

end RomanoffC45aUB
