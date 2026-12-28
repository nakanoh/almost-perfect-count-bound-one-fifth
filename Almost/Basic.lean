module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace AlmostPerfectNumbers

open scoped ArithmeticFunction.sigma

/-- The predicate at the pinned Formal Conjectures revision. -/
def AlmostPerfect (n : ℕ) : Prop :=
  1 + σ 1 n = 2 * n

/-- Product of the distinct prime divisors. -/
def rad (e : ℕ) := ∏ p ∈ e.primeFactors, p

end AlmostPerfectNumbers
