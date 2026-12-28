module

public import Almost.Count
public import Almost.Statistics
public import Almost.UnitRoots

/-!
# Almost perfect integers up to a cutoff

The main estimate counts all positive solutions, including powers of two.
The existence of a solution outside that family is a separate question.
-/

namespace AlmostPerfectNumbers

open Filter

/-- The one-fifth bound, in the epsilon formulation of an upper exponent. -/
public theorem count_one_fifth (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (count X : ℝ) ≤ (X : ℝ) ^ (1/5 + ε) :=
  count_estimate ε hε

/-- The same bound for every sufficiently large real cutoff. -/
public theorem count_one_fifth_real (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, (count ⌊X⌋₊ : ℝ) ≤ X ^ (1/5 + ε) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (count_one_fifth ε hε)
  filter_upwards [eventually_ge_atTop (n : ℝ)] with X hX
  have hx := (Nat.cast_nonneg n).trans hX
  exact (hn _ (Nat.le_floor hX)).trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.floor_le hx) (by positivity))

/-- Choosing a fixed margin gives a strict improvement on the fourth root. -/
public theorem count_lt_quarter :
    ∀ᶠ X : ℝ in atTop, (count ⌊X⌋₊ : ℝ) < X ^ (1/4 : ℝ) := by
  filter_upwards [count_one_fifth_real (1/40) (by norm_num), eventually_gt_atTop 1] with X h hX
  exact h.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hX (by norm_num))

end AlmostPerfectNumbers
