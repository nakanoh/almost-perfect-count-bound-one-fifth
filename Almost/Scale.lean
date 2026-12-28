module

public import Almost.Support

/-!
# Rounding the scale and absorbing the subpower factors

Use `N = ceil(X^(1/20))`. Three factors of `D` and the rounding constant
are each absorbed by one fourth of the exponent allowance.
-/

namespace AlmostPerfectNumbers
open Filter

private theorem collect_terms (N D : ℕ) (hN : 1 ≤ N) (hD : 1 ≤ D) :
    2 * (2 * N^3 + D * (2 * (8 * D * N^4) * D + 2 * N^4)) ≤
    40 * D^3 * N^4 := by
  have h1 : N ^ 3 ≤ D ^ 3 * N ^ 4 :=
    (Nat.pow_le_pow_right hN (by decide : 3 ≤ 4)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos hD _))
  have h2 : D * N ^ 4 ≤ D ^ 3 * N ^ 4 :=
    Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 3 ≠ 0) D)
  linarith

private theorem rounded_scale (X : ℕ) (hX : 1 ≤ X) :
    ∃ N : ℕ, 1 ≤ N ∧ X ≤ N^20 ∧ (N : ℝ)^4 ≤ 16 * (X : ℝ) ^ (1/5 : ℝ) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  let u := (X : ℝ) ^ (1/20 : ℝ)
  have hu : 1 ≤ u := Real.one_le_rpow hx (by norm_num)
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  refine ⟨⌈u⌉₊, Nat.ceil_pos.mpr hu0, ?_, ?_⟩
  · have hpow : u ^ 20 = (X : ℝ) := by
      unfold u
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have hxN : (X : ℝ) ≤ (⌈u⌉₊ : ℝ)^20 :=
      hpow.symm.le.trans (pow_le_pow_left₀ hu0.le (Nat.le_ceil u) _)
    exact_mod_cast hxN
  · have hN : (⌈u⌉₊ : ℝ) ≤ 2 * u := by linarith [Nat.ceil_lt_add_one hu0.le]
    calc
      _ ≤ (2 * u)^4 := pow_le_pow_left₀ (by positivity) hN _
      _ = _ := by
        unfold u
        rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
        norm_num

/-- Choose one integer scale and one uniform bound for all divisor and
radical counts, with the final total at most the desired real power. -/
public theorem scale_bounds (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop, ∃ N D : ℕ, 1 ≤ N ∧ 1 ≤ D ∧ X ≤ N^20 ∧
      (∀ m : ℕ, m ≤ X ^ 2 → m.divisors.card ≤ D) ∧
      (∀ r : ℕ, r ≤ X → ∀ s : Finset ℕ,
        (∀ e ∈ s, 0 < e ∧ e ≤ X ∧ rad e = r) → s.card ≤ D) ∧
      ((2 * (2 * N^3 + D * (2 * (8 * D * N^4) * D + 2 * N^4)) : ℕ) : ℝ) ≤
        (X : ℝ) ^ (1/5 + ε) := by
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [support_bounds δ hδ, eventually_ge_atTop 1,
    eventually_ge_atTop ⌈(640 : ℝ) ^ δ⁻¹⌉₊] with X hsup hX hlarge
  obtain ⟨D, hD, hDle, hdiv, hrad⟩ := hsup
  obtain ⟨N, hN, hXN, hNle⟩ := rounded_scale X hX
  refine ⟨N, D, hN, hD, hXN, hdiv, hrad, ?_⟩
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hc : (640 : ℝ) ≤ (X : ℝ) ^ δ :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) hx.le hδ).mp (Nat.ceil_le.mp hlarge)
  calc
    _ ≤ 40 * (D : ℝ)^3 * (N : ℝ)^4 := by exact_mod_cast collect_terms N D hN hD
    _ ≤ 40 * ((X : ℝ)^δ)^3 * (16 * (X : ℝ) ^ (1/5 : ℝ)) := by
      gcongr
    _ = (640 : ℝ) * ((X : ℝ)^δ)^3 * (X : ℝ) ^ (1/5 : ℝ) := by ring
    _ ≤ (X : ℝ)^δ * ((X : ℝ)^δ)^3 * (X : ℝ) ^ (1/5 : ℝ) := by gcongr
    _ = _ := by
      rw [← pow_succ', ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
      congr 1
      unfold δ
      ring

end AlmostPerfectNumbers
