module

public import Almost.Basic

/-!
# The odd part of an almost perfect number

Each odd prime has even valuation, by the parity of its geometric sum.
Absorbing the square part of the power of two gives only two possible
coefficients in the square parametrization.
-/

namespace AlmostPerfectNumbers

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

public theorem geom_parity {p : ℕ} (hp : Odd p) (m : ℕ) :
    (∑ i ∈ Finset.range m, p ^ i) % 2 = m % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp hp.pow]
    omega

private theorem ap_even_valuation {n p : ℕ} (h : AlmostPerfect n)
    (hp : p.Prime) (h2 : p ≠ 2) : Even (n.factorization p) := by
  unfold AlmostPerfect at h
  have hn : n ≠ 0 := by omega
  by_cases hd : p ∣ n
  · have ho : Odd (σ 1 n) := by rw [Nat.odd_iff]; omega
    have hs : (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) ∣ σ 1 n := by
      rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
      simp only [mul_one]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)
    have hm := Nat.odd_iff.mp (ho.coprime_two_left.coprime_dvd_right hs).odd_of_left
    rw [geom_parity (hp.odd_of_ne_two h2)] at hm
    rw [Nat.even_iff]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Even.zero

/-- An almost perfect number is a power of two times an odd square. -/
public theorem ap_odd_part {n : ℕ} (h : AlmostPerfect n) :
    ∃ k a : ℕ, Odd a ∧ 0 < a ∧ n = 2 ^ k * a ^ 2 := by
  have hn : n ≠ 0 := by unfold AlmostPerfect at h; omega
  have hs : IsSquare (n / 2 ^ n.factorization 2) := by
    rw [Nat.isSquare_iff_even_factorization, Nat.factorization_ordCompl]
    intro p hp
    by_cases h2 : p = 2
    · rw [h2, Finsupp.erase_same]
      exact Even.zero
    rw [Finsupp.erase_ne h2]
    exact ap_even_valuation h hp h2
  obtain ⟨a, ha⟩ := hs
  have ho := (Nat.coprime_ordCompl Nat.prime_two hn).odd_of_left
  rw [ha, Nat.odd_mul] at ho
  refine ⟨n.factorization 2, a, ho.1, ?_, ?_⟩
  · have := Nat.odd_iff.mp ho.1
    omega
  · rw [pow_two, ← ha, Nat.ordProj_mul_ordCompl_eq_self]

/-- The square coefficient can be reduced to one or two. -/
public theorem ap_shape {n : ℕ} (h : AlmostPerfect n) :
    ∃ d a : ℕ, (d = 1 ∨ d = 2) ∧ 0 < a ∧ n = d * a ^ 2 := by
  obtain ⟨k, a, _, ha, rfl⟩ := ap_odd_part h
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · refine ⟨1, 2 ^ j * a, Or.inl rfl, by positivity, ?_⟩
    rw [pow_add, mul_pow, one_mul, pow_two (2 ^ j)]
  · refine ⟨2, 2 ^ j * a, Or.inr rfl, by positivity, ?_⟩
    rw [pow_succ, mul_comm 2 j, pow_mul, mul_pow]
    ring

/-- Every power of two is almost perfect, including one. -/
public theorem ap_pow_two (k : ℕ) : AlmostPerfect (2 ^ k) := by
  unfold AlmostPerfect
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
    ring

end AlmostPerfectNumbers
