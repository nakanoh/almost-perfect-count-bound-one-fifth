module

public import Almost.Basic

/-!
# The smallest prime left over

The sum over proper divisors replaces the Euler product estimate in the
input argument. Each proper divisor of v² is at most v²/p. This changes the
logarithmic loss into a divisor count, still bounded by any positive power.
-/

namespace AlmostPerfectNumbers
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

public theorem sigma_ge (n : ℕ) : n ≤ σ 1 n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  exact Nat.le_add_left _ _

public theorem base_coprime {d e f : ℕ} (hd : d = 1 ∨ d = 2)
    (hc : e.Coprime f) (ho : Odd f) : (d * e^2).Coprime (f^2) := by
  have hd' : d.Coprime f := by
    rcases hd with rfl | rfl
    · simp
    · exact ho.coprime_two_left
  exact (hd'.mul_left (hc.pow_left 2)).pow_right 2

public theorem split_sigma {d e f : ℕ} (hd : d = 1 ∨ d = 2)
    (hc : e.Coprime f) (ho : Odd f) (hap : AlmostPerfect (d*(e*f)^2)) :
    1 + σ 1 (d*e^2) * σ 1 (f^2) = 2 * (d*e^2) * f^2 := by
  unfold AlmostPerfect at hap
  rwa [mul_pow, ← mul_assoc, isMultiplicative_sigma.map_mul_of_coprime
    (base_coprime hd hc ho), ← mul_assoc] at hap

private theorem prop_bound {v p D : ℕ} (hv : 0 < v)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ v → p ≤ q) (hd : (v^2).divisors.card ≤ D) :
    (∑ i ∈ (v^2).properDivisors, i) * p ≤ D * v^2 := by
  rw [sum_mul]
  have hterm (i : ℕ) (hi : i ∈ (v^2).properDivisors) : i*p ≤ v^2 := by
    obtain ⟨hi', hlt⟩ := Nat.mem_properDivisors.mp hi
    obtain ⟨k, hk⟩ := hi'
    have hk1 : k ≠ 1 := by
      rintro rfl
      simp [hk] at hlt
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
    have hqv : q ∣ v := hq.dvd_of_dvd_pow (show q ∣ v^2 by rw [hk]; exact dvd_mul_of_dvd_right hqk _)
    have hk0 : k ≠ 0 := by
      intro h
      rw [h, mul_zero] at hk
      exact (by positivity : 0 < v^2).ne' hk
    exact (Nat.mul_le_mul_left i ((hmin q hq hqv).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hqk))).trans_eq hk.symm
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card Nat.properDivisors_subset_divisors).trans hd)

private theorem gap_estimate {S Y V W D p : ℕ} (hV : 2 ≤ V)
    (heq : 1 + S * (W + V) = 2 * Y * V) (hb : W * p ≤ D * V) :
    p ≤ 4 * D * Y := by
  have ht : S < 2 * Y := by
    apply Nat.lt_of_mul_lt_mul_right (a := V)
    rw [← heq, mul_add]
    omega
  have h1 := Nat.mul_le_mul_right V (show S + 1 ≤ 2 * Y from ht)
  have h2 : V ≤ 2 * S * W := by
    rw [← heq, add_mul, one_mul, mul_add] at h1
    rw [mul_assoc]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < V by omega)
  calc
    V * p ≤ 2 * S * W * p := Nat.mul_le_mul_right _ h2
    _ = 2 * S * (W * p) := by ring
    _ ≤ 2 * (2 * Y) * (D * V) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 ht.le) hb
    _ = V * (4 * D * Y) := by ring

/-- Deficiency controls the smallest prime in the complementary factor. -/
public theorem prime_bound {d u v p D X : ℕ} (hd : d = 1 ∨ d = 2) (hu : 0 < u)
    (hv : 0 < v) (hc : u.Coprime v) (ho : Odd v) (hp : p.Prime) (hdv : p ∣ v)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ v → p ≤ q) (hx : d*(u*v)^2 ≤ X)
    (hdiv : ∀ m : ℕ, m ≤ X^2 → m.divisors.card ≤ D)
    (hap : AlmostPerfect (d*(u*v)^2)) : p ≤ 4 * D * (d * u^2) := by
  have hv' : 2 ≤ v^2 :=
    (hp.two_le.trans (Nat.le_of_dvd hv hdv)).trans (Nat.le_self_pow (by decide) v)
  have hd0 : 0 < d := by omega
  have hvs : v^2 ≤ X^2 := by
    rw [mul_pow, ← mul_assoc] at hx
    exact ((Nat.le_mul_of_pos_left _ (by positivity : 0 < d*u^2)).trans hx).trans
      (Nat.le_self_pow (by decide) X)
  have hs := split_sigma hd hc ho hap
  rw [sigma_one_apply (v^2), Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  exact gap_estimate hv' hs (prop_bound hv hmin (hdiv _ hvs))

end AlmostPerfectNumbers
