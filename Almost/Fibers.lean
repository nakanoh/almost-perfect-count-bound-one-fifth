module

public import Almost.Defect
public import Almost.Residue

/-!
# Bounds for one selected factor

The remaining factor is either restricted to one or a prime, or it runs over
roots of a modular equation. The quadratic has at most one positive root.
-/
namespace AlmostPerfectNumbers

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

public theorem sigma_prime_square {p : ℕ} (hp : p.Prime) :
    σ 1 (p^2) = 1 + p + p^2 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [sum_range_succ]

/-- Identity behind the independent last-prime test, in the integers. -/
public theorem last_prime_identity (Y p : ℕ) (hp : p.Prime) (hc : Y.Coprime p) :
    2 * (Y : ℤ) * p^2 - 1 - ↑(σ 1 (Y*p^2)) =
      (2 * (Y : ℤ) - ↑(σ 1 Y))*p^2 - ↑(σ 1 Y)*p - (↑(σ 1 Y) + 1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right 2), sigma_prime_square hp]
  push_cast
  ring

private theorem root_increasing {p q S : ℕ} (hlt : p < q) :
    (1 + S*(1+q+q^2))*p^2 < (1 + S*(1+p+p^2))*q^2 := by
  have hsq := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  have hcross : q*p^2 ≤ p*q^2 := by
    calc
      _ = p*q*p := by ring
      _ ≤ p*q*q := Nat.mul_le_mul_left _ hlt.le
      _ = _ := by ring
  have haux := Nat.mul_le_mul_left S (Nat.add_le_add hsq.le hcross)
  linarith only [hsq, haux]

private theorem root_unique {p q S c : ℕ}
    (h : 1 + S*(1+p+p^2) = c*p^2) (h' : 1 + S*(1+q+q^2) = c*q^2) : p = q := by
  rcases lt_trichotomy p q with hlt | heq | hlt
  · have ha := root_increasing (S := S) hlt
    rw [h, h', mul_right_comm] at ha
    exact (lt_irrefl _ ha).elim
  · exact heq
  · have ha := root_increasing (S := S) hlt
    rw [h, h', mul_right_comm] at ha
    exact (lt_irrefl _ ha).elim

public theorem small_fiber {d e : ℕ} (hd : d = 1 ∨ d = 2) (s : Finset ℕ)
    (h : ∀ f ∈ s, e.Coprime f ∧ Odd f ∧ AlmostPerfect (d*(e*f)^2) ∧
      (f = 1 ∨ f.Prime)) : s.card ≤ 2 := by
  let t := s.filter Nat.Prime
  have hsub : s ⊆ insert 1 t := by
    intro f hf
    rcases (h f hf).2.2.2 with h1 | hpr
    · exact mem_insert.mpr (Or.inl h1)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hf, hpr⟩))
  have eqn (f : ℕ) (hf : f ∈ t) :
      1 + σ 1 (d*e^2)*(1+f+f^2) = 2 * (d*e^2) * f^2 := by
    obtain ⟨hs, hp⟩ := mem_filter.mp hf
    obtain ⟨hc, ho, hap, _⟩ := h f hs
    rw [← sigma_prime_square hp]
    exact split_sigma hd hc ho hap
  have ht : t.card ≤ 1 := card_le_one.mpr fun p hp q hq =>
    root_unique (eqn p hp) (eqn q hq)
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ht 1))

public theorem large_fiber {d e X N D : ℕ} (hd : d = 1 ∨ d = 2) (he : 0 < e)
    (hX : X ≤ N^20) (hdiv : ∀ m : ℕ, m ≤ X^2 → m.divisors.card ≤ D)
    (s : Finset ℕ) (h : ∀ f ∈ s, 0 < f ∧ d*(e*f)^2 ≤ X ∧ e.Coprime f ∧
      Odd f ∧ AlmostPerfect (d*(e*f)^2)) :
    s.card ≤ D * (N^10 / e^3 + 1) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact Nat.zero_le _
  let Y := d*e^2
  let M := σ 1 Y
  have hd0 : 0 < d := by omega
  obtain ⟨hz0, hzX, hzc, hzo, hza⟩ := h z hz
  have hY : Y ≤ X := by
    rw [mul_pow, ← mul_assoc] at hzX
    exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < z^2)).trans hzX
  have hM : M ≤ X^2 := (sigma_le_pow_succ 1 Y).trans (Nat.pow_le_pow_left hY _)
  have hMo : Odd M := by
    have ha := split_sigma hd hzc hzo hza
    have ho : Odd (σ 1 (d*e^2) * σ 1 (z^2)) := by
      rw [mul_assoc 2 _ _] at ha
      rw [Nat.odd_iff]
      omega
    exact (Nat.odd_mul.mp ho).1
  have root (f : ℕ) (hf : f ∈ s) :
      f ≤ N^10 / e ∧ 1 % M = (2 * Y * f^2) % M := by
    obtain ⟨_, hl, hc, ho, ha⟩ := h f hf
    constructor
    · apply (Nat.le_div_iff_mul_le he).mpr
      rw [mul_comm]
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [← pow_mul]
      exact (Nat.le_mul_of_pos_left _ hd0).trans (hl.trans hX)
    · change _ = (2 * (d*e^2) * f^2) % M
      rw [← split_sigma hd hc ho ha]
      exact (Nat.add_mul_mod_self_left 1 M (σ 1 (f^2))).symm
  apply (residue_bound M (2 * Y) _ hMo s root).trans
  apply Nat.mul_le_mul (hdiv _ hM)
  rw [Nat.div_div_eq_div_mul]
  apply Nat.add_le_add_right
  apply Nat.div_le_div_left _ (by positivity)
  rw [show e^3 = e * e^2 from pow_succ' e 2]
  exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ hd0).trans (sigma_ge _))

end AlmostPerfectNumbers
