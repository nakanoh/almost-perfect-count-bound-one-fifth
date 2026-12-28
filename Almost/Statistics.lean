module

public import Almost.Finite

/-!
# Independent arithmetic checks from the audit

The rows use the exponent of two and the index of an odd integer, both
starting at zero. The four counters record admissible parts, eligible moduli,
solutions in all complete residue systems, and eligible last-prime tests.
-/

namespace AlmostPerfectNumbers
open scoped ArithmeticFunction.sigma
open Finset ArithmeticFunction

/-- Exponent arithmetic from the certificate, including the original power
of the coefficient in the tail estimate. -/
public theorem exponent_identities :
    5 * (1/5 : ℚ) = 1 ∧ 3 * (1/5 : ℚ) / 4 = 3/20 ∧
    (1/2 : ℚ) - 2 * (3/20) = 1/5 ∧ (1/5 : ℚ) < 1/4 ∧ (1 : ℚ) - 3/2 = -1/2 := by
  norm_num

/-- The factorization and parity tested on all admissible parts, without
a bound on either parameter. -/
public theorem sigma_odd_part (k u : ℕ) (hu : Odd u) :
    σ 1 (2^k * u^2) = (2*2^k - 1) * σ 1 (u^2) ∧ Odd (σ 1 (2^k * u^2)) := by
  have h2 := ap_pow_two k
  unfold AlmostPerfect at h2
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hu.coprime_two_left.pow_left k).pow_right 2)]
  refine ⟨congrArg (· * σ 1 (u^2)) (by omega), Nat.odd_mul.mpr ⟨?_, ?_⟩⟩
  · rw [Nat.odd_iff]
    omega
  · have hu0 : u ≠ 0 := by have := Nat.odd_iff.mp hu; omega
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hu0)]
    apply prod_induction _ Odd (fun _ _ ha hb => Nat.odd_mul.mpr ⟨ha, hb⟩) odd_one
    intro p hp
    have hpo := (hu.pow (n := 2)).of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    simp only [mul_one, Nat.odd_iff, geom_parity hpo, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul]
    omega

namespace Audit

@[expose] public def value (k i : ℕ) := 2 ^ k * (2*i + 1)^2

@[expose] public def rows : List (ℕ × ℕ) :=
  ((List.range 18).flatMap fun k => (List.range 40).map fun i => (k,i)).filter
    (fun ki => decide (value ki.1 ki.2 ≤ 200000))

@[expose] public def modRows (S : ℕ → ℕ → ℕ) : List (ℕ × ℕ) :=
  rows.filter fun ki =>
    let Y := value ki.1 ki.2
    let M := S ki.1 ki.2
    decide (M ≤ 5000 ∧ (2*Y).gcd M = 1)

@[expose] public def roots (Y M : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => roots Y M i + ((2*Y*i*i)%M == (1%M)).toNat

/-- Give the recursive counter its usual finite-set interpretation. -/
public theorem roots_eq (Y M n : ℕ) :
    roots Y M n = ((range n).filter (fun i => (2*Y*i^2)%M = 1%M)).card := by
  rw [card_filter]
  induction n with
  | zero => simp [roots]
  | succ n ih =>
    rw [roots, ih, sum_range_succ, mul_assoc (2 * Y) n n, ← sq]
    by_cases h : 2 * Y * n ^ 2 % M = 1 % M <;> simp [h]

@[expose] public def lastCount (k i : ℕ) : ℕ :=
  [3,5,7,11,13,17,19,23].countP fun p =>
    decide (value k i * p^2 ≤ 200000 ∧ (2*i+1)%p ≠ 0)

@[expose] public def stats (S : ℕ → ℕ → ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (rows.length, (modRows S).length,
    ((modRows S).map fun ki =>
      let M := S ki.1 ki.2
      roots (value ki.1 ki.2) M M).sum,
    (rows.map fun ki => lastCount ki.1 ki.2).sum)

private def fast (k i : ℕ) : ℕ := (2*2^k - 1)*sqSigma 4 (2*i+1)

private theorem fast_eq : (fun k i => σ 1 (value k i)) = fast := by
  funext k i
  rw [fast, sqSigma_eq]
  exact (sigma_odd_part k (2*i+1) ⟨i, rfl⟩).1

set_option maxRecDepth 12000 in
private theorem computed : stats fast = (334, 72, 195, 581) := by decide +kernel

end Audit

/-- All four counts in the certificate. Each modulus in the statement is
the divisor sum itself. The kernel computation uses its multiplicative form. -/
public theorem audit_statistics :
    Audit.stats (fun k i => σ 1 (Audit.value k i)) = (334, 72, 195, 581) := by
  rw [Audit.fast_eq]
  exact Audit.computed

end AlmostPerfectNumbers
