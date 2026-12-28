module

public import Almost.Residue

/-!
# The bound by the number of distinct prime factors

For a unitary divisor, each prime power belongs entirely to the divisor or
to its cofactor. Thus prime support alone encodes the divisor. This recovers
the factor of two per prime in the interval and complete residue bounds.
-/

namespace AlmostPerfectNumbers

private theorem unitary_dvd_of_support {M d e : ℕ} (hd : d ∈ M.divisors)
    (he : e ∈ M.divisors) (hc : e.Coprime (M / e)) (hs : d.primeFactors = e.primeFactors) :
    d ∣ e := by
  have hem := Nat.dvd_of_mem_divisors he
  have hM := Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2
  have hq := Nat.div_pos (Nat.le_of_dvd hM hem) (Nat.pos_of_mem_divisors he)
  have hcop : d.Coprime (M / e) := by
    rw [← Nat.disjoint_primeFactors (Nat.pos_of_mem_divisors hd).ne' hq.ne', hs]
    exact hc.disjoint_primeFactors
  apply hcop.dvd_of_dvd_mul_right
  rw [Nat.mul_div_cancel' hem]
  exact Nat.dvd_of_mem_divisors hd

/-- A unitary divisor is determined by a subset of the distinct prime divisors. -/
public theorem unitary_count (M : ℕ) :
    (M.divisors.filter (fun d => d.Coprime (M / d))).card ≤ 2 ^ M.primeFactors.card := by
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn Nat.primeFactors
  · intro d hd
    obtain ⟨hdm, hM⟩ := Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hdm hM)
  · intro d hd e he h
    obtain ⟨hd', hdc⟩ := Finset.mem_filter.mp hd
    obtain ⟨he', hec⟩ := Finset.mem_filter.mp he
    exact Nat.dvd_antisymm (unitary_dvd_of_support hd' he' hec h)
      (unitary_dvd_of_support he' hd' hdc h.symm)

/-- The interval estimate with two choices per distinct prime. -/
public theorem residue_bound_sharp (M c B : ℕ) (ho : Odd M) (s : Finset ℕ)
    (hs : ∀ x ∈ s, x ≤ B ∧ 1 % M = (c*x^2) % M) :
    s.card ≤ 2 ^ M.primeFactors.card * (B / M + 1) :=
  (residue_bound_unitary M c B ho s hs).trans (Nat.mul_le_mul_right _ (unitary_count M))

/-- Bound for a complete set of residues, valid also for modulus one. -/
public theorem unit_roots (M c : ℕ) (ho : Odd M) :
    ((Finset.range M).filter (fun x => 1 % M = (c*x^2) % M)).card ≤ 2 ^ M.primeFactors.card := by
  have hM : 0 < M := by obtain ⟨m, rfl⟩ := ho; omega
  let s := (Finset.range M).filter (fun x => 1 % M = (c*x^2) % M)
  have hs (x : ℕ) (h : x ∈ s) : x ≤ M - 1 ∧ 1 % M = (c*x^2) % M := by
    obtain ⟨hx, hroot⟩ := Finset.mem_filter.mp h
    exact ⟨Nat.le_sub_one_of_lt (Finset.mem_range.mp hx), hroot⟩
  have h := residue_bound_sharp M c (M - 1) ho s hs
  rwa [Nat.div_eq_of_lt (Nat.sub_lt hM Nat.one_pos), zero_add, mul_one] at h

end AlmostPerfectNumbers
