module

public import Almost.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform subpower bounds

Taking a fixed integral power of the counts keeps the combinatorial estimates
over the naturals. Only the final choice of the exponent needs real powers.
-/

namespace AlmostPerfectNumbers
open Finset Filter

private def cost (k : ℕ) : ℕ := (k ^ k) ^ (2 ^ k)

/-- A prime at least `2 ^ k` pays no constant. For the others split the
exponent into quotient and remainder modulo `k`. -/
private theorem local_cost (k p t : ℕ) (hk : 0 < k) (hp : 2 ≤ p) :
    (t + 1) ^ k ≤ (if p < 2 ^ k then k ^ k else 1) * p ^ t := by
  split
  · have ht : t + 1 ≤ k * (t / k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.div_add_mod t k
      have := Nat.mod_lt t hk
      omega
    calc
      (t + 1) ^ k ≤ (k * 2 ^ (t / k)) ^ k :=
        Nat.pow_le_pow_left (ht.trans (Nat.mul_le_mul_left k Nat.lt_two_pow_self)) k
      _ = k ^ k * 2 ^ (t / k * k) := by rw [mul_pow, pow_mul]
      _ ≤ k ^ k * p ^ t := Nat.mul_le_mul_left _ <|
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self t k)).trans
          (Nat.pow_le_pow_left hp t)
  · rename_i h
    rw [one_mul]
    calc
      (t + 1) ^ k ≤ (2 ^ t) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = (2 ^ k) ^ t := by rw [← pow_mul, mul_comm t, pow_mul]
      _ ≤ p ^ t := Nat.pow_le_pow_left (le_of_not_gt h) _

/-- A constant independent of the integer whose divisors we count. -/
private theorem divisor_cost (k n : ℕ) (hk : 0 < k) :
    n.divisors.card ^ k ≤ cost k * n := by
  by_cases hn : n = 0
  · simp [hn, hk.ne']
  have hsize : (n.primeFactors.filter (· < 2 ^ k)).card ≤ 2 ^ k := by
    exact (card_le_card (show n.primeFactors.filter (· < 2 ^ k) ⊆ range (2 ^ k)
      from fun _ hp => mem_range.mpr (mem_filter.mp hp).2)).trans (card_range _).le
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2 ^ k then k ^ k else 1) * p ^ n.factorization p :=
      prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp =>
        local_cost k p _ hk (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (k ^ k) ^ (n.primeFactors.filter (· < 2 ^ k)).card * n := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn,
        ← prod_filter (· < 2 ^ k) (fun _ => k ^ k), prod_const]
    _ ≤ cost k * n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hsize)

/-- The product of prime powers with remainder exponents is a divisor of the radical
raised to `k`. This avoids estimating an Euler product. -/
private theorem split_supported (k e : ℕ) (hk : 0 < k) (he : 0 < e) :
    ∃ a b : ℕ, 0 < a ∧ a ^ k ≤ e ∧ b ∈ ((rad e) ^ k).divisors ∧ a ^ k * b = e := by
  let a := ∏ p ∈ e.primeFactors, p ^ (e.factorization p / k)
  let b := ∏ p ∈ e.primeFactors, p ^ (e.factorization p % k)
  have heq : a ^ k * b = e := by
    unfold a b
    rw [← Finset.prod_pow, ← prod_mul_distrib]
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization he.ne').symm
    apply prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add, mul_comm _ k, Nat.div_add_mod]
  have ha : 0 < a := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hr : 0 < rad e := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  refine ⟨a, b, ha, Nat.le_of_dvd he ⟨b, heq.symm⟩, Nat.mem_divisors.mpr
    ⟨?_, (pow_pos hr _).ne'⟩, heq⟩
  unfold rad
  rw [← Finset.prod_pow]
  exact prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow _ (Nat.mod_lt _ hk).le

/-- Count positive bases of powers by the largest permissible base. -/
private theorem roots_card (k X : ℕ) (hk : 0 < k) :
    ((Icc 1 X).filter (fun a => a ^ k ≤ X)).card ^ k ≤ X := by
  let t := (Icc 1 X).filter (fun a => a ^ k ≤ X)
  change t.card ^ k ≤ X
  by_cases ht : t.Nonempty
  · have hsub : t ⊆ Icc 1 (t.max' ht) := fun _ ha =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1, le_max' _ _ ha⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact (Nat.pow_le_pow_left hcard k).trans (mem_filter.mp (t.max'_mem ht)).2
  · rw [not_nonempty_iff_eq_empty.mp ht, card_empty, zero_pow hk.ne']
    exact Nat.zero_le _

private theorem support_cost (k X r : ℕ) (hk : 0 < k) (hr : r ≤ X)
    (hc : cost (k * k) ≤ X)
    (s : Finset ℕ) (hs : ∀ e ∈ s, 0 < e ∧ e ≤ X ∧ rad e = r) :
    s.card ^ k ≤ X ^ 3 := by
  let t := (Icc 1 X).filter (fun a => a ^ k ≤ X)
  let u := (r ^ k).divisors
  have hsu : s.card ≤ t.card * u.card := by
    rw [← card_product]
    refine card_le_card_of_surjOn (fun ab : ℕ × ℕ => ab.1 ^ k * ab.2) ?_
    intro e he
    obtain ⟨hpos, hle, hrad⟩ := hs e he
    obtain ⟨a, b, ha, hae, hb, heq⟩ := split_supported k e hk hpos
    rw [hrad] at hb
    have hak := hae.trans hle
    exact ⟨(a, b), mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, (Nat.le_self_pow hk.ne' a).trans hak⟩, hak⟩, hb⟩, heq⟩
  have hu : u.card ^ k ≤ X ^ 2 := by
    apply le_of_pow_le_pow_left₀ hk.ne' (Nat.zero_le _)
    calc
      (u.card ^ k) ^ k = u.card ^ (k * k) := (pow_mul _ _ _).symm
      _ ≤ cost (k * k) * r ^ k := divisor_cost _ _ (Nat.mul_pos hk hk)
      _ ≤ X ^ k * X ^ k :=
        Nat.mul_le_mul (hc.trans (Nat.le_self_pow hk.ne' X)) (Nat.pow_le_pow_left hr _)
      _ = (X ^ 2) ^ k := by rw [sq, mul_pow]
  calc
    s.card ^ k ≤ (t.card * u.card) ^ k := Nat.pow_le_pow_left hsu _
    _ = t.card ^ k * u.card ^ k := mul_pow _ _ _
    _ ≤ X * X ^ 2 := Nat.mul_le_mul (roots_card _ _ hk) hu
    _ = X ^ 3 := (pow_succ' X 2).symm

/-- The same subpower envelope controls both the divisor counts up to the
square of the cutoff and every fiber of the radical up to the cutoff. -/
public theorem support_bounds (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) ≤ (X : ℝ) ^ δ ∧
      (∀ m : ℕ, m ≤ X ^ 2 → m.divisors.card ≤ D) ∧
      (∀ r : ℕ, r ≤ X → ∀ s : Finset ℕ, (∀ e ∈ s, 0 < e ∧ e ≤ X ∧ rad e = r) →
        s.card ≤ D) := by
  obtain ⟨k, hkδ⟩ := exists_nat_gt (3 / δ)
  have hexp : 3 < δ * (k : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp hkδ
  have hk : 0 < k := by
    by_contra! h
    norm_num [Nat.eq_zero_of_le_zero h] at hexp
  filter_upwards [eventually_ge_atTop (cost k), eventually_ge_atTop (cost (k * k)),
    eventually_ge_atTop 1] with X hc hcc hX
  have hxr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hbound (z : ℕ) (hz : z ^ k ≤ X ^ 3) : z ≤ ⌊(X : ℝ) ^ δ⌋₊ := by
    apply Nat.le_floor
    apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity)]
    calc
      (z : ℝ) ^ k ≤ (X : ℝ) ^ 3 := by exact_mod_cast hz
      _ = (X : ℝ) ^ (3 : ℝ) := by norm_cast
      _ ≤ (X : ℝ) ^ (δ * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hxr hexp.le
  refine ⟨⌊(X : ℝ) ^ δ⌋₊, hbound 1 (by simpa using Nat.pow_le_pow_left hX 3),
    Nat.floor_le (by positivity), ?_, ?_⟩
  · intro m hm
    apply hbound
    calc
      _ ≤ cost k * m := divisor_cost k m hk
      _ ≤ X * X ^ 2 := Nat.mul_le_mul hc hm
      _ = X ^ 3 := (pow_succ' X 2).symm
  · intro r hr s hs
    exact hbound _ (support_cost k X r hk hr hcc s hs)

end AlmostPerfectNumbers
