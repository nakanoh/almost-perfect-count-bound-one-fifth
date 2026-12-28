module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Almost perfect integers and the one-fifth upper exponent

This independent specification imports only Mathlib. The definition of
AlmostPerfect matches the pinned Formal Conjectures question.
-/

namespace AlmostPerfectNumbers
open Filter Finset
open scoped ArithmeticFunction.sigma Classical

@[expose] public def AlmostPerfect (n : ℕ) : Prop :=
  1 + σ 1 n = 2 * n

@[expose] public noncomputable def count (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter AlmostPerfect).card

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

@[expose] public def lastCount (k i : ℕ) : ℕ :=
  [3,5,7,11,13,17,19,23].countP fun p =>
    decide (value k i * p^2 ≤ 200000 ∧ (2*i+1)%p ≠ 0)

@[expose] public def stats (S : ℕ → ℕ → ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (rows.length, (modRows S).length,
    ((modRows S).map fun ki =>
      let M := S ki.1 ki.2
      roots (value ki.1 ki.2) M M).sum,
    (rows.map fun ki => lastCount ki.1 ki.2).sum)

end Audit

public theorem count_one_fifth (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (count X : ℝ) ≤ (X : ℝ) ^ (1/5 + ε) := by
  sorry

public theorem count_one_fifth_real (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, (count ⌊X⌋₊ : ℝ) ≤ X ^ (1/5 + ε) := by
  sorry

public theorem count_lt_quarter :
    ∀ᶠ X : ℝ in atTop, (count ⌊X⌋₊ : ℝ) < X ^ (1/4 : ℝ) := by
  sorry

public theorem ap_odd_part {n : ℕ} (h : AlmostPerfect n) :
    ∃ k a : ℕ, Odd a ∧ 0 < a ∧ n = 2 ^ k * a ^ 2 := by
  sorry

public theorem ap_pow_two (k : ℕ) : AlmostPerfect (2 ^ k) := by
  sorry

public theorem ap_finite_list (n : ℕ) : (n ≤ 200000 ∧ AlmostPerfect n) ↔
    n ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192,
      16384, 32768, 65536, 131072] : List ℕ) := by
  sorry

public theorem sigma_odd_part (k u : ℕ) (hu : Odd u) :
    σ 1 (2^k * u^2) = (2*2^k - 1) * σ 1 (u^2) ∧ Odd (σ 1 (2^k * u^2)) := by
  sorry

public theorem last_prime_identity (Y p : ℕ) (hp : p.Prime) (hc : Y.Coprime p) :
    2 * (Y : ℤ) * p^2 - 1 - ↑(σ 1 (Y*p^2)) =
      (2 * (Y : ℤ) - ↑(σ 1 Y))*p^2 - ↑(σ 1 Y)*p - (↑(σ 1 Y) + 1) := by
  sorry

public theorem unit_roots (M c : ℕ) (ho : Odd M) :
    ((Finset.range M).filter (fun x => 1 % M = (c*x^2) % M)).card ≤ 2 ^ M.primeFactors.card := by
  sorry

public theorem exponent_identities :
    5 * (1/5 : ℚ) = 1 ∧ 3 * (1/5 : ℚ) / 4 = 3/20 ∧
    (1/2 : ℚ) - 2 * (3/20) = 1/5 ∧ (1/5 : ℚ) < 1/4 ∧ (1 : ℚ) - 3/2 = -1/2 := by
  sorry

public theorem audit_statistics :
    Audit.stats (fun k i => σ 1 (Audit.value k i)) = (334, 72, 195, 581) := by
  sorry

end AlmostPerfectNumbers
