module

public import Almost.Shape

/-!
# Kernel-checked finite certificate

For `n = 2^k a²` with `a` odd, write `S = σ₁(a²)`. Almost perfection
forces `S - 1 = 2 (S - a²) 2^k`. One remainder test therefore rules out
every exponent at once for each odd `a` between 3 and 447.
-/

namespace AlmostPerfectNumbers

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

private theorem ap_necessary {k a : ℕ} (ha : Odd a)
    (h : AlmostPerfect (2 ^ k * a ^ 2)) :
    2 * (σ 1 (a ^ 2) - a ^ 2) ∣ σ 1 (a ^ 2) - 1 := by
  have h2 := ap_pow_two k
  unfold AlmostPerfect at h h2
  rw [isMultiplicative_sigma.map_mul_of_coprime
    ((ha.coprime_two_left.pow_left k).pow_right 2)] at h
  have hs : 2 ^ k * 2 * σ 1 (a ^ 2) + 1 = 2 ^ k * 2 * a ^ 2 + σ 1 (a ^ 2) := by
    rw [mul_comm (2 ^ k) 2, ← h2, add_mul, one_mul, h2, mul_assoc 2 (2 ^ k)]
    omega
  refine ⟨2 ^ k, ?_⟩
  rw [mul_comm _ (2 ^ k), ← mul_assoc, Nat.mul_sub]
  omega

/- A failed split or exhausted fuel falls back to the defining function.
   Correctness thus holds for every input and every fuel value. -/
@[expose] public def geom (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => geom p n + p ^ n

private theorem geom_eq (p n : ℕ) :
    geom p n = ∑ i ∈ Finset.range n, p ^ i := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [geom, ih, Finset.sum_range_succ]

@[expose] public def expo (n p : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if n % p ^ (e + 1) = 0 then e + 1 else expo n p e
@[expose] public def sqSigma : ℕ → ℕ → ℕ
  | 0, n => σ 1 (n ^ 2)
  | k + 1, n =>
    if n = 1 then 1 else
      let p := n.minFac
      let e := expo n p 5
      let d := p ^ e
      let m := n / d
      if d * m = n ∧ d.gcd m = 1 then geom p (e * 2 + 1) * sqSigma k m
      else σ 1 (n ^ 2)

public theorem sqSigma_eq (k n : ℕ) : sqSigma k n = σ 1 (n ^ 2) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [sqSigma]
    by_cases hn : n = 1
    · simp [hn, sigma_one]
    rw [ite_eq_right hn]
    let p := n.minFac
    let e := expo n p 5
    let d := p ^ e
    let m := n / d
    change (if d * m = n ∧ d.gcd m = 1 then geom p (e * 2 + 1) * sqSigma k m
      else σ 1 (n ^ 2)) = _
    split
    · next hf =>
        have hc : d.Coprime m := hf.2
        have hd : σ 1 (d ^ 2) = geom p (e * 2 + 1) := by
          rw [geom_eq, ← sigma_one_apply_prime_pow (Nat.minFac_prime hn), pow_mul]
        calc
          _ = σ 1 (d ^ 2) * σ 1 (m ^ 2) := by rw [hd, ih]
          _ = σ 1 ((d * m) ^ 2) := by
            rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
              ((hc.pow_left 2).pow_right 2)]
          _ = _ := by rw [hf.1]
    · rfl

private def check (i : ℕ) :=
  let a := 2 * i + 3
  let S := sqSigma 4 a
  decide ((S - 1) % (2 * (S - a^2)) ≠ 0)
private theorem verified : (List.range 223).all check = true := by decide +kernel

/-- Exact classification up to the cutoff in the certificate. -/
public theorem ap_finite {n : ℕ} (hn : n ≤ 200000) :
    AlmostPerfect n ↔ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · intro h
    obtain ⟨k, a, ho, _, rfl⟩ := ap_odd_part h
    by_cases ha : a = 1
    · exact ⟨k, by simp [ha]⟩
    have hu : a < 448 := by
      by_contra! hge
      have := (Nat.pow_le_pow_left hge 2).trans
        ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))).trans hn)
      exact (by decide : ¬(448 ^ 2 ≤ (200000 : ℕ))) this
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 223 ∧ a = 2 * i + 3 := by
      have := Nat.odd_iff.mp ho
      exact ⟨a / 2 - 1, by omega, by omega⟩
    have ht := List.all_eq_true.mp verified i (List.mem_range.mpr hi)
    simp only [check, sqSigma_eq, decide_eq_true_iff] at ht
    exact False.elim (ht (Nat.mod_eq_zero_of_dvd (ap_necessary ho h)))
  · rintro ⟨k, rfl⟩
    exact ap_pow_two k

/-- The eighteen values listed in the certificate, with both endpoints checked. -/
public theorem ap_finite_list (n : ℕ) : (n ≤ 200000 ∧ AlmostPerfect n) ↔
    n ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192,
      16384, 32768, 65536, 131072] : List ℕ) := by
  change _ ↔ n ∈ (List.range 18).map (fun k => (2 : ℕ) ^ k)
  rw [List.mem_map]
  constructor
  · rintro ⟨hn, h⟩
    obtain ⟨k, rfl⟩ := (ap_finite hn).mp h
    refine ⟨k, List.mem_range.mpr ?_, rfl⟩
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (hn.trans_lt (by decide : 200000 < (2 : ℕ) ^ 18))
  · rintro ⟨k, hk, rfl⟩
    have hle : k ≤ 17 := Nat.le_of_lt_succ (List.mem_range.mp hk)
    exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans (by decide), ap_pow_two k⟩

end AlmostPerfectNumbers
