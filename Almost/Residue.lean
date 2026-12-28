module

public import Almost.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod

/-!
# Counting square roots of a unit in an interval

Fix one solution `z`. Each solution `x` determines a divisor `d = gcd M (x + z)`.
Then `x` is congruent to `z` modulo `M / d` and to its negative modulo `d`.
These two factors are coprime since their common divisors divide both `2z`
and the odd modulus, and `z` is a unit. Thus the divisor identifies the
residue class. The proof also works for modulus one.
-/

namespace AlmostPerfectNumbers

private theorem root_complement {M c z x : ℕ} (hM : 0 < M)
    (hz : c * z ^ 2 ≡ 1 [MOD M]) (hx : c * x ^ 2 ≡ 1 [MOD M]) :
    x ≡ z [MOD M / M.gcd (x + z)] := by
  have hc := Nat.coprime_of_mul_modEq_one _ hz
  have hs : x ^ 2 ≡ z ^ 2 [MOD M] :=
    Nat.ModEq.cancel_left_of_coprime hc.symm (hx.trans hz.symm)
  apply Nat.ModEq.cancel_left_div_gcd hM
  rw [add_mul, add_mul, mul_comm z x, add_comm (x * z) (z * z)]
  simpa only [pow_two] using hs.add_right (x * z)

private theorem root_split {M c z x : ℕ} (ho : Odd M)
    (hz : c * z ^ 2 ≡ 1 [MOD M]) (hx : c * x ^ 2 ≡ 1 [MOD M]) :
    (M.gcd (x + z)).Coprime (M / M.gcd (x + z)) := by
  have hM : 0 < M := by obtain ⟨m, rfl⟩ := ho; omega
  have hu : z.Coprime M := by
    apply Nat.coprime_of_mul_modEq_one (c * z)
    rwa [mul_left_comm, ← pow_two]
  let d := M.gcd (x + z)
  let g := d.gcd (M / d)
  have hgM : g ∣ M := (Nat.gcd_dvd_left d _).trans (Nat.gcd_dvd_left _ _)
  have hgplus : g ∣ x + z := (Nat.gcd_dvd_left d _).trans (Nat.gcd_dvd_right _ _)
  have hxz : x ≡ z [MOD g] :=
    (root_complement hM hz hx).of_dvd (Nat.gcd_dvd_right _ _)
  have hgtwo : g ∣ 2 * z := by
    rw [two_mul]
    exact ((hxz.add_right z).dvd_iff dvd_rfl).mp hgplus
  exact ((ho.coprime_two_left.mul_left hu).symm.of_dvd_left hgM).eq_one_of_dvd hgtwo

/-- Bound the number of roots of `c x² ≡ 1` up to `B` using a unitary divisor and a quotient. -/
public theorem residue_bound_unitary (M c B : ℕ) (ho : Odd M) (s : Finset ℕ)
    (hs : ∀ x ∈ s, x ≤ B ∧ 1 % M = (c * x ^ 2) % M) :
    s.card ≤ (M.divisors.filter (fun d => d.Coprime (M / d))).card * (B / M + 1) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact Nat.zero_le _
  have hM : 0 < M := by obtain ⟨m, rfl⟩ := ho; omega
  have root (x : ℕ) (h : x ∈ s) : c * x ^ 2 ≡ 1 [MOD M] := (hs x h).2.symm
  let code := fun x => (M.gcd (x + z), x / M)
  let t := (M.divisors.filter (fun d => d.Coprime (M / d))) ×ˢ Finset.range (B / M + 1)
  calc
    _ ≤ t.card := by
      apply Finset.card_le_card_of_injOn code
      · intro x hx
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hM.ne'⟩,
             root_split ho (root z hz) (root x hx)⟩,
           Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs x hx).1))⟩
      · intro x hx y hy h
        have hd : M.gcd (x + z) = M.gcd (y + z) := congrArg Prod.fst h
        apply Nat.ext_div_modEq (n := M) (congrArg Prod.snd h)
        have h₁ : x ≡ y [MOD M.gcd (x + z)] := by
          apply Nat.ModEq.add_right_cancel' z
          have hdy : M.gcd (x + z) ∣ y + z := hd ▸ Nat.gcd_dvd_right _ _
          exact (Nat.gcd_dvd_right M (x + z)).modEq_zero_nat.trans hdy.zero_modEq_nat
        have h₂ : x ≡ y [MOD M / M.gcd (x + z)] := by
          apply (root_complement hM (root z hz) (root x hx)).trans
          rw [hd]
          exact (root_complement hM (root z hz) (root y hy)).symm
        have hxy := (Nat.modEq_and_modEq_iff_modEq_mul
          (root_split ho (root z hz) (root x hx))).mp ⟨h₁, h₂⟩
        rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hxy
    _ = _ := by rw [Finset.card_product, Finset.card_range]

/-- Bound the number of roots of `c x² ≡ 1` up to `B` using a divisor and a quotient. -/
public theorem residue_bound (M c B : ℕ) (ho : Odd M) (s : Finset ℕ)
    (hs : ∀ x ∈ s, x ≤ B ∧ 1 % M = (c * x ^ 2) % M) :
    s.card ≤ M.divisors.card * (B / M + 1) := by
  exact (residue_bound_unitary M c B ho s hs).trans
    (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))

end AlmostPerfectNumbers
