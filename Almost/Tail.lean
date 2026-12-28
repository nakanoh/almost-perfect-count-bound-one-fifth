module
public import Almost.Basic

namespace AlmostPerfectNumbers
open Finset

private theorem telescope_step (N e : ℕ) (he : 0 < e) :
    N / e ^ 3 + 2 * N / (e + 1) ^ 2 ≤ 2 * N / e ^ 2 := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < e * (e + 1)^2 by positivity)
  have hp : (e+1)^2 + 2 * e^3 ≤ 2 * e * (e+1)^2 := by
    nlinarith
  calc
    _ = N / e ^ 3 * e ^ 3 * (e+1)^2 +
        (2 * N / (e+1)^2 * (e+1)^2) * e ^ 3 := by ring
    _ ≤ N * (e+1)^2 + (2*N) * e^3 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
        (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
    _ = N * ((e+1)^2 + 2 * e^3) := by ring
    _ ≤ N * (2 * e * (e+1)^2) := Nat.mul_le_mul_left _ hp
    _ = _ := by ring

private theorem telescope_interval (N A b : ℕ) (hA : 0 < A) (hb : A ≤ b) :
    (∑ e ∈ Ico A b, N / e ^ 3) + 2 * N / b ^ 2 ≤ 2 * N / A ^ 2 := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h, add_assoc]
    exact (Nat.add_le_add_left (telescope_step N b (hA.trans_le h)) _).trans ih

public theorem cubic_tail (N A : ℕ) (hA : 0 < A) (s : Finset ℕ)
    (hs : ∀ e ∈ s, A ≤ e) : (∑ e ∈ s, N / e ^ 3) ≤ 2 * N / A ^ 2 := by
  let b := A + s.sup id + 1
  have hsub : s ⊆ Ico A b := by
    intro e he
    have hl : e ≤ s.sup id := le_sup (f := id) he
    exact mem_Ico.mpr ⟨hs _ he, by unfold b; omega⟩
  exact (sum_le_sum_of_subset hsub).trans ((Nat.le_add_right _ _).trans
    (telescope_interval N A b hA (by unfold b; omega)))

end AlmostPerfectNumbers
