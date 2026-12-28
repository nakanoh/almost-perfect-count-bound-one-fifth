module

public import Almost.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Max

/-!
# Selecting full prime powers

We process primes from largest to smallest. The invariant remembers the last
prime skipped, together with the primes already selected when it was skipped.
The factor 2 is always included, even when this doubles the budget.
-/

namespace AlmostPerfectNumbers

open Finset

/-- The budget before visiting 2 is `T`. Each skipped prime replaces the
previous witness. Smaller primes selected later preserve that witness. -/
private theorem greedy (T : ℕ) (hT : 1 ≤ T) (s : Finset ℕ) (hs : ∀ q ∈ s, 2 ≤ q) :
    ∃ b : Finset ℕ, b ⊆ s ∧ (∏ q ∈ b, q) ≤ 2 * T ∧
      ((∀ q ∈ s, 2 < q) → (∏ q ∈ b, q) ≤ T) ∧
      (b = s ∨ ∃ (p : ℕ) (w : Finset ℕ),
        p ∈ s ∧ p ∉ b ∧ 2 < p ∧ (∀ q ∈ s, q < p → q ∈ b) ∧
        w ⊆ b ∧ (∀ q ∈ w, p < q) ∧ T < p * ∏ q ∈ w, q) := by
  induction s using Finset.induction_on_min with
  | empty =>
    refine ⟨∅, Subset.rfl, ?_, ?_, Or.inl rfl⟩
    · rw [prod_empty]
      omega
    · rw [prod_empty]
      exact fun _ => hT
  | insert x s hx ih =>
    have hx2 := hs x (mem_insert_self x s)
    obtain ⟨b, hb, _, hcost, hcase⟩ := ih fun q hq => hs q (mem_insert_of_mem hq)
    have hsmall := hcost fun q hq => lt_of_le_of_lt hx2 (hx q hq)
    by_cases htake : x = 2 ∨ x * (∏ q ∈ b, q) ≤ T
    · have hxb : x ∉ b := fun h => lt_irrefl x (hx x (hb h))
      refine ⟨insert x b, insert_subset_insert x hb, ?_, ?_, ?_⟩
      · rw [prod_insert hxb]
        rcases htake with rfl | ht
        · exact Nat.mul_le_mul_left 2 hsmall
        · omega
      · intro hodd
        rw [prod_insert hxb]
        exact htake.resolve_left (ne_of_gt (hodd x (mem_insert_self x s)))
      · rcases hcase with h | ⟨p, w, hp, hpb, hp2, hlow, hw, hhigh, hskip⟩
        · exact Or.inl (congrArg (insert x) h)
        · refine Or.inr ⟨p, w, mem_insert_of_mem hp, ?_, hp2, ?_, ?_, hhigh, hskip⟩
          · exact fun h => (mem_insert.mp h).elim (ne_of_gt (hx p hp)) hpb
          · intro q hq hqp
            rcases mem_insert.mp hq with rfl | hq
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (hlow q hq hqp)
          · exact fun q hq => mem_insert_of_mem (hw hq)
    · have hx3 : 2 < x := lt_of_le_of_ne hx2 (Ne.symm fun h => htake (.inl h))
      refine ⟨b, fun q hq => mem_insert_of_mem (hb hq), by omega, fun _ => hsmall,
        Or.inr ⟨x, b, mem_insert_self x s, fun h => lt_irrefl x (hx x (hb h)), hx3,
          ?_, Subset.rfl, fun q hq => hx q (hb hq), lt_of_not_ge (fun h => htake (.inr h))⟩⟩
      intro q hq hqx
      rcases mem_insert.mp hq with rfl | hq
      · exact absurd hqx (lt_irrefl _)
      · exact absurd hqx (not_lt_of_ge (hx q hq).le)

private def part (a : ℕ) (s : Finset ℕ) := ∏ q ∈ s, q ^ a.factorization q

private theorem part_ne {a : ℕ} {s : Finset ℕ} (hs : s ⊆ a.primeFactors) :
    part a s ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs hq)).ne_zero

private theorem part_factors {a : ℕ} {s : Finset ℕ} (hs : s ⊆ a.primeFactors) :
    (part a s).primeFactors = s := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (part_ne hs)]
  constructor
  · rintro ⟨hp, hd⟩
    obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have heq := (Nat.prime_of_mem_primeFactors (hs hq)).dvd_iff_eq hp.ne_one
    rwa [← heq.mp (hp.dvd_of_dvd_pow hdq)]
  · intro hp
    obtain ⟨hp', hd, ha⟩ := Nat.mem_primeFactors.mp (hs hp)
    refine ⟨hp', dvd_trans (dvd_pow_self p (hp'.factorization_pos_of_dvd ha hd).ne') ?_⟩
    exact dvd_prod_of_mem (fun q => q ^ a.factorization q) hp

private theorem split_parts {a : ℕ} (ha : 0 < a) {s : Finset ℕ} (hs : s ⊆ a.primeFactors) :
    a = part a s * part a (a.primeFactors \ s) ∧
    (part a s).Coprime (part a (a.primeFactors \ s)) := by
  constructor
  · unfold part
    rw [mul_comm, prod_sdiff hs]
    exact Nat.prod_primeFactors_pow_factorization ha.ne'
  · have ht : a.primeFactors \ s ⊆ a.primeFactors := sdiff_subset
    rw [← Nat.disjoint_primeFactors (part_ne hs) (part_ne ht), part_factors hs, part_factors ht]
    exact disjoint_left.mpr fun _ hx h => (mem_sdiff.mp h).2 hx

private theorem part_lower_bound {a : ℕ} {s w b : Finset ℕ} (hb : b ⊆ a.primeFactors)
    (hw : w ⊆ b) (hs : s ⊆ b) (hd : Disjoint w s) :
    (∏ q ∈ w, q) * part a s ≤ part a b := by
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero (part_ne hb))
  have hm : (∏ q ∈ w, q) ∣ part a w := by
    have h := Nat.prod_primeFactors_dvd (part a w)
    rwa [part_factors (hw.trans hb)] at h
  apply dvd_trans (mul_dvd_mul_right hm (part a s))
  unfold part
  rw [← prod_union hd]
  exact prod_dvd_prod_of_subset _ _ _ (union_subset hw hs)

private theorem odd_part {a : ℕ} {s : Finset ℕ} (hs : s ⊆ a.primeFactors) (h2 : 2 ∉ s) :
    Odd (part a s) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, part_ne hs⟩
  rw [part_factors hs] at hmem
  exact h2 hmem

/-- Split the square root into coprime parts. If some prime was skipped,
`u` is the entire part below the smallest skipped prime `p`, and `R` is the
product of selected primes larger than `p`. -/
public theorem select_parts (a T : ℕ) (ha : 0 < a) (hT : 1 ≤ T) :
    ∃ e f : ℕ, a = e*f ∧ e.Coprime f ∧ Odd f ∧ rad e ≤ 2*T ∧
      (f = 1 ∨ ∃ p u v R : ℕ, p.Prime ∧ 2 < p ∧ a = u*v ∧ u.Coprime v ∧ Odd v ∧ p ∣ v ∧
        (∀ q : ℕ, q.Prime → q ∣ v → p ≤ q) ∧ T < p*R ∧ (R = 1 ∨ p < R) ∧ R*u ≤ e ∧
        (v = p → e = u)) := by
  obtain ⟨b, hb, hcost, _, hcase⟩ := greedy T hT a.primeFactors
    (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)
  obtain ⟨hef, hcop⟩ := split_parts ha hb
  have hd : a.primeFactors \ b ⊆ a.primeFactors := sdiff_subset
  refine ⟨_, _, hef, hcop, odd_part hd ?_, ?_, ?_⟩
  · intro h
    obtain ⟨h2, hnot⟩ := mem_sdiff.mp h
    apply hnot
    rcases hcase with h | ⟨p, _, _, _, hp2, hlow, _⟩
    · rwa [h]
    · exact hlow 2 h2 hp2
  · rwa [rad, part_factors hb]
  rcases hcase with rfl | ⟨p, w, hp, hpb, hp2, hlow, hw, hhigh, hskip⟩
  · left
    simp [part]
  let s := a.primeFactors.filter (· < p)
  have hs : s ⊆ a.primeFactors := filter_subset _ _
  have hsb : s ⊆ b := by
    intro q hq
    obtain ⟨hq', hlt⟩ := mem_filter.mp hq
    exact hlow q hq' hlt
  have hdis : Disjoint w s := disjoint_left.mpr fun q hq h =>
    (hhigh q hq).not_ge (mem_filter.mp h).2.le
  have ht : a.primeFactors \ s ⊆ a.primeFactors := sdiff_subset
  obtain ⟨huv, hcuv⟩ := split_parts ha hs
  have hpd : p ∣ part a (a.primeFactors \ s) := by
    apply Nat.dvd_of_mem_primeFactors
    rw [part_factors ht]
    exact mem_sdiff.mpr ⟨hp, fun h => lt_irrefl p (mem_filter.mp h).2⟩
  have hRpos : 0 < ∏ q ∈ w, q := by
    exact Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr
      fun _ hq => (Nat.prime_of_mem_primeFactors (hb (hw hq))).ne_zero)
  have hbound := part_lower_bound hb hw hsb hdis
  refine Or.inr ⟨p, _, _, _, Nat.prime_of_mem_primeFactors hp, hp2, huv, hcuv, odd_part ht ?_,
    hpd, ?_, hskip, ?_, hbound, ?_⟩
  · intro h
    obtain ⟨h2, hnot⟩ := mem_sdiff.mp h
    exact hnot (mem_filter.mpr ⟨h2, hp2⟩)
  · intro q hq hqv
    have h := Nat.mem_primeFactors.mpr ⟨hq, hqv, part_ne ht⟩
    rw [part_factors ht] at h
    obtain ⟨hq', hnot⟩ := mem_sdiff.mp h
    exact le_of_not_gt fun hlt => hnot (mem_filter.mpr ⟨hq', hlt⟩)
  · rcases w.eq_empty_or_nonempty with he | ⟨q, hq⟩
    · left
      rw [he, prod_empty]
    · right
      exact lt_of_lt_of_le (hhigh q hq) (Nat.le_of_dvd hRpos (dvd_prod_of_mem (fun q => q) hq))
  · intro hvp
    have hpf : p ∣ part a (a.primeFactors \ b) := by
      apply Nat.dvd_of_mem_primeFactors
      rw [part_factors hd]
      exact mem_sdiff.mpr ⟨hp, hpb⟩
    apply Nat.le_antisymm
    · apply Nat.le_of_mul_le_mul_right _ (Nat.prime_of_mem_primeFactors hp).pos
      rw [← hvp, ← huv, hvp]
      exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero (part_ne hd)) hpf)).trans
        (le_of_eq hef.symm)
    · exact (Nat.le_mul_of_pos_left _ hRpos).trans hbound

end AlmostPerfectNumbers
