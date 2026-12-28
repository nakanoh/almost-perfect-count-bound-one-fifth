module

public import Almost.Dichotomy
public import Almost.Fibers
public import Almost.Tail
public import Almost.Shape
public import Almost.Scale

/-!
# Counting the cover

For each of the two square coefficients, bound the union over selected
factors. Overlaps between different representations can only reduce the
count. All the finite estimates, including the tail sum, use natural numbers.
-/

namespace AlmostPerfectNumbers
open Finset Filter
open scoped Classical

/-- Count every positive solution through the inclusive cutoff. -/
@[expose] public noncomputable def count (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter AlmostPerfect).card

private def eligible (X d N e f : ℕ) : Prop :=
  0 < f ∧ d*(e*f)^2 ≤ X ∧ e.Coprime f ∧ Odd f ∧ AlmostPerfect (d*(e*f)^2) ∧
    (N^3 ≤ e ∨ f = 1 ∨ f.Prime)

private noncomputable def candidates (X d N e : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (eligible X d N e)

private noncomputable def values (X d N e : ℕ) : Finset ℕ :=
  (candidates X d N e).image (fun f => d*(e*f)^2)

private def large (X D N : ℕ) : Finset ℕ :=
  (Icc (N^3) X).filter (fun e => rad e ≤ 2*(8*D*N^4))

private noncomputable def cover (X D N d : ℕ) : Finset ℕ :=
  (range (N^3)).biUnion (values X d N) ∪ (large X D N).biUnion (values X d N)

/-- The support bound applies separately for each radical. -/
private theorem large_card {X D N : ℕ} (hN : 1 ≤ N)
    (hrad : ∀ r : ℕ, r ≤ X → ∀ s : Finset ℕ,
      (∀ e ∈ s, 0 < e ∧ e ≤ X ∧ rad e = r) → s.card ≤ D) :
    (large X D N).card ≤ 2*(8*D*N^4)*D := by
  let t := Icc 1 (min X (2*(8*D*N^4)))
  have bounds (e : ℕ) (he : e ∈ large X D N) : 0 < e ∧ e ≤ X := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp (mem_filter.mp he).1
    exact ⟨lt_of_lt_of_le (pow_pos hN _) hl, hu⟩
  have hmap (e : ℕ) (he : e ∈ large X D N) : rad e ∈ t := by
    obtain ⟨hp, hx⟩ := bounds e he
    have hr : rad e ∣ e := Nat.prod_primeFactors_dvd e
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hr hp,
      le_min ((Nat.le_of_dvd hp hr).trans hx) (mem_filter.mp he).2⟩
  have hper (r : ℕ) (hr : r ∈ t) :
      ((large X D N).filter (fun e => rad e = r)).card ≤ D := by
    apply hrad r ((mem_Icc.mp hr).2.trans (min_le_left _ _))
    intro e he
    obtain ⟨hs, heq⟩ := mem_filter.mp he
    exact ⟨(bounds e hs).1, (bounds e hs).2, heq⟩
  refine (card_le_mul_card_image_of_maps_to hmap D hper).trans ?_
  rw [mul_comm D, show t = Icc 1 (min X (2*(8*D*N^4))) from rfl, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.mul_le_mul_right _ (min_le_right _ _)

private theorem sum_small {X N d : ℕ} (hd : d = 1 ∨ d = 2) :
    ((range (N^3)).biUnion (values X d N)).card ≤ 2*N^3 := by
  refine card_biUnion_le.trans ?_
  have hs (e : ℕ) (he : e ∈ range (N^3)) : (values X d N e).card ≤ 2 := by
    refine card_image_le.trans (small_fiber (e := e) hd (candidates X d N e) ?_)
    intro f hf
    obtain ⟨_, _, hc, ho, ha, hsplit⟩ := (mem_filter.mp hf).2
    exact ⟨hc, ho, ha, hsplit.resolve_left (not_le_of_gt (mem_range.mp he))⟩
  refine (sum_le_card_nsmul _ _ _ hs).trans ?_
  rw [card_range, smul_eq_mul, mul_comm]

private theorem sum_large {X D N d : ℕ} (hd : d = 1 ∨ d = 2) (hN : 1 ≤ N)
    (hX : X ≤ N^20) (hdiv : ∀ m : ℕ, m ≤ X^2 → m.divisors.card ≤ D)
    (hrad : ∀ r : ℕ, r ≤ X → ∀ s : Finset ℕ,
      (∀ e ∈ s, 0 < e ∧ e ≤ X ∧ rad e = r) → s.card ≤ D) :
    ((large X D N).biUnion (values X d N)).card ≤ D*(2*(8*D*N^4)*D + 2*N^4) := by
  have hl (e : ℕ) (he : e ∈ large X D N) : N^3 ≤ e := (mem_Icc.mp (mem_filter.mp he).1).1
  have h3 := Nat.pow_pos (n := 3) hN
  have ht := cubic_tail (N^10) (N^3) h3 (large X D N) hl
  have heq : 2*N^10 / (N^3)^2 = 2*N^4 := by
    rw [show 2*N^10 = (N^3)^2 * (2*N^4) by ring, Nat.mul_div_right _ (pow_pos h3 _)]
  rw [heq] at ht
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ e ∈ large X D N, D * (N^10 / e^3 + 1) := by
      apply sum_le_sum
      intro e he
      refine card_image_le.trans (large_fiber hd (h3.trans_le (hl e he)) hX hdiv
        (candidates X d N e) ?_)
      intro f hf
      obtain ⟨hp, hx, hc, ho, ha, _⟩ := (mem_filter.mp hf).2
      exact ⟨hp, hx, hc, ho, ha⟩
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one, add_comm]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (large_card hN hrad) ht)

private theorem mem_cover {X D N d a : ℕ} (hd : d = 1 ∨ d = 2)
    (hN : 1 ≤ N) (hD : 1 ≤ D) (hX : X ≤ N^20)
    (hdiv : ∀ m : ℕ, m ≤ X^2 → m.divisors.card ≤ D)
    (ha : 0 < a) (hx : d*a^2 ≤ X) (hap : AlmostPerfect (d*a^2)) :
    d*a^2 ∈ cover X D N d := by
  obtain ⟨e, f, rfl, hc, ho, hr, hs⟩ := split_ap hd ha hD hN hx hX hdiv hap
  have he := Nat.pos_of_mul_pos_right ha
  have hf := Nat.pos_of_mul_pos_left ha
  have hd0 : 0 < d := by omega
  have hef : e*f ≤ X :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans ((Nat.le_mul_of_pos_left _ hd0).trans hx)
  have hval : d*(e*f)^2 ∈ values X d N e := by
    apply mem_image.mpr
    refine ⟨f, mem_filter.mpr ⟨mem_Icc.mpr ⟨hf, ?_⟩, hf, hx, hc, ho, hap, hs⟩, rfl⟩
    exact (Nat.le_mul_of_pos_left _ he).trans hef
  apply mem_union.mpr
  rcases lt_or_ge e (N^3) with hl | hl
  · exact Or.inl (mem_biUnion.mpr ⟨e, mem_range.mpr hl, hval⟩)
  · have hle := (Nat.le_mul_of_pos_right e hf).trans hef
    exact Or.inr (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hle⟩, hr⟩, hval⟩)

/-- Finite estimate before the choice of the subpower envelope. -/
public theorem count_finite_bound {X D N : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hX : X ≤ N^20) (hdiv : ∀ m : ℕ, m ≤ X^2 → m.divisors.card ≤ D)
    (hrad : ∀ r : ℕ, r ≤ X → ∀ s : Finset ℕ,
      (∀ e ∈ s, 0 < e ∧ e ≤ X ∧ rad e = r) → s.card ≤ D) :
    count X ≤ 2*(2*N^3 + D*(2*(8*D*N^4)*D + 2*N^4)) := by
  have hsub : (Icc 1 X).filter AlmostPerfect ⊆ cover X D N 1 ∪ cover X D N 2 := by
    intro n hn
    obtain ⟨hi, ha⟩ := mem_filter.mp hn
    obtain ⟨d, a, hd, hp, rfl⟩ := ap_shape ha
    have hm := mem_cover hd hN hD hX hdiv hp (mem_Icc.mp hi).2 ha
    rcases hd with rfl | rfl
    · exact mem_union_left _ hm
    · exact mem_union_right _ hm
  have hb (d : ℕ) (hd : d = 1 ∨ d = 2) :
      (cover X D N d).card ≤ 2*N^3 + D*(2*(8*D*N^4)*D + 2*N^4) :=
    (card_union_le _ _).trans (Nat.add_le_add (sum_small hd) (sum_large hd hN hX hdiv hrad))
  rw [two_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (hb 1 (Or.inl rfl)) (hb 2 (Or.inr rfl))))

/-- The asymptotic count with a natural cutoff, with no external hypotheses. -/
public theorem count_estimate (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (count X : ℝ) ≤ (X : ℝ) ^ (1/5 + ε) := by
  filter_upwards [scale_bounds ε hε] with X hs
  obtain ⟨N, D, hN, hD, hX, hdiv, hrad, hb⟩ := hs
  exact le_trans (Nat.cast_le.mpr (count_finite_bound hN hD hX hdiv hrad)) hb

end AlmostPerfectNumbers
