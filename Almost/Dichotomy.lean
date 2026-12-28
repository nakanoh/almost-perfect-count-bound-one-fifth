module

public import Almost.Select
public import Almost.Defect

/-!
# The size dichotomy

For an upper bound of `N^20` on the original number, the target exponent
corresponds to `N^4`. The greedy selection uses a budget inflated by the
uniform divisor bound `D`. Its selected part reaches `N^3` unless the
remaining part is trivial or a single prime.
-/

namespace AlmostPerfectNumbers

private theorem sq_le_of_two_factors {p v : ℕ} (hv : 0 < v)
    (hdv : p ∣ v) (hmin : ∀ q : ℕ, q.Prime → q ∣ v → p ≤ q) (hne : v ≠ p) :
    p^2 ≤ v := by
  obtain ⟨m, rfl⟩ := hdv
  have hm : m ≠ 1 := fun h => hne (by rw [h, mul_one])
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm
  rw [sq]
  exact Nat.mul_le_mul_left p ((hmin q hq (dvd_mul_of_dvd_right hqm p)).trans
    (Nat.le_of_dvd (Nat.pos_of_mul_pos_left hv) hqm))

/-- A skipped prime forces the selected part to be large, unless the
entire upper factor is that prime. -/
public theorem dichotomy {d u v e p R D N : ℕ} (hd : d = 1 ∨ d = 2) (hu : 0 < u)
    (hv : 0 < v) (hD : 1 ≤ D) (hN : 1 ≤ N) (hx : d*(u*v)^2 ≤ N^20)
    (hp : p.Prime) (hdv : p ∣ v) (hmin : ∀ q : ℕ, q.Prime → q ∣ v → p ≤ q)
    (hskip : 8*D*N^4 < p*R) (hR : R = 1 ∨ p < R) (he : R*u ≤ e)
    (hbound : p ≤ 4 * D * (d * u^2)) : N^3 ≤ e ∨ v = p := by
  have hbudget : N^4 ≤ 8*D*N^4 := Nat.le_mul_of_pos_left _ (by omega)
  rcases hR with rfl | hR
  · right
    rw [mul_one] at hskip
    by_contra hne
    have hsq := sq_le_of_two_factors hv hdv hmin hne
    have hY : N^4 < d * u^2 := by
      apply Nat.lt_of_mul_lt_mul_left (a := 4 * D)
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 4 * D ≤ 8 * D by omega))
        (lt_of_lt_of_le hskip hbound)
    have hsize : N^4 ≤ p := hbudget.trans hskip.le
    have hlarge : N^20 < d * (u*v)^2 := by
      calc
        N^20 = N^4 * ((N^4)^2)^2 := by ring
        _ < (d * u^2) * ((N^4)^2)^2 :=
          Nat.mul_lt_mul_of_pos_right hY (by positivity)
        _ ≤ (d * u^2) * v^2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.pow_le_pow_left hsize 2).trans hsq) 2)
        _ = d * (u*v)^2 := by ring
    exact hlarge.not_ge hx
  · left
    have hRN : N^2 ≤ R := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      calc
        (N^2)^2 = N^4 := by ring
        _ ≤ p*R := hbudget.trans hskip.le
        _ ≤ R^2 := by
          rw [sq]
          exact (Nat.mul_lt_mul_of_pos_right hR (hp.pos.trans hR)).le
    have hdu : d * u^2 ≤ 2 * u^2 := by
      rcases hd with h | h
      · exact (Nat.mul_lt_mul_of_pos_right (show d < 2 by omega) (Nat.pow_pos hu)).le
      · rw [h]
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8 * D by omega)
    calc
      8 * D * (N^3)^2 = 8*D*N^4 * N^2 := by ring
      _ ≤ (p*R)*R := Nat.mul_le_mul hskip.le hRN
      _ ≤ (4 * D * (2 * u^2) * R) * R :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (hbound.trans (Nat.mul_le_mul_left _ hdu)))
      _ = 8 * D * (R*u)^2 := by ring
      _ ≤ 8 * D * e^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)

/-- Full decomposition used by the counting argument, including the case
when no prime is skipped. -/
public theorem split_ap {d a D N X : ℕ} (hd : d = 1 ∨ d = 2) (ha : 0 < a)
    (hD : 1 ≤ D) (hN : 1 ≤ N) (hx : d*a^2 ≤ X) (hX : X ≤ N^20)
    (hdiv : ∀ m : ℕ, m ≤ X^2 → m.divisors.card ≤ D) (hap : AlmostPerfect (d*a^2)) :
    ∃ e f : ℕ, a = e*f ∧ e.Coprime f ∧ Odd f ∧ rad e ≤ 2*(8*D*N^4) ∧
      (N^3 ≤ e ∨ f = 1 ∨ f.Prime) := by
  obtain ⟨e, f, hef, hcop, hodd, hrad, hcase⟩ :=
    select_parts a (8*D*N^4) ha (show 0 < 8*D*N^4 by positivity)
  refine ⟨e, f, hef, hcop, hodd, hrad, ?_⟩
  rcases hcase with htriv |
    ⟨p, u, v, R, hp, _, huv, hc, ho, hdv, hmin, hskip, hR, he, hlast⟩
  · exact .inr (.inl htriv)
  rw [huv] at ha hx hap
  have hu := Nat.pos_of_mul_pos_right ha
  have hv := Nat.pos_of_mul_pos_left ha
  have hbound := prime_bound hd hu hv hc ho hp hdv hmin hx hdiv hap
  rcases dichotomy hd hu hv hD hN (hx.trans hX) hp hdv hmin hskip hR he hbound with
    hlarge | hvp
  · exact .inl hlarge
  · rw [hlast hvp] at hef
    have hfv := Nat.mul_left_cancel hu (hef.symm.trans huv)
    rw [hfv, hvp]
    exact .inr (.inr hp)

end AlmostPerfectNumbers
