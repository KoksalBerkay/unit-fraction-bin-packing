import UnitFraction.Arithmetic
import Mathlib.Data.Nat.Choose.Factorization

/-! A quadratic range contains enough ordinary primes; no progression theorem. -/

namespace UnitFraction
open scoped BigOperators

def smallPrimes (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter Nat.Prime

theorem smallPrimes_mem {m p : ℕ} : p ∈ smallPrimes m ↔ p ≤ m ∧ p.Prime := by
  simp [smallPrimes]

theorem square_lt_four_pow {t : ℕ} (ht : 0 < t) : 2 * t^2 < 4^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h0 : t = 0
    · subst t
      decide
    · have h1 : t + 1 ≤ 2 * t := by omega
      have h2 : (t + 1)^2 ≤ (2*t)^2 := Nat.pow_le_pow_left h1 2
      calc
        2 * (t+1)^2 ≤ 2 * (2*t)^2 := Nat.mul_le_mul_left 2 h2
        _ = 4 * (2*t^2) := by ring
        _ < 4 * 4^t := Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide)
        _ = 4^(t+1) := by rw [pow_succ']

theorem prime_supply_square {t : ℕ} (ht : 0 < t) :
    t ≤ (smallPrimes (2 * t^2)).card := by
  classical
  let n := t^2
  let E := 2 * n
  let P := smallPrimes E
  have hn : 0 < n := by dsimp [n]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have prodP : (∏ p ∈ P, p^(Nat.centralBinom n).factorization p) = Nat.centralBinom n := by
    calc
      _ = ∏ p ∈ Finset.range (2*n+1), p^(Nat.centralBinom n).factorization p := by
        apply Finset.prod_subset
        · exact Finset.filter_subset _ _
        · intro p hp hout
          have hnp : ¬ p.Prime := by
            intro hpp
            exact hout (Finset.mem_filter.mpr ⟨hp, hpp⟩)
          rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
      _ = _ := Nat.prod_pow_factorization_centralBinom n
  have hb : Nat.centralBinom n ≤ E ^ P.card := by
    rw [← prodP, ← Finset.prod_const]
    apply Finset.prod_le_prod
    intro p _
    exact Nat.pow_factorization_choose_le hE
  have lower : 4 ^ n ≤ E * Nat.centralBinom n := Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
  change t ≤ P.card
  by_cases hsmall : t ≤ P.card
  · exact hsmall
  exfalso
  have hs : P.card + 1 ≤ t := by omega
  have hel : E < 4^t := square_lt_four_pow ht
  have hle : E ^ (P.card+1) ≤ E^t := Nat.pow_le_pow_right hE hs
  have hlt : E^t < (4^t)^t := Nat.pow_lt_pow_left hel ht.ne'
  have hbad : 4^n < 4^n := calc
    4^n ≤ E * Nat.centralBinom n := lower
    _ ≤ E * E^P.card := Nat.mul_le_mul_left E hb
    _ = E^(P.card+1) := (pow_succ' _ _).symm
    _ ≤ E^t := hle
    _ < (4^t)^t := hlt
    _ = 4^n := by rw [← pow_mul]; simp [n,pow_two]
  exact (lt_irrefl _ hbad)

theorem many_primes_above (H k : ℕ) :
    k ≤ ((smallPrimes (2 * (H+k+1)^2)).filter fun p ↦ H < p).card := by
  classical
  let t := H+k+1
  let P := smallPrimes (2*t^2)
  have ht : 0 < t := by dsimp [t]; omega
  have hcard : t ≤ P.card := prime_supply_square ht
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun p ↦ H < p)
  have hsmall : (P.filter fun p ↦ ¬ H < p).card ≤ H+1 := by
    have hsub : P.filter (fun p ↦ ¬ H < p) ⊆ Finset.range (H+1) := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by omega)
    simpa using Finset.card_le_card hsub
  change k ≤ (P.filter fun p ↦ H < p).card
  dsimp [t] at hcard
  omega

/-- An explicit finite set with exactly the requested number of primes in
    the quadratic search range. -/
theorem choose_primes (H k : ℕ) :
    ∃ t : Finset ℕ, t.card = k ∧ ∀ p ∈ t, H < p ∧ p ≤ 2*(H+k+1)^2 ∧ p.Prime := by
  classical
  obtain ⟨t, _, ht, hcard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.empty_subset _)
      (show (∅ : Finset ℕ).card ≤ k by simp) (many_primes_above H k)
  refine ⟨t, hcard, fun p hp ↦ ?_⟩
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (ht hp)
  exact ⟨h2, (smallPrimes_mem.mp h1).1, (smallPrimes_mem.mp h1).2⟩

end UnitFraction
