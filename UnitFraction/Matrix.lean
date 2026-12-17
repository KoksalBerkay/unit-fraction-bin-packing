import UnitFraction.Explicit

/-! The arithmetic stage of sparse prime encoding. It is not an axiom
    asserting that a SAT instance is feasible. -/

namespace UnitFraction
open scoped BigOperators

section Matrix

variable {I R : Type*} [Fintype I] [Fintype R]

def rowSelection (a : R → I → ℤ) (s : I → Bool) (r : R) : ℤ :=
  ∑ i, (bit (s i) : ℤ) * a r i

def tagCount (s : I → Bool) : ℕ :=
  ∑ i, bit (s i)

def rawWeight (a : R → I → ℤ) (p : R → ℕ) (i : I) : ℚ :=
  1 + ∑ r, (a r i : ℚ) / (p r : ℚ)

def rawSelection (a : R → I → ℤ) (p : R → ℕ) (s : I → Bool) : ℚ :=
  ∑ i, (bit (s i) : ℚ) * rawWeight a p i

def normalizedWeight (a : R → I → ℤ) (p : R → ℕ) (N : ℕ) (i : I) : ℚ :=
  rawWeight a p i / (3 * N)

theorem rawSelection_expand (a : R → I → ℤ) (p : R → ℕ) (s : I → Bool) :
    rawSelection a p s =
      (tagCount s : ℚ) + ∑ r, (rowSelection a s r : ℚ) / (p r : ℚ) := by
  classical
  unfold rawSelection rawWeight tagCount rowSelection
  simp only [mul_add, mul_one, Finset.sum_add_distrib, Nat.cast_sum,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, div_eq_mul_inv,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]

theorem raw_total (a : R → I → ℤ) (p : R → ℕ)
    (hbal : ∀ r, ∑ i, a r i = 0) : (∑ i, rawWeight a p i) = Fintype.card I := by
  have hh := rawSelection_expand a p (fun _ ↦ true)
  simp only [rawSelection, bit, ite_true, Nat.cast_one, one_mul] at hh
  rw [hh]
  simp [tagCount, rowSelection, bit, hbal]

theorem strict_small (p : ℤ) {x : ℤ} (h : |x| < p) (hd : p ∣ x) : x = 0 :=
  (Int.eq_zero_of_abs_lt_dvd hd (by
    have hp : 0 < p := lt_of_le_of_lt (abs_nonneg x) h
    simpa [abs_of_pos hp] using h))

omit [Fintype R] in
theorem rowSelection_small (a : R → I → ℤ) (p : R → ℕ) (s : I → Bool) (r : R)
    (h : (∑ i, |a r i|) < (p r : ℤ)) : |rowSelection a s r| < (p r : ℤ) := by
  apply lt_of_le_of_lt _ h
  unfold rowSelection
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  cases hs : s i <;> simp [bit, abs_nonneg]

theorem recover_rows {a : R → I → ℤ} {p : R → ℕ} {s : I → Bool} {N : ℕ}
    (hpos : ∀ r, 0 < p r)
    (hcop : ∀ r r', r ≠ r' → IsCoprime (p r : ℤ) (p r' : ℤ))
    (hrow : ∀ r, (∑ i, |a r i|) < (p r : ℤ))
    (he : rawSelection a p s = (N : ℚ)) :
      tagCount s = N ∧ ∀ r, rowSelection a s r = 0 := by
  classical
  rw [rawSelection_expand] at he
  have hzero (r : R) : rowSelection a s r = 0 := by
    let X : R → ℚ := fun j ↦ (rowSelection a s j : ℚ) / (p j : ℚ)
    have hrest : Local (p r : ℤ) (∑ j ∈ Finset.univ.erase r, X j) := by
      apply local_sum
      intro j hj
      have hd : (p j : ℤ) ≠ 0 := by exact_mod_cast (hpos j).ne'
      simpa [X] using local_ratio (m := rowSelection a s j) hd
        (hcop r j (Ne.symm (Finset.ne_of_mem_erase hj)))
    have hloc1 := local_sub
      (local_sub (local_int (p r : ℤ) (N : ℤ))
        (local_int (p r : ℤ) (tagCount s : ℤ))) hrest
    have hh : (∑ j ∈ Finset.univ.erase r, X j) + X r = ∑ j, X j :=
      Finset.sum_erase_add Finset.univ X (Finset.mem_univ r)
    have hX : X r = (N : ℚ) - (tagCount s : ℚ) - (∑ j ∈ Finset.univ.erase r, X j) := by
      change (tagCount s : ℚ) + ∑ j, X j = (N : ℚ) at he
      linarith
    have hloc : Local (p r : ℤ) (X r) := by
      rw [hX]
      simpa only [Int.cast_natCast] using hloc1
    have hd : (p r : ℤ) ≠ 0 := by exact_mod_cast (hpos r).ne'
    have hv : (p r : ℤ) ∣ rowSelection a s r := by
      apply divides_of_local_ratio hd (dvd_refl _)
      simpa [X] using hloc
    exact strict_small _ (rowSelection_small a p s r (hrow r)) hv
  refine ⟨?_, hzero⟩
  simp_rw [hzero, Int.cast_zero, zero_div, Finset.sum_const_zero, add_zero] at he
  exact_mod_cast he

theorem rawSelection_iff {a : R → I → ℤ} {p : R → ℕ} {s : I → Bool} {N : ℕ}
    (hp : ∀ r, 0 < p r)
    (hcop : ∀ r r', r ≠ r' → IsCoprime (p r : ℤ) (p r' : ℤ))
    (hrow : ∀ r, (∑ i, |a r i|) < (p r : ℤ)) :
    rawSelection a p s = (N : ℚ) ↔
      tagCount s = N ∧ ∀ r, rowSelection a s r = 0 := by
  constructor
  · exact recover_rows hp hcop hrow
  · rintro ⟨hc,hr⟩
    rw [rawSelection_expand, hc]
    simp [hr]

theorem normalized_selection_iff {a : R → I → ℤ} {p : R → ℕ} {N : ℕ}
    (hN : 0 < N) (s : I → Bool) :
    (∑ i, (bit (s i) : ℚ) * normalizedWeight a p N i) = 1 / 3 ↔
      rawSelection a p s = (N : ℚ) := by
  have hc : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (∑ i, (bit (s i) : ℚ) * normalizedWeight a p N i) =
      rawSelection a p s / (3 * (N : ℚ)) := by
    unfold normalizedWeight rawSelection
    simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  rw [he]
  have h3 : (3 * (N : ℚ)) ≠ 0 := mul_ne_zero (by norm_num) hc
  rw [div_eq_iff h3]
  ring_nf

theorem normalized_total {a : R → I → ℤ} {p : R → ℕ} {N : ℕ}
    (hN : 0 < N) (hcard : Fintype.card I = 2*N) (hbal : ∀ r, ∑ i, a r i = 0) :
    (∑ i, normalizedWeight a p N i) = 2 / 3 := by
  have hc : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [normalizedWeight, div_eq_mul_inv, ← Finset.sum_mul, raw_total _ _ hbal, hcard,
    Nat.cast_mul, Nat.cast_ofNat]
  change (2 * (N : ℚ)) / (3 * (N : ℚ)) = 2 / 3
  field_simp

theorem combined_fixed_two {a : R → I → ℤ} {p : R → ℕ} {N : ℕ} {b : I → Bundle}
    (hb : Ready b) (hN : 0 < N) (hweights : ∀ i, (b i).weight = normalizedWeight a p N i)
    (hp : ∀ r, 0 < p r)
    (hcop : ∀ r r', r ≠ r' → IsCoprime (p r : ℤ) (p r' : ℤ))
    (hrow : ∀ r, (∑ i, |a r i|) < (p r : ℤ)) :
      FitsTwo (family b) ↔ ∃ s : I → Bool, tagCount s = N ∧ ∀ r, rowSelection a s r = 0 := by
  rw [fitsTwo_iff_source hb]
  unfold SourceHalf
  simp only [hweights, normalized_selection_iff hN, rawSelection_iff hp hcop hrow]

end Matrix

end UnitFraction
