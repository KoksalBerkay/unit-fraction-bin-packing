import UnitFraction.Prepare

/-! Uniform construction from bounded-column, balanced modular selection
    matrices. All primes, numerators, denominators and multiplicities are
    bounded in terms of the two dimensions. -/

namespace UnitFraction
open scoped BigOperators

section Sparse
variable {I R : Type*} [Fintype I] [Fintype R]

noncomputable def columnSupport (a : R → I → ℤ) (i : I) : Finset R := by
  classical
  exact Finset.univ.filter (fun r ↦ a r i ≠ 0)

noncomputable def commonColDenom (a : R → I → ℤ) (p : R → ℕ) (i : I) : ℕ :=
  ∏ r ∈ columnSupport a i, p r

omit [Fintype I] in
theorem commonCol_pos (a : R → I → ℤ) (p : R → ℕ) (i : I) (hp : ∀ r, 0 < p r) :
    0 < commonColDenom a p i := by
  unfold commonColDenom
  exact Finset.prod_pos (fun r _ ↦ hp r)

omit [Fintype I] in
theorem rawWeight_clears (a : R → I → ℤ) (p : R → ℕ) (i : I) (hp : ∀ r, 0 < p r) :
    Clears (commonColDenom a p i : ℤ) (rawWeight a p i) := by
  classical
  unfold rawWeight
  apply clears_add
  · exact ⟨(commonColDenom a p i : ℤ), by simp⟩
  · apply clears_sum
    intro r _
    by_cases hr : a r i = 0
    · simpa [hr] using clears_zero (commonColDenom a p i : ℤ)
    · have hmem : r ∈ columnSupport a i := by simp [columnSupport,hr]
      have hdiv : p r ∣ commonColDenom a p i := Finset.dvd_prod_of_mem _ hmem
      have hp0 : (p r : ℤ) ≠ 0 := by exact_mod_cast (hp r).ne'
      exact clears_dvd (by exact_mod_cast hdiv) (clears_ratio _ hp0)

omit [Fintype I] in
theorem normDen_dvd {a : R → I → ℤ} {p : R → ℕ} {N : ℕ}
    (hN : 0 < N) (hp : ∀ r, 0 < p r) (i : I) :
    (normalizedWeight a p N i).den ∣ (3*N)*commonColDenom a p i := by
  have hd : 0 < (3*N)*commonColDenom a p i :=
    Nat.mul_pos (Nat.mul_pos (by decide) hN) (commonCol_pos a p i hp)
  apply clearing_bounds_denominator hd
  obtain ⟨m,hm⟩ := rawWeight_clears a p i hp
  refine ⟨m,?_⟩
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  calc
    _ = rawWeight a p i * (commonColDenom a p i : ℚ) := by
      simp only [normalizedWeight, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      push_cast
      ring
    _ = _ := by simpa only [Int.cast_natCast] using hm

theorem prime_div_product {α : Type*} (s : Finset α) (p : ℕ) (hp : p.Prime)
    (f : α → ℕ) (hh : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hh; exact (hp.ne_one hh).elim
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hh
    rcases hp.dvd_mul.mp hh with h | h
    · exact ⟨i,Finset.mem_insert_self _ _,h⟩
    · obtain ⟨j,hj,hj'⟩ := ih h
      exact ⟨j,Finset.mem_insert_of_mem hj,hj'⟩

omit [Fintype I] in
theorem norm_prime_factor {a : R → I → ℤ} {p : R → ℕ} {N : ℕ}
    (hN : 0 < N) (hp : ∀ r, 0 < p r) (hpp : ∀ r, (p r).Prime) (i : I)
    {q : ℕ} (hq : q.Prime) (hqd : q ∣ (normalizedWeight a p N i).den) :
    q ∣ 3*N ∨ ∃ r, q = p r := by
  rcases hq.dvd_mul.mp (hqd.trans (normDen_dvd hN hp i)) with h | h
  · exact Or.inl h
  · obtain ⟨r,_,hr⟩ := prime_div_product _ _ hq p h
    exact Or.inr ⟨r,(Nat.prime_dvd_prime_iff_eq hq (hpp r)).mp hr⟩

omit [Fintype I] in
theorem raw_close (a : R → I → ℤ) (p : R → ℕ) (i : I)
    (hp : ∀ r, 7 ≤ p r) (hsum : (∑ r, |a r i|) ≤ 6) :
    |rawWeight a p i - 1| ≤ (6/7 : ℚ) := by
  have hi (r : R) : |(a r i : ℚ) / (p r : ℚ)| ≤ (|a r i| : ℚ) / 7 := by
    have hp0 : (0 : ℚ) < (p r : ℚ) := by exact_mod_cast (show 0 < p r from by have := hp r; omega)
    have hh : |(a r i : ℚ) / (p r : ℚ)| = |(a r i : ℚ)| / (p r : ℚ) := by
      by_cases ha : (0 : ℚ) ≤ (a r i : ℚ)
      · rw [abs_of_nonneg (div_nonneg ha hp0.le), abs_of_nonneg ha]
      · have hn := lt_of_not_ge ha
        rw [abs_of_neg ((div_lt_iff₀ hp0).mpr (by simpa using hn)), abs_of_neg hn, neg_div]
    rw [hh, ← Int.cast_abs]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hp r)
  unfold rawWeight
  rw [add_sub_cancel_left]
  calc
    _ ≤ ∑ r, |(a r i : ℚ) / (p r : ℚ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, (|a r i| : ℚ) / 7 := Finset.sum_le_sum (fun r _ ↦ hi r)
    _ = (∑ r, (|a r i| : ℚ)) / 7 := by simp [div_eq_mul_inv,Finset.sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hsum) (by norm_num)

omit [Fintype I] in
theorem normalized_positive_le (a : R → I → ℤ) (p : R → ℕ) {N : ℕ}
    (hN : 0 < N) (i : I) (hp : ∀ r, 7 ≤ p r)
    (hsum : (∑ r, |a r i|) ≤ 6) :
    0 < normalizedWeight a p N i ∧ normalizedWeight a p N i ≤ 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (raw_close a p i hp hsum)
  have hN' : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  have h3 : (0 : ℚ) < 3*(N : ℚ) := by linarith
  unfold normalizedWeight
  exact ⟨div_pos (by linarith) h3, (div_le_iff₀ h3).mpr (by linarith)⟩

omit [Fintype I] in
theorem normalized_den_bound {a : R → I → ℤ} {p : R → ℕ} {N B : ℕ}
    (hN : 0 < N) (hp : ∀ r, 0 < p r) (hB : ∀ r, p r ≤ B) (hB0 : 0 < B)
    (i : I) (hs : (columnSupport a i).card ≤ 5) :
    (normalizedWeight a p N i).den ≤ (3*N)*B^5 := by
  have hc : commonColDenom a p i ≤ B^(columnSupport a i).card := by
    unfold commonColDenom
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun r _ ↦ hB r)
  have hc' := hc.trans (Nat.pow_le_pow_right hB0 hs)
  exact (Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (by decide) hN) (commonCol_pos a p i hp))
    (normDen_dvd hN hp i)).trans (Nat.mul_le_mul_left _ hc')

def sourcePrimeLimit (N M : ℕ) : ℕ :=
  2*(165*N + M + 8 + M + 1)^2

def sourceDenLimit (N M : ℕ) : ℕ :=
  (3*N) * sourcePrimeLimit N M ^ 5

def finalSearchLimit (N M : ℕ) : ℕ :=
  (M+2)*(2*N*sourceDenLimit N M)*(165*N) + 165*N + 33

def finalPrimeLimit (N M : ℕ) : ℕ :=
  2*(finalSearchLimit N M + 2*N + 1)^2

theorem sparse_matrix_to_two_bins (a : R → I → ℤ) {N : ℕ}
    (hN : 0 < N) (hCard : Fintype.card I = 2*N)
    (h5 : ¬ 5 ∣ N) (h11 : ¬ 11 ∣ N)
    (hBal : ∀ r, ∑ i, a r i = 0)
    (hRow : ∀ r, (∑ i, |a r i|) ≤ 8) (hCol : ∀ i, (∑ r, |a r i|) ≤ 6)
    (hSparse : ∀ i, (columnSupport a i).card ≤ 5) :
    ∃ b : I → Bundle, Ready b ∧
      (FitsTwo (family b) ↔ ∃ s : I → Bool, tagCount s = N ∧ ∀ r, rowSelection a s r = 0) ∧
      (∀ i, (b i).tag ≤ finalSearchLimit N (Fintype.card R) *
        (finalPrimeLimit N (Fintype.card R) * finalSearchLimit N (Fintype.card R)) ∧
        (b i).copies < finalPrimeLimit N (Fintype.card R) * finalSearchLimit N (Fintype.card R)) := by
  classical
  let M := Fintype.card R
  let F := 165*N
  let H := F+M+8
  let Q := sourcePrimeLimit N M
  let D := sourceDenLimit N M
  have hF : 0 < F := Nat.mul_pos (by decide) hN
  have hFd : F ≤ H := by dsimp [H]; omega
  have hFH : 11 ≤ F := by dsimp [F]; omega
  obtain ⟨S,hS,hSp⟩ := choose_primes H M
  let E : R ≃ S := Fintype.equivOfCardEq (by simpa [M] using hS.symm)
  let p : R → ℕ := fun r ↦ (E r).val
  have hbp (r : R) : H < p r ∧ p r ≤ Q ∧ (p r).Prime := hSp (p r) (E r).property
  have hp (r : R) : 0 < p r := (hbp r).2.2.pos
  have hp7 (r : R) : 7 ≤ p r := by have hh := (hbp r).1; dsimp [H] at hh; omega
  have hpp (r : R) : (p r).Prime := (hbp r).2.2
  let w := normalizedWeight a p N
  have hd (i : I) : (w i).den ≤ D :=
    normalized_den_bound hN hp (fun r ↦ (hbp r).2.1) (by unfold Q sourcePrimeLimit; positivity)
      i (hSparse i)
  have h3 : 3 ∣ F := dvd_mul_of_dvd_left (by decide : 3 ∣ 165) _
  have hF5 : 5 ∣ F := dvd_mul_of_dvd_left (by decide : 5 ∣ 165) _
  have hF11 : 11 ∣ F := dvd_mul_of_dvd_left (by decide : 11 ∣ 165) _
  have hFn : (3*N) ∣ F := ⟨55, by unfold F; ring⟩
  have hsp : ∀ s ∈ S, s.Prime ∧ S.card < s := by
    intro s hs
    obtain ⟨hg,_,hp'⟩ := hSp s hs
    exact ⟨hp', by dsimp [H] at hg; omega⟩
  have hparts (i : I) (q : ℕ) (hq : q.Prime) (hqd : q ∣ (w i).den) : q ∣ F ∨ q ∈ S := by
    rcases norm_prime_factor hN hp hpp i hq hqd with h | ⟨r,rfl⟩
    · exact Or.inl (h.trans hFn)
    · exact Or.inr (E r).property
  have hfsmall (q : ℕ) (hq : q.Prime) (hqs : q ≤ 11) (h3q : ¬ q ∣ (3:ℕ))
      (hNq : ¬ q ∣ N) (i : I) : ¬ q ∣ (w i).den := by
    intro hh
    rcases norm_prime_factor hN hp hpp i hq hh with h | ⟨r,hr⟩
    · rcases hq.dvd_mul.mp h with hd' | hd'
      · exact h3q hd'
      · exact hNq hd'
    · have hr' := (hbp r).1
      omega
  obtain ⟨b,hb,hb'⟩ := prepare_bundles w S hF h3 hF5 hF11
      (fun i ↦ normalized_positive_le a p hN i hp7 (hCol i)) (normalized_total hN hCard hBal)
      hsp hparts (hfsmall 5 (by decide) (by decide) (by decide) h5)
      (hfsmall 11 (by decide) (by decide) (by decide) h11)
  have hpInj : Function.Injective p := fun i j he ↦ E.injective (Subtype.ext he)
  have hpc (r r' : R) (he : r ≠ r') : IsCoprime (p r : ℤ) (p r' : ℤ) := by
    apply int_coprime_cast
    apply ((hpp r).coprime_iff_not_dvd).mpr
    intro hh
    exact he (hpInj ((Nat.prime_dvd_prime_iff_eq (hpp r) (hpp r')).mp hh))
  have hrow' (r : R) : (∑ i, |a r i|) < (p r : ℤ) := by
    have hr := hRow r
    have hp' : H < p r := (hbp r).1
    have hp8 : 8 < p r := by dsimp [H] at hp'; omega
    have hp8' : (8 : ℤ) < (p r : ℤ) := by exact_mod_cast hp8
    omega
  refine ⟨b,hb,combined_fixed_two hb hN (fun i ↦ (hb' i).1) hp hpc hrow',?_⟩
  have hDS : (∑ i, (w i).den) ≤ (2*N)*D := by
    calc
      _ ≤ ∑ _i : I, D := Finset.sum_le_sum (fun i _ ↦ hd i)
      _ = _ := by simp [hCard]
  have hsBound : searchBound w S F ≤ finalSearchLimit N M := by
    dsimp [searchBound,finalSearchLimit]
    change (S.card+2)*(∑ i, (w i).den)*F + F + 33 ≤
      (M+2)*(2*N*D)*F + F + 33
    rw [hS]
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDS)) F) 33
  have hpBound : primeBound w S F ≤ finalPrimeLimit N M := by
    unfold primeBound finalPrimeLimit
    rw [hCard]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    omega
  intro i
  refine ⟨(hb' i).2.1.trans (Nat.mul_le_mul hsBound (Nat.mul_le_mul hpBound hsBound)),
    (hb' i).2.2.trans_le (Nat.mul_le_mul hpBound hsBound)⟩

end Sparse
end UnitFraction
