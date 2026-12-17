import UnitFraction.Primes
import UnitFraction.Multipliers
import UnitFraction.Matrix

/-! Assemble valid bundles from source rationals, with polynomial-sized
    numerical bounds whenever the source denominators are polynomial. -/

namespace UnitFraction
open scoped BigOperators

private theorem coprime_too_small {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (h : d < p) :
    p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun hh ↦ (not_le_of_gt h) (Nat.le_of_dvd hd hh))

private theorem coprime_distinct_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    p.Coprime q := hp.coprime_iff_not_dvd.mpr (fun hh ↦ h ((Nat.prime_dvd_prime_iff_eq hp hq).mp hh))

private theorem coprime_dvd_source {p c F : ℕ} (hp : p.Prime) (hd : p ∣ F)
    (hc : c.Coprime F) : p.Coprime c := by
  refine hp.coprime_iff_not_dvd.mpr (fun h ↦ ?_)
  have h1 : p ∣ 1 := hc ▸ Nat.dvd_gcd h hd
  exact hp.ne_one (Nat.dvd_one.mp h1)

private theorem num_abs_eq {x : ℚ} (hx : 0 < x) : (x.num.natAbs : ℤ) = x.num :=
  Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx.le)

theorem positive_rat_form {x : ℚ} (hx : 0 < x) :
    (x.num.natAbs : ℚ) / (x.den : ℚ) = x := by
  have he := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div, Int.cast_natCast, ← num_abs_eq hx, Int.cast_natCast] at he
  exact he

theorem clearing_bounds_denominator {x : ℚ} {d : ℕ} (hd : 0 < d)
    (h : Clears (d : ℤ) x) : x.den ∣ d := by
  obtain ⟨m,hm⟩ := h
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hx : x = (m : ℚ) / (d : ℚ) := by
    rw [eq_div_iff hd']
    simpa using hm
  rw [← Int.natCast_dvd_natCast, hx]
  simpa only [Rat.divInt_eq_div, Int.cast_natCast] using (Rat.den_dvd m (d : ℤ))

variable {I : Type*} [Fintype I]

def searchBound (w : I → ℚ) (S : Finset ℕ) (F : ℕ) : ℕ :=
  (S.card+2)*(∑ i, (w i).den)*F + F + 33

def primeBound (w : I → ℚ) (S : Finset ℕ) (F : ℕ) : ℕ :=
  2*(searchBound w S F + Fintype.card I + 1)^2

/-- The members of S are the sparse source primes. F contains the small
    normalization factors and the anchor primes. -/
theorem prepare_bundles (w : I → ℚ) (S : Finset ℕ) {F : ℕ}
    (hF : 0 < F) (hF3 : 3 ∣ F) (hF5 : 5 ∣ F) (hF11 : 11 ∣ F)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hTot : ∑ i, w i = 2 / 3)
    (hS : ∀ p ∈ S, p.Prime ∧ S.card < p)
    (hparts : ∀ i p, p.Prime → p ∣ (w i).den → p ∣ F ∨ p ∈ S)
    (hA5 : ∀ i, ¬ 5 ∣ (w i).den) (hA11 : ∀ i, ¬ 11 ∣ (w i).den) :
    ∃ b : I → Bundle, Ready b ∧
      (∀ i, (b i).weight = w i ∧
        (b i).tag ≤ searchBound w S F * (primeBound w S F * searchBound w S F) ∧
        (b i).copies < primeBound w S F * searchBound w S F) := by
  classical
  let D : I → ℕ := fun i ↦ (w i).den
  let A : I → ℕ := fun i ↦ (w i).num.natAbs
  let H := searchBound w S F
  let Q := primeBound w S F
  have hD (i : I) : 0 < D i := Rat.pos (w i)
  have hDsum (i : I) : D i ≤ ∑ i, D i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (D i)) (Finset.mem_univ i)
  have hFac (i : I) : (S.card+2)*D i*F ≤ (S.card+2)*(∑ i, D i)*F :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hDsum i))
  have hC (i : I) : D i ≤ H := by
    have hx : 1 ≤ (S.card + 2)*F := Nat.mul_pos (by omega) hF
    have hm : D i ≤ (S.card+2)*D i*F := by
      calc
        D i = D i * 1 := (mul_one _).symm
        _ ≤ D i * ((S.card+2)*F) := Nat.mul_le_mul_left _ hx
        _ = _ := by ring
    have hp := hFac i
    change D i ≤ (S.card+2)*(∑ i, D i)*F + F + 33
    omega
  have hdB : 33 ≤ H := by unfold H searchBound; omega
  have hApos (i : I) : 0 < A i := by
    have hx : (A i : ℚ) / (D i : ℚ) = w i := positive_rat_form (hw i).1
    have hd' : (0 : ℚ) < (D i : ℚ) := by exact_mod_cast hD i
    have ha : (0 : ℚ) < (A i : ℚ) := by
      have hh : (0 : ℚ) < (A i : ℚ)/(D i : ℚ) := hx.symm ▸ (hw i).1
      simpa using (lt_div_iff₀ hd').mp hh
    exact_mod_cast ha
  have hA_le (i : I) : A i ≤ D i := by
    have hd' : (0 : ℚ) < (D i : ℚ) := by exact_mod_cast hD i
    have hc : ((A i : ℚ) / (D i : ℚ)) ≤ 1 := (positive_rat_form (hw i).1).le.trans (hw i).2
    have hAD : (A i : ℚ) ≤ (D i : ℚ) := by simpa using (div_le_iff₀ hd').mp hc
    exact_mod_cast hAD
  obtain ⟨T,hT,hTb⟩ := choose_primes H (Fintype.card I)
  let E : I ≃ T := Fintype.equivOfCardEq (by simpa using hT.symm)
  let q : I → ℕ := fun i ↦ (E i).val
  have hq (i : I) : H < q i ∧ q i ≤ Q ∧ (q i).Prime := hTb (q i) (E i).property
  have hq_inj : Function.Injective q := fun i j hij ↦ E.injective (Subtype.ext hij)
  have hDq (i j : I) : (q i).Coprime (D j) :=
    coprime_too_small (hq i).2.2 (hD j) (lt_of_le_of_lt (hC j) (hq i).1)
  have ha (i : I) : (A i * q i).Coprime (D i) :=
    ((Rat.reduced (w i)).symm.mul_right (hDq i i).symm).symm
  have hex (i : I) := bounded_multiplier S (hD i) hF (ha i) hS
  choose c hcpos hcb hcong hcopF hcS using hex
  have hcH (i : I) : c i ≤ H := by
    have h' := hFac i
    have h'' := hcb i
    change c i ≤ (S.card+2)*(∑ i, D i)*F + F + 33
    omega
  have hDc (i j : I) : (c i).Coprime (D j) := by
    apply coprime_of_no_common_prime
    intro p hp hpd hpc
    rcases hparts j p hp hpd with hf | hs
    · have h1 : p ∣ 1 := (hcopF i) ▸ Nat.dvd_gcd hpc hf
      exact hp.ne_one (Nat.dvd_one.mp h1)
    · exact hcS i p hs hpc
  have hbex (i : I) := make_bundle (hApos i) (hA_le i) (hD i) (hq i).2.2
    (lt_of_le_of_lt (hC i) (hq i).1) (hcpos i) (hcong i)
  choose b hbA hbD hbq hbc hbValid hbCopies0 hbCopies using hbex
  have hbWeight (i : I) : (b i).weight = w i := by
    simpa [Bundle.weight, hbA i, hbD i, A, D] using positive_rat_form (hw i).1
  have hcSource (i : I) : IsCoprime (sourceDenom b) ((b i).c : ℤ) := by
    rw [hbc i]
    apply IsCoprime.mul_left
    · exact int_coprime_cast (coprime_dvd_source Nat.prime_three hF3 (hcopF i))
    · apply IsCoprime.prod_left
      intro j _
      rw [hbD j]
      exact int_coprime_cast (hDc i j).symm
  have hIso (i j : I ⊕ Bool) (hij : i ≠ j) :
      IsCoprime ((family b i).q : ℤ) ((family b j).tag : ℤ) := by
    apply int_coprime_cast
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hij' : i ≠ j := fun he ↦ hij (congrArg Sum.inl he)
        simp only [family, Sum.elim_inl, Bundle.tag, Bundle.coarse, hbq, hbc, hbD]
        exact (hDq i j).mul_right
          ((coprime_distinct_primes (hq i).2.2 (hq j).2.2
             (fun he ↦ hij' (hq_inj he))).mul_right
           (coprime_too_small (hq i).2.2 (hcpos j) (lt_of_le_of_lt (hcH j) (hq i).1)))
      | inr j =>
        simp only [family, Sum.elim_inl, Sum.elim_inr, hbq]
        have hj : (anchor j).tag ≤ H := by
          cases j <;> simp [anchor, Bundle.tag, Bundle.coarse] <;> omega
        exact coprime_too_small (hq i).2.2 (anchor_valid j).tag_pos (lt_of_le_of_lt hj (hq i).1)
    | inr i =>
      cases j with
      | inl j =>
        simp only [family, Sum.elim_inl, Sum.elim_inr, Bundle.tag, Bundle.coarse, hbq, hbc, hbD]
        cases i
        · have h5 : Nat.Prime 5 := by decide
          exact (h5.coprime_iff_not_dvd.mpr (hA5 j)).mul_right
            ((coprime_too_small (hq j).2.2 (by decide) (by have := (hq j).1; omega)).symm.mul_right
              (coprime_dvd_source h5 hF5 (hcopF j)))
        · have h11 : Nat.Prime 11 := by decide
          exact (h11.coprime_iff_not_dvd.mpr (hA11 j)).mul_right
            ((coprime_too_small (hq j).2.2 (by decide) (by have := (hq j).1; omega)).symm.mul_right
              (coprime_dvd_source h11 hF11 (hcopF j)))
      | inr j =>
        have hij' : i ≠ j := fun he ↦ hij (congrArg Sum.inr he)
        cases i <;> cases j
        · exact (hij' rfl).elim
        · change Nat.Coprime 5 33; decide
        · change Nat.Coprime 11 15; decide
        · exact (hij' rfl).elim
  have hStd (i : I) : 2 ≤ (b i).coarse := by
    rw [Bundle.coarse, hbq i, hbc i]
    have hqC : q i ≤ q i*c i := by simpa using Nat.mul_le_mul_left (q i) (hcpos i)
    have hqH := (hq i).1
    omega
  refine ⟨b, ⟨hbValid, by simpa [hbWeight] using hTot, hIso, hcSource, hStd⟩, fun i ↦ ?_⟩
  refine ⟨hbWeight i, ?_, ?_⟩
  · change (b i).tag ≤ H*(Q*H)
    rw [Bundle.tag, Bundle.coarse, hbD i, hbq i, hbc i]
    exact Nat.mul_le_mul (hC i) (Nat.mul_le_mul (hq i).2.1 (hcH i))
  · change (b i).copies < Q*H
    exact lt_of_lt_of_le (hbCopies i) (Nat.mul_le_mul (hq i).2.1 (hcH i))

theorem prepared_exact_reduction (w : I → ℚ) (S : Finset ℕ) {F : ℕ}
    (hF : 0 < F) (hF3 : 3 ∣ F) (hF5 : 5 ∣ F) (hF11 : 11 ∣ F)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hTot : ∑ i, w i = 2 / 3)
    (hS : ∀ p ∈ S, p.Prime ∧ S.card < p)
    (hparts : ∀ i p, p.Prime → p ∣ (w i).den → p ∣ F ∨ p ∈ S)
    (hA5 : ∀ i, ¬ 5 ∣ (w i).den) (hA11 : ∀ i, ¬ 11 ∣ (w i).den) :
    ∃ b : I → Bundle, Ready b ∧
      (FitsTwo (family b) ↔ ∃ s : I → Bool, ∑ i, (bit (s i) : ℚ)*w i = 1 / 3) := by
  obtain ⟨b, hb, hb'⟩ := prepare_bundles w S hF hF3 hF5 hF11 hw hTot hS hparts hA5 hA11
  refine ⟨b,hb,?_⟩
  rw [fitsTwo_iff_source hb]
  simp only [SourceHalf, fun i ↦ (hb' i).1]

end UnitFraction
