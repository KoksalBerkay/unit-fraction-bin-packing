import UnitFraction.Explicit
import Mathlib.Data.Nat.ChineseRemainder

/-! Bounded multiplier construction by an ordinary CRT and a pigeonhole
    argument. Neither Linnik's theorem nor primes in progressions are used. -/

namespace UnitFraction

theorem int_coprime_cast {a b : ℕ} (h : a.Coprime b) :
    IsCoprime (a : ℤ) (b : ℤ) := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  simpa using h

theorem inverse_residue {a D : ℕ} (hD : 0 < D) (h : a.Coprime D) :
    ∃ x : ℕ, a * x ≡ 1 [MOD D] := by
  obtain ⟨x,y,hxy⟩ := int_coprime_cast h
  let u := (x % (D : ℤ)).toNat
  have hDn : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have hu : (u : ℤ) = x % (D : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hDn)
  refine ⟨u, Nat.modEq_iff_dvd.mpr ?_⟩
  refine ⟨y + (a : ℤ) * (x / (D : ℤ)), ?_⟩
  simp only [Nat.cast_mul, Nat.cast_one, hu]
  calc
    1 - (a : ℤ) * (x % (D : ℤ)) =
        x * (a : ℤ) + y * (D : ℤ) - (a : ℤ) * (x % (D : ℤ)) := by rw [hxy]
    _ = (a : ℤ) * (x - x % (D : ℤ)) + y * (D : ℤ) := by ring
    _ = _ := by
      have e := Int.emod_add_mul_ediv x (D : ℤ)
      rw [show x - x % (D : ℤ) = (D : ℤ) * (x / (D : ℤ)) by linarith]
      ring

theorem mod_step {D V m : ℕ} (c j : ℕ) (h : m ∣ D*V) :
    c + j*(D*V) ≡ c [MOD m] := by
  simpa using (Nat.ModEq.refl c).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h j))

theorem coprime_part {D F : ℕ} (hF : 0 < F) :
    ∃ V : ℕ, 0 < V ∧ V ∣ F ∧ D.Coprime V ∧
      ∀ p, p.Prime → p ∣ F → p ∣ D ∨ p ∣ V := by
  classical
  let S := (Finset.range (F+1)).filter (fun j ↦ 0 < j ∧ j ∣ F ∧ D.Coprime j)
  have h1 : 1 ∈ S := by simp [S, hF]
  have hS : S.Nonempty := ⟨1,h1⟩
  let V := S.max' hS
  have hVS : V ∈ S := Finset.max'_mem _ _
  obtain ⟨_, hv, hvd, hcop⟩ := Finset.mem_filter.mp hVS
  refine ⟨V, hv, hvd, hcop, ?_⟩
  intro p hp hpf
  by_contra! hb
  have hc := (hp.coprime_iff_not_dvd.mpr hb.2)
  have hd := hc.mul_dvd_of_dvd_of_dvd hpf hvd
  have hm : D.Coprime (p*V) := (hp.coprime_iff_not_dvd.mpr hb.1).symm.mul_right hcop
  have hh : p*V ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd hF hd; omega), ?_⟩
    exact ⟨Nat.mul_pos hp.pos hv, hd, hm⟩
  have hmax : p*V ≤ V := Finset.le_max' _ _ hh
  have hlt : V < p*V := by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < p from hp.one_lt) hv
  omega

private theorem no_dvd_coprime {p a b : ℕ} (hp : p.Prime) (h : a.Coprime b)
    (ha : p ∣ a) (hb : p ∣ b) : False := by
  have h1 : p ∣ 1 := h ▸ Nat.dvd_gcd ha hb
  have he : p = 1 := Nat.dvd_one.mp h1
  exact hp.ne_one he

theorem exists_step_avoiding (F : Finset ℕ) (c d : ℕ) (hc : c.Coprime d)
    (hF : ∀ p ∈ F, Nat.Prime p ∧ F.card < p) :
    ∃ j : ℕ, j ≤ F.card ∧ ∀ p ∈ F, ¬ p ∣ c + j * d := by
  classical
  by_contra! h
  choose g hg hdiv using h
  let f : ℕ → ℕ := fun j ↦ if hj : j ≤ F.card then g j hj else 0
  have hmap j (hj : j ∈ Finset.range (F.card+1)) : f j ∈ F := by
    have hj' : j ≤ F.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simpa [f, hj'] using hg j hj'
  have hd j (hj : j ∈ Finset.range (F.card+1)) : f j ∣ c+j*d := by
    have hj' : j ≤ F.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simpa [f, hj'] using hdiv j hj'
  have hinj : ((Finset.range (F.card+1) : Finset ℕ) : Set ℕ).InjOn f := by
    intro j hj k hk he
    have hj' : j ≤ F.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hk' : k ≤ F.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨hp, hpbig⟩ := hF (f j) (hmap j hj)
    have h1 := hd j hj
    have h2 : f j ∣ c + k*d := he ▸ hd k hk
    have hnot : ¬ f j ∣ d := by
      intro hD
      have hmod : c + j*d ≡ c [MOD f j] := by
        simpa using (Nat.ModEq.refl c).add
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hD j))
      exact no_dvd_coprime hp hc ((hmod.dvd_iff (dvd_refl _)).mp h1) hD
    have hmod : c + j*d ≡ c + k*d [MOD f j] :=
      h1.modEq_zero_nat.trans h2.modEq_zero_nat.symm
    have hmul := Nat.ModEq.add_left_cancel' c hmod
    have hcancel := Nat.ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr hnot) hmul
    exact hcancel.eq_of_lt_of_lt (by omega) (by omega)
  have hc' := Finset.card_le_card_of_injOn f hmap hinj
  simp at hc'

theorem coprime_of_no_common_prime {a b : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ b → ¬ p ∣ a) : a.Coprime b := by
  by_contra he
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show a.gcd b ≠ 1 from he)
  exact h p hp (hd.trans (Nat.gcd_dvd_right _ _)) (hd.trans (Nat.gcd_dvd_left _ _))

theorem bounded_multiplier (S : Finset ℕ) {A D F : ℕ}
    (hD : 0 < D) (hF : 0 < F) (hA : A.Coprime D)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card < p) :
    ∃ c : ℕ, 0 < c ∧ c ≤ (S.card+2)*D*F ∧ A*c ≡ 1 [MOD D] ∧
      c.Coprime F ∧ ∀ p ∈ S, ¬ p ∣ c := by
  obtain ⟨V,hV,hVF,hDV,hpart⟩ := coprime_part (D := D) hF
  obtain ⟨u,hu⟩ := inverse_residue hD hA
  let w := Nat.chineseRemainder hDV u 1
  have hw : (w : ℕ) < D*V := Nat.chineseRemainder_lt_mul hDV u 1 hD.ne' hV.ne'
  let c0 := (w : ℕ) + 1*(D*V)
  have hcD : c0 ≡ (w : ℕ) [MOD D] := mod_step _ _ (dvd_mul_right _ _)
  have hcV : c0 ≡ (w : ℕ) [MOD V] := mod_step _ _ (dvd_mul_left _ _)
  have hc1 : A*c0 ≡ 1 [MOD D] := ((hcD.trans w.property.1).mul_left A).trans hu
  have hc2 : c0 ≡ 1 [MOD V] := hcV.trans w.property.2
  have hcoD : c0.Coprime D := Nat.coprime_of_mul_modEq_one A (by simpa [mul_comm] using hc1)
  have hcoV : c0.Coprime V := Nat.coprime_of_mul_modEq_one 1 (by simpa using hc2)
  obtain ⟨j,hj,havoid⟩ := exists_step_avoiding S c0 (D*V) (hcoD.mul_right hcoV) hs
  let c := c0+j*(D*V)
  have hrD : c ≡ c0 [MOD D] := mod_step _ _ (dvd_mul_right _ _)
  have hrV : c ≡ c0 [MOD V] := mod_step _ _ (dvd_mul_left _ _)
  have hm : A*c ≡ 1 [MOD D] := (hrD.mul_left A).trans hc1
  have hmV : c ≡ 1 [MOD V] := hrV.trans hc2
  have hcpD : c.Coprime D := Nat.coprime_of_mul_modEq_one A (by simpa [mul_comm] using hm)
  have hcpV : c.Coprime V := Nat.coprime_of_mul_modEq_one 1 (by simpa using hmV)
  refine ⟨c, ?_, ?_, hm, ?_, havoid⟩
  · have hh := Nat.mul_pos hD hV
    dsimp [c,c0]
    omega
  · have hVF' : V ≤ F := Nat.le_of_dvd hF hVF
    have hprod : (j+2)*(D*V) ≤ (S.card+2)*(D*F) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hVF')
    calc
      c ≤ (j+2)*(D*V) := by dsimp [c,c0]; nlinarith
      _ ≤ (S.card+2)*(D*F) := hprod
      _ = _ := by ring
  · apply coprime_of_no_common_prime
    intro p hp hpf hpc
    rcases hpart p hp hpf with hd | hv
    · exact no_dvd_coprime hp hcpD hpc hd
    · exact no_dvd_coprime hp hcpV hpc hv

/-- Concrete bundle existence and a bound on its individually listed copies. -/
theorem make_bundle {A D q c : ℕ}
    (hA : 0 < A) (hAD : A ≤ D) (hD : 0 < D) (hq : q.Prime) (hlarge : D < q)
    (hc : 0 < c) (hm : A*q*c ≡ 1 [MOD D]) :
    ∃ b : Bundle, b.a = A ∧ b.d = D ∧ b.q = q ∧ b.c = c ∧
      b.Valid ∧ 0 < b.copies ∧ b.copies < q*c := by
  let W := A*q*c
  have hW : D < W := by
    have h1 : q ≤ A*q := by simpa using Nat.mul_le_mul_right q (show 1 ≤ A by omega)
    have h2 : A*q ≤ A*q*c := by
      simpa using Nat.mul_le_mul_left (A*q) (show 1 ≤ c by omega)
    dsimp [W]
    omega
  have hdiv : D ∣ W-1 := (Nat.modEq_iff_dvd' (show 1 ≤ W by omega)).mp hm.symm
  let K := (W-1)/D
  have hid : D*K+1 = W := by
    dsimp [K]
    rw [Nat.mul_div_cancel' hdiv]
    omega
  have hnd : ¬ q ∣ D := fun hh ↦ (not_le_of_gt hlarge) (Nat.le_of_dvd hD hh)
  have hcop := int_coprime_cast (hq.coprime_iff_not_dvd.mpr hnd)
  have hKpos : 0 < K := by
    by_cases hz : K = 0
    · rw [hz, mul_zero, zero_add] at hid
      omega
    · exact Nat.pos_of_ne_zero hz
  refine ⟨⟨A,D,q,c,K⟩, rfl, rfl, rfl, rfl, ⟨hD,hq.pos,hc,hcop,?_⟩,hKpos,?_⟩
  · simpa [Bundle.coarse, mul_assoc, W] using hid
  · change K < q*c
    by_contra hK
    have h0 : D*(q*c) ≤ D*K := Nat.mul_le_mul_left D (Nat.le_of_not_gt hK)
    have h1 : A*(q*c) ≤ D*(q*c) := Nat.mul_le_mul_right _ hAD
    have h2 : W = A*(q*c) := by simp [W, mul_assoc]
    omega

end UnitFraction
