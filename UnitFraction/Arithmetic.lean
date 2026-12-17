import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Rational arithmetic certificates used by the unit-fraction encoding. -/

namespace UnitFraction
open scoped BigOperators

def Clears (d : ℤ) (x : ℚ) : Prop :=
  ∃ m : ℤ, x * (d : ℚ) = (m : ℚ)

def Local (q : ℤ) (x : ℚ) : Prop :=
  ∃ d : ℤ, IsCoprime q d ∧ Clears d x

theorem clears_zero (d : ℤ) : Clears d 0 := ⟨0, by simp⟩

theorem clears_add {d : ℤ} {x y : ℚ} (hx : Clears d x) (hy : Clears d y) :
    Clears d (x + y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, by simp [add_mul, ha, hb]⟩

theorem clears_sub {d : ℤ} {x y : ℚ} (hx : Clears d x) (hy : Clears d y) :
    Clears d (x - y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a - b, by simp [sub_mul, ha, hb]⟩

theorem clears_dvd {d e : ℤ} {x : ℚ} (h : d ∣ e) (hx : Clears d x) :
    Clears e x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨a, ha⟩ := hx
  refine ⟨a * k, ?_⟩
  simpa only [Int.cast_mul, ← mul_assoc] using congrArg (· * (k : ℚ)) ha

theorem clears_ratio (m : ℤ) {d : ℤ} (hd : d ≠ 0) :
    Clears d ((m : ℚ) / (d : ℚ)) := by
  refine ⟨m, ?_⟩
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  exact div_mul_cancel₀ _ hd'

theorem clears_sum {ι : Type*} {d : ℤ} {x : ι → ℚ} (s : Finset ι)
    (h : ∀ i ∈ s, Clears d (x i)) : Clears d (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [clears_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact clears_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem local_int (q m : ℤ) : Local q (m : ℚ) :=
  ⟨1, ⟨0, 1, by ring⟩, m, by simp⟩

theorem local_ratio {q m d : ℤ} (hd : d ≠ 0) (hc : IsCoprime q d) :
    Local q ((m : ℚ) / (d : ℚ)) :=
  ⟨d, hc, clears_ratio m hd⟩

theorem local_add {q : ℤ} {x y : ℚ} (hx : Local q x) (hy : Local q y) :
    Local q (x + y) := by
  obtain ⟨d, hd, hx⟩ := hx
  obtain ⟨e, he, hy⟩ := hy
  exact ⟨d * e, hd.mul_right he,
    clears_add (clears_dvd (dvd_mul_right d e) hx) (clears_dvd (dvd_mul_left e d) hy)⟩

theorem local_sub {q : ℤ} {x y : ℚ} (hx : Local q x) (hy : Local q y) :
    Local q (x - y) := by
  obtain ⟨d, hd, hx⟩ := hx
  obtain ⟨e, he, hy⟩ := hy
  exact ⟨d * e, hd.mul_right he,
    clears_sub (clears_dvd (dvd_mul_right d e) hx) (clears_dvd (dvd_mul_left e d) hy)⟩

theorem local_sum {ι : Type*} {q : ℤ} {x : ι → ℚ} (s : Finset ι)
    (h : ∀ i ∈ s, Local q (x i)) : Local q (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact_mod_cast local_int q 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact local_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Bézout removes the multiplier from a congruence. -/
theorem cancel_coprime {q d m : ℤ} (h : IsCoprime q d) (hm : q ∣ m * d) :
    q ∣ m := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨k, hk⟩ := hm
  refine ⟨a * m + b * k, ?_⟩
  calc
    m = (a * q + b * d) * m := by rw [hab, one_mul]
    _ = (a * m) * q + b * (m * d) := by ring
    _ = q * (a * m + b * k) := by rw [hk]; ring

theorem divides_of_local_ratio {q m d : ℤ} (hd : d ≠ 0) (hq : q ∣ d)
    (h : Local q ((m : ℚ) / (d : ℚ))) : q ∣ m := by
  obtain ⟨e, he, z, hz⟩ := h
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hm : (m : ℚ) * (e : ℚ) = (z : ℚ) * (d : ℚ) := by
    calc
      _ = ((m : ℚ) / (d : ℚ) * (d : ℚ)) * (e : ℚ) := by rw [div_mul_cancel₀ _ hd']
      _ = ((m : ℚ) / (d : ℚ) * (e : ℚ)) * (d : ℚ) := by ring
      _ = _ := by rw [hz]
  apply cancel_coprime he
  have hz' : m * e = z * d := by exact_mod_cast hm
  rw [hz']
  exact dvd_mul_of_dvd_right hq z

/-- Two coprime clearing denominators imply integrality. -/
theorem integral_of_local {d : ℤ} {x : ℚ} (hd : Clears d x) (hx : Local d x) :
    ∃ m : ℤ, x = (m : ℚ) := by
  obtain ⟨m, hm⟩ := hd
  obtain ⟨e, hde, n, hn⟩ := hx
  obtain ⟨a, b, hab⟩ := hde
  have hab' : (a : ℚ) * (d : ℚ) + (b : ℚ) * (e : ℚ) = 1 := by exact_mod_cast hab
  refine ⟨a * m + b * n, ?_⟩
  calc
    x = x * ((a : ℚ) * (d : ℚ) + (b : ℚ) * (e : ℚ)) := by rw [hab', mul_one]
    _ = (a : ℚ) * (x * (d : ℚ)) + (b : ℚ) * (x * (e : ℚ)) := by ring
    _ = _ := by simp [hm, hn]

theorem integer_between_thirds {x : ℚ} (hl : -(1 / 3 : ℚ) ≤ x)
    (hr : x ≤ 1 / 3) (h : ∃ m : ℤ, x = (m : ℚ)) : x = 0 := by
  obtain ⟨m, rfl⟩ := h
  have hl' : (-1 : ℚ) < (m : ℚ) := by linarith
  have hr' : (m : ℚ) < 1 := by linarith
  have h1 : (-1 : ℤ) < m := by exact_mod_cast hl'
  have h2 : m < 1 := by exact_mod_cast hr'
  have : m = 0 := by omega
  simp [this]

def bit (z : Bool) : ℕ := if z then 1 else 0

structure Bundle where
  a : ℕ
  d : ℕ
  q : ℕ
  c : ℕ
  copies : ℕ

def Bundle.coarse (b : Bundle) : ℕ := b.q * b.c

def Bundle.tag (b : Bundle) : ℕ := b.d * b.coarse

def Bundle.weight (b : Bundle) : ℚ := (b.a : ℚ) / (b.d : ℚ)

def Bundle.pick (b : Bundle) (k : ℕ) (z : Bool) : ℚ :=
  (k : ℚ) / (b.coarse : ℚ) + (bit z : ℚ) / (b.tag : ℚ)

structure Bundle.Valid (b : Bundle) : Prop where
  d_pos : 0 < b.d
  q_pos : 0 < b.q
  c_pos : 0 < b.c
  q_coprime_d : IsCoprime (b.q : ℤ) (b.d : ℤ)
  identity : b.d * b.copies + 1 = b.a * b.coarse

theorem Bundle.Valid.coarse_pos {b : Bundle} (h : b.Valid) : 0 < b.coarse :=
  Nat.mul_pos h.q_pos h.c_pos

theorem Bundle.Valid.tag_pos {b : Bundle} (h : b.Valid) : 0 < b.tag :=
  Nat.mul_pos h.d_pos h.coarse_pos

theorem Bundle.pick_ratio {b : Bundle} (h : b.Valid) (k : ℕ) (z : Bool) :
    b.pick k z = ((b.d : ℚ) * (k : ℚ) + (bit z : ℚ)) / (b.tag : ℚ) := by
  have hd : (b.d : ℚ) ≠ 0 := by exact_mod_cast h.d_pos.ne'
  have hc : (b.coarse : ℚ) ≠ 0 := by exact_mod_cast h.coarse_pos.ne'
  simp only [Bundle.pick, Bundle.tag, Nat.cast_mul]
  field_simp

theorem Bundle.full {b : Bundle} (h : b.Valid) : b.pick b.copies true = b.weight := by
  have hd : (b.d : ℚ) ≠ 0 := by exact_mod_cast h.d_pos.ne'
  have hc : (b.coarse : ℚ) ≠ 0 := by exact_mod_cast h.coarse_pos.ne'
  have hh : (b.d : ℚ) * (b.copies : ℚ) + 1 = (b.a : ℚ) * (b.coarse : ℚ) := by
    exact_mod_cast h.identity
  rw [b.pick_ratio h]
  simp only [bit, ite_true, Nat.cast_one, hh, Bundle.tag, Nat.cast_mul, Bundle.weight]
  field_simp

@[simp] theorem Bundle.empty (b : Bundle) : b.pick 0 false = 0 := by
  simp [Bundle.pick, bit]

theorem Bundle.pick_nonneg (b : Bundle) {k : ℕ} {z : Bool} : 0 ≤ b.pick k z := by
  unfold Bundle.pick
  exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem Bundle.pick_le_full {b : Bundle} (h : b.Valid) {k : ℕ} (hk : k ≤ b.copies)
    (z : Bool) : b.pick k z ≤ b.weight := by
  rw [← b.full h]
  unfold Bundle.pick
  apply add_le_add
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    cases z <;> norm_num [bit]

theorem Bundle.local_pick {b : Bundle} (h : b.Valid) {q : ℤ}
    (hq : IsCoprime q (b.tag : ℤ)) (k : ℕ) (z : Bool) : Local q (b.pick k z) := by
  rw [b.pick_ratio h]
  have hn : (b.tag : ℤ) ≠ 0 := by exact_mod_cast h.tag_pos.ne'
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
    (local_ratio (m := (b.d : ℤ) * (k : ℤ) + (bit z : ℤ)) hn hq)

/-- The tag does not force a bundle to stay together. It fixes the coarse
    count only modulo the private prime. -/
theorem Bundle.lift {b : Bundle} (hb : b.Valid) {k : ℕ} {z : Bool}
    (hl : Local (b.q : ℤ) (b.pick k z)) :
    ∃ u : ℤ, (k : ℤ) = (bit z : ℤ) * (b.copies : ℤ) + (b.q : ℤ) * u := by
  have ht : (b.tag : ℤ) ≠ 0 := by exact_mod_cast hb.tag_pos.ne'
  have hq : (b.q : ℤ) ∣ (b.tag : ℤ) := by
    refine ⟨(b.d : ℤ) * (b.c : ℤ), ?_⟩
    simp [Bundle.tag, Bundle.coarse]
    ring
  have h1 : (b.q : ℤ) ∣ ((b.d : ℤ) * (k : ℤ) + (bit z : ℤ)) := by
    apply divides_of_local_ratio ht hq
    simpa only [b.pick_ratio hb, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hl
  have h2 : (b.q : ℤ) ∣ (bit z : ℤ) * ((b.d : ℤ) * (b.copies : ℤ) + 1) := by
    have HH : (b.d : ℤ) * (b.copies : ℤ) + 1 = (b.a : ℤ) * (b.coarse : ℤ) := by
      exact_mod_cast hb.identity
    refine ⟨(bit z : ℤ) * (b.a : ℤ) * (b.c : ℤ), ?_⟩
    simp [HH, Bundle.coarse]
    ring
  have h3 : (b.q : ℤ) ∣ ((k : ℤ) - (bit z : ℤ) * (b.copies : ℤ)) * (b.d : ℤ) := by
    convert dvd_sub h1 h2 using 1; ring
  obtain ⟨u, hu⟩ := cancel_coprime hb.q_coprime_d h3
  exact ⟨u, by linarith⟩

theorem Bundle.lift_value {b : Bundle} (hb : b.Valid) {k : ℕ} {z : Bool} {u : ℤ}
    (hu : (k : ℤ) = (bit z : ℤ) * (b.copies : ℤ) + (b.q : ℤ) * u) :
    b.pick k z = (bit z : ℚ) * b.weight + (u : ℚ) / (b.c : ℚ) := by
  have hh : (k : ℚ) = (bit z : ℚ) * (b.copies : ℚ) + (b.q : ℚ) * (u : ℚ) := by
    exact_mod_cast hu
  have hq : (b.q : ℚ) ≠ 0 := by exact_mod_cast hb.q_pos.ne'
  have hc : (b.c : ℚ) ≠ 0 := by exact_mod_cast hb.c_pos.ne'
  have hcoarse : (b.coarse : ℚ) ≠ 0 := by exact_mod_cast hb.coarse_pos.ne'
  have haux : ((b.copies : ℚ) / (b.coarse : ℚ) + 1 / (b.tag : ℚ)) = b.weight := by
    simpa [Bundle.pick, bit] using b.full hb
  rw [← haux]
  unfold Bundle.pick
  rw [hh]
  simp only [Bundle.coarse, Nat.cast_mul]
  field_simp; ring

end UnitFraction
