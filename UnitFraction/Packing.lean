import UnitFraction.Arithmetic

/-! The fixed-two target: two anchors and arbitrary many encoded items. -/

namespace UnitFraction
open scoped BigOperators

def anchor (j : Bool) : Bundle :=
  if j then ⟨2, 3, 11, 1, 7⟩ else ⟨2, 3, 5, 1, 3⟩

theorem anchor_valid (j : Bool) : (anchor j).Valid := by
  cases j
  · refine ⟨by decide, by decide, by decide, ⟨-1, 2, by decide⟩, by decide⟩
  · refine ⟨by decide, by decide, by decide, ⟨-1, 4, by decide⟩, by decide⟩

@[simp] theorem anchor_weight (j : Bool) : (anchor j).weight = 2 / 3 := by
  cases j <;> norm_num [anchor, Bundle.weight]

theorem anchor_pick (j : Bool) {k : ℕ} {z : Bool} (hk : k ≤ (anchor j).copies)
    (hl : Local ((anchor j).q : ℤ) ((anchor j).pick k z)) :
    (anchor j).pick k z = (bit z : ℚ) * (2 / 3) := by
  obtain ⟨u, hu⟩ := (anchor j).lift (anchor_valid j) hl
  have hm : k = bit z * (anchor j).copies := by
    cases j <;> cases z <;> simp [anchor, bit] at hk hu ⊢ <;> omega
  cases z
  · simp [bit] at hm
    simp [hm, bit]
  · simp [bit] at hm
    simpa [hm, bit] using (anchor j).full (anchor_valid j)

variable {ι : Type*} [Fintype ι]

def family (b : ι → Bundle) : ι ⊕ Bool → Bundle := Sum.elim b anchor

def sourceDenom (b : ι → Bundle) : ℤ :=
  3 * ∏ i, ((b i).d : ℤ)

def SourceHalf (b : ι → Bundle) : Prop :=
  ∃ s : ι → Bool, ∑ i, (bit (s i) : ℚ) * (b i).weight = 1 / 3

/-- Count representation of an explicitly listed multiset. A coarse count can
    be any natural at most the total multiplicity; each tag occurs once. -/
def ExactOne (b : ι → Bundle) : Prop :=
  ∃ k : ι ⊕ Bool → ℕ, ∃ z : ι ⊕ Bool → Bool,
    (∀ j, k j ≤ (family b j).copies) ∧ ∑ j, (family b j).pick (k j) (z j) = 1

structure Ready (b : ι → Bundle) : Prop where
  valid : ∀ i, (b i).Valid
  total : ∑ i, (b i).weight = 2 / 3
  isolated : ∀ i j : ι ⊕ Bool, i ≠ j →
    IsCoprime ((family b i).q : ℤ) ((family b j).tag : ℤ)
  correction : ∀ i, IsCoprime (sourceDenom b) ((b i).c : ℤ)
  standard : ∀ i, 2 ≤ (b i).coarse

theorem Ready.family_valid {b : ι → Bundle} (h : Ready b) (j : ι ⊕ Bool) :
    (family b j).Valid := by
  cases j with
  | inl i => exact h.valid i
  | inr j => exact anchor_valid j

theorem Ready.family_standard {b : ι → Bundle} (h : Ready b) (j : ι ⊕ Bool) :
    2 ≤ (family b j).coarse := by
  cases j with
  | inl i => exact h.standard i
  | inr j =>
    cases j
    · change 2 ≤ (5 : ℕ); decide
    · change 2 ≤ (11 : ℕ); decide

theorem sourceD_clears_target (b : ι → Bundle) :
    Clears (sourceDenom b) (1 / 3) := by
  have h : (3 : ℤ) ∣ sourceDenom b := dvd_mul_right _ _
  apply clears_dvd h
  exact clears_ratio (1 : ℤ) (by decide)

theorem sourceD_clears_tag {b : ι → Bundle} (h : Ready b) (i : ι) (z : Bool) :
    Clears (sourceDenom b) ((bit z : ℚ) * (b i).weight) := by
  classical
  have hd : ((b i).d : ℤ) ∣ (∏ j, ((b j).d : ℤ)) :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hd' : ((b i).d : ℤ) ∣ sourceDenom b := dvd_mul_of_dvd_right hd 3
  apply clears_dvd hd'
  have hn : ((b i).d : ℤ) ≠ 0 := by exact_mod_cast (h.valid i).d_pos.ne'
  simpa [Bundle.weight, mul_div_assoc] using clears_ratio ((bit z : ℤ) * ((b i).a : ℤ)) hn

theorem Ready.local_selected {b : ι → Bundle} (h : Ready b)
    {k : ι ⊕ Bool → ℕ} {z : ι ⊕ Bool → Bool}
    (he : ∑ j, (family b j).pick (k j) (z j) = 1) (i : ι ⊕ Bool) :
    Local ((family b i).q : ℤ) ((family b i).pick (k i) (z i)) := by
  classical
  let x : ι ⊕ Bool → ℚ := fun j => (family b j).pick (k j) (z j)
  have hrest : Local ((family b i).q : ℤ) (∑ j ∈ Finset.univ.erase i, x j) := by
    apply local_sum
    intro j hj
    exact (family b j).local_pick (h.family_valid j)
      (h.isolated i j (Ne.symm (Finset.ne_of_mem_erase hj))) _ _
  have hh : (∑ j ∈ Finset.univ.erase i, x j) + x i = 1 :=
    (Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)).trans he
  have hform : x i = (1 : ℚ) - (∑ j ∈ Finset.univ.erase i, x j) := by linarith
  rw [show (family b i).pick (k i) (z i) = x i from rfl, hform]
  simpa using local_sub (local_int ((family b i).q : ℤ) 1) hrest

theorem internal_pick_bounds {b : ι → Bundle} (h : Ready b)
    {k : ι ⊕ Bool → ℕ} {z : ι ⊕ Bool → Bool} (hk : ∀ j, k j ≤ (family b j).copies) :
    0 ≤ (∑ i : ι, (b i).pick (k (Sum.inl i)) (z (Sum.inl i))) ∧
    (∑ i : ι, (b i).pick (k (Sum.inl i)) (z (Sum.inl i))) ≤ 2 / 3 := by
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ (b i).pick_nonneg
  · rw [← h.total]
    exact Finset.sum_le_sum fun i _ ↦ (b i).pick_le_full (h.valid i) (hk (.inl i)) _

theorem tag_sum_bounds {b : ι → Bundle} (h : Ready b) (z : ι → Bool) :
    0 ≤ (∑ i, (bit (z i) : ℚ) * (b i).weight) ∧
    (∑ i, (bit (z i) : ℚ) * (b i).weight) ≤ 2 / 3 := by
  have hw (i : ι) : 0 ≤ (b i).weight := by
    unfold Bundle.weight
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  constructor
  · apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (Nat.cast_nonneg _) (hw i)
  · rw [← h.total]
    apply Finset.sum_le_sum
    intro i _
    cases hi : z i <;> simp [bit, hw i]

theorem tag_correction {b : ι → Bundle} (h : Ready b) (z : ι → Bool) (u : ι → ℤ)
    (he : 1 / 3 - ∑ i, (bit (z i) : ℚ) * (b i).weight =
      ∑ i, (u i : ℚ) / ((b i).c : ℚ)) : SourceHalf b := by
  let x : ℚ := 1 / 3 - ∑ i, (bit (z i) : ℚ) * (b i).weight
  have hclears : Clears (sourceDenom b) x := by
    apply clears_sub (sourceD_clears_target b)
    exact clears_sum Finset.univ fun i _ ↦ sourceD_clears_tag h i (z i)
  have hloc : Local (sourceDenom b) x := by
    change Local (sourceDenom b) (1 / 3 - ∑ i, (bit (z i) : ℚ) * (b i).weight)
    rw [he]
    apply local_sum
    intro i _
    have hc : ((b i).c : ℤ) ≠ 0 := by exact_mod_cast (h.valid i).c_pos.ne'
    simpa using local_ratio (m := u i) hc (h.correction i)
  obtain ⟨h0, h1⟩ := tag_sum_bounds h z
  have hx0 : -(1 / 3 : ℚ) ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 / 3 := by dsimp [x]; linarith
  have hz := integer_between_thirds hx0 hx1 (integral_of_local hclears hloc)
  exact ⟨z, by dsimp [x] at hz; linarith⟩

/-- The soundness direction allows every possible split of every coarse run. -/
theorem exactOne_implies_source {b : ι → Bundle} (h : Ready b) (hp : ExactOne b) :
    SourceHalf b := by
  classical
  obtain ⟨k, z, hk, he⟩ := hp
  have hparts : (∑ i : ι, (b i).pick (k (.inl i)) (z (.inl i))) +
    ((anchor false).pick (k (.inr false)) (z (.inr false)) +
    (anchor true).pick (k (.inr true)) (z (.inr true))) = 1 := by
      rw [Fintype.sum_sum_type] at he
      simpa [family, Fintype.sum_bool, add_comm] using he
  have hf := anchor_pick false (hk (.inr false)) (h.local_selected he (.inr false))
  have ht := anchor_pick true (hk (.inr true)) (h.local_selected he (.inr true))
  obtain ⟨hn, hx⟩ := internal_pick_bounds h hk (z := z)
  have horiginal : (∑ i : ι, (b i).pick (k (.inl i)) (z (.inl i))) = 1 / 3 := by
    rw [hf, ht] at hparts
    cases hzf : z (.inr false) <;> cases hzt : z (.inr true) <;>
      norm_num [hzf, hzt, bit] at hparts <;> linarith
  have hex (i : ι) := (b i).lift (h.valid i) (h.local_selected he (.inl i))
  choose u hu using hex
  have hi (i : ι) := (b i).lift_value (h.valid i) (hu i)
  simp_rw [hi, Finset.sum_add_distrib] at horiginal
  apply tag_correction h (fun i ↦ z (.inl i)) u
  linarith

theorem source_implies_exactOne {b : ι → Bundle} (h : Ready b) (hp : SourceHalf b) :
    ExactOne b := by
  classical
  obtain ⟨s, hs⟩ := hp
  let z : ι ⊕ Bool → Bool := Sum.elim s id
  let k : ι ⊕ Bool → ℕ := fun j ↦ if z j then (family b j).copies else 0
  have hh (j : ι ⊕ Bool) :
      (family b j).pick (k j) (z j) = (bit (z j) : ℚ) * (family b j).weight := by
    cases hz : z j
    · simp [k, hz, bit]
    · simp [k, hz, bit, (family b j).full (h.family_valid j)]
  refine ⟨k, z, fun j ↦ by unfold k; split <;> omega, ?_⟩
  simp_rw [hh]
  rw [Fintype.sum_sum_type]
  change (∑ i, (bit (s i) : ℚ) * (b i).weight) +
    (∑ j : Bool, (bit j : ℚ) * (anchor j).weight) = 1
  rw [hs, Fintype.sum_bool]
  norm_num [bit]

theorem exactOne_iff_source {b : ι → Bundle} (h : Ready b) :
    ExactOne b ↔ SourceHalf b :=
  ⟨exactOne_implies_source h, source_implies_exactOne h⟩

theorem coded_total {b : ι → Bundle} (h : Ready b) :
    (∑ i, (family b i).pick (family b i).copies true) = 2 := by
  have hi i := (family b i).full (h.family_valid i)
  simp_rw [hi]
  rw [Fintype.sum_sum_type]
  change (∑ i, (b i).weight) + (∑ j : Bool, (anchor j).weight) = 2
  rw [h.total, Fintype.sum_bool]
  norm_num

/-- Conversion from a capacity test for both bins to the exact-one test. -/
theorem two_bin_volume_two {x : ℚ} :
    (x ≤ 1 ∧ 2 - x ≤ 1) ↔ x = 1 := by
  constructor <;> intro h
  · obtain ⟨h1, h2⟩ := h
    linarith
  · subst x
    norm_num

/-- The ratio calculation, given the cited additive-one upper bound. -/
theorem additive_one_ratio {opt used : ℕ} (hopt : 2 ≤ opt) (hg : used ≤ opt + 1) :
    (used : ℚ) ≤ (3 / 2 : ℚ) * (opt : ℚ) := by
  have h1 : (2 : ℚ) ≤ (opt : ℚ) := by exact_mod_cast hopt
  have h2 : (used : ℚ) ≤ (opt : ℚ) + 1 := by exact_mod_cast hg
  linarith

theorem strict_ratio_separates_two_three {r : ℚ} {opt used : ℕ}
    (hr : r < 3 / 2) (hl : opt ≤ used)
    (hu : (used : ℚ) ≤ r * (opt : ℚ)) :
    (opt = 2 ∨ opt = 3) → (used = 2 ↔ opt = 2) := by
  intro hg
  constructor
  · intro h2
    omega
  · intro h2
    subst opt
    norm_num at hu
    have hz : (used : ℚ) < 3 := by linarith
    have hz' : used < 3 := by exact_mod_cast hz
    omega

end UnitFraction
