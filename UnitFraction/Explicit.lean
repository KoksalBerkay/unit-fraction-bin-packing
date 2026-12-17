import UnitFraction.Packing

/-! Actual individual occurrences, not an encoded multiplicity input. -/

namespace UnitFraction
open scoped BigOperators

variable {J : Type*} [Fintype J]

def Coin (B : J → Bundle) :=
  (Σ j, Fin (B j).copies) ⊕ J

noncomputable instance (B : J → Bundle) : Fintype (Coin B) := by
  classical
  unfold Coin
  infer_instance

def denomination (B : J → Bundle) (v : Coin B) : ℕ :=
  match v with
  | .inl t => (B t.1).coarse
  | .inr j => (B j).tag

def weigh (B : J → Bundle) (v : Coin B) : ℚ :=
  1 / (denomination B v : ℚ)

noncomputable def selected (B : J → Bundle) (s : Coin B → Bool) : ℚ :=
  ∑ v, if s v then weigh B v else 0

def usedCount (B : J → Bundle) (s : Coin B → Bool) (j : J) : ℕ :=
  (Finset.univ.filter fun t : Fin (B j).copies ↦ s (.inl ⟨j,t⟩)).card

omit [Fintype J] in
theorem usedCount_le (B : J → Bundle) (s : Coin B → Bool) (j : J) :
    usedCount B s j ≤ (B j).copies := by
  unfold usedCount
  simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin (B j).copies)))
    (fun t ↦ s (.inl ⟨j,t⟩) = true)

theorem selected_eq_pick (B : J → Bundle) (s : Coin B → Bool) :
    selected B s = ∑ j, (B j).pick (usedCount B s j) (s (.inr j)) := by
  classical
  unfold selected
  change (∑ v : (Σ j, Fin (B j).copies) ⊕ J, if s v then weigh B v else 0) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hh : (∑ t : Fin (B j).copies,
      if s (.inl ⟨j, t⟩) then (1 / ((B j).coarse : ℚ)) else 0) =
      (usedCount B s j : ℚ) / ((B j).coarse : ℚ) := by
    rw [← Finset.sum_filter]
    simp [usedCount, div_eq_mul_inv, nsmul_eq_mul]
  change (∑ t : Fin (B j).copies, if s (.inl ⟨j,t⟩) then
      1 / ((B j).coarse : ℚ) else 0) +
        (if s (.inr j) then 1 / ((B j).tag : ℚ) else 0) = _
  rw [hh]
  cases hz : s (.inr j) <;> simp [Bundle.pick, bit]

theorem finite_counter {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  classical
  let E : Fin k ↪ Fin n := ⟨Fin.castLE hk, fun a b hab ↦ Fin.ext (congrArg (fun i : Fin n ↦ i.val) hab)⟩
  have hh : Finset.univ.map E = Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨t, rfl⟩
      exact t.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  rw [← hh, Finset.card_map, Finset.card_univ, Fintype.card_fin]

def chooseCoins (B : J → Bundle) (k : J → ℕ) (z : J → Bool) (v : Coin B) : Bool :=
  match v with
  | .inl t => decide (t.2.val < k t.1)
  | .inr j => z j

theorem selected_choose (B : J → Bundle) (k : J → ℕ) (z : J → Bool)
    (hk : ∀ j, k j ≤ (B j).copies) :
    selected B (chooseCoins B k z) = ∑ j, (B j).pick (k j) (z j) := by
  rw [selected_eq_pick]
  apply Finset.sum_congr rfl
  intro j _
  have hc : usedCount B (chooseCoins B k z) j = k j := by
    simpa [usedCount, chooseCoins] using finite_counter (hk j)
  simp only [hc, chooseCoins]

theorem selected_complement (B : J → Bundle) (s : Coin B → Bool) :
    selected B s + selected B (fun v ↦ !s v) = ∑ v, weigh B v := by
  unfold selected
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  cases h : s v <;> simp [h]

theorem physical_total (B : J → Bundle) :
    (∑ v, weigh B v) = ∑ j, (B j).pick (B j).copies true := by
  have h : selected B (fun _ ↦ true) = ∑ v, weigh B v := by simp [selected]
  have hc : chooseCoins B (fun i ↦ (B i).copies) (fun _ ↦ true) = fun _ ↦ true := by
    funext v
    cases v with
    | inr j => rfl
    | inl t => simp [chooseCoins, t.2.isLt]
  rw [← h, ← hc]
  exact selected_choose B _ _ (fun _ ↦ le_rfl)

variable {ι : Type*} [Fintype ι]

theorem standard_denominators {b : ι → Bundle} (h : Ready b) (v : Coin (family b)) :
    2 ≤ denomination (family b) v := by
  cases v with
  | inl i => exact h.family_standard i.1
  | inr j =>
    have hh : (family b j).coarse ≤ (family b j).tag := by
      change (family b j).coarse ≤ (family b j).d * (family b j).coarse
      simpa using Nat.mul_le_mul_right (family b j).coarse (h.family_valid j).d_pos
    exact (h.family_standard j).trans hh

def FitsTwo (B : J → Bundle) : Prop :=
  ∃ s : Coin B → Bool, selected B s ≤ 1 ∧ selected B (fun v ↦ !s v) ≤ 1

theorem fitsTwo_iff_exactOne {b : ι → Bundle} (h : Ready b) :
    FitsTwo (family b) ↔ ExactOne b := by
  have ht : (∑ v, weigh (family b) v) = 2 := (physical_total (family b)).trans (coded_total h)
  constructor
  · rintro ⟨s, h1, h2⟩
    have he := (selected_complement (family b) s).trans ht
    refine ⟨usedCount (family b) s, fun j ↦ s (.inr j), usedCount_le (family b) s, ?_⟩
    rw [← selected_eq_pick]
    linarith
  · rintro ⟨k, z, hk, he⟩
    let s := chooseCoins (family b) k z
    have h1 : selected (family b) s = 1 := (selected_choose (family b) k z hk).trans he
    have h2 := (selected_complement (family b) s).trans ht
    refine ⟨s, le_of_eq h1, ?_⟩
    linarith

theorem fitsTwo_iff_source {b : ι → Bundle} (h : Ready b) :
    FitsTwo (family b) ↔ SourceHalf b :=
  (fitsTwo_iff_exactOne h).trans (exactOne_iff_source h)

/-- A three-way partition on labeled items indeed exists, even in NO instances:
    use all original bundles and the two anchors as three separate bins. -/
theorem three_class_packing {b : ι → Bundle} (h : Ready b) :
    ∃ label : Coin (family b) → ι ⊕ Bool, (∀ bin : Fin 3,
      selected (family b) (fun v ↦
        decide ((Sum.elim (fun _ : ι ↦ (0 : Fin 3))
          (fun f : Bool ↦ if f then (2 : Fin 3) else 1)) (label v) = bin)) ≤ 1) := by
  classical
  let owner : Coin (family b) → ι ⊕ Bool := Sum.elim Sigma.fst id
  refine ⟨owner, ?_⟩
  intro bin
  let z : ι ⊕ Bool → Bool := fun j ↦ decide
    (Sum.elim (fun _ : ι ↦ (0 : Fin 3)) (fun f : Bool ↦ if f then (2 : Fin 3) else 1) j = bin)
  let k : ι ⊕ Bool → ℕ := fun j ↦ if z j then (family b j).copies else 0
  have hs : (fun v ↦ decide
      (Sum.elim (fun _ : ι ↦ (0 : Fin 3)) (fun f : Bool ↦ if f then (2 : Fin 3) else 1)
      (owner v) = bin)) = chooseCoins (family b) k z := by
    funext v
    cases v with
    | inr j => rfl
    | inl t =>
      change z t.1 = decide (t.2.val < k t.1)
      cases hz : z t.1 <;> simp [k, hz, t.2.isLt]
  rw [hs, selected_choose _ _ _ (fun j ↦ by unfold k; split <;> omega)]
  have hi (j : ι ⊕ Bool) : (family b j).pick (k j) (z j) =
      if z j then (family b j).weight else 0 := by
    cases hz : z j <;> simp [k,hz,(family b j).full (h.family_valid j)]
  simp_rw [hi]
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  have hbin : bin = 0 ∨ bin = 1 ∨ bin = 2 := by
    have hv : bin.val = 0 ∨ bin.val = 1 ∨ bin.val = 2 := by have := bin.isLt; omega
    rcases hv with hv | hv | hv
    · exact Or.inl (Fin.ext hv)
    · exact Or.inr (Or.inl (Fin.ext hv))
    · exact Or.inr (Or.inr (Fin.ext hv))
  rcases hbin with rfl | rfl | rfl <;>
    norm_num [z, family, h.total, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (0 : Fin 3) ≠ 2 by decide]

end UnitFraction
