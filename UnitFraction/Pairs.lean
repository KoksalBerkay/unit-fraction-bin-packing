import UnitFraction.Sparse

/-! Semantic bridge between equations in signs and paired columns. -/

namespace UnitFraction
open scoped BigOperators

section Pairs

variable {V E R : Type*} [Fintype V] [Fintype E] [Fintype R]

def vertexCount (s : V × Bool → Bool) (v : V) : ℕ :=
  bit (s (v, true)) + bit (s (v, false))

def vertexDelta (s : V × Bool → Bool) (v : V) : ℤ :=
  (bit (s (v, true)) : ℤ) - (bit (s (v, false)) : ℤ)

def spin (t : Bool) : ℤ := if t then 1 else -1

noncomputable def incidence (l : E → V × V) (e : E) (v : V) : ℤ := by
  classical
  exact (if v = (l e).1 then 1 else 0) - (if v = (l e).2 then 1 else 0)

noncomputable def pairedMatrix (l : E → V × V) (a : R → V → ℤ) :
    E ⊕ R → V × Bool → ℤ :=
  fun r x ↦ match r with
  | .inl e => incidence l e x.1
  | .inr r => spin x.2 * a r x.1

def ConnectedCounts (l : E → V × V) : Prop :=
  ∀ c : V → ℕ, (∀ e, c (l e).1 = c (l e).2) → ∀ u v, c u = c v

theorem total_vertex_count (s : V × Bool → Bool) :
    tagCount s = ∑ v, vertexCount s v := by
  unfold tagCount vertexCount
  rw [Fintype.sum_prod_type]
  simp

omit [Fintype E] [Fintype R] in
theorem count_row_eval (l : E → V × V) (a : R → V → ℤ)
    (s : V × Bool → Bool) (e : E) :
    rowSelection (pairedMatrix l a) s (.inl e) =
      (vertexCount s (l e).1 : ℤ) - (vertexCount s (l e).2 : ℤ) := by
  classical
  unfold rowSelection
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pairedMatrix]
  simp_rw [← add_mul, ← Nat.cast_add]
  change (∑ v, (vertexCount s v : ℤ) * incidence l e v) = _
  simp only [incidence, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp

omit [Fintype E] [Fintype R] in
theorem sign_row_eval (l : E → V × V) (a : R → V → ℤ)
    (s : V × Bool → Bool) (r : R) :
    rowSelection (pairedMatrix l a) s (.inr r) = ∑ v, vertexDelta s v * a r v := by
  unfold rowSelection
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pairedMatrix]
  apply Finset.sum_congr rfl
  intro v _
  simp [vertexDelta, spin]
  ring

omit [Fintype V] in
theorem unique_bit (s : V × Bool → Bool) (v : V) (h : vertexCount s v = 1) :
    vertexDelta s v = spin (s (v,true)) := by
  cases ht : s (v,true) <;> cases hf : s (v,false) <;>
    simp [vertexCount, vertexDelta, spin, bit, ht, hf] at h ⊢

omit [Fintype E] [Fintype R] in
theorem paired_selection_iff (l : E → V × V) (a : R → V → ℤ)
    (hl : ConnectedCounts l) :
    (∃ s : V × Bool → Bool, tagCount s = Fintype.card V ∧
      ∀ r, rowSelection (pairedMatrix l a) s r = 0) ↔
    (∃ t : V → Bool, ∀ r, ∑ v, spin (t v) * a r v = 0) := by
  constructor
  · rintro ⟨s,hs,he⟩
    have hconn : ∀ u v, vertexCount s u = vertexCount s v := by
      apply hl
      intro e
      have hr := he (.inl e)
      rw [count_row_eval] at hr
      exact_mod_cast (sub_eq_zero.mp hr)
    have ht : ∀ v, vertexCount s v = 1 := by
      intro v
      have hca : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      rw [total_vertex_count] at hs
      have hrw : (∑ i, vertexCount s i) = Fintype.card V * vertexCount s v := by
        calc
          _ = ∑ _i : V, vertexCount s v :=
            Finset.sum_congr rfl (fun i _ ↦ hconn i v)
          _ = _ := by simp
      rw [hrw] at hs
      exact Nat.eq_of_mul_eq_mul_left hca (by simpa using (hs.trans (mul_one _).symm))
    refine ⟨fun v ↦ s (v,true), fun r ↦ ?_⟩
    have h := he (.inr r)
    simp only [sign_row_eval, unique_bit s _ (ht _)] at h
    exact h
  · rintro ⟨t,ht⟩
    let s : V × Bool → Bool := fun x ↦ decide (x.2 = t x.1)
    have hc (v : V) : vertexCount s v = 1 := by
      cases h : t v <;> simp [vertexCount,s,h,bit]
    have hf (v : V) : s (v,true) = t v := by cases h : t v <;> simp [s,h]
    refine ⟨s, by rw [total_vertex_count]; simp [hc], fun r ↦ ?_⟩
    cases r with
    | inl e => rw [count_row_eval, hc, hc]; norm_num
    | inr r =>
      rw [sign_row_eval]
      simp_rw [fun v ↦ unique_bit s v (hc v), hf]
      exact ht r

variable {n : ℕ}

def pathLinks (n : ℕ) : Fin n → Fin (n+1) × Fin (n+1) :=
  fun i ↦ (i.castSucc, i.succ)

theorem path_connected (n : ℕ) : ConnectedCounts (pathLinks n) := by
  intro c h u v
  have h0 (d : ℕ) (hd : d < n+1) : c ⟨d,hd⟩ = c 0 := by
    induction d with
    | zero => rfl
    | succ d ih =>
      have hd' : d < n := by omega
      have hh := h ⟨d,hd'⟩
      have hh' : c ⟨d,by omega⟩ = c ⟨d+1,hd⟩ := hh
      exact hh'.symm.trans (ih (by omega))
  exact (h0 u.val u.isLt).trans (h0 v.val v.isLt).symm

/-- With reference sign true, an all-positive three-literal row says exactly
    one of its three values is true. -/
theorem clause_triplet (x y z : Bool) :
    spin x + spin y + spin z + spin true = 0 ↔ bit x + bit y + bit z = 1 := by
  cases x <;> cases y <;> cases z <;> decide

omit [Fintype E] [Fintype R] in
theorem paired_balanced (l : E → V × V) (a : R → V → ℤ) (r : E ⊕ R) :
    (∑ i, pairedMatrix l a r i) = 0 := by
  have h : rowSelection (pairedMatrix l a) (fun _ ↦ true) r = 0 := by
    cases r with
    | inl e => simp [count_row_eval, vertexCount, bit]
    | inr r => simp [sign_row_eval, vertexDelta, bit]
  simpa [rowSelection, bit] using h

theorem spin_not (x : Bool) : spin (!x) = -spin x := by cases x <;> decide

omit [Fintype R] in
theorem flip_signs (a : R → V → ℤ) (x : V → Bool)
    (h : ∀ r, ∑ v, spin (x v) * a r v = 0) :
    ∀ r, ∑ v, spin (!(x v)) * a r v = 0 := by
  intro r
  simp [spin_not, Finset.sum_neg_distrib, h]

theorem solution_from_sign_rows (l : E → V × V) (a : R → V → ℤ)
    (hl : ConnectedCounts l)
    (hN : 0 < Fintype.card V) (h5 : ¬ 5 ∣ Fintype.card V) (h11 : ¬ 11 ∣ Fintype.card V)
    (hRow : ∀ r, (∑ i, |pairedMatrix l a r i|) ≤ 8)
    (hCol : ∀ i, (∑ r, |pairedMatrix l a r i|) ≤ 6)
    (hSparse : ∀ i, (columnSupport (pairedMatrix l a) i).card ≤ 5) :
    ∃ b : V × Bool → Bundle, Ready b ∧
      (FitsTwo (family b) ↔ ∃ t : V → Bool, ∀ r, ∑ v, spin (t v) * a r v = 0) := by
  have hCard : Fintype.card (V × Bool) = 2 * Fintype.card V := by simp [mul_comm]
  obtain ⟨b,hb,he,_⟩ := sparse_matrix_to_two_bins (pairedMatrix l a)
    hN hCard h5 h11 (paired_balanced l a) hRow hCol hSparse
  exact ⟨b,hb,he.trans (paired_selection_iff l a hl)⟩

theorem padding_coprime_five_eleven (n : ℕ) :
    0 < 55*(n+1)+1 ∧ ¬ 5 ∣ 55*(n+1)+1 ∧ ¬ 11 ∣ 55*(n+1)+1 := by
  omega

end Pairs
end UnitFraction
