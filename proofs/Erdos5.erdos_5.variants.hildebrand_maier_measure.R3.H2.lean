import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3
import Mathlib

/-!
# Packing nine points above a short set

Step `H2` of reduction `Erdos5.erdos_5.variants.hildebrand_maier_measure.R3`.

The statement is pure measure theory and holds for an arbitrary set `A ⊆ ℝ` (no measurability
is used): if `A ∩ [0,T]` has (outer) measure less than `T/8 - ε`, there are nine increasing
points of `[0,T]` none of whose differences lies in `A`.

Greedy argument. Start with `β 0 = 0`. Having `β 0 < … < β j` (`j ≤ 7`), let `U'` be the union
of the translates `β i + (A ∩ [0,T])`, `i ≤ j`, and let `G` be the set of points of `(β j, T]`
outside `U'`. Take `β (j+1) ∈ G` within `ε` of `inf G`. Every point between `β j` and `inf G`
lies in `U'`, so by induction `[0, β j]` is covered by the `j` translates used so far up to a
set of measure at most `j ε`. If `G` were empty, `[0,T]` would be covered by `j + 1 ≤ 8`
translates up to measure `j ε`, giving `T ≤ 8 λ(A ∩ [0,T]) + 7 ε < T`.
-/

namespace Erdos5Packing

open MeasureTheory Set

theorem greedy (A : Set ℝ) (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε)
    (hm : volume.real (A ∩ Icc 0 T) < T / 8 - ε) :
    ∀ j : ℕ, j ≤ 8 → ∃ β : ℕ → ℝ, β 0 = 0 ∧ (∀ i k, i < k → k ≤ j → β i < β k) ∧
      (∀ i, i ≤ j → β i ≤ T) ∧ (∀ i k, i < k → k ≤ j → β k - β i ∉ A) ∧
      volume.real (Icc 0 (β j) \
          ⋃ i ∈ Finset.range j, (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T))
        ≤ j * ε := by
  have hBfin : volume (A ∩ Icc (0 : ℝ) T) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)
  have hSm : ∀ b : ℝ, volume ((fun x : ℝ => x + (-b)) ⁻¹' (A ∩ Icc 0 T)) =
      volume (A ∩ Icc (0 : ℝ) T) := fun b => measure_preimage_add_right _ _ _
  have hSreal : ∀ b : ℝ, volume.real ((fun x : ℝ => x + (-b)) ⁻¹' (A ∩ Icc 0 T)) =
      volume.real (A ∩ Icc (0 : ℝ) T) := fun b => by
    simp only [measureReal_def, hSm]
  have hm0 : 0 ≤ volume.real (A ∩ Icc (0 : ℝ) T) := measureReal_nonneg
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ => 0, rfl, ?_, ?_, ?_, ?_⟩
    · intro i k hik hk; omega
    · intro i _; exact hT.le
    · intro i k hik hk; omega
    · simp [measureReal_def]
  | succ j ih =>
    intro hj
    obtain ⟨β, h0, hmono, hle, hdiff, hcov⟩ := ih (by omega)
    have hnn : ∀ i, i ≤ j → 0 ≤ β i := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h, h0]
      · rw [← h0]; exact (hmono 0 i h hi).le
    have hlec : ∀ i, i ≤ j → β i ≤ β j := by
      intro i hi
      rcases Nat.lt_or_ge i j with h | h
      · exact (hmono i j h le_rfl).le
      · rw [le_antisymm hi h]
    have hUfin : volume (⋃ i ∈ Finset.range (j + 1),
        (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le _ _)
      refine (ENNReal.sum_lt_top.2 ?_).ne
      intro i _
      rw [hSm]; exact hBfin.lt_top
    have hUreal : volume.real (⋃ i ∈ Finset.range (j + 1),
        (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T)) ≤
        ((j : ℝ) + 1) * volume.real (A ∩ Icc (0 : ℝ) T) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      simp only [hSreal, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      exact le_rfl
    have hUsub : (⋃ i ∈ Finset.range j, (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T)) ⊆
        ⋃ i ∈ Finset.range (j + 1), (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T) := by
      intro x hx
      simp only [mem_iUnion, Finset.mem_range] at hx ⊢
      obtain ⟨i, hi, hx⟩ := hx
      exact ⟨i, by omega, hx⟩
    have hdfin : volume (Icc 0 (β j) \
        ⋃ i ∈ Finset.range j, (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T)) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono sdiff_subset)
    -- the good set
    have hG : ((Ioc (β j) T) \ ⋃ i ∈ Finset.range (j + 1),
        (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T)).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
      have hsub : Icc (0 : ℝ) T ⊆
          (⋃ i ∈ Finset.range (j + 1), (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T)) ∪
          (Icc 0 (β j) \
            ⋃ i ∈ Finset.range j, (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T)) := by
        intro x hx
        by_cases hxc : x ≤ β j
        · by_cases hxU : x ∈ ⋃ i ∈ Finset.range j,
              (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T)
          · exact Or.inl (hUsub hxU)
          · exact Or.inr ⟨⟨hx.1, hxc⟩, hxU⟩
        · exact Or.inl (hne ⟨lt_of_not_ge hxc, hx.2⟩)
      have h1 : volume.real (Icc (0 : ℝ) T) ≤
          ((j : ℝ) + 1) * volume.real (A ∩ Icc (0 : ℝ) T) + j * ε :=
        calc volume.real (Icc (0 : ℝ) T) ≤ _ :=
              measureReal_mono hsub (measure_union_ne_top hUfin hdfin)
          _ ≤ _ := measureReal_union_le _ _
          _ ≤ _ := add_le_add hUreal hcov
      rw [Real.volume_real_Icc_of_le hT.le] at h1
      have hj' : (j : ℝ) ≤ 7 := by exact_mod_cast (by omega : j ≤ 7)
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : (j : ℝ) + 1 ≤ 8) hm0,
        mul_le_mul_of_nonneg_right hj' hε.le]
    have hbdd : BddBelow ((Ioc (β j) T) \ ⋃ i ∈ Finset.range (j + 1),
        (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T)) :=
      ⟨β j, fun x hx => hx.1.1.le⟩
    obtain ⟨c', hc'G, hc'lt⟩ := Real.lt_sInf_add_pos hG hε
    have hgc' : sInf ((Ioc (β j) T) \ ⋃ i ∈ Finset.range (j + 1),
        (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T)) ≤ c' := csInf_le hbdd hc'G
    have hupd : ∀ i, i ≤ j → Function.update β (j + 1) c' i = β i := by
      intro i hi
      exact Function.update_of_ne (by omega) _ _
    have hupd' : Function.update β (j + 1) c' (j + 1) = c' := Function.update_self _ _ _
    have hnotA : ∀ i, i ≤ j → c' - β i ∉ A := by
      intro i hi hA
      apply hc'G.2
      simp only [mem_iUnion, Finset.mem_range]
      refine ⟨i, by omega, ?_⟩
      show c' + -(β i) ∈ A ∩ Icc 0 T
      refine ⟨by rwa [← sub_eq_add_neg], ?_, ?_⟩
      · have := hlec i hi; have := hc'G.1.1; linarith
      · have := hnn i hi; have := hc'G.1.2; linarith
    refine ⟨Function.update β (j + 1) c', ?_, ?_, ?_, ?_, ?_⟩
    · rw [hupd 0 (by omega)]; exact h0
    · intro i k hik hk
      rcases Nat.lt_or_ge k (j + 1) with h | h
      · rw [hupd i (by omega), hupd k (by omega)]
        exact hmono i k hik (by omega)
      · have hk' : k = j + 1 := le_antisymm hk h
        rw [hk', hupd', hupd i (by omega)]
        exact lt_of_le_of_lt (hlec i (by omega)) hc'G.1.1
    · intro i hi
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · rw [hupd i (by omega)]; exact hle i (by omega)
      · rw [le_antisymm hi h, hupd']; exact hc'G.1.2
    · intro i k hik hk
      rcases Nat.lt_or_ge k (j + 1) with h | h
      · rw [hupd i (by omega), hupd k (by omega)]
        exact hdiff i k hik (by omega)
      · have hk' : k = j + 1 := le_antisymm hk h
        rw [hk', hupd', hupd i (by omega)]
        exact hnotA i (by omega)
    · rw [hupd']
      have hUeq : (⋃ i ∈ Finset.range (j + 1),
          (fun x : ℝ => x + (-(Function.update β (j + 1) c' i))) ⁻¹' (A ∩ Icc 0 T)) =
          ⋃ i ∈ Finset.range (j + 1), (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T) := by
        refine iUnion₂_congr fun i hi => ?_
        rw [hupd i (by have := Finset.mem_range.1 hi; omega)]
      rw [hUeq]
      have hsub : (Icc 0 c' \ ⋃ i ∈ Finset.range (j + 1),
          (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T)) ⊆
          (Icc 0 (β j) \
            ⋃ i ∈ Finset.range j, (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T)) ∪
          Icc (sInf ((Ioc (β j) T) \ ⋃ i ∈ Finset.range (j + 1),
            (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T))) c' := by
        intro x hx
        by_cases hxc : x ≤ β j
        · exact Or.inl ⟨⟨hx.1.1, hxc⟩, fun h => hx.2 (hUsub h)⟩
        · refine Or.inr ⟨?_, hx.1.2⟩
          exact csInf_le hbdd ⟨⟨lt_of_not_ge hxc, hx.1.2.trans hc'G.1.2⟩, hx.2⟩
      calc volume.real (Icc 0 c' \ ⋃ i ∈ Finset.range (j + 1),
              (fun x : ℝ => x + (-(β i))) ⁻¹' (A ∩ Icc 0 T)) ≤ _ :=
            measureReal_mono hsub (measure_union_ne_top hdfin measure_Icc_lt_top.ne)
        _ ≤ _ := measureReal_union_le _ _
        _ ≤ j * ε + ε := by
            refine add_le_add hcov ?_
            rw [Real.volume_real_Icc_of_le hgc']
            linarith
        _ = ((j + 1 : ℕ) : ℝ) * ε := by push_cast; ring

end Erdos5Packing

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3.H2 := by
  intro T hT ε hε hm
  obtain ⟨β, h0, hmono, hle, hdiff, -⟩ :=
    Erdos5Packing.greedy Erdos5.limitPointSet T ε hT hε hm 8 le_rfl
  refine ⟨fun i => β i, ?_, ?_, ?_⟩
  · intro i
    have hi : (i : ℕ) ≤ 8 := by omega
    refine ⟨?_, hle i hi⟩
    show 0 ≤ β (i : ℕ)
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · rw [h, h0]
    · rw [← h0]; exact (hmono 0 i h hi).le
  · intro a b hab
    exact hmono a b hab (by omega)
  · intro i k hik
    exact hdiff i k hik (by omega)
