import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R1.H2: disproof of hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R1
-- Credit: @goncalomsdias

/-! Refutation of the step. Its conclusion quantifies over every affine subspace `L`, so `L = ⊤`
makes it unsatisfiable, while its hypotheses are met by points on the cubic `x = y ^ 3`:
three such points are collinear when their parameters sum to zero. -/

namespace OMA.P_dis

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical
open OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R1

/-- The cubic `x = y ^ 3`. -/
noncomputable def Fc : MvPolynomial (Fin 2) ℝ := X 0 - X 1 ^ 3

lemma Fc_irr : Irreducible Fc := by
  have h : (finSuccEquiv ℝ 1) Fc =
      Polynomial.X - Polynomial.C ((X 0 : MvPolynomial (Fin 1) ℝ) ^ 3) := by
    have e : (1 : Fin 2) = Fin.succ 0 := rfl
    simp only [Fc, map_sub, map_pow, finSuccEquiv_X_zero, e, finSuccEquiv_X_succ]
  have hi := Polynomial.irreducible_X_sub_C ((X 0 : MvPolynomial (Fin 1) ℝ) ^ 3)
  rw [← h] at hi
  exact (MulEquiv.irreducible_iff (finSuccEquiv ℝ 1).toMulEquiv).mp hi

lemma Fc_deg_le : Fc.totalDegree ≤ 3 := by
  refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
  · rw [totalDegree_X]; norm_num
  · exact le_trans (totalDegree_pow _ _) (by rw [totalDegree_X])

lemma Fc_deg_ge : 2 ≤ Fc.totalDegree := by
  have hs : Finsupp.single (1 : Fin 2) 3 ∈ Fc.support := by
    rw [mem_support_iff, Fc, coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_X']
    have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 3 := by
      intro h
      have := congrArg (fun f => f 1) h
      simp at this
    simp [hne]
  have := le_totalDegree hs
  simp at this
  omega

lemma Fc_eval (p : ℝ²) : eval (fun i => p i) Fc = p 0 - p 1 ^ 3 := by
  simp [Fc]

/-- The point with parameter `a` on the cubic. -/
noncomputable def Pt (a : ℤ) : ℝ² := !₂[(a : ℝ) ^ 3, (a : ℝ)]

@[simp] lemma Pt_zero (a : ℤ) : Pt a 0 = (a : ℝ) ^ 3 := by simp [Pt]
@[simp] lemma Pt_one (a : ℤ) : Pt a 1 = (a : ℝ) := by simp [Pt]

lemma Pt_inj {a b : ℤ} (h : Pt a = Pt b) : a = b := by
  have := congrArg (fun p : ℝ² => p 1) h
  simpa using this

lemma Pt_collinear (a b c : ℤ) (hab : a ≠ b) (h : a + b + c = 0) :
    Collinear ℝ ({Pt a, Pt b, Pt c} : Set ℝ²) := by
  have hab' : (b : ℝ) - a ≠ 0 := by
    intro h0; apply hab; have : (b : ℝ) = a := by linarith
    exact_mod_cast this.symm
  have hc : (c : ℝ) = -a - b := by
    have : ((a + b + c : ℤ) : ℝ) = 0 := by exact_mod_cast h
    push_cast at this; linarith
  rw [collinear_iff_of_mem (p₀ := Pt a) (by simp)]
  refine ⟨Pt b -ᵥ Pt a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨((c : ℝ) - a) / ((b : ℝ) - a), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pt_zero, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      rw [hc]; field_simp; ring
    · simp only [Fin.mk_one, Pt_one, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      field_simp; ring

lemma Pt_on_line {a b x : ℤ} (h : Pt x ∈ line[ℝ, Pt a, Pt b]) :
    x = a ∨ x = b ∨ x + a + b = 0 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  have h0 := congrArg (fun p : ℝ² => p 0) ht
  have h1 := congrArg (fun p : ℝ² => p 1) ht
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, Pt_zero, Pt_one] at h0 h1
  have key : ((x : ℝ) - a) * ((x : ℝ) - b) * ((x : ℝ) + a + b) = 0 := by
    linear_combination (-1 : ℝ) * h0 + ((a : ℝ) ^ 2 + a * b + b ^ 2) * h1
  rcases mul_eq_zero.mp key with h2 | h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · left; have : (x : ℝ) = a := by linarith
      exact_mod_cast this
    · right; left; have : (x : ℝ) = b := by linarith
      exact_mod_cast this
  · right; right; exact_mod_cast h2


lemma Pt_injective : Function.Injective Pt := fun _ _ h => Pt_inj h

lemma cube_inj {x y : ℝ} (h : x ^ 3 = y ^ 3) : x = y :=
  (Odd.strictMono_pow (by decide : Odd 3)).injective h

noncomputable def Sset (m : ℕ) : Finset ℝ² := (Finset.Icc (-3 * (m : ℤ)) (2 * (m : ℤ))).image Pt

lemma Pt_mem_S {m : ℕ} {a : ℤ} (h1 : -3 * (m : ℤ) ≤ a) (h2 : a ≤ 2 * (m : ℤ)) : Pt a ∈ Sset m :=
  Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩

noncomputable def mkS (m : ℕ) (a : ℤ) : {x // x ∈ Sset m} :=
  if h : Pt a ∈ Sset m then ⟨Pt a, h⟩ else ⟨Pt 0, Pt_mem_S (by omega) (by omega)⟩

lemma mkS_val {m : ℕ} {a : ℤ} (h1 : -3 * (m : ℤ) ≤ a) (h2 : a ≤ 2 * (m : ℤ)) :
    ((mkS m a : {x // x ∈ Sset m}) : ℝ²) = Pt a := by
  simp [mkS, Pt_mem_S h1 h2]

noncomputable def phi (m : ℕ) (ab : ℤ × ℤ) :
    {x // x ∈ Sset m} × {x // x ∈ Sset m} × {x // x ∈ Sset m} :=
  (mkS m ab.1, mkS m ab.2, mkS m (-ab.1 - ab.2))

def Dom (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (1 : ℤ) m ×ˢ Finset.Icc ((m : ℤ) + 1) (2 * (m : ℤ))

lemma mem_Dom {m : ℕ} {a b : ℤ} :
    (a, b) ∈ Dom m ↔ (1 ≤ a ∧ a ≤ m) ∧ ((m : ℤ) + 1 ≤ b ∧ b ≤ 2 * (m : ℤ)) := by
  simp [Dom]

noncomputable def T2 (m : ℕ) :
    Finset ({x // x ∈ Sset m} × {x // x ∈ Sset m} × {x // x ∈ Sset m}) :=
  (Dom m).image (phi m)

lemma phi_fst {m : ℕ} {a b : ℤ} (h : (a, b) ∈ Dom m) : ((phi m (a, b)).1 : ℝ²) = Pt a := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_Dom.mp h
  exact mkS_val (by omega) (by omega)

lemma phi_snd {m : ℕ} {a b : ℤ} (h : (a, b) ∈ Dom m) : ((phi m (a, b)).2.1 : ℝ²) = Pt b := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_Dom.mp h
  exact mkS_val (by omega) (by omega)

lemma phi_thd {m : ℕ} {a b : ℤ} (h : (a, b) ∈ Dom m) :
    ((phi m (a, b)).2.2 : ℝ²) = Pt (-a - b) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_Dom.mp h
  exact mkS_val (by omega) (by omega)

lemma phi_injOn (m : ℕ) : Set.InjOn (phi m) (Dom m : Set (ℤ × ℤ)) := by
  rintro ⟨a, b⟩ h ⟨a', b'⟩ h' heq
  have e1 : ((phi m (a, b)).1 : ℝ²) = ((phi m (a', b')).1 : ℝ²) := by rw [heq]
  have e2 : ((phi m (a, b)).2.1 : ℝ²) = ((phi m (a', b')).2.1 : ℝ²) := by rw [heq]
  rw [phi_fst h, phi_fst h'] at e1
  rw [phi_snd h, phi_snd h'] at e2
  rw [Pt_inj e1, Pt_inj e2]

lemma card_T2 (m : ℕ) : (T2 m).card = m * m := by
  rw [T2, Finset.card_image_of_injOn (phi_injOn m), Dom, Finset.card_product]
  simp [Int.card_Icc]
  congr 1
  omega

lemma card_S_le (m : ℕ) : (Sset m).card ≤ 5 * m + 1 := by
  refine le_trans Finset.card_image_le ?_
  simp [Int.card_Icc]
  omega

lemma card_S_ge (m : ℕ) : m ≤ (Sset m).card := by
  have hsub : (Finset.Icc (1 : ℤ) m).image Pt ⊆ Sset m :=
    Finset.image_subset_image (Finset.Icc_subset_Icc (by omega) (by omega))
  have hc : ((Finset.Icc (1 : ℤ) m).image Pt).card = m := by
    rw [Finset.card_image_of_injective _ Pt_injective]; simp [Int.card_Icc]
  calc m = ((Finset.Icc (1 : ℤ) m).image Pt).card := hc.symm
    _ ≤ (Sset m).card := Finset.card_le_card hsub

lemma line_injOn (m : ℕ) : Set.InjOn
    (fun t : {x // x ∈ Sset m} × {x // x ∈ Sset m} × {x // x ∈ Sset m} =>
      line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) (↑(T2 m)) := by
  intro t ht t' ht' heq
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨⟨a', b'⟩, hab', rfl⟩ := Finset.mem_image.mp ht'
  simp only [phi_fst hab, phi_snd hab, phi_fst hab', phi_snd hab'] at heq
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_Dom.mp (Finset.mem_coe.mp hab)
  obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := mem_Dom.mp (Finset.mem_coe.mp hab')
  have ma : Pt a' ∈ line[ℝ, Pt a, Pt b] := by
    rw [heq]; exact left_mem_affineSpan_pair ℝ _ _
  have mb : Pt b' ∈ line[ℝ, Pt a, Pt b] := by
    rw [heq]; exact right_mem_affineSpan_pair ℝ _ _
  have ea : a' = a := by rcases Pt_on_line ma with h | h | h <;> omega
  have eb : b' = b := by rcases Pt_on_line mb with h | h | h <;> omega
  rw [ea, eb]

theorem not_H2 : ¬ H2 := by
  intro h
  obtain ⟨N, hN⟩ := h 3 (1 / 36) (by norm_num)
  set m : ℕ := N + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have key := hN (5 * m + 1) (by omega) (Sset m)
    ((Finset.Icc (1 : ℤ) m).image Pt)
    ((Finset.Icc ((m : ℤ) + 1) (2 * (m : ℤ))).image Pt)
    ((Finset.Icc (-3 * (m : ℤ)) (-1)).image Pt)
    (card_S_le m)
    (Finset.image_subset_image (Finset.Icc_subset_Icc (by omega) (by omega)))
    (Finset.image_subset_image (Finset.Icc_subset_Icc (by omega) (by omega)))
    (Finset.image_subset_image (Finset.Icc_subset_Icc (by omega) (by omega)))
    ((Finset.disjoint_image Pt_injective).mpr (by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega))
    ((Finset.disjoint_image Pt_injective).mpr (by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega))
    ((Finset.disjoint_image Pt_injective).mpr (by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega))
    Fc Fc Fc Fc_irr Fc_irr Fc_irr Fc_deg_ge Fc_deg_ge Fc_deg_ge Fc_deg_le Fc_deg_le Fc_deg_le
    (T2 m)
    (by
      rw [card_T2]
      have h6 : ((5 * m + 1 : ℕ) : ℝ) ≤ 6 * (m : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        push_cast; linarith
      have h0 : (0 : ℝ) ≤ ((5 * m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at h6 h0 ⊢
      nlinarith)
    (line_injOn m)
    (by rw [card_T2]; nlinarith [card_S_ge m])
    (by
      intro t ht
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_Dom.mp hab
      rw [phi_fst hab, phi_snd hab, phi_thd hab]
      have hne1 : a ≠ b := by omega
      have ra : (a : ℝ) ≠ b := by exact_mod_cast hne1
      have rc1 : (a : ℝ) ≠ ((-a - b : ℤ) : ℝ) := by
        have : a ≠ -a - b := by omega
        exact_mod_cast this
      have rc2 : (b : ℝ) ≠ ((-a - b : ℤ) : ℝ) := by
        have : b ≠ -a - b := by omega
        exact_mod_cast this
      refine ⟨Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩,
        Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨h3, h4⟩, rfl⟩,
        Finset.mem_image.mpr ⟨-a - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · beta_reduce; rw [Fc_eval]; simp
      · beta_reduce; rw [Fc_eval]; simp
      · beta_reduce; rw [Fc_eval]; simp
      · rw [Pt_zero, Pt_zero]; exact fun h => ra (cube_inj h)
      · rw [Pt_zero, Pt_zero]; exact fun h => rc1 (cube_inj h)
      · rw [Pt_zero, Pt_zero]; exact fun h => rc2 (cube_inj h)
      · rw [Pt_one, Pt_one]; exact ra
      · rw [Pt_one, Pt_one]; exact rc1
      · rw [Pt_one, Pt_one]; exact rc2
      · exact Pt_collinear a b (-a - b) hne1 (by ring))
  obtain ⟨e, r, α, β, γ, f₁, f₂, f₃, hr, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := key
  have hne : (!₂[(0 : ℝ), α 0] : ℝ²) ≠ !₂[r / 2, α (r / 2)] := by
    intro h
    have := congrArg (fun p : ℝ² => p 0) h
    simp at this
    linarith
  exact hL ⊤ !₂[(0 : ℝ), α 0] !₂[r / 2, α (r / 2)] !₂[(0 : ℝ), β 0] hne
    (AffineSubspace.mem_top ℝ ℝ² _) (AffineSubspace.mem_top ℝ ℝ² _) (AffineSubspace.mem_top ℝ ℝ² _)
    0 (by constructor <;> linarith) (r / 2) (by constructor <;> linarith) 0
    (by constructor <;> linarith) (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)

end OMA.P_dis

/-- The step is false as stated. -/
theorem OMA.P_dis.refutation : ¬ (OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R1.H2) :=
  OMA.P_dis.not_H2
