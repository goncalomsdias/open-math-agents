import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4
-- Credit: @goncalomsdias
--
-- The Hecke L-function of a weight-two cusp form whose coefficients are those of an elliptic curve
-- has a finite order of vanishing at 1. If the order were infinite, the entire function would be
-- identically zero, so the Dirichlet series of the coefficients would vanish on the real axis;
-- by the injectivity of L-series this forces all coefficients to vanish or the abscissa of absolute
-- convergence to be infinite. The first coefficient is 1 (the Euler product is multiplicative: the
-- cardinality of a residue field is a prime power, or 0 where Mathlib uses the constant junk value),
-- and the series converges absolutely at s = 3. The agreement of the Hecke L-function with the
-- Dirichlet series on Re s > 2 is the lemma hecke_eq_dirichlet_of_two_lt of the merged reduction
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1 (credit @carterleffen).

open IsDedekindDomain NumberField ArithmeticFunction

namespace BSDOrder

/-- For a field `F`, the arithmetic function `ofPowerSeries (Nat.card F) f` is multiplicative
when `f` has constant coefficient `1`: the cardinality is a prime power, or `0` (junk value). -/
theorem isMultiplicative_ofPowerSeries_card (F : Type*) [Field F] (f : PowerSeries ℤ)
    (hf : f.constantCoeff = 1) : IsMultiplicative (ofPowerSeries (Nat.card F) f) := by
  classical
  by_cases hfin : Finite F
  · let _ : Fintype F := Fintype.ofFinite _
    refine isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ _ hf
    rw [Nat.card_eq_fintype_card]
    exact Fintype.isPrimePow_card_of_field
  · have h0 : Nat.card F = 0 := by
      rw [not_finite_iff_infinite] at hfin
      exact Nat.card_eq_zero_of_infinite
    have h1 : ofPowerSeries (Nat.card F) f = 1 := by
      rw [h0]
      simp [ofPowerSeries, hf]
    rw [h1]
    exact isMultiplicative_one

/-- The first coefficient of the L-function of a Weierstrass curve over a number field is `1`. -/
theorem LFunction_one {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 := by
  unfold WeierstrassCurve.LFunction
  refine (isMultiplicative_eulerProduct _ fun v => ?_).map_one
  unfold WeierstrassCurve.localEulerFactor
  exact isMultiplicative_ofPowerSeries_card _ _ (by simp [WeierstrassCurve.localPowerSeries])

/-- The Hecke L-function of a weight-two cusp form with the coefficients of an elliptic curve
has a finite order of vanishing at `1`. -/
theorem exists_order (E : WeierstrassCurve.Affine ℚ) (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) :
    ∃ a : ℕ,
      (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 := by
  set L := ModularForm.L (two_pos : (0 : ℤ) < 2) f with hL
  set c : ℕ → ℂ := fun n => (E.LFunction n : ℂ) with hcdef
  have hdiff : Differentiable ℂ L := CuspForm.differentiable_L _ f
  have han : AnalyticAt ℂ L 1 := hdiff.analyticAt 1
  have heq : ∀ s : ℂ, 2 < s.re → L s = LSeries c s := fun s hs =>
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.hecke_eq_dirichlet_of_two_lt
      (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f c hc hs
  have hne : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    have hz : ∀ᶠ z in nhds (1 : ℂ), L z = 0 := analyticOrderAt_eq_top.mp htop
    have hzero : ∀ z : ℂ, L z = 0 := by
      have hA : AnalyticOnNhd ℂ L Set.univ := fun z _ => hdiff.analyticAt z
      have := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ (1 : ℂ)) hz
      exact fun z => this (Set.mem_univ z)
    have hev : (fun x : ℝ => LSeries c x) =ᶠ[Filter.atTop] 0 := by
      filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with x hx
      rw [← heq (x : ℂ) (by simpa using hx)]
      exact hzero _
    rcases LSeries_eventually_eq_zero_iff'.mp hev with h | h
    · have h1 := h 1 one_ne_zero
      simp only [hcdef] at h1
      rw [LFunction_one] at h1
      norm_num at h1
    · have hsum : LSeriesSummable c 3 := by
        have hs := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := (3 : ℂ))
          (by push_cast; norm_num)
        have he : LSeries.term c 3 =
            fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ (3 : ℂ) := by
          funext n
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · rw [LSeries.term_of_ne_zero hn.ne', hc n hn]
        rw [CongruenceSubgroup.strictWidthInfty_Gamma0 N] at hs
        unfold LSeriesSummable
        rw [he]
        exact hs.summable
      have := hsum.abscissaOfAbsConv_le
      rw [h] at this
      simp at this
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hne
  exact ⟨a, (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han).mp ha.symm⟩

end BSDOrder

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4.H1 := by
  intro E _ N _ f hc
  exact BSDOrder.exists_order E N f hc
