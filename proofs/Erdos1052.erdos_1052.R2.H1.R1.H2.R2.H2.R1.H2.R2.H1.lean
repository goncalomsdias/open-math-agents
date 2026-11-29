import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H2.R2
-- Credit: @goncalomsdias
-- No unitary perfect number has 2-adic valuation 5, four simple odd primes and a repeated odd
-- prime: the 2-adic count leaves at most six odd components, 3 and 11 divide n, every other
-- component is a simple prime 1 mod 4, and then the abundancy stays below 2.

namespace A5Step

open Finset

lemma prod_ge13 (T : Finset ℕ) (hT : ∀ p ∈ T, 13 ≤ p) :
    ∏ p ∈ T, (1 + (p : ℚ)) ≤ (14 / 13) ^ T.card * ∏ p ∈ T, (p : ℚ) := by
  calc ∏ p ∈ T, (1 + (p : ℚ)) ≤ ∏ p ∈ T, ((14 / 13) * (p : ℚ)) := by
        apply Finset.prod_le_prod
        · intro p _; positivity
        · intro p hp
          have : (13 : ℚ) ≤ p := by exact_mod_cast hT p hp
          linarith
    _ = (14 / 13) ^ T.card * ∏ p ∈ T, (p : ℚ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

lemma prod_mod4 (T : Finset ℕ) (m : ℕ) (hT : ∀ p ∈ T, p = 5 ∨ 13 ≤ p) (hc : T.card ≤ m + 1) :
    ∏ p ∈ T, (1 + (p : ℚ)) ≤ 6 / 5 * (14 / 13) ^ m * ∏ p ∈ T, (p : ℚ) := by
  classical
  have hD : (0 : ℚ) ≤ ∏ p ∈ T, (p : ℚ) := Finset.prod_nonneg (fun p _ => by positivity)
  by_cases h5 : 5 ∈ T
  · have hE : ∀ p ∈ T.erase 5, 13 ≤ p := by
      intro p hp
      obtain ⟨hne, hpT⟩ := Finset.mem_erase.mp hp
      rcases hT p hpT with h | h
      · exact absurd h hne
      · exact h
    have h1 := prod_ge13 (T.erase 5) hE
    have hcard : (T.erase 5).card ≤ m := by rw [Finset.card_erase_of_mem h5]; omega
    have hpow : (14 / 13 : ℚ) ^ (T.erase 5).card ≤ (14 / 13) ^ m :=
      pow_le_pow_right₀ (by norm_num) hcard
    have hDe : (0 : ℚ) ≤ ∏ p ∈ T.erase 5, (p : ℚ) := Finset.prod_nonneg (fun p _ => by positivity)
    have h2 : ∏ p ∈ T.erase 5, (1 + (p : ℚ)) ≤ (14 / 13) ^ m * ∏ p ∈ T.erase 5, (p : ℚ) :=
      le_trans h1 (mul_le_mul_of_nonneg_right hpow hDe)
    have eA := Finset.mul_prod_erase T (fun p : ℕ => 1 + (p : ℚ)) h5
    have eD := Finset.mul_prod_erase T (fun p : ℕ => (p : ℚ)) h5
    rw [← eA, ← eD]
    calc (1 + ((5 : ℕ) : ℚ)) * ∏ p ∈ T.erase 5, (1 + (p : ℚ))
        = 6 * ∏ p ∈ T.erase 5, (1 + (p : ℚ)) := by norm_num
      _ ≤ 6 * ((14 / 13) ^ m * ∏ p ∈ T.erase 5, (p : ℚ)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 6 / 5 * (14 / 13) ^ m * (((5 : ℕ) : ℚ) * ∏ p ∈ T.erase 5, (p : ℚ)) := by
          push_cast; ring
  · have hE : ∀ p ∈ T, 13 ≤ p := fun p hp => (hT p hp).resolve_left (fun h => h5 (h ▸ hp))
    have h1 := prod_ge13 T hE
    have hpow : (14 / 13 : ℚ) ^ T.card ≤ (14 / 13) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) hc
    have h2 := le_trans h1 (mul_le_mul_of_nonneg_right hpow hD)
    have hX : (0 : ℚ) ≤ (14 / 13) ^ m * ∏ p ∈ T, (p : ℚ) := mul_nonneg (by positivity) hD
    have h3 : (14 / 13 : ℚ) ^ (m + 1) * ∏ p ∈ T, (p : ℚ) ≤
        6 / 5 * (14 / 13) ^ m * ∏ p ∈ T, (p : ℚ) := by
      rw [pow_succ]; nlinarith
    linarith

lemma fin {w3 w11 A1 d3 d11 D1 c3 c11 c1 : ℚ} (hd3 : 0 < d3) (hd11 : 0 < d11) (hD1 : 0 < D1)
    (h3 : w3 ≤ c3 * d3) (h11 : w11 ≤ c11 * d11) (h1 : A1 ≤ c1 * D1)
    (hw11 : 0 ≤ w11) (hA1 : 0 ≤ A1) (hc3 : 0 ≤ c3) (hc11 : 0 ≤ c11)
    (hc : 33 * (c3 * c11 * c1) < 64)
    (heq : 33 * (w3 * (w11 * A1)) = 64 * (d3 * (d11 * D1))) : False := by
  have hX : 0 < d3 * (d11 * D1) := mul_pos hd3 (mul_pos hd11 hD1)
  have h2 : w11 * A1 ≤ c11 * d11 * (c1 * D1) := mul_le_mul h11 h1 hA1 (mul_nonneg hc11 hd11.le)
  have h4 : w3 * (w11 * A1) ≤ c3 * d3 * (c11 * d11 * (c1 * D1)) :=
    mul_le_mul h3 h2 (mul_nonneg hw11 hA1) (mul_nonneg hc3 hd3.le)
  have h5 : 33 * (c3 * c11 * c1) * (d3 * (d11 * D1)) < 64 * (d3 * (d11 * D1)) :=
    mul_lt_mul_of_pos_right hc hX
  have h6 : c3 * d3 * (c11 * d11 * (c1 * D1)) = c3 * c11 * c1 * (d3 * (d11 * D1)) := by ring
  rw [h6] at h4
  linarith

lemma abstract_core (O : Finset ℕ) (f : ℕ → ℕ)
    (hOmem : ∀ p ∈ O, p.Prime ∧ p ≠ 2 ∧ 0 < f p)
    (hvO : ∑ p ∈ O, (1 + p ^ f p).factorization 2 = 6)
    (hS4 : 4 ≤ (O.filter (fun p => f p = 1)).card)
    (hR : (O.filter (fun p => ¬ f p = 1)).Nonempty)
    (h3O : 3 ∈ O) (h11O : 11 ∈ O)
    (hbal : 33 * ∏ p ∈ O, (1 + p ^ f p) = 64 * ∏ p ∈ O, p ^ f p) : False := by
  classical
  have hodd : ∀ p ∈ O, p % 2 = 1 := fun p hp =>
    ((hOmem p hp).1.eq_two_or_odd).resolve_left (hOmem p hp).2.1
  have hvge1 : ∀ p ∈ O, 1 ≤ (1 + p ^ f p).factorization 2 := by
    intro p hp
    have hd : 2 ∣ 1 + p ^ f p := by
      have : (p ^ f p) % 2 = 1 := by rw [Nat.pow_mod, hodd p hp]; simp
      omega
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) hd
  have hvge2 : ∀ p ∈ O, f p = 1 → p % 4 = 3 → 2 ≤ (1 + p ^ f p).factorization 2 := by
    intro p hp hf1 h3
    have hd : 2 ^ 2 ∣ 1 + p ^ f p := by
      rw [hf1, pow_one]; apply Nat.dvd_of_mod_eq_zero; omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd
  have hsplit := Finset.sum_filter_add_sum_filter_not O (fun p => f p = 1)
    (fun p => (1 + p ^ f p).factorization 2)
  rw [hvO] at hsplit
  have hSge : (O.filter (fun p => f p = 1)).card +
      ((O.filter (fun p => f p = 1)).filter (fun p => p % 4 = 3)).card ≤
      ∑ p ∈ O.filter (fun p => f p = 1), (1 + p ^ f p).factorization 2 := by
    calc (O.filter (fun p => f p = 1)).card +
          ((O.filter (fun p => f p = 1)).filter (fun p => p % 4 = 3)).card
        = ∑ p ∈ O.filter (fun p => f p = 1), (1 + if p % 4 = 3 then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole,
            Nat.cast_id]
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpO, hf1⟩ := Finset.mem_filter.mp hp
          split_ifs with h
          · have := hvge2 p hpO hf1 h; omega
          · have := hvge1 p hpO; omega
  have hRge : (O.filter (fun p => ¬ f p = 1)).card ≤
      ∑ p ∈ O.filter (fun p => ¬ f p = 1), (1 + p ^ f p).factorization 2 := by
    calc (O.filter (fun p => ¬ f p = 1)).card
        = ∑ _p ∈ O.filter (fun p => ¬ f p = 1), 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun p hp => hvge1 p (Finset.mem_filter.mp hp).1)
  have hRpos : 1 ≤ (O.filter (fun p => ¬ f p = 1)).card := Finset.card_pos.mpr hR
  have hT3 : 3 ∈ ((O.filter (fun p => f p = 1)).filter (fun p => p % 4 = 3)) ∪
      O.filter (fun p => ¬ f p = 1) := by
    by_cases h : f 3 = 1
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h3O, h⟩, by norm_num⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h3O, h⟩)
  have hT11 : 11 ∈ ((O.filter (fun p => f p = 1)).filter (fun p => p % 4 = 3)) ∪
      O.filter (fun p => ¬ f p = 1) := by
    by_cases h : f 11 = 1
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h11O, h⟩, by norm_num⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h11O, h⟩)
  have hTcard : (((O.filter (fun p => f p = 1)).filter (fun p => p % 4 = 3)) ∪
      O.filter (fun p => ¬ f p = 1)).card ≤ 2 :=
    le_trans (Finset.card_union_le _ _) (by omega)
  have hTeq : ((O.filter (fun p => f p = 1)).filter (fun p => p % 4 = 3)) ∪
      O.filter (fun p => ¬ f p = 1) = ({3, 11} : Finset ℕ) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hT3
      · exact hT11
    · exact le_trans hTcard (by decide)
  have hS1 : ∀ p ∈ (O.erase 3).erase 11, f p = 1 ∧ (p = 5 ∨ 13 ≤ p) := by
    intro p hp
    obtain ⟨hne11, hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨hne3, hpO⟩ := Finset.mem_erase.mp hp'
    obtain ⟨hpp, hne2, -⟩ := hOmem p hpO
    have hnT : p ∉ ((O.filter (fun p => f p = 1)).filter (fun p => p % 4 = 3)) ∪
        O.filter (fun p => ¬ f p = 1) := by
      rw [hTeq, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hf1 : f p = 1 := by
      by_contra h
      exact hnT (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpO, h⟩))
    have h43 : p % 4 ≠ 3 := fun h =>
      hnT (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpO, hf1⟩, h⟩))
    have hodd' := hodd p hpO
    refine ⟨hf1, ?_⟩
    by_contra hcon
    obtain ⟨hc5, hlt⟩ := not_or.mp hcon
    have hlt' : p < 13 := by omega
    interval_cases p <;> first | omega | (exact absurd hpp (by norm_num))
  have hOcard : (O.filter (fun p => f p = 1)).card + (O.filter (fun p => ¬ f p = 1)).card =
      O.card := by
    have h := Finset.sum_filter_add_sum_filter_not O (fun p => f p = 1) (fun _ => 1)
    simpa using h
  have h11O' : 11 ∈ O.erase 3 := Finset.mem_erase.mpr ⟨by norm_num, h11O⟩
  have hS1card : ((O.erase 3).erase 11).card + 2 = O.card := by
    rw [Finset.card_erase_of_mem h11O', Finset.card_erase_of_mem h3O]
    omega
  have hS1O : ∀ p ∈ (O.erase 3).erase 11, p ∈ O := fun p hp =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
  have eA1 := Finset.mul_prod_erase O (fun p => 1 + p ^ f p) h3O
  have eA2 := Finset.mul_prod_erase (O.erase 3) (fun p => 1 + p ^ f p) h11O'
  have eD1 := Finset.mul_prod_erase O (fun p => p ^ f p) h3O
  have eD2 := Finset.mul_prod_erase (O.erase 3) (fun p => p ^ f p) h11O'
  have eA3 : ∏ p ∈ (O.erase 3).erase 11, (1 + p ^ f p) = ∏ p ∈ (O.erase 3).erase 11, (1 + p) :=
    Finset.prod_congr rfl (fun p hp => by rw [(hS1 p hp).1, pow_one])
  have eD3 : ∏ p ∈ (O.erase 3).erase 11, p ^ f p = ∏ p ∈ (O.erase 3).erase 11, p :=
    Finset.prod_congr rfl (fun p hp => by rw [(hS1 p hp).1, pow_one])
  have hbal' : 33 * ((1 + 3 ^ f 3) * ((1 + 11 ^ f 11) * ∏ p ∈ (O.erase 3).erase 11, (1 + p))) =
      64 * (3 ^ f 3 * (11 ^ f 11 * ∏ p ∈ (O.erase 3).erase 11, p)) := by
    rw [← eA3, ← eD3]
    have a1 : (1 + 3 ^ f 3) * ((1 + 11 ^ f 11) * ∏ p ∈ (O.erase 3).erase 11, (1 + p ^ f p)) =
        ∏ p ∈ O, (1 + p ^ f p) := by rw [← eA1, ← eA2]
    have a2 : 3 ^ f 3 * (11 ^ f 11 * ∏ p ∈ (O.erase 3).erase 11, p ^ f p) =
        ∏ p ∈ O, p ^ f p := by rw [← eD1, ← eD2]
    rw [a1, a2]; exact hbal
  have hq : (33 : ℚ) * ((1 + (3 : ℚ) ^ f 3) * ((1 + (11 : ℚ) ^ f 11) *
      ∏ p ∈ (O.erase 3).erase 11, (1 + (p : ℚ)))) =
      64 * ((3 : ℚ) ^ f 3 * ((11 : ℚ) ^ f 11 * ∏ p ∈ (O.erase 3).erase 11, (p : ℚ))) := by
    have h := congrArg (fun x : ℕ => (x : ℚ)) hbal'
    push_cast at h
    exact h
  have hD1 : (0 : ℚ) < ∏ p ∈ (O.erase 3).erase 11, (p : ℚ) :=
    Finset.prod_pos (fun p hp => by
      have := (hOmem p (hS1O p hp)).1.pos
      exact_mod_cast this)
  have hA1 : (0 : ℚ) ≤ ∏ p ∈ (O.erase 3).erase 11, (1 + (p : ℚ)) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have f3pos := (hOmem 3 h3O).2.2
  have f11pos := (hOmem 11 h11O).2.2
  have h11ge : (11 : ℚ) ≤ (11 : ℚ) ^ f 11 := by
    calc (11 : ℚ) = 11 ^ 1 := by norm_num
      _ ≤ 11 ^ f 11 := pow_le_pow_right₀ (by norm_num) f11pos
  by_cases hf3 : f 3 = 1
  · -- 3 is simple: 11 is repeated and three other primes remain
    have h3S3 : 3 ∈ (O.filter (fun p => f p = 1)).filter (fun p => p % 4 = 3) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h3O, hf3⟩, by norm_num⟩
    have hf11 : f 11 ≠ 1 := by
      intro h
      have h11S3 : 11 ∈ (O.filter (fun p => f p = 1)).filter (fun p => p % 4 = 3) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h11O, h⟩, by norm_num⟩
      have hsub : ({3, 11} : Finset ℕ) ⊆ (O.filter (fun p => f p = 1)).filter (fun p => p % 4 = 3) := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h3S3
        · exact h11S3
      have hc2 := Finset.card_le_card hsub
      have : ({3, 11} : Finset ℕ).card = 2 := by decide
      omega
    have hc1 : 1 ≤ ((O.filter (fun p => f p = 1)).filter (fun p => p % 4 = 3)).card :=
      Finset.card_pos.mpr ⟨3, h3S3⟩
    have hcard : ((O.erase 3).erase 11).card ≤ 2 + 1 := by omega
    have h1 := prod_mod4 ((O.erase 3).erase 11) 2 (fun p hp => (hS1 p hp).2) hcard
    have h121 : (121 : ℚ) ≤ (11 : ℚ) ^ f 11 := by
      calc (121 : ℚ) = 11 ^ 2 := by norm_num
        _ ≤ 11 ^ f 11 := pow_le_pow_right₀ (by norm_num) (by omega)
    refine fin (c3 := 4 / 3) (c11 := 122 / 121) (c1 := 6 / 5 * (14 / 13) ^ 2)
      (by positivity) (by positivity) hD1 ?_ ?_ h1 (by positivity) hA1 (by norm_num)
      (by norm_num) (by norm_num) hq
    · rw [hf3]; norm_num
    · linarith
  · -- 3 is repeated
    have hf3' : 2 ≤ f 3 := by omega
    have h9 : (9 : ℚ) ≤ (3 : ℚ) ^ f 3 := by
      calc (9 : ℚ) = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ f 3 := pow_le_pow_right₀ (by norm_num) hf3'
    have hcard : ((O.erase 3).erase 11).card ≤ 3 + 1 := by omega
    have h1 := prod_mod4 ((O.erase 3).erase 11) 3 (fun p hp => (hS1 p hp).2) hcard
    refine fin (c3 := 10 / 9) (c11 := 12 / 11) (c1 := 6 / 5 * (14 / 13) ^ 3)
      (by positivity) (by positivity) hD1 ?_ ?_ h1 (by positivity) hA1 (by norm_num)
      (by norm_num) (by norm_num) hq
    · linarith
    · linarith

lemma no_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h5 : n.factorization 2 = 5)
    (hS4 : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card)
    (hR : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).Nonempty) : False := by
  classical
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hpos.ne'
  have B : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0]; exact hsum
  have Dn := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, h5]; norm_num
  have hSe : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) =
      (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  have hRe : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) =
      (n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p = 1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]; tauto
  rw [hSe] at hS4
  rw [hRe] at hR
  have hvsum : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 = 6 := by
    calc ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2
        = (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 :=
          (Nat.factorization_prod_apply (fun _ _ => by omega)).symm
      _ = 6 := by
          rw [B, Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
            Nat.Prime.factorization_self Nat.prime_two, h5]
  have hv2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    rw [h5]; exact Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have hvO : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = 6 := by
    have h := Finset.add_sum_erase n.primeFactors
      (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem
    have h' : (1 + 2 ^ n.factorization 2).factorization 2 +
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := h
    omega
  have h33 : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← B]; exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  rw [h5] at h33
  have h3n : 3 ∣ n := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 3 2))
    (Dvd.dvd.trans (by norm_num : 3 ∣ 1 + 2 ^ 5) h33)
  have h11n : 11 ∣ n := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 11 2))
    (Dvd.dvd.trans (by norm_num : 11 ∣ 1 + 2 ^ 5) h33)
  have h3O : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨by norm_num, h3n, hn0⟩⟩
  have h11O : 11 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨by norm_num, h11n, hn0⟩⟩
  have hOmem : ∀ p ∈ n.primeFactors.erase 2, p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    intro p hp
    obtain ⟨hne, hpP⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpP
    exact ⟨hpp, hne, hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpP)⟩
  have hbal : 33 * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      64 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    have e1 := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
    have e2 := Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem
    have e1' : (1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := e1.trans B
    have e2' : 2 ^ n.factorization 2 *
        ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n := e2.trans Dn
    rw [h5] at e1' e2'
    norm_num at e1' e2'
    omega
  exact abstract_core (n.primeFactors.erase 2) (fun p => n.factorization p) hOmem hvO hS4 hR
    h3O h11O hbal

end A5Step

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R2.H1 := by
  refine ⟨0, fun n hn => ?_⟩
  intro S R h5 hS4 q hqR _ _ _ _
  exact (A5Step.no_five hn h5 hS4 ⟨q, hqR⟩).elim
