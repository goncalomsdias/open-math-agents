import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-! For every prime `q ≥ 1000` the set in the step is empty, so only `q = 3` and `5 ≤ q < 1000`
remain. Reason: when `q ≠ 3`, every prime of `S` other than `3` is `1` modulo `3`, each odd prime
`r ≠ q` dividing some `1 + p` lies in `S`, and each prime of `S` divides at most one `1 + p`. Hence
the primes of `S` below `512` are among `3` and thirteen explicit primes, and the reciprocals of the
primes above `512` are bounded by charging every prime to its least odd child (or to the pair of
exponents of `2` and `q` when it has none). The resulting bound on `∏ (1 + 1/p)` is below the value
`2^(a+1) q^e / ((1 + 2^a)(1 + q^e))` forced by the equation. -/

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1.H2
-- Credit: @goncalomsdias

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1

open Finset


/-- A product of distinct primes is not divisible by the square of a prime. -/
lemma not_sq_dvd_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (r : ℕ) (hr : r.Prime) :
    ¬ r * r ∣ ∏ z ∈ S, z := by
  intro h
  have h1 : r ∣ ∏ z ∈ S, z := dvd_trans (dvd_mul_right r r) h
  obtain ⟨z, hz, hzr⟩ := (hr.prime.dvd_finsetProd_iff _).mp h1
  have hz' : r = z := (Nat.prime_dvd_prime_iff_eq hr (hS z hz)).mp hzr
  subst hz'
  rw [← Finset.mul_prod_erase S (fun z => z) hz] at h
  have h2 : r ∣ ∏ z ∈ S.erase r, z := Nat.dvd_of_mul_dvd_mul_left hr.pos h
  obtain ⟨w, hw, hwr⟩ := (hr.prime.dvd_finsetProd_iff _).mp h2
  have hwS := Finset.mem_erase.mp hw
  exact hwS.1 ((Nat.prime_dvd_prime_iff_eq hr (hS w hwS.2)).mp hwr).symm

lemma closure_mem {q e a : ℕ} {S : Finset ℕ} (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime)
    (hE : (1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p)
    {p r : ℕ} (hp : p ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q) (hd : r ∣ 1 + p) :
    r ∈ S := by
  have h1 : r ∣ ∏ p ∈ S, (1 + p) := dvd_trans hd (Finset.dvd_prod_of_mem (fun p => 1 + p) hp)
  have h2 : r ∣ 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p := by rw [← hE]; exact dvd_mul_of_dvd_right h1 _
  rcases (hr.dvd_mul).mp h2 with h | h
  · rcases (hr.dvd_mul).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)) hr2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)) hrq
  · obtain ⟨z, hz, hzr⟩ := (hr.prime.dvd_finsetProd_iff _).mp h
    rw [(Nat.prime_dvd_prime_iff_eq hr (hS z hz)).mp hzr]; exact hz

lemma single_supplier {q e a : ℕ} {S : Finset ℕ} (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime)
    (hE : (1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p)
    {p p' r : ℕ} (hp : p ∈ S) (hp' : p' ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hd : r ∣ 1 + p) (hd' : r ∣ 1 + p') : p = p' := by
  by_contra hne
  have h9 : r * r ∣ ∏ z ∈ S, (1 + z) := by
    rw [← Finset.mul_prod_erase S (fun z => 1 + z) hp]
    exact mul_dvd_mul hd (dvd_trans hd' (Finset.dvd_prod_of_mem (fun z => 1 + z)
      (Finset.mem_erase.mpr ⟨fun h => hne h.symm, hp'⟩)))
  have hR : r * r ∣ 2 ^ (a + 1) * q ^ e * ∏ z ∈ S, z := by
    rw [← hE]; exact dvd_mul_of_dvd_right h9 _
  have hnd : ¬ r ∣ 2 ^ (a + 1) * q ^ e := by
    intro h
    rcases (hr.dvd_mul).mp h with h | h
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h))
  have hco : Nat.Coprime (r * r) (2 ^ (a + 1) * q ^ e) :=
    Nat.Coprime.mul_left ((hr.coprime_iff_not_dvd).mpr hnd) ((hr.coprime_iff_not_dvd).mpr hnd)
  exact not_sq_dvd_prod S hS r hr (hco.dvd_of_dvd_mul_left hR)

lemma ratio_eq {q e a : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hE : (1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) =
      ((2 : ℚ) ^ (a + 1) * (q : ℚ) ^ e) / ((1 + (2 : ℚ) ^ a) * (1 + (q : ℚ) ^ e)) := by
  have hpos : ∀ p ∈ S, (p : ℚ) ≠ 0 := fun p hp => by exact_mod_cast (hS p hp).ne_zero
  have h1 : ∏ p ∈ S, (1 + 1 / (p : ℚ)) = (∏ p ∈ S, (1 + (p : ℚ))) / ∏ p ∈ S, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have := hpos p hp
    field_simp
    ring
  have hEq : ((1 + (2 : ℚ) ^ a) * (1 + (q : ℚ) ^ e)) * ∏ p ∈ S, (1 + (p : ℚ)) =
      (2 : ℚ) ^ (a + 1) * (q : ℚ) ^ e * ∏ p ∈ S, (p : ℚ) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) hE
    push_cast at h
    exact h
  have hP : (∏ p ∈ S, (p : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hpos
  have hD : ((1 + (2 : ℚ) ^ a) * (1 + (q : ℚ) ^ e)) ≠ 0 := by positivity
  rw [h1, div_eq_div_iff hP hD]
  linear_combination hEq

lemma ratio_lower {q e a : ℕ} (hq : 1000 ≤ q) (he : 2 ≤ e) (ha : 5 ≤ a) :
    (2 : ℚ) * (32 / 33) * (1000000 / 1000001) ≤
      ((2 : ℚ) ^ (a + 1) * (q : ℚ) ^ e) / ((1 + (2 : ℚ) ^ a) * (1 + (q : ℚ) ^ e)) := by
  have hx : (32 : ℚ) ≤ (2 : ℚ) ^ a := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha
    norm_num at h; exact h
  have hq1 : (1000 : ℚ) ≤ q := by exact_mod_cast hq
  have hy : (1000000 : ℚ) ≤ (q : ℚ) ^ e := by
    calc (1000000 : ℚ) = 1000 ^ 2 := by norm_num
      _ ≤ (q : ℚ) ^ 2 := by gcongr
      _ ≤ (q : ℚ) ^ e := pow_le_pow_right₀ (by linarith) he
  rw [le_div_iff₀ (by positivity)]
  have e1 : (2 : ℚ) ^ (a + 1) = 2 * (2 : ℚ) ^ a := by rw [pow_succ]; ring
  rw [e1]
  have a1 : (32 / 33 : ℚ) * (1 + (2 : ℚ) ^ a) ≤ (2 : ℚ) ^ a := by linarith
  have a2 : (1000000 / 1000001 : ℚ) * (1 + (q : ℚ) ^ e) ≤ (q : ℚ) ^ e := by linarith
  have a3 := mul_le_mul a1 a2 (by positivity) (by positivity)
  linarith

/-- For nonnegative `x i` with sum below one, `∏ (1 + x i) ≤ 1 / (1 - ∑ x i)`. -/
lemma prod_one_add_le {ι : Type*} (s : Finset ι) (x : ι → ℚ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hs : ∑ i ∈ s, x i < 1) : (∏ i ∈ s, (1 + x i)) * (1 - ∑ i ∈ s, x i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha] at *
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hxs
    have ih' := ih hxs (by linarith)
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg (fun i hi => by linarith [hxs i hi])
    nlinarith [mul_nonneg hP (mul_nonneg hxa (add_nonneg hxa hsum))]

set_option maxRecDepth 100000 in
lemma primes_lt_512 : ∀ p < 512, p.Prime → p ≠ 2 → p % 3 ≠ 2 →
    p = 3 ∨ p ∈ ({7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499} : Finset ℕ) := by
  decide

lemma small_in_L {q e a : ℕ} {S : Finset ℕ} (hq : q.Prime) (hq1000 : 1000 ≤ q)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) (hmod : ∀ p ∈ S, p % 3 ≠ 2)
    (hE : (1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p) :
    ∀ p, p ∈ S → p < 512 → p = 3 ∨ p ∈ ({7, 13, 31, 61, 97, 103, 127, 181, 193, 223, 337, 433, 487} : Finset ℕ) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro hp hlt
  have hpp := (hS p hp).1
  have hp2 := (hS p hp).2.1
  have hp3 := hmod p hp
  have hodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hall : ∀ r, r.Prime → r ≠ 2 → r ∣ 1 + p → r = 3 ∨ r ∈ ({7, 13, 31, 61, 97, 103, 127, 181, 193, 223, 337, 433, 487} : Finset ℕ) := by
    intro r hr hr2 hd
    have hrodd : r % 2 = 1 := by
      rcases hr.eq_two_or_odd with h | h
      · exact absurd h hr2
      · exact h
    obtain ⟨k, hk⟩ := hd
    have hrle : r ≤ 1 + p := Nat.le_of_dvd (by omega) ⟨k, hk⟩
    have hk2 : k ≠ 1 := by
      intro h1; rw [h1, Nat.mul_one] at hk; omega
    have hk0 : k ≠ 0 := by
      intro h0; rw [h0, Nat.mul_zero] at hk; omega
    have hrlt : r < p := by
      have : 2 * r ≤ r * k := by
        have : 2 ≤ k := by omega
        calc 2 * r = r * 2 := by ring
          _ ≤ r * k := Nat.mul_le_mul_left r this
      have hr3 : 2 ≤ r := hr.two_le
      omega
    have hrS := closure_mem hq (fun p hp => (hS p hp).1) hE hp hr hr2 (by omega) ⟨k, hk⟩
    exact ih r hrlt hrS (by omega)
  rcases primes_lt_512 p hlt hpp hp2 hp3 with h | h
  · left; exact h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right; decide
  · right; decide
  · exact absurd (hall 5 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · right; decide
  · exact absurd (hall 19 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 11 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · right; decide
  · exact absurd (hall 17 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 37 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 5 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · right; decide
  · right; decide
  · exact absurd (hall 5 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · right; decide
  · exact absurd (hall 5 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 19 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 79 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 41 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · right; decide
  · right; decide
  · exact absurd (hall 5 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 53 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · right; decide
  · exact absurd (hall 5 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 11 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 17 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 139 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 71 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 11 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 157 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 83 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · right; decide
  · exact absurd (hall 5 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 23 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 11 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 5 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 199 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 5 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 211 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · right; decide
  · exact absurd (hall 5 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 229 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact absurd (hall 29 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · right; decide
  · exact absurd (hall 5 (by norm_num) (by norm_num) (by norm_num)) (by decide)

lemma geomIco (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) (m n : ℕ) :
    ∑ i ∈ Finset.Ico m n, x ^ i ≤ x ^ m / (1 - x) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h1 : ∑ k ∈ Finset.range (n - m), x ^ (m + k) = x ^ m * ∑ k ∈ Finset.range (n - m), x ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => pow_add x m k)
  rw [h1]
  have h2 := mul_neg_geom_sum x (n - m)
  have hpos : 0 < 1 - x := by linarith
  have h3 : ∑ k ∈ Finset.range (n - m), x ^ k ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ hpos]
    have : (1 : ℚ) - x ^ (n - m) ≤ 1 := by linarith [pow_nonneg hx0 (n - m)]
    linarith [h2]
  calc x ^ m * ∑ k ∈ Finset.range (n - m), x ^ k ≤ x ^ m * (1 / (1 - x)) :=
        mul_le_mul_of_nonneg_left h3 (pow_nonneg hx0 m)
    _ = x ^ m / (1 - x) := by ring

lemma leaf_form {q p : ℕ} (hq2 : q ≠ 2)
    (hleaf : ∀ r, r.Prime → r ∣ 1 + p → r = 2 ∨ r = q) :
    1 + p = 2 ^ (1 + p).factorization 2 * q ^ (1 + p).factorization q := by
  have hn : 1 + p ≠ 0 := by omega
  have hsupp : (1 + p).factorization.support ⊆ ({2, q} : Finset ℕ) := by
    intro r hr
    rw [Nat.support_factorization] at hr
    have h := Nat.mem_primeFactors.mp hr
    rcases hleaf r h.1 h.2.1 with h | h <;> simp [h]
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod_of_support_subset _ hsupp _ (by intros; simp)] at h
  rw [Finset.prod_pair hq2.symm] at h
  exact h.symm

lemma leaf_sum {q : ℕ} (hq1000 : 1000 ≤ q) (Lf : Finset ℕ) (hge : ∀ p ∈ Lf, 512 ≤ p)
    (hform : ∀ p ∈ Lf, ∃ v k : ℕ, 1 ≤ v ∧ 1 + p = 2 ^ v * q ^ k) :
    ∑ p ∈ Lf, (1 / (p : ℚ)) ≤ 1 / 256 + 2 / 999 := by
  classical
  choose! v k hvk using hform
  set V : ℕ := Lf.sup id + 2 with hV
  have hqq : (1000 : ℚ) ≤ q := by exact_mod_cast hq1000
  have hq0 : (0 : ℚ) < q := by linarith
  have hple : ∀ p ∈ Lf, p ≤ Lf.sup id := fun p hp => Finset.le_sup (f := id) hp
  have hvV : ∀ p ∈ Lf, v p < V := by
    intro p hp
    have h1 : 2 ^ v p ≤ 1 + p := by
      rw [(hvk p hp).2]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have h2 : v p < 2 ^ v p := Nat.lt_two_pow_self
    have := hple p hp
    omega
  have hkV : ∀ p ∈ Lf, k p < V := by
    intro p hp
    have h1 : q ^ k p ≤ 1 + p := by
      rw [(hvk p hp).2]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by norm_num))
    have h2 : k p < q ^ k p := Nat.lt_pow_self (by omega)
    have := hple p hp
    omega
  let h : ℕ × ℕ → ℚ := fun x => 2 * (1 / 2 : ℚ) ^ x.1 * (1 / (q : ℚ)) ^ x.2
  have hh0 : ∀ x, 0 ≤ h x := fun x => by positivity
  have hterm : ∀ p ∈ Lf, (1 / (p : ℚ)) ≤ h (v p, k p) := by
    intro p hp
    have hp512 : (512 : ℚ) ≤ p := by exact_mod_cast hge p hp
    have he : ((1 + p : ℕ) : ℚ) = (2 : ℚ) ^ v p * (q : ℚ) ^ k p := by
      have := congrArg (fun n : ℕ => (n : ℚ)) (hvk p hp).2
      push_cast at this ⊢; exact this
    have hval : h (v p, k p) = 2 / ((1 + p : ℕ) : ℚ) := by
      rw [he]; simp only [h, one_div, inv_pow]; field_simp
    rw [hval]; push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hinj : Set.InjOn (fun p => (v p, k p)) (Lf : Set ℕ) := by
    intro p hp p' hp' heq
    have e1 : v p = v p' := congrArg Prod.fst heq
    have e2 : k p = k p' := congrArg Prod.snd heq
    have a1 := (hvk p hp).2
    have a2 := (hvk p' hp').2
    rw [e1, e2] at a1
    omega
  set B1 : Finset (ℕ × ℕ) := Finset.Ico 10 V ×ˢ ({0} : Finset ℕ) with hB1
  set B2 : Finset (ℕ × ℕ) := Finset.Ico 1 V ×ˢ Finset.Ico 1 V with hB2
  have hsub : Lf.image (fun p => (v p, k p)) ⊆ B1 ∪ B2 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hv1 := (hvk p hp).1
    have hveq := (hvk p hp).2
    have hvlt := hvV p hp
    have hklt := hkV p hp
    rw [Finset.mem_union]
    by_cases hk0 : k p = 0
    · left
      rw [hB1, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton]
      refine ⟨⟨?_, hvlt⟩, hk0⟩
      by_contra hlt
      have hv9 : v p ≤ 9 := by omega
      have : 2 ^ v p ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hv9
      rw [hk0, pow_zero, Nat.mul_one] at hveq
      have := hge p hp
      omega
    · right
      rw [hB2, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
      exact ⟨⟨hv1, hvlt⟩, by omega, hklt⟩
  have hdisj : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [hB1, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton] at h1
    simp only [hB2, Finset.mem_product, Finset.mem_Ico] at h2
    omega
  have hx2 : (1 / (q : ℚ)) < 1 := by rw [div_lt_one hq0]; linarith
  have s1 : ∑ x ∈ B1, h x ≤ 1 / 256 := by
    rw [hB1, Finset.sum_product]
    have : ∀ a ∈ Finset.Ico 10 V, ∑ b ∈ ({0} : Finset ℕ), h (a, b) = 2 * (1 / 2 : ℚ) ^ a := by
      intro a _; simp [h]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    have g := geomIco (1 / 2 : ℚ) (by norm_num) (by norm_num) 10 V
    norm_num at g ⊢
    linarith
  have s2 : ∑ x ∈ B2, h x ≤ 2 / 999 := by
    rw [hB2, Finset.sum_product]
    have : ∀ a ∈ Finset.Ico 1 V, ∑ b ∈ Finset.Ico 1 V, h (a, b) =
        2 * (1 / 2 : ℚ) ^ a * ∑ b ∈ Finset.Ico 1 V, (1 / (q : ℚ)) ^ b := by
      intro a _; simp only [h]; rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    have g1 := geomIco (1 / 2 : ℚ) (by norm_num) (by norm_num) 1 V
    have g2 := geomIco (1 / (q : ℚ)) (by positivity) hx2 1 V
    have g1' : ∑ a ∈ Finset.Ico 1 V, 2 * (1 / 2 : ℚ) ^ a ≤ 2 := by
      rw [← Finset.mul_sum]; norm_num at g1 ⊢; linarith
    have g2' : ∑ b ∈ Finset.Ico 1 V, (1 / (q : ℚ)) ^ b ≤ 1 / 999 := by
      refine le_trans g2 ?_
      rw [pow_one, div_le_div_iff₀ (by linarith [hx2]) (by norm_num)]
      have : (1 / (q : ℚ)) * q = 1 := by field_simp
      nlinarith
    have n1 : 0 ≤ ∑ a ∈ Finset.Ico 1 V, 2 * (1 / 2 : ℚ) ^ a :=
      Finset.sum_nonneg (fun a _ => by positivity)
    have n2 : 0 ≤ ∑ b ∈ Finset.Ico 1 V, (1 / (q : ℚ)) ^ b :=
      Finset.sum_nonneg (fun b _ => by positivity)
    calc (∑ a ∈ Finset.Ico 1 V, 2 * (1 / 2 : ℚ) ^ a) * ∑ b ∈ Finset.Ico 1 V, (1 / (q : ℚ)) ^ b
        ≤ 2 * (1 / 999) := mul_le_mul g1' g2' n2 (by norm_num)
      _ = 2 / 999 := by norm_num
  calc ∑ p ∈ Lf, (1 / (p : ℚ)) ≤ ∑ p ∈ Lf, h (v p, k p) := Finset.sum_le_sum hterm
    _ = ∑ x ∈ Lf.image (fun p => (v p, k p)), h x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ B1 ∪ B2, h x := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hh0 x)
    _ = ∑ x ∈ B1, h x + ∑ x ∈ B2, h x := Finset.sum_union hdisj
    _ ≤ 1 / 256 + 2 / 999 := add_le_add s1 s2

lemma prod_le_of_subset {A B : Finset ℕ} (h : A ⊆ B) (f : ℕ → ℚ) (h1 : ∀ p ∈ B, 1 ≤ f p) :
    ∏ p ∈ A, f p ≤ ∏ p ∈ B, f p := by
  classical
  rw [← Finset.prod_sdiff h]
  have hA : 0 ≤ ∏ p ∈ A, f p := Finset.prod_nonneg (fun p hp => by linarith [h1 p (h hp)])
  have hD : 1 ≤ ∏ p ∈ B \ A, f p := by
    apply Finset.prod_induction _ (fun x => 1 ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    intro p hp; exact h1 p (Finset.mem_sdiff.mp hp).1
  nlinarith

lemma tail_bound {q e a : ℕ} {S : Finset ℕ} (hq : q.Prime) (hq1000 : 1000 ≤ q)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) (hmod : ∀ p ∈ S, p % 3 ≠ 2)
    (hE : (1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p) :
    ∑ p ∈ S.filter (fun p => 512 ≤ p), (1 / (p : ℚ)) ≤
      (13 / 512 + 1 / 256 + 2 / 999) * (1023 / 511) := by
  classical
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hoddS : ∀ p ∈ S, p % 2 = 1 := by
    intro p hp
    rcases (hSp p hp).eq_two_or_odd with h | h
    · exact absurd h (hS p hp).2.1
    · exact h
  set T := S.filter (fun p => 512 ≤ p) with hT
  let Int : ℕ → Prop := fun p => ∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ r ∣ 1 + p
  let c : ℕ → ℕ := fun p => if h : Int p then Nat.find h else 0
  have hc : ∀ p, Int p → (c p).Prime ∧ c p ≠ 2 ∧ c p ≠ q ∧ c p ∣ 1 + p := by
    intro p h
    have : c p = Nat.find h := by simp only [c, dif_pos h]
    rw [this]; exact Nat.find_spec h
  have hTS : ∀ p ∈ T, p ∈ S ∧ 512 ≤ p := fun p hp => Finset.mem_filter.mp hp
  have hcS : ∀ p ∈ T, Int p → c p ∈ S := fun p hp h =>
    closure_mem hq hSp hE (hTS p hp).1 (hc p h).1 (hc p h).2.1 (hc p h).2.2.1 (hc p h).2.2.2
  have hc2 : ∀ p ∈ T, Int p → 2 * c p ≤ 1 + p := by
    intro p hp h
    obtain ⟨hcp, hcne2, -, k, hk⟩ := hc p h
    have hpodd := hoddS p (hTS p hp).1
    have hcodd : c p % 2 = 1 := by
      rcases hcp.eq_two_or_odd with h' | h'
      · exact absurd h' hcne2
      · exact h'
    have hk1 : k ≠ 1 := by
      intro h1; rw [h1, Nat.mul_one] at hk; omega
    have hk0 : k ≠ 0 := by
      intro h0; rw [h0, Nat.mul_zero] at hk; omega
    have hk2 : 2 ≤ k := by omega
    calc 2 * c p = c p * 2 := by ring
      _ ≤ c p * k := Nat.mul_le_mul_left _ hk2
      _ = 1 + p := hk.symm
  have hcinj : ∀ p ∈ T, ∀ p' ∈ T, Int p → Int p' → c p = c p' → p = p' := by
    intro p hp p' hp' h h' heq
    exact single_supplier hq hSp hE (hTS p hp).1 (hTS p' hp').1 (hc p h).1 (hc p h).2.1
      (hc p h).2.2.1 (hc p h).2.2.2 (heq ▸ (hc p' h').2.2.2)
  set X := ∑ p ∈ T, (1 / (p : ℚ)) with hX
  have hsplit : ∑ p ∈ T.filter Int, (1 / (p : ℚ)) + ∑ p ∈ T.filter (fun p => ¬ Int p), (1 / (p : ℚ))
      = X := Finset.sum_filter_add_sum_filter_not T Int _
  have hleaf : ∑ p ∈ T.filter (fun p => ¬ Int p), (1 / (p : ℚ)) ≤ 1 / 256 + 2 / 999 := by
    apply leaf_sum hq1000
    · intro p hp; exact (hTS p (Finset.mem_filter.mp hp).1).2
    · intro p hp
      obtain ⟨hpT, hnI⟩ := Finset.mem_filter.mp hp
      have hq2 : q ≠ 2 := by omega
      have hall : ∀ r, r.Prime → r ∣ 1 + p → r = 2 ∨ r = q := by
        intro r hr hd
        by_contra hcon
        have hcon' := not_or.mp hcon
        exact hnI ⟨r, hr, hcon'.1, hcon'.2, hd⟩
      have hpodd := hoddS p (hTS p hpT).1
      have h2 : 2 ∣ 1 + p := by omega
      exact ⟨(1 + p).factorization 2, (1 + p).factorization q,
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2, leaf_form hq2 hall⟩
  set Ti := T.filter Int with hTi
  have hsplit2 : ∑ p ∈ Ti.filter (fun p => c p < 512), (1 / (p : ℚ)) +
      ∑ p ∈ Ti.filter (fun p => ¬ c p < 512), (1 / (p : ℚ)) = ∑ p ∈ Ti, (1 / (p : ℚ)) :=
    Finset.sum_filter_add_sum_filter_not Ti _ _
  have hTi_mem : ∀ p ∈ Ti, p ∈ T ∧ Int p := fun p hp => Finset.mem_filter.mp hp
  have hsmall : ∑ p ∈ Ti.filter (fun p => c p < 512), (1 / (p : ℚ)) ≤ 13 / 512 := by
    have hcard : (Ti.filter (fun p => c p < 512)).card ≤
        ({7, 13, 31, 61, 97, 103, 127, 181, 193, 223, 337, 433, 487} : Finset ℕ).card := by
      apply Finset.card_le_card_of_injOn c
      · intro p hp
        obtain ⟨hpTi, hlt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨hpT, hI⟩ := hTi_mem p hpTi
        rcases small_in_L hq hq1000 hS hmod hE (c p) (hcS p hpT hI) hlt with h3 | hL
        · exfalso
          have hd := (hc p hI).2.2.2
          rw [h3] at hd
          have := hmod p (hTS p hpT).1
          omega
        · exact Finset.mem_coe.mpr hL
      · intro p hp p' hp' heq
        obtain ⟨hpTi, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨hpTi', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp')
        exact hcinj p (hTi_mem p hpTi).1 p' (hTi_mem p' hpTi').1 (hTi_mem p hpTi).2
          (hTi_mem p' hpTi').2 heq
    have hcard' : ((Ti.filter (fun p => c p < 512)).card : ℚ) ≤ 13 := by
      have : (Ti.filter (fun p => c p < 512)).card ≤ 13 := le_trans hcard (by decide)
      exact_mod_cast this
    have hterm : ∀ p ∈ Ti.filter (fun p => c p < 512), (1 / (p : ℚ)) ≤ 1 / 512 := by
      intro p hp
      have h512 := (hTS p (hTi_mem p (Finset.mem_filter.mp hp).1).1).2
      have : (512 : ℚ) ≤ p := by exact_mod_cast h512
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [nsmul_eq_mul] at this
    linarith
  have hbig : ∑ p ∈ Ti.filter (fun p => ¬ c p < 512), (1 / (p : ℚ)) ≤ 512 / 1023 * X := by
    have hmem : ∀ p ∈ Ti.filter (fun p => ¬ c p < 512), p ∈ T ∧ Int p ∧ 512 ≤ c p := by
      intro p hp
      obtain ⟨hpTi, hnlt⟩ := Finset.mem_filter.mp hp
      exact ⟨(hTi_mem p hpTi).1, (hTi_mem p hpTi).2, by omega⟩
    have hterm : ∀ p ∈ Ti.filter (fun p => ¬ c p < 512),
        (1 / (p : ℚ)) ≤ 512 / 1023 * (1 / ((c p : ℕ) : ℚ)) := by
      intro p hp
      obtain ⟨hpT, hI, hcge⟩ := hmem p hp
      have h2 := hc2 p hpT hI
      have hcq : (512 : ℚ) ≤ ((c p : ℕ) : ℚ) := by exact_mod_cast hcge
      have hpq : (2 : ℚ) * ((c p : ℕ) : ℚ) ≤ 1 + (p : ℚ) := by exact_mod_cast h2
      have hp0 : (0 : ℚ) < p := by linarith
      have hc0 : (0 : ℚ) < ((c p : ℕ) : ℚ) := by linarith
      rw [mul_one_div, div_le_div_iff₀ hp0 hc0]
      linarith
    have hinj : Set.InjOn c (Ti.filter (fun p => ¬ c p < 512) : Set ℕ) := by
      intro p hp p' hp' heq
      obtain ⟨hpT, hI, -⟩ := hmem p (Finset.mem_coe.mp hp)
      obtain ⟨hpT', hI', -⟩ := hmem p' (Finset.mem_coe.mp hp')
      exact hcinj p hpT p' hpT' hI hI' heq
    have hsub : (Ti.filter (fun p => ¬ c p < 512)).image c ⊆ T := by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hpT, hI, hcge⟩ := hmem p hp
      exact Finset.mem_filter.mpr ⟨hcS p hpT hI, hcge⟩
    calc ∑ p ∈ Ti.filter (fun p => ¬ c p < 512), (1 / (p : ℚ))
        ≤ ∑ p ∈ Ti.filter (fun p => ¬ c p < 512), 512 / 1023 * (1 / ((c p : ℕ) : ℚ)) :=
          Finset.sum_le_sum hterm
      _ = ∑ r ∈ (Ti.filter (fun p => ¬ c p < 512)).image c, 512 / 1023 * (1 / (r : ℚ)) :=
          (Finset.sum_image (f := fun r : ℕ => (512 : ℚ) / 1023 * (1 / (r : ℚ))) hinj).symm
      _ ≤ ∑ r ∈ T, 512 / 1023 * (1 / (r : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => by positivity)
      _ = 512 / 1023 * X := by rw [hX, Finset.mul_sum]
  linarith

theorem no_solution {q e a : ℕ} {S : Finset ℕ} (hq : q.Prime) (hq1000 : 1000 ≤ q) (he : 2 ≤ e)
    (ha : 5 ≤ a) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) (hmod : ∀ p ∈ S, p % 3 ≠ 2)
    (hE : (1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p) :
    False := by
  classical
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hr := ratio_eq hSp hE
  have hl := ratio_lower hq1000 he ha
  have ht := tail_bound hq hq1000 hS hmod hE
  have hf1 : ∀ p : ℕ, (1 : ℚ) ≤ 1 + 1 / (p : ℚ) := fun p => by
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith
  have hprod := Finset.prod_filter_mul_prod_filter_not S (fun p => 512 ≤ p)
    (fun p => 1 + 1 / (p : ℚ))
  have hsm : ∏ p ∈ S.filter (fun p => ¬ 512 ≤ p), (1 + 1 / (p : ℚ)) ≤
      ∏ p ∈ ({3, 7, 13, 31, 61, 97, 103, 127, 181, 193, 223, 337, 433, 487} : Finset ℕ),
        (1 + 1 / (p : ℚ)) := by
    apply prod_le_of_subset _ _ (fun p _ => hf1 p)
    intro p hp
    obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
    rcases small_in_L hq hq1000 hS hmod hE p hpS (by omega) with h | h
    · rw [h]; decide
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      tauto
  have hW : ∏ p ∈ ({3, 7, 13, 31, 61, 97, 103, 127, 181, 193, 223, 337, 433, 487} : Finset ℕ),
      (1 + 1 / (p : ℚ)) = 39330711148200722432 / 21724495798588603599 := by
    norm_num [Finset.prod_insert]
  rw [hW] at hsm
  have hX1 : ∑ p ∈ S.filter (fun p => 512 ≤ p), (1 / (p : ℚ)) < 1 := by
    refine lt_of_le_of_lt ht ?_
    norm_num
  have hbig := prod_one_add_le (S.filter (fun p => 512 ≤ p)) (fun p => 1 / (p : ℚ))
    (fun p _ => by positivity) hX1
  have hPT0 : 0 ≤ ∏ p ∈ S.filter (fun p => 512 ≤ p), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg (fun p _ => by linarith [hf1 p])
  have hPs0 : 0 ≤ ∏ p ∈ S.filter (fun p => ¬ 512 ≤ p), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg (fun p _ => by linarith [hf1 p])
  set PT := ∏ p ∈ S.filter (fun p => 512 ≤ p), (1 + 1 / (p : ℚ)) with hPT
  set Ps := ∏ p ∈ S.filter (fun p => ¬ 512 ≤ p), (1 + 1 / (p : ℚ)) with hPs
  set X := ∑ p ∈ S.filter (fun p => 512 ≤ p), (1 / (p : ℚ)) with hXd
  have hl' : (2 : ℚ) * (32 / 33) * (1000000 / 1000001) ≤ PT * Ps := by
    rw [hprod, hr]; exact hl
  have h1 : PT * (1 - (13 / 512 + 1 / 256 + 2 / 999) * (1023 / 511)) ≤ 1 := by
    have : PT * (1 - (13 / 512 + 1 / 256 + 2 / 999) * (1023 / 511)) ≤ PT * (1 - X) :=
      mul_le_mul_of_nonneg_left (by linarith) hPT0
    linarith
  have h2 : PT * Ps ≤ PT * (39330711148200722432 / 21724495798588603599) :=
    mul_le_mul_of_nonneg_left hsm hPT0
  have hpos : (0 : ℚ) < 1 - (13 / 512 + 1 / 256 + 2 / 999) * (1023 / 511) := by norm_num
  have h3 : (2 : ℚ) * (32 / 33) * (1000000 / 1000001) *
      (1 - (13 / 512 + 1 / 256 + 2 / 999) * (1023 / 511)) ≤
      39330711148200722432 / 21724495798588603599 := by
    have := mul_le_mul_of_nonneg_right (le_trans hl' h2) hpos.le
    have hh : PT * (39330711148200722432 / 21724495798588603599) *
        (1 - (13 / 512 + 1 / 256 + 2 / 999) * (1023 / 511)) ≤
        39330711148200722432 / 21724495798588603599 := by
      have := mul_le_mul_of_nonneg_right h1
        (by norm_num : (0 : ℚ) ≤ 39330711148200722432 / 21724495798588603599)
      linarith
    linarith
  norm_num at h3


-- The step for the prime 3.
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    q = 3 →
    {a : ℕ | 5 ≤ a ∧ Odd a ∧
      (q ≠ 3 → ¬ 3 ∣ a ∧
        (a.primeFactors.filter (fun d => d % 6 = 5)).card ≤ (if q % 3 = 2 then 1 else 0)) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) ∧
        (q ≠ 3 → 3 ∈ S ∧ ∀ p ∈ S, p % 3 ≠ 2) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

-- The step for the primes from 5 to 997.
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    q ≠ 3 → q < 1000 →
    {a : ℕ | 5 ≤ a ∧ Odd a ∧
      (q ≠ 3 → ¬ 3 ∣ a ∧
        (a.primeFactors.filter (fun d => d % 6 = 5)).card ≤ (if q % 3 = 2 then 1 else 0)) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) ∧
        (q ≠ 3 → 3 ∈ S ∧ ∀ p ∈ S, p % 3 ≠ 2) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 q e hq hq2 he hev h9 h4 hsq
  by_cases h3 : q = 3
  · exact h1 q e hq hq2 he hev h9 h4 hsq h3
  by_cases hlt : q < 1000
  · exact h2 q e hq hq2 he hev h9 h4 hsq h3 hlt
  refine Set.Finite.subset Set.finite_empty ?_
  intro a ha
  exfalso
  obtain ⟨ha5, -, -, -, -, S, -, -, hS, -, h3S, -, -, hE⟩ := ha
  exact no_solution hq (by omega) he ha5 hS (h3S h3).2 hE

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1
