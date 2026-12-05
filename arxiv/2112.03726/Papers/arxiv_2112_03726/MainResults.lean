module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom (with an appendix co-written
   by Bhavik Mehta), "On a density conjecture about unit fractions", arXiv:2112.03726 (v2),
   https://arxiv.org/abs/2112.03726. Original paper copyright (c) 2021 Thomas F. Bloom, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03726.Iterative
public import Papers.arxiv_2112_03726.Sieve

import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Density, Quantitative, and Colouring Theorems for Unit Fractions

This module deduces the main qualitative, quantitative, extremal, and colouring results on finite
sets of unit fractions summing to $1$ under standard Lean axioms for `arXiv:2112.03726v2`.

## Main declarations

- **Prime-divisor unit-fraction extraction**:
  `Papers.arxiv_2112_03726.eventually_exists_subset_recSum_eq_one_of_prime_div`: for sufficiently
  large $N$, any smooth, $\omega$-regular set $A \subseteq [N^{1 - 1/\log\log N}, N]$ with
  $R(A) \ge (\log N)^{1/200}$ whose elements each have a prime factor
  $p \in [5, (\log N)^{1/500}]$ contains $S \subseteq A$ with $R(S) = 1$.
- **Quantitative reciprocal-sum threshold and bounds on $\lambda(N)$**:
  `Papers.arxiv_2112_03726.exists_const_eventually_exists_subset_recSum_eq_one`,
  `Papers.arxiv_2112_03726.exists_const_forall_sixteen_le_exists_subset_recSum_eq_one`,
  `Papers.arxiv_2112_03726.exists_const_eventually_maxUnitFracAvoid_le`, and
  `Papers.arxiv_2112_03726.exists_consts_eventually_maxUnitFracAvoid_bounds`.
- **Erdős–Graham density criterion and logarithmic-density consequence**:
  `Papers.arxiv_2112_03726.exists_finset_recSum_eq_one_of_upperNaturalDensity_pos`,
  `Papers.arxiv_2112_03726.exists_finset_recSum_eq_one_of_hasAsymptoticDensity_pos`, and
  `Papers.arxiv_2112_03726.exists_finset_recSum_eq_one_of_upperLogarithmicDensity_pos`.
- **Natural density of $[2, \infty)$ and Croot's colouring theorem**:
  `Papers.arxiv_2112_03726.hasAsymptoticDensity_Ici_two`,
  `Papers.arxiv_2112_03726.lowerAsymptoticDensity_Ici_two_eq_one`,
  `Papers.arxiv_2112_03726.upperNaturalDensity_Ici_two_eq_one`,
  `Papers.arxiv_2112_03726.exists_monochromatic_finset_recSum_eq_one`, and
  `Papers.arxiv_2112_03726.exists_monochromatic_finset_recSum_eq_one_on_Ici`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.03726v2`):
- Lines 62–64: `exists_monochromatic_finset_recSum_eq_one` and
  `exists_monochromatic_finset_recSum_eq_one_on_Ici`.
- Lines 70–76 & 262–278 & 624–627:
  `exists_finset_recSum_eq_one_of_upperNaturalDensity_pos`,
  `exists_finset_recSum_eq_one_of_hasAsymptoticDensity_pos`, and
  `exists_finset_recSum_eq_one_of_upperLogarithmicDensity_pos`.
- Lines 77–84 & 215–240 & 634–638:
  `exists_const_eventually_exists_subset_recSum_eq_one`,
  `exists_const_forall_sixteen_le_exists_subset_recSum_eq_one`,
  `exists_const_eventually_maxUnitFracAvoid_le`, and
  `exists_consts_eventually_maxUnitFracAvoid_bounds`.
- Lines 181–198:
  `eventually_exists_subset_recSum_eq_one_of_prime_div`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped ArithmeticFunction Topology

namespace Papers.arxiv_2112_03726

/-! ### Part 1: Combinatorial Disjoint-Union Helpers and Prime-Divisor Extraction -/

section PrimeDivExtraction

private lemma recSum_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Finset ℕ) :
    recSum (s.biUnion f) ≤ ∑ i ∈ s, recSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [recSum_union_le (f a) (s.biUnion f)]

private lemma cast_recSum_mono {A B : Finset ℕ} (h : A ⊆ B) :
    (recSum A : ℝ) ≤ (recSum B : ℝ) :=
  (Rat.cast_le (K := ℝ)).mpr (recSum_mono h)

private lemma cast_recSum_union_le (A B : Finset ℕ) :
    (recSum (A ∪ B) : ℝ) ≤ (recSum A : ℝ) + (recSum B : ℝ) := by
  simpa only [Rat.cast_add] using (Rat.cast_le (K := ℝ)).mpr (recSum_union_le A B)

private lemma cast_recSum_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Finset ℕ) :
    (recSum (s.biUnion f) : ℝ) ≤ ∑ i ∈ s, (recSum (f i) : ℝ) := by
  simpa only [Rat.cast_sum] using (Rat.cast_le (K := ℝ)).mpr (recSum_biUnion_le s f)

private lemma cast_recSum_sdiff {A B : Finset ℕ} (h : B ⊆ A) :
    (recSum (A \ B) : ℝ) = (recSum A : ℝ) - (recSum B : ℝ) := by
  simpa only [Rat.cast_sub] using congrArg (Rat.cast (K := ℝ)) (recSum_sdiff h)

private lemma recSum_biUnion_eq_one_of_card_eq {S_seq : ℕ → Finset ℕ} {J : Finset ℕ} {d : ℕ}
    (hd : 1 ≤ d) (hdisj : (J : Set ℕ).PairwiseDisjoint S_seq) (hcard : J.card = d)
    (hrec : ∀ i ∈ J, recSum (S_seq i) = 1 / (d : ℚ)) :
    recSum (J.biUnion S_seq) = 1 := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [recSum_biUnion hdisj, Finset.sum_congr rfl hrec, Finset.sum_const, hcard, nsmul_eq_mul,
    mul_one_div_cancel hd0]

private lemma exists_subset_recSum_eq_one_of_one_div_step {A : Finset ℕ} {D : ℕ} {R₀ : ℝ}
    (hrec : (D : ℝ) + R₀ ≤ (recSum A : ℝ))
    (hstep : ∀ B ⊆ A, R₀ ≤ (recSum B : ℝ) →
      ∃ S ⊆ B, ∃ d ∈ Finset.Icc 1 D, recSum S = 1 / (d : ℚ)) :
    ∃ S ⊆ A, recSum S = 1 := by
  have hchain : ∀ k : ℕ,
      (∃ S ⊆ A, recSum S = 1) ∨
      (∃ (S_seq : ℕ → Finset ℕ) (d_seq : ℕ → ℕ),
        (∀ i < k, S_seq i ⊆ A) ∧
        ((Finset.range k : Set ℕ).PairwiseDisjoint S_seq) ∧
        (∀ i < k, d_seq i ∈ Finset.Icc 1 D ∧ recSum (S_seq i) = 1 / (d_seq i : ℚ)) ∧
        (∀ d ∈ Finset.Icc 1 D, ((Finset.range k).filter (fun i ↦ d_seq i = d)).card < d)) := by
    intro k
    induction k with
    | zero =>
      refine Or.inr ⟨fun _ ↦ ∅, fun _ ↦ 1, by simp, by simp, by simp, fun d hd ↦ ?_⟩
      have hd1 := (Finset.mem_Icc.mp hd).1
      simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty]
      omega
    | succ k ih =>
      rcases ih with hdone | ⟨S_seq, d_seq, hsub, hdisj, hd_mem, hmult⟩
      · exact Or.inl hdone
      · set U : Finset ℕ := (Finset.range k).biUnion S_seq
        have hU_sub : U ⊆ A := Finset.biUnion_subset.mpr fun i hi ↦ hsub i (Finset.mem_range.mp hi)
        have hmaps : ∀ i ∈ Finset.range k, d_seq i ∈ Finset.Icc 1 D := fun i hi ↦
          (hd_mem i (Finset.mem_range.mp hi)).1
        have hU_rec : recSum U ≤ (D : ℚ) := by
          rw [recSum_biUnion hdisj,
            ← Finset.sum_fiberwise_of_maps_to hmaps (fun i ↦ recSum (S_seq i))]
          have hfib : ∀ d ∈ Finset.Icc 1 D,
              (∑ i ∈ (Finset.range k).filter (fun i ↦ d_seq i = d), recSum (S_seq i)) ≤ 1 := by
            intro d hd
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hcongr1 : (∑ i ∈ (Finset.range k).filter (fun i ↦ d_seq i = d),
                recSum (S_seq i)) =
                ∑ _i ∈ (Finset.range k).filter (fun i ↦ d_seq i = d), (1 / (d : ℚ)) :=
              Finset.sum_congr rfl fun i hi ↦ by
                rcases Finset.mem_filter.mp hi with ⟨hik, hd_eq⟩
                rw [← hd_eq]
                exact (hd_mem i (Finset.mem_range.mp hik)).2
            rw [hcongr1, Finset.sum_const, nsmul_eq_mul, mul_one_div,
              div_le_one (Nat.cast_pos.mpr (by omega))]
            exact_mod_cast (hmult d hd).le
          calc ∑ d ∈ Finset.Icc 1 D,
                ∑ i ∈ (Finset.range k).filter (fun i ↦ d_seq i = d), recSum (S_seq i)
              ≤ ∑ _d ∈ Finset.Icc 1 D, (1 : ℚ) := Finset.sum_le_sum hfib
            _ = (D : ℚ) := by simp
        have hU_recR : (recSum U : ℝ) ≤ (D : ℝ) := by exact_mod_cast hU_rec
        have hdiff_rec : R₀ ≤ (recSum (A \ U) : ℝ) := by
          have hsdiff := cast_recSum_sdiff hU_sub
          linarith
        obtain ⟨S_new, hS_new, d_new, hd_new, hrec_new⟩ :=
          hstep (A \ U) Finset.sdiff_subset hdiff_rec
        let S_seq' : ℕ → Finset ℕ := fun i ↦ if i = k then S_new else S_seq i
        let d_seq' : ℕ → ℕ := fun i ↦ if i = k then d_new else d_seq i
        have hsub' : ∀ i < k + 1, S_seq' i ⊆ A := fun i hi ↦ by
          dsimp only [S_seq']; split_ifs with h
          · exact hS_new.trans Finset.sdiff_subset
          · exact hsub i (by omega)
        have hdisj_new : ∀ i < k, Disjoint S_new (S_seq i) := fun i hi ↦
          Finset.disjoint_left.mpr fun x hx_new hxi ↦
            (Finset.mem_sdiff.mp (hS_new hx_new)).2
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hxi⟩)
        have hdisj' : ((Finset.range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint S_seq' := by
          intro i hi j hj hij
          have hi_lt : i < k + 1 := Finset.mem_range.mp hi
          have hj_lt : j < k + 1 := Finset.mem_range.mp hj
          change Disjoint (S_seq' i) (S_seq' j)
          dsimp only [S_seq']
          split_ifs with hik hjk
          · omega
          · exact hdisj_new j (by omega)
          · exact (hdisj_new i (by omega)).symm
          · exact hdisj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hij
        have hd_mem' : ∀ i < k + 1,
            d_seq' i ∈ Finset.Icc 1 D ∧ recSum (S_seq' i) = 1 / (d_seq' i : ℚ) := fun i hi ↦ by
          dsimp only [S_seq', d_seq']; split_ifs with h
          · exact ⟨hd_new, hrec_new⟩
          · exact hd_mem i (by omega)
        let F_new : Finset ℕ := (Finset.range (k + 1)).filter (fun i ↦ d_seq' i = d_new)
        have hF_eq : F_new = insert k ((Finset.range k).filter (fun i ↦ d_seq i = d_new)) := by
          ext i
          simp only [F_new, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, d_seq']
          constructor
          · intro ⟨hi, hd_eq⟩
            by_cases hik : i = k
            · exact Or.inl hik
            · rw [ite_eq_right hik] at hd_eq
              exact Or.inr ⟨by omega, hd_eq⟩
          · rintro (rfl | ⟨hi, hd_eq⟩)
            · exact ⟨by omega, by simp⟩
            · exact ⟨by omega, by rw [ite_eq_right (by omega)]; exact hd_eq⟩
        have hF_card : F_new.card ≤ d_new := by
          rw [hF_eq, Finset.card_insert_of_notMem (by simp)]
          have hlt := hmult d_new hd_new
          omega
        rcases eq_or_lt_of_le hF_card with hcard_eq | hcard_lt
        · refine Or.inl ⟨F_new.biUnion S_seq', ?_, ?_⟩
          · exact Finset.biUnion_subset.mpr fun i hi ↦
              hsub' i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
          · exact recSum_biUnion_eq_one_of_card_eq (Finset.mem_Icc.mp hd_new).1
              (hdisj'.subset fun i hi ↦ (Finset.mem_filter.mp hi).1) hcard_eq fun i hi ↦ by
              rcases Finset.mem_filter.mp hi with ⟨hik, hd_eq⟩
              rw [← hd_eq]
              exact (hd_mem' i (Finset.mem_range.mp hik)).2
        · refine Or.inr ⟨S_seq', d_seq', hsub', hdisj', hd_mem', fun d hd ↦ ?_⟩
          by_cases hdd : d = d_new
          · subst hdd; exact hcard_lt
          · have hsame : (Finset.range (k + 1)).filter (fun i ↦ d_seq' i = d) =
                (Finset.range k).filter (fun i ↦ d_seq i = d) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_range, d_seq']
              constructor
              · intro ⟨hi, hd_eq⟩
                have hik : i ≠ k := by rintro rfl; simp [Ne.symm hdd] at hd_eq
                rw [ite_eq_right hik] at hd_eq
                exact ⟨by omega, hd_eq⟩
              · intro ⟨hi, hd_eq⟩
                exact ⟨by omega, by rw [ite_eq_right (by omega)]; exact hd_eq⟩
            rw [hsame]
            exact hmult d hd
  rcases hchain (D * D + 1) with hdone | ⟨_, d_seq, _, _, hd_mem, hmult⟩
  · exact hdone
  · exfalso
    have hmaps : ∀ i ∈ Finset.range (D * D + 1), d_seq i ∈ Finset.Icc 1 D := fun i hi ↦
      (hd_mem i (Finset.mem_range.mp hi)).1
    have hcard_eq := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_range] at hcard_eq
    have hsum_le : ∑ d ∈ Finset.Icc 1 D,
        ((Finset.range (D * D + 1)).filter (fun i ↦ d_seq i = d)).card ≤
        ∑ _d ∈ Finset.Icc 1 D, D :=
      Finset.sum_le_sum fun d hd ↦ (hmult d hd).le.trans (Finset.mem_Icc.mp hd).2
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at hsum_le
    omega

/-- **Unit-fraction subset extraction from small prime divisors**: for sufficiently large $N$, any
finite set $A \subseteq [N^{1 - 1/\log\log N}, N]$ satisfying $R(A) \ge (\log N)^{1/200}$, a prime
divisor $p \in [5, (\log N)^{1/500}]$ for every $n \in A$, prime-power smoothness
$q \le N^{1 - 6/\log\log N}$, and $\frac{99}{100}\log\log N \le \omega(n) \le 2\log\log N$ contains
a subset $S \subseteq A$ with $R(S) = 1$. -/
theorem eventually_exists_subset_recSum_eq_one_of_prime_div :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℕ,
      (∀ n ∈ A, (N : ℝ) ^ (1 - 1 / Real.log (Real.log (N : ℝ))) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) →
      (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) ≤ (recSum A : ℝ) →
      (∀ n ∈ A, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ (p : ℝ) ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 500) ∧
        p ∣ n) →
      (∀ n ∈ A, ∀ q : ℕ, IsPrimePow q → q ∣ n →
        (q : ℝ) ≤ (N : ℝ) ^ (1 - 6 / Real.log (Real.log (N : ℝ)))) →
      (∀ n ∈ A, (99 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
          (ArithmeticFunction.cardDistinctFactors n : ℝ) ∧
        (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
          2 * Real.log (Real.log (N : ℝ))) →
      ∃ S ⊆ A, recSum S = 1 := by
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16,
    hlog_top.eventually_ge_atTop ((2 : ℝ) ^ (1000 : ℝ)),
    eventually_exists_subset_recSum_eq_one_div_mem_Icc] with N _ hL_big htech
  intro A hA_mem hRA hA_prime hA_smooth hA_ω
  set L : ℝ := Real.log (N : ℝ)
  set z : ℝ := L ^ ((1 : ℝ) / 500)
  set D : ℕ := ⌊z⌋₊
  set R₀ : ℝ := 2 + L ^ (-(1 : ℝ) / 200)
  have hL_ge1 : 1 ≤ L := (Real.one_le_rpow one_le_two (by norm_num)).trans hL_big
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  set u : ℝ := L ^ ((1 : ℝ) / 1000)
  have hu_ge2 : 2 ≤ u := by
    have h2 : (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℝ)) ^ ((1 : ℝ) / 1000) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    exact h2 ▸ Real.rpow_le_rpow (by positivity) hL_big (by norm_num)
  have hu2 : z = u ^ (2 : ℕ) := by
    dsimp only [z, u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hu5 : L ^ ((1 : ℝ) / 200) = u ^ (5 : ℕ) := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hinv200 : L ^ (-(1 : ℝ) / 200) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)).trans_eq (Real.rpow_zero L)
  have hz_ge1 : 1 ≤ z := by rw [hu2]; nlinarith
  have hD_le_z : (D : ℝ) ≤ z := Nat.floor_le (by positivity)
  have hrec_budget : (D : ℝ) + R₀ ≤ (recSum A : ℝ) := by
    have hgap : u ^ (2 : ℕ) + 3 ≤ u ^ (5 : ℕ) := by
      have hu3 : 8 ≤ u ^ (3 : ℕ) := by nlinarith
      have hu2_4 : 4 ≤ u ^ (2 : ℕ) := by nlinarith
      nlinarith
    dsimp only [R₀]
    linarith [hD_le_z, hu2, hu5, hinv200, hRA]
  refine exists_subset_recSum_eq_one_of_one_div_step hrec_budget fun B hBA hRB ↦ ?_
  have hRB' : 2 / (1 : ℝ) + L ^ (-(1 : ℝ) / 200) ≤ (recSum B : ℝ) := by
    simpa [R₀] using hRB
  have hdiv : ∀ n ∈ B, ∃ d₁ d₂ : ℕ,
      d₁ ∣ n ∧ d₂ ∣ n ∧ (1 : ℝ) ≤ (d₁ : ℝ) ∧ 4 * d₁ ≤ d₂ ∧ (d₂ : ℝ) ≤ z := fun n hn ↦ by
    obtain ⟨p, _, hp5, hpz, hpn⟩ := hA_prime n (hBA hn)
    exact ⟨1, p, one_dvd n, hpn, by norm_num, by omega, hpz⟩
  obtain ⟨S, hSB, d, hd1, hdz, hS_rec⟩ :=
    htech 1 z B le_rfl hz_ge1 le_rfl (fun n hn ↦ hA_mem n (hBA hn)) hRB' hdiv
      (fun n hn ↦ hA_smooth n (hBA hn)) (fun n hn ↦ hA_ω n (hBA hn))
  exact ⟨S, hSB, d, Finset.mem_Icc.mpr ⟨by exact_mod_cast hd1, Nat.le_floor hdz⟩, hS_rec⟩

end PrimeDivExtraction

/-! ### Part 2: Quantitative Reciprocal-Sum Threshold and Extremal Bounds on $\lambda(N)$ -/

section QuantitativeThreshold

private lemma log_le_sqrt_of_pos_aux {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hsq := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos (half_pos hsq)
  rw [Real.log_div hsq.ne' two_ne_zero, Real.log_sqrt hx.le] at h1
  linarith [Real.log_two_lt_d9]

private lemma card_filter_dvd_Icc_le (M q : ℕ) (hq : 0 < q) :
    ((Finset.Icc 1 M).filter (q ∣ ·)).card ≤ M / q := by
  refine (Finset.card_le_card_of_injOn (· / q) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)).trans_eq
    (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hn) with ⟨hnIcc, hqn⟩
    rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnM⟩
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hn1 hqn) hq, Nat.div_le_div_right hnM⟩)
  · have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2
    dsimp only at h
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, h]

private lemma recSum_filter_dvd_Icc_le (M q : ℕ) (hq : 0 < q) :
    (recSum ((Finset.Icc 1 M).filter (q ∣ ·)) : ℝ) ≤
      (1 / (q : ℝ)) * (Real.log ((M / q : ℕ) : ℝ) + 1) := by
  set F := (Finset.Icc 1 M).filter (q ∣ ·)
  have hinj : Set.InjOn (· / q) (F : Set ℕ) := fun n₁ hn₁ n₂ hn₂ h ↦ by
    have h1 := (Finset.mem_filter.mp hn₁).2
    have h2 := (Finset.mem_filter.mp hn₂).2
    dsimp only at h
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, h]
  have himg_sub : F.image (· / q) ⊆ Finset.Icc 1 (M / q) := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hqn⟩
    rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnM⟩
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hqn) hq, Nat.div_le_div_right hnM⟩
  have hsum_eq : (recSum F : ℝ) = (1 / (q : ℝ)) * (recSum (F.image (· / q)) : ℝ) := by
    rw [cast_recSum, cast_recSum, Finset.mul_sum, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hqn := (Finset.mem_filter.mp hn).2
    have hmul : (q : ℝ) * ((n / q : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hqn
    rw [← hmul]
    ring
  rw [hsum_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (cast_recSum_mono himg_sub).trans (cast_recSum_Icc_one_le (M / q))

private lemma sum_primePow_inv_gt_smooth_le {M : ℕ}
    (hM : 16 ≤ M) (hLM : 132 ≤ Real.log (M : ℝ))
    (hLLM : 12 ≤ Real.log (Real.log (M : ℝ))) :
    (∑ q ∈ (Finset.Ioc ⌊(M : ℝ) ^ (1 - 6 / Real.log (Real.log (M : ℝ)))⌋₊ M).filter IsPrimePow,
        (1 / (q : ℝ))) ≤
      144 / Real.log (Real.log (M : ℝ)) := by
  set LM : ℝ := Real.log (M : ℝ)
  set LLM : ℝ := Real.log LM
  set Y : ℝ := (M : ℝ) ^ (1 - 6 / LLM)
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM_ge16 : (16 : ℝ) ≤ M := by exact_mod_cast hM
  have hLLM_pos : 0 < LLM := by linarith
  have hexp_ge_half : (1 / 2 : ℝ) ≤ 1 - 6 / LLM := by
    have : 6 / LLM ≤ 1 / 2 := (div_le_div_iff₀ hLLM_pos two_pos).mpr (by linarith)
    linarith
  have hexp_le1 : 1 - 6 / LLM ≤ 1 := by
    linarith [div_pos (by norm_num : (0 : ℝ) < 6) hLLM_pos]
  have hY_ge2 : 2 ≤ Y := by
    have h4 : (2 : ℝ) ≤ (16 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    calc (2 : ℝ) ≤ (16 : ℝ) ^ ((1 : ℝ) / 2) := h4
      _ ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hM_ge16 (by norm_num)
      _ ≤ Y := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge_half
  have hY_le_M : Y ≤ (M : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le1).trans_eq (Real.rpow_one _)
  have hmert : (∑ q ∈ (Finset.Ioc ⌊Y⌋₊ M).filter IsPrimePow, (1 / (q : ℝ))) ≤
      Real.log (LM / Real.log Y) + 66 / Real.log Y := by
    simpa [Nat.floor_natCast, LM] using sum_primePow_inv_Ioc_le hY_ge2 hY_le_M
  have hlogY : Real.log Y = (1 - 6 / LLM) * LM := Real.log_rpow hM_pos _
  have hlogY_pos : 0 < Real.log Y := by rw [hlogY]; nlinarith
  have hratio_le : LM / Real.log Y ≤ 1 + 12 / LLM := by
    rw [hlogY, div_le_iff₀ (by nlinarith)]
    have h1 : (1 + 12 / LLM) * ((1 - 6 / LLM) * LM) =
        LM * (1 + (6 / LLM) * (1 - 12 / LLM)) := by ring
    rw [h1]
    have h2 : 12 / LLM ≤ 1 := (div_le_one hLLM_pos).mpr hLLM
    have h3 : 0 ≤ (6 / LLM) * (1 - 12 / LLM) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hlog_ratio : Real.log (LM / Real.log Y) ≤ 12 / LLM := by
    have h1 := Real.log_le_log (div_pos (by linarith) hlogY_pos) hratio_le
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 12 / LLM)
    linarith
  have h66_le : 66 / Real.log Y ≤ 132 / LLM := by
    have hLM_ge_LLM : LLM ≤ LM :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hlogY_ge : (1 / 2 : ℝ) * LLM ≤ Real.log Y := by rw [hlogY]; nlinarith
    rw [div_le_div_iff₀ hlogY_pos hLLM_pos]
    nlinarith
  calc (∑ q ∈ (Finset.Ioc ⌊Y⌋₊ M).filter IsPrimePow, (1 / (q : ℝ)))
      ≤ Real.log (LM / Real.log Y) + 66 / Real.log Y := hmert
    _ ≤ 12 / LLM + 132 / LLM := add_le_add hlog_ratio h66_le
    _ = 144 / LLM := by ring

private lemma recSum_large_primePow_dvd_le {M : ℕ} {A : Finset ℕ}
    (hM : 16 ≤ M) (hLM : 132 ≤ Real.log (M : ℝ))
    (hLLM : 12 ≤ Real.log (Real.log (M : ℝ)))
    (hA : A ⊆ Finset.Icc 1 M)
    (hbad : ∀ n ∈ A, ∃ q : ℕ, IsPrimePow q ∧ q ∣ n ∧
      (M : ℝ) ^ (1 - 6 / Real.log (Real.log (M : ℝ))) < (q : ℝ)) :
    (recSum A : ℝ) ≤
      1008 * Real.log (M : ℝ) / (Real.log (Real.log (M : ℝ))) ^ 2 := by
  set LM : ℝ := Real.log (M : ℝ)
  set LLM : ℝ := Real.log LM
  set Y_pp : ℝ := (M : ℝ) ^ (1 - 6 / LLM)
  have hLLM_pos : 0 < LLM := by linarith
  let Q_bad : Finset ℕ := (Finset.Ioc ⌊Y_pp⌋₊ M).filter IsPrimePow
  have hcover : A ⊆ Q_bad.biUnion (fun q ↦ (Finset.Icc 1 M).filter (q ∣ ·)) := fun n hnA ↦ by
    obtain ⟨q, hpp, hqn, hq_gt⟩ := hbad n hnA
    rcases Finset.mem_Icc.mp (hA hnA) with ⟨hn1, hnM⟩
    have hqM : q ≤ M := (Nat.le_of_dvd hn1 hqn).trans hnM
    have hq_fl : ⌊Y_pp⌋₊ < q := by
      by_contra hle
      have : (q : ℝ) ≤ Y_pp :=
        (by exact_mod_cast Nat.le_of_not_lt hle : (q : ℝ) ≤ (⌊Y_pp⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      linarith
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_fl, hqM⟩, hpp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnM⟩, hqn⟩⟩
  have hsub_sum : (recSum A : ℝ) ≤
      ∑ q ∈ Q_bad, (recSum ((Finset.Icc 1 M).filter (q ∣ ·)) : ℝ) :=
    (cast_recSum_mono hcover).trans (cast_recSum_biUnion_le _ _)
  have hterm_bd : ∀ q ∈ Q_bad, (recSum ((Finset.Icc 1 M).filter (q ∣ ·)) : ℝ) ≤
      (7 * (LM / LLM)) * (1 / (q : ℝ)) := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqIoc, hpp⟩
    rcases Finset.mem_Ioc.mp hqIoc with ⟨hq_lo, hq_hi⟩
    have hq_pos : 0 < q := hpp.pos
    have hY_lt_q : Y_pp < (q : ℝ) :=
      (Nat.lt_floor_add_one Y_pp).trans_le (by exact_mod_cast Nat.succ_le_of_lt hq_lo)
    have hdiv_pos : 0 < M / q := Nat.div_pos hq_hi hq_pos
    have hdiv_le : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) ^ (6 / LLM) := by
      have h1 : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) :=
        (le_div_iff₀ (Nat.cast_pos.mpr hq_pos)).mpr
          (by exact_mod_cast Nat.div_mul_le_self M q)
      have h2 : (M : ℝ) / (q : ℝ) ≤ (M : ℝ) / Y_pp :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hY_lt_q.le
      have h3 : (M : ℝ) / Y_pp = (M : ℝ) ^ (6 / LLM) := by
        dsimp only [Y_pp]
        calc (M : ℝ) / (M : ℝ) ^ (1 - 6 / LLM)
            = (M : ℝ) ^ (1 : ℝ) / (M : ℝ) ^ (1 - 6 / LLM) := by rw [Real.rpow_one]
          _ = (M : ℝ) ^ ((1 : ℝ) - (1 - 6 / LLM)) :=
              (Real.rpow_sub (by positivity : (0 : ℝ) < M) _ _).symm
          _ = (M : ℝ) ^ (6 / LLM) := by congr 1; ring
      exact h1.trans (h2.trans_eq h3)
    have hlog_div : Real.log ((M / q : ℕ) : ℝ) + 1 ≤ 7 * (LM / LLM) := by
      have h1 := (Real.log_le_log (Nat.cast_pos.mpr hdiv_pos) hdiv_le).trans_eq
        (Real.log_rpow (by positivity) _)
      have h2 : 1 ≤ LM / LLM := (one_le_div hLLM_pos).mpr
        ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
      have h3 : 6 / LLM * LM = 6 * (LM / LLM) := by ring
      linarith
    calc (recSum ((Finset.Icc 1 M).filter (q ∣ ·)) : ℝ)
        ≤ (1 / (q : ℝ)) * (Real.log ((M / q : ℕ) : ℝ) + 1) :=
          recSum_filter_dvd_Icc_le M q hq_pos
      _ ≤ (1 / (q : ℝ)) * (7 * (LM / LLM)) :=
          mul_le_mul_of_nonneg_left hlog_div (by positivity)
      _ = (7 * (LM / LLM)) * (1 / (q : ℝ)) := mul_comm _ _
  have hq_sum : ∑ q ∈ Q_bad, (1 / (q : ℝ)) ≤ 144 / LLM :=
    sum_primePow_inv_gt_smooth_le hM hLM hLLM
  calc (recSum A : ℝ)
      ≤ ∑ q ∈ Q_bad, (7 * (LM / LLM)) * (1 / (q : ℝ)) :=
        hsub_sum.trans (Finset.sum_le_sum hterm_bd)
    _ = (7 * (LM / LLM)) * ∑ q ∈ Q_bad, (1 / (q : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (7 * (LM / LLM)) * (144 / LLM) :=
        mul_le_mul_of_nonneg_left hq_sum (by positivity)
    _ = 1008 * LM / LLM ^ 2 := by ring

private lemma eventually_recSum_not_dvd_prime_Icc_exp_sqrt_le :
    ∃ C_X : ℝ, 0 < C_X ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ X : Finset ℕ,
      X ⊆ Finset.Icc ⌈Real.exp (Real.sqrt (Real.log (N : ℝ)))⌉₊ N →
      (∀ n ∈ X, ∀ p : ℕ, p.Prime → 5 ≤ p →
        (p : ℝ) ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 1200) → ¬ p ∣ n) →
      (recSum X : ℝ) ≤
        C_X * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  obtain ⟨C₀, hC₀, hsieve⟩ := exists_card_not_dvd_prime_Ico_real_le
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨2400 * C₀ * Real.log 5 / Real.log 2, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 16,
    hlog_top.eventually_ge_atTop ((5 : ℝ) ^ (1200 : ℝ))] with N hN16 hL_big
  intro X hX_sub hX_avoid
  set L : ℝ := Real.log (N : ℝ)
  set LL : ℝ := Real.log L
  set X₀ : ℝ := Real.exp (Real.sqrt L)
  set z : ℝ := L ^ ((1 : ℝ) / 1200)
  have hL_gt_e : Real.exp 1 < L := exp_one_lt_log_of_sixteen_le hN16
  have hL_gt1 : 1 < L := lt_trans (by linarith [Real.exp_one_gt_d9]) hL_gt_e
  have hL_ge1 : 1 ≤ L := hL_gt1.le
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hLL_pos : 0 < LL := Real.log_pos hL_gt1
  have hX₀_pos : 0 < X₀ := Real.exp_pos _
  have hX₀_ge1 : 1 ≤ X₀ := Real.one_le_exp (Real.sqrt_nonneg _)
  have hz_ge5 : 5 ≤ z := by
    have h5 : (5 : ℝ) = ((5 : ℝ) ^ (1200 : ℝ)) ^ ((1 : ℝ) / 1200) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    exact h5 ▸ Real.rpow_le_rpow (by positivity) hL_big (by norm_num)
  have hz_le_X₀ : z ≤ X₀ := by
    have h1 : z ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    exact h1.trans ((by linarith : Real.sqrt L ≤ Real.sqrt L + 1).trans (Real.add_one_le_exp _))
  have hX₀_le_N : X₀ ≤ (N : ℝ) := by
    have hN_pos : (0 : ℝ) < N := by positivity
    have hsq : Real.sqrt L ≤ L := by
      have h1 : 1 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by simpa using hL_ge1)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg L)
      rwa [one_mul, Real.mul_self_sqrt hL_pos.le] at h2
    exact (Real.exp_le_exp.mpr hsq).trans_eq (Real.exp_log hN_pos)
  set K : ℕ := ⌊Real.log ((N : ℝ) / X₀) / Real.log 2⌋₊
  let D : ℕ → Finset ℕ := fun k ↦
    X.filter (fun n ↦ ⌈(2 : ℝ) ^ k * X₀⌉₊ ≤ n ∧ n < ⌈2 * ((2 : ℝ) ^ k * X₀)⌉₊)
  have hX_cover : X ⊆ (Finset.range (K + 1)).biUnion D := fun n hn ↦ by
    rcases Finset.mem_Icc.mp (hX_sub hn) with ⟨hn_lo, hn_hi⟩
    have hX₀_le_n : X₀ ≤ (n : ℝ) := Nat.ceil_le.mp hn_lo
    have hn_pos : (0 : ℝ) < n := hX₀_pos.trans_le hX₀_le_n
    have hn_div_pos : 0 < (n : ℝ) / X₀ := div_pos hn_pos hX₀_pos
    set k : ℕ := ⌊Real.log ((n : ℝ) / X₀) / Real.log 2⌋₊
    have hk_le : k ≤ K := Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log hn_div_pos (div_le_div_of_nonneg_right
        (by exact_mod_cast hn_hi) hX₀_pos.le)) hlog2.le)
    have hk_lo : (2 : ℝ) ^ k ≤ (n : ℝ) / X₀ := by
      have h1 : (k : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) / X₀) := (le_div_iff₀ hlog2).mp
        (Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hX₀_pos).mpr hX₀_le_n)) hlog2.le))
      rw [← Real.log_pow 2 k] at h1
      exact (Real.log_le_log_iff (by positivity) hn_div_pos).mp (by simpa using h1)
    have hk_hi : (n : ℝ) / X₀ < (2 : ℝ) ^ (k + 1) := by
      have h1 : Real.log ((n : ℝ) / X₀) < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        push_cast; exact (div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one _)
      rw [← Real.log_pow 2 (k + 1)] at h1
      exact (Real.log_lt_log_iff hn_div_pos (by positivity)).mp (by simpa using h1)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hn, Nat.ceil_le.mpr ((le_div_iff₀ hX₀_pos).mp hk_lo),
        Nat.lt_ceil.mpr (by
          rw [show 2 * ((2 : ℝ) ^ k * X₀) = (2 : ℝ) ^ (k + 1) * X₀ by rw [pow_succ]; ring]
          exact (div_lt_iff₀ hX₀_pos).mp hk_hi)⟩⟩
  have hlogz : Real.log z = (1 / 1200 : ℝ) * LL := Real.log_rpow hL_pos _
  have hD_bd : ∀ k ∈ Finset.range (K + 1),
      (recSum (D k) : ℝ) ≤ (1200 * C₀ * Real.log 5) / LL := fun k _ ↦ by
    classical
    set xk : ℝ := (2 : ℝ) ^ k * X₀
    have hxk_ge : X₀ ≤ xk := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two; dsimp [xk]; nlinarith
    have hxk_pos : 0 < xk := by positivity
    have hsub_D : D k ⊆ (Finset.Ico ⌈xk⌉₊ ⌈2 * xk⌉₊).filter (fun n ↦
        ∀ p : ℕ, p.Prime → (5 : ℝ) ≤ (p : ℝ) → (p : ℝ) ≤ z → ¬ p ∣ n) := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnX, hlo, hhi⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, fun p hp hp5 hpz ↦ ?_⟩
      exact hX_avoid n hnX p hp (by exact_mod_cast hp5) hpz
    have hcard_D : ((D k).card : ℝ) ≤ C₀ * (Real.log 5 / Real.log z) * xk :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub_D)).trans
        (by simpa only [Finset.filter_congr_decidable] using
          hsieve xk 5 z (by norm_num) hz_ge5 (hz_le_X₀.trans (hxk_ge.trans (by linarith))))
    calc (recSum (D k) : ℝ) = ∑ n ∈ D k, (1 / (n : ℝ)) := cast_recSum _
      _ ≤ ((D k).card : ℝ) / xk := by
          rw [← mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun n hn ↦
            one_div_le_one_div_of_le hxk_pos (Nat.ceil_le.mp (Finset.mem_filter.mp hn).2.1)
      _ ≤ (C₀ * (Real.log 5 / Real.log z) * xk) / xk :=
          div_le_div_of_nonneg_right hcard_D hxk_pos.le
      _ = (1200 * C₀ * Real.log 5) / LL := by
          rw [hlogz]; field_simp [hxk_pos.ne', hLL_pos.ne']
  have hK_le : (K : ℝ) + 1 ≤ 2 * (L / Real.log 2) := by
    have hK_bd : (K : ℝ) ≤ L / Real.log 2 :=
      (Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hX₀_pos).mpr hX₀_le_N))
        hlog2.le)).trans (div_le_div_of_nonneg_right
          (Real.log_le_log (by positivity) (div_le_self (Nat.cast_nonneg N) hX₀_ge1)) hlog2.le)
    have h1 : 1 ≤ L / Real.log 2 :=
      (one_le_div hlog2).mpr ((Real.log_le_log zero_lt_two (by norm_num : (2 : ℝ) ≤ 16)).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast hN16)))
    linarith
  have hsub_sum : (recSum X : ℝ) ≤ ∑ k ∈ Finset.range (K + 1), (recSum (D k) : ℝ) :=
    (cast_recSum_mono hX_cover).trans (cast_recSum_biUnion_le _ _)
  calc (recSum X : ℝ)
      ≤ ∑ _k ∈ Finset.range (K + 1), ((1200 * C₀ * Real.log 5) / LL) :=
        hsub_sum.trans (Finset.sum_le_sum hD_bd)
    _ = ((K : ℝ) + 1) * ((1200 * C₀ * Real.log 5) / LL) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2 * (L / Real.log 2)) * ((1200 * C₀ * Real.log 5) / LL) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = (2400 * C₀ * Real.log 5 / Real.log 2) * L / LL := by ring

private lemma exists_mem_range_Icc_of_antitone (f : ℕ → ℝ) (T : ℕ) (hT : 1 ≤ T) (x : ℝ)
    (hlo : f T ≤ x) (hhi : x ≤ f 0) :
    ∃ i < T, f (i + 1) ≤ x ∧ x ≤ f i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT
  clear hT
  induction k with
  | zero => exact ⟨0, by omega, hlo, hhi⟩
  | succ k ih =>
    by_cases hmid : f (k + 1) ≤ x
    · obtain ⟨i, hik, h1, h2⟩ := ih hmid
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨k + 1, by omega, hlo, (not_le.mp hmid).le⟩

/-- **Quantitative reciprocal-sum threshold for unit fractions (asymptotic form)**: there exists
$C > 0$ such that for all sufficiently large $N$ and every $A \subseteq \{1, \dots, N\}$ with
$R(A) \ge C \frac{\log\log\log N}{\log\log N} \log N$, there is a subset $S \subseteq A$ with
$R(S) = 1$. -/
theorem exists_const_eventually_exists_subset_recSum_eq_one :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N →
      C * (Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) *
        Real.log (N : ℝ) ≤ (recSum A : ℝ) →
      ∃ S ⊆ A, recSum S = 1 := by
  obtain ⟨M_cor, hcor⟩ := Filter.eventually_atTop.mp
    eventually_exists_subset_recSum_eq_one_of_prime_div
  obtain ⟨C_X, hC_X, hev_X⟩ := eventually_recSum_not_dvd_prime_Icc_exp_sqrt_le
  obtain ⟨C_Y, hC_Y, hev_Y⟩ := eventually_sum_rec_omega_bad_Icc_exp_sqrt_le
  set C : ℝ := max (2 * (2 + C_X + C_Y)) 16000
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hlll_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hll_top
  have hexp_sqrt_top :
      Tendsto (fun N : ℕ ↦ Real.exp (Real.sqrt (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp hlog_top)
  have hll_le_rpow : ∀ᶠ N : ℕ in atTop,
      Real.log (Real.log (N : ℝ)) ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
    have ho : Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((1 : ℝ) / 4)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    filter_upwards [(ho.comp hlog_top).eventually (gt_mem_nhds zero_lt_one),
      Filter.eventually_ge_atTop 16] with N hlt hN16
    have hL_pos : 0 < Real.log (N : ℝ) := (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hN16)
    have hr_pos : 0 < (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hL_pos _
    exact ((div_lt_one hr_pos).mp hlt).le
  filter_upwards [Filter.eventually_ge_atTop 16,
    hll_top.eventually_ge_atTop 16,
    hlll_top.eventually_ge_atTop 2,
    hexp_sqrt_top.eventually_ge_atTop (max (max (M_cor : ℝ) 16) (Real.exp 132)),
    hll_le_rpow, hev_X, hev_Y] with N hN16 hLL16 hLLL2 hexp_big hLL_rpow hX_bd hY_bd
  intro A hA_Icc hRA
  set L : ℝ := Real.log (N : ℝ)
  set LL : ℝ := Real.log L
  set LLL : ℝ := Real.log LL
  set ε : ℝ := LLL / LL
  set X₀ : ℝ := Real.exp (Real.sqrt L)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hLL_pos : 0 < LL := by linarith
  have hLLL_pos : 0 < LLL := by linarith
  have hL_ge16 : 16 ≤ L := by
    have h1 : (132 : ℝ) ≤ Real.sqrt L := by
      have h := Real.log_le_log (Real.exp_pos 132) ((le_max_right _ _).trans hexp_big)
      rwa [Real.log_exp, Real.log_exp] at h
    have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ L)
    nlinarith
  have hL_pos : 0 < L := by linarith
  have hε_pos : 0 < ε := div_pos hLLL_pos hLL_pos
  have hLLL_le_quarter : LLL ≤ (1 / 4 : ℝ) * LL := by
    have h1 : LLL ≤ Real.sqrt LL := log_le_sqrt_of_pos_aux hLL_pos
    have h4 : 4 ≤ Real.sqrt LL := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have hsq := Real.mul_self_sqrt hLL_pos.le
    nlinarith
  have hε_lt1 : ε < 1 := (div_lt_one hLL_pos).mpr (by linarith)
  have hsqrtL_le_εL : Real.sqrt L ≤ ε * L := by
    have h1 : LL ≤ Real.sqrt L := log_le_sqrt_of_pos_aux hL_pos
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    dsimp only [ε]
    rw [div_mul_eq_mul_div, le_div_iff₀ hLL_pos]
    nlinarith
  have hX₀_le_Nε : X₀ ≤ (N : ℝ) ^ ε := by
    rw [Real.rpow_def_of_pos hN_pos]
    exact Real.exp_le_exp.mpr (by dsimp [L]; linarith)
  have hX₀_ge16 : 16 ≤ X₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hexp_big
  have hNε_ge1 : 1 ≤ (N : ℝ) ^ ε := (by linarith : (1 : ℝ) ≤ X₀).trans hX₀_le_Nε
  classical
  let A_small : Finset ℕ := A.filter (fun n ↦ (n : ℝ) < (N : ℝ) ^ ε)
  let X_set : Finset ℕ := (Finset.Icc ⌈X₀⌉₊ N).filter (fun n ↦
    ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℝ) ≤ L ^ ((1 : ℝ) / 1200) → ¬ p ∣ n)
  let Y_set : Finset ℕ := (Finset.Icc ⌈X₀⌉₊ N).filter (fun n ↦
    (ArithmeticFunction.cardDistinctFactors n : ℝ) < (99 / 100 : ℝ) * LL ∨
    (101 / 100 : ℝ) * LL ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ))
  let A₁ : Finset ℕ := (A.filter (fun n ↦ (N : ℝ) ^ ε ≤ (n : ℝ))) \ (X_set ∪ Y_set)
  have hAsmall_bd : (recSum A_small : ℝ) ≤ 2 * (ε * L) := by
    have hsub : A_small ⊆ Finset.Icc 1 ⌊(N : ℝ) ^ ε⌋₊ := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnA, hlt⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA_Icc hnA)).1,
        (Nat.le_floor_iff (by positivity)).mpr hlt.le⟩
    have hrec_le : (recSum A_small : ℝ) ≤ Real.log (⌊(N : ℝ) ^ ε⌋₊ : ℝ) + 1 :=
      (cast_recSum_mono hsub).trans (cast_recSum_Icc_one_le _)
    have hfl_pos : (0 : ℝ) < ⌊(N : ℝ) ^ ε⌋₊ :=
      Nat.cast_pos.mpr (Nat.le_floor (by exact_mod_cast hNε_ge1))
    have hlog_le : Real.log (⌊(N : ℝ) ^ ε⌋₊ : ℝ) ≤ ε * L :=
      (Real.log_le_log hfl_pos (Nat.floor_le (by positivity))).trans_eq (Real.log_rpow hN_pos ε)
    have h1_le : 1 ≤ ε * L := (Real.le_sqrt_of_sq_le (by norm_num; linarith)).trans hsqrtL_le_εL
    linarith
  have hdiv_LL_le_ε : L / LL ≤ ε * L := by
    dsimp only [ε]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hL_pos.le (by linarith)) hLL_pos.le
  have hX_bd' : (recSum X_set : ℝ) ≤ C_X * (ε * L) := by
    have h1 : C_X * L / LL = C_X * (L / LL) := by ring
    exact (hX_bd X_set (Finset.filter_subset _ _) fun _ hn ↦ (Finset.mem_filter.mp hn).2).trans
      (h1.trans_le (mul_le_mul_of_nonneg_left hdiv_LL_le_ε hC_X.le))
  have hY_bd' : (recSum Y_set : ℝ) ≤ C_Y * (ε * L) := by
    have h1 : C_Y * L / LL = C_Y * (L / LL) := by ring
    have hY_eq : (recSum Y_set : ℝ) ≤ C_Y * L / LL := by
      simpa only [Y_set, L, LL, X₀, Finset.filter_congr_decidable] using hY_bd
    exact hY_eq.trans (h1.trans_le (mul_le_mul_of_nonneg_left hdiv_LL_le_ε hC_Y.le))
  have hA_cover : A ⊆ ((A_small ∪ X_set) ∪ Y_set) ∪ A₁ := fun n hn ↦ by
    by_cases hlt : (n : ℝ) < (N : ℝ) ^ ε
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hlt⟩)))
    · have hge : (N : ℝ) ^ ε ≤ (n : ℝ) := not_lt.mp hlt
      by_cases hXY : n ∈ X_set ∪ Y_set
      · rcases Finset.mem_union.mp hXY with hnX | hnY
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hnX))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hnY)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hn, hge⟩, hXY⟩)
  have hA_sum_le : (recSum A : ℝ) ≤
      (recSum A_small : ℝ) + (recSum X_set : ℝ) + (recSum Y_set : ℝ) + (recSum A₁ : ℝ) := by
    linarith [cast_recSum_mono hA_cover,
      cast_recSum_union_le ((A_small ∪ X_set) ∪ Y_set) A₁,
      cast_recSum_union_le (A_small ∪ X_set) Y_set,
      cast_recSum_union_le A_small X_set]
  have hRA₁ : (C / 2) * (ε * L) ≤ (recSum A₁ : ℝ) := by
    have hC1 : 2 * (2 + C_X + C_Y) ≤ C := le_max_left _ _
    have hRA' : C * (ε * L) ≤ (recSum A : ℝ) := by simpa only [mul_assoc] using hRA
    nlinarith [mul_pos hε_pos hL_pos]
  set δ : ℝ := 1 - 1 / LL
  have hδ_pos : 0 < δ := by
    have : 1 / LL < 1 := (div_lt_one hLL_pos).mpr (by linarith)
    linarith
  let Nseq : ℕ → ℝ := fun i ↦ (N : ℝ) ^ (δ ^ i)
  set T : ℕ := ⌊Real.log (1 / ε) * LL⌋₊ + 1
  have hlog_inv_ε_pos : 0 < Real.log (1 / ε) :=
    Real.log_pos ((one_lt_div hε_pos).mpr hε_lt1)
  have hlog_inv_ε_le : Real.log (1 / ε) ≤ LLL := by
    have h1 : 1 / ε ≤ LL := by
      dsimp only [ε]; rw [one_div_div]
      exact div_le_self hLL_pos.le (by linarith)
    exact Real.log_le_log (by positivity) h1
  have hNseq_T : Nseq T ≤ (N : ℝ) ^ ε := by
    have hδ_exp : δ ≤ Real.exp (-1 / LL) := by
      have := Real.add_one_le_exp (-1 / LL)
      dsimp only [δ]; linarith [show -1 / LL = -(1 / LL) by ring]
    have hpow_exp : δ ^ T ≤ ε := by
      have h1 : δ ^ T ≤ (Real.exp (-1 / LL)) ^ T := pow_le_pow_left₀ hδ_pos.le hδ_exp T
      rw [← Real.exp_nat_mul] at h1
      have hT_gt : Real.log (1 / ε) * LL < (T : ℝ) := by
        dsimp only [T]; push_cast; exact Nat.lt_floor_add_one _
      have h2 : (T : ℝ) * (-1 / LL) ≤ Real.log ε := by
        have hdiv : Real.log (1 / ε) < (T : ℝ) / LL := (lt_div_iff₀ hLL_pos).mpr hT_gt
        have hneg : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
        linarith [show (T : ℝ) * (-1 / LL) = -((T : ℝ) / LL) by ring]
      exact h1.trans ((Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log hε_pos))
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hpow_exp
  let A_part : ℕ → Finset ℕ := fun i ↦
    A₁.filter (fun n ↦ Nseq (i + 1) ≤ (n : ℝ) ∧ (n : ℝ) ≤ Nseq i)
  have hA₁_cover : A₁ ⊆ (Finset.range T).biUnion A_part := fun n hn ↦ by
    have hn_filt := (Finset.mem_sdiff.mp hn).1
    rcases Finset.mem_filter.mp hn_filt with ⟨hnA, hn_ge⟩
    have hn_le : (n : ℝ) ≤ Nseq 0 := by
      dsimp only [Nseq]; rw [pow_zero, Real.rpow_one]
      exact_mod_cast (Finset.mem_Icc.mp (hA_Icc hnA)).2
    obtain ⟨i, hiT, hlo, hhi⟩ := exists_mem_range_Icc_of_antitone Nseq T (by omega) (n : ℝ)
      (hNseq_T.trans hn_ge) hn_le
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hiT,
      Finset.mem_filter.mpr ⟨hn, hlo, hhi⟩⟩
  have hA₁_sum : (recSum A₁ : ℝ) ≤ ∑ i ∈ Finset.range T, (recSum (A_part i) : ℝ) :=
    (cast_recSum_mono hA₁_cover).trans (cast_recSum_biUnion_le _ _)
  have hex_i : ∃ i ∈ Finset.range T, (recSum A₁ : ℝ) / (T : ℝ) ≤ (recSum (A_part i) : ℝ) := by
    by_contra! hlt
    have hsum_lt : ∑ i ∈ Finset.range T, (recSum (A_part i) : ℝ) <
        ∑ _i ∈ Finset.range T, ((recSum A₁ : ℝ) / (T : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hlt
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))] at hsum_lt
    linarith
  obtain ⟨i, _, hRAi_div⟩ := hex_i
  let Ai : Finset ℕ := A_part i
  have hT_le : (T : ℝ) ≤ 2 * (LLL * LL) := by
    have hfl : (⌊Real.log (1 / ε) * LL⌋₊ : ℝ) ≤ Real.log (1 / ε) * LL :=
      Nat.floor_le (by positivity)
    have h1 : (T : ℝ) ≤ LLL * LL + 1 := by
      dsimp only [T]; push_cast
      linarith [mul_le_mul_of_nonneg_right hlog_inv_ε_le hLL_pos.le]
    have h2 : 1 ≤ LLL * LL := by nlinarith
    linarith
  have hRAi : (C / 4) * (L / LL ^ 2) ≤ (recSum Ai : ℝ) := by
    have hT_pos : (0 : ℝ) < T := by positivity
    calc (C / 4) * (L / LL ^ 2)
        = ((C / 2) * (ε * L)) / (2 * (LLL * LL)) := by
          dsimp only [ε]; field_simp [hLL_pos.ne', hLLL_pos.ne']; ring
      _ ≤ ((C / 2) * (ε * L)) / (T : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hT_pos hT_le
      _ ≤ (recSum A₁ : ℝ) / (T : ℝ) := div_le_div_of_nonneg_right hRA₁ hT_pos.le
      _ ≤ (recSum Ai : ℝ) := hRAi_div
  have hRAi_pos : 0 < recSum Ai := by
    have hposR : 0 < (recSum Ai : ℝ) := lt_of_lt_of_le (by positivity) hRAi
    exact (Rat.cast_pos (K := ℝ)).mp hposR
  obtain ⟨n₀, hn₀, _⟩ := recSum_pos_iff.mp hRAi_pos
  set Mi : ℕ := ⌊Nseq i⌋₊
  have hn₀_A₁ : n₀ ∈ A₁ := (Finset.mem_filter.mp hn₀).1
  have hn₀_ge : (N : ℝ) ^ ε ≤ (n₀ : ℝ) :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn₀_A₁).1).2
  have hn₀_le_Nseq : (n₀ : ℝ) ≤ Nseq i := (Finset.mem_filter.mp hn₀).2.2
  have hn₀_le_Mi : n₀ ≤ Mi := Nat.le_floor hn₀_le_Nseq
  have hNε_le_Mi : (N : ℝ) ^ ε ≤ (Mi : ℝ) := hn₀_ge.trans (by exact_mod_cast hn₀_le_Mi)
  have hX₀_le_Mi : X₀ ≤ (Mi : ℝ) := hX₀_le_Nε.trans hNε_le_Mi
  have hMi_cor : M_cor ≤ Mi := by
    have h1 : (M_cor : ℝ) ≤ X₀ :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hexp_big
    exact_mod_cast h1.trans hX₀_le_Mi
  have hMi_ge16 : 16 ≤ Mi := by exact_mod_cast hX₀_ge16.trans hX₀_le_Mi
  have hMi_le_Nseq : (Mi : ℝ) ≤ Nseq i := Nat.floor_le (by positivity)
  have hNseq_le_N : Nseq i ≤ (N : ℝ) := by
    dsimp only [Nseq]
    exact (Real.rpow_le_rpow_of_exponent_le hN_ge1
      (pow_le_one₀ hδ_pos.le (by dsimp [δ]; linarith [div_pos one_pos hLL_pos]))).trans_eq
      (Real.rpow_one _)
  have hMi_le_N : (Mi : ℝ) ≤ (N : ℝ) := hMi_le_Nseq.trans hNseq_le_N
  set LM : ℝ := Real.log (Mi : ℝ)
  set LLM : ℝ := Real.log LM
  have hLM_ge132 : 132 ≤ LM := by
    have h1 := Real.log_le_log (Real.exp_pos 132)
      (((le_max_right _ _).trans hexp_big).trans hX₀_le_Mi)
    rwa [Real.log_exp] at h1
  have hLM_le_L : LM ≤ L := Real.log_le_log (by positivity) hMi_le_N
  have hLM_ge_sqrtL : Real.sqrt L ≤ LM := by
    simpa [X₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX₀_le_Mi
  have hLM_ge_div : L / LL ≤ LM :=
    hdiv_LL_le_ε.trans ((Real.log_rpow hN_pos ε).symm.trans_le
      (Real.log_le_log (by positivity) hNε_le_Mi))
  have hLLM_le_LL : LLM ≤ LL := Real.log_le_log (by positivity) hLM_le_L
  have hLLM_ge_34 : (3 / 4 : ℝ) * LL ≤ LLM := by
    have h1 := Real.log_le_log (div_pos hL_pos hLL_pos) hLM_ge_div
    rw [Real.log_div hL_pos.ne' hLL_pos.ne'] at h1
    linarith [hLLL_le_quarter]
  have hLLM_ge12 : 12 ≤ LLM := by linarith
  have hLLM_pos : 0 < LLM := by linarith
  have hAi_A : Ai ⊆ A := fun n hn ↦
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hn).1).1).1
  have hAi_interval : ∀ n ∈ Ai, (Mi : ℝ) ^ (1 - 1 / LLM) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (Mi : ℝ) := by
    intro n hn
    rcases (Finset.mem_filter.mp hn).2 with ⟨hn_lo, hn_hi⟩
    refine ⟨?_, by exact_mod_cast (Nat.le_floor hn_hi : n ≤ Mi)⟩
    have hexp_le : 1 - 1 / LLM ≤ δ := by
      dsimp only [δ]
      have : 1 / LL ≤ 1 / LLM := one_div_le_one_div_of_le hLLM_pos hLLM_le_LL
      linarith
    have h1 : (Mi : ℝ) ^ (1 - 1 / LLM) ≤ (Mi : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Mi)) hexp_le
    have h2 : (Mi : ℝ) ^ δ ≤ (Nseq i) ^ δ :=
      Real.rpow_le_rpow (by positivity) hMi_le_Nseq hδ_pos.le
    have h3 : (Nseq i) ^ δ = Nseq (i + 1) := by
      dsimp only [Nseq]
      rw [← Real.rpow_mul hN_pos.le, ← pow_succ]
    exact (h1.trans (h2.trans_eq h3)).trans hn_lo
  have hAi_Icc : Ai ⊆ Finset.Icc 1 Mi := fun n hn ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA_Icc (hAi_A hn))).1,
      by exact_mod_cast (hAi_interval n hn).2⟩
  set Y_pp : ℝ := (Mi : ℝ) ^ (1 - 6 / LLM)
  let Ai_bad : Finset ℕ := Ai.filter (fun n ↦ ∃ q : ℕ, IsPrimePow q ∧ q ∣ n ∧ Y_pp < (q : ℝ))
  have hAibad_bd : (recSum Ai_bad : ℝ) ≤ 1792 * (L / LL ^ 2) := by
    have h1 := recSum_large_primePow_dvd_le hMi_ge16 hLM_ge132 hLLM_ge12
      ((Finset.filter_subset _ Ai).trans hAi_Icc) (fun _ hn ↦ (Finset.mem_filter.mp hn).2)
    have hLLM_sq : (9 / 16 : ℝ) * LL ^ 2 ≤ LLM ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hLLM_ge_34 2
      linarith
    calc (recSum Ai_bad : ℝ)
        ≤ 1008 * LM / LLM ^ 2 := h1
      _ ≤ 1008 * L / ((9 / 16 : ℝ) * LL ^ 2) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hLLM_sq
      _ = 1792 * (L / LL ^ 2) := by ring
  let Ai' : Finset ℕ := Ai \ Ai_bad
  have hAi'_rec : LM ^ ((1 : ℝ) / 200) ≤ (recSum Ai' : ℝ) := by
    have hC2 : 16000 ≤ C := le_max_right _ _
    have h4000 : 4000 * (L / LL ^ 2) ≤ (recSum Ai : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith : (4000 : ℝ) ≤ C / 4) (by positivity)).trans hRAi
    have hsdiff : (recSum Ai' : ℝ) = (recSum Ai : ℝ) - (recSum Ai_bad : ℝ) :=
      cast_recSum_sdiff (Finset.filter_subset _ Ai)
    have h1 : L / LL ^ 2 ≤ (recSum Ai' : ℝ) := by
      have : (0 : ℝ) ≤ L / LL ^ 2 := by positivity
      linarith
    have hLL2_le : LL ^ 2 ≤ L ^ ((1 : ℝ) / 2) := by
      calc LL ^ 2
          ≤ (L ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := pow_le_pow_left₀ hLL_pos.le hLL_rpow 2
        _ = (L ^ ((1 : ℝ) / 4)) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
        _ = L ^ (((1 : ℝ) / 4) * ((2 : ℕ) : ℝ)) := (Real.rpow_mul hL_pos.le _ _).symm
        _ = L ^ ((1 : ℝ) / 2) := by norm_num
    have hL_half : L ^ ((1 : ℝ) / 2) ≤ L / LL ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hLL_pos)]
      calc L ^ ((1 : ℝ) / 2) * LL ^ 2
          ≤ L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hLL2_le (by positivity)
        _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
    have hLM_200 : LM ^ ((1 : ℝ) / 200) ≤ L ^ ((1 : ℝ) / 2) :=
      (Real.rpow_le_rpow (by positivity) hLM_le_L (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    exact hLM_200.trans (hL_half.trans h1)
  have h1200_le_500 : L ^ ((1 : ℝ) / 1200) ≤ LM ^ ((1 : ℝ) / 500) := by
    have h1 : L ^ ((1 : ℝ) / 1000) ≤ LM ^ ((1 : ℝ) / 500) := by
      have hsqrt_rpow : L ^ ((1 : ℝ) / 2) ≤ LM := by rwa [← Real.sqrt_eq_rpow]
      calc L ^ ((1 : ℝ) / 1000)
          = (L ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 500) := by
            rw [← Real.rpow_mul hL_pos.le]; norm_num
        _ ≤ LM ^ ((1 : ℝ) / 500) := Real.rpow_le_rpow (by positivity) hsqrt_rpow (by norm_num)
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans h1
  have hAi'_prime : ∀ n ∈ Ai', ∃ p : ℕ,
      p.Prime ∧ 5 ≤ p ∧ (p : ℝ) ≤ LM ^ ((1 : ℝ) / 500) ∧ p ∣ n := fun n hn ↦ by
    have hnA₁ : n ∈ A₁ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).1
    rcases Finset.mem_sdiff.mp hnA₁ with ⟨hn_ge_filt, hn_not_XY⟩
    rcases Finset.mem_filter.mp hn_ge_filt with ⟨hnA, hn_ge⟩
    have hn_not_X : n ∉ X_set := fun hX ↦ hn_not_XY (Finset.mem_union_left _ hX)
    have hn_Icc : n ∈ Finset.Icc ⌈X₀⌉₊ N := Finset.mem_Icc.mpr
      ⟨Nat.ceil_le.mpr (hX₀_le_Nε.trans hn_ge), (Finset.mem_Icc.mp (hA_Icc hnA)).2⟩
    have hex : ¬ ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℝ) ≤ L ^ ((1 : ℝ) / 1200) → ¬ p ∣ n :=
      fun hall ↦ hn_not_X (Finset.mem_filter.mpr ⟨hn_Icc, hall⟩)
    push Not at hex
    obtain ⟨p, hp, hp5, hp_le, hpn⟩ := hex
    exact ⟨p, hp, hp5, hp_le.trans h1200_le_500, hpn⟩
  have hAi'_smooth : ∀ n ∈ Ai', ∀ q : ℕ, IsPrimePow q → q ∣ n → (q : ℝ) ≤ Y_pp := by
    intro n hn q hpp hqn
    by_contra hgt
    exact (Finset.mem_sdiff.mp hn).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hn).1, q, hpp, hqn, not_le.mp hgt⟩)
  have hAi'_ω : ∀ n ∈ Ai', (99 / 100 : ℝ) * LLM ≤
        (ArithmeticFunction.cardDistinctFactors n : ℝ) ∧
      (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤ 2 * LLM := fun n hn ↦ by
    have hnA₁ : n ∈ A₁ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).1
    rcases Finset.mem_sdiff.mp hnA₁ with ⟨hn_ge_filt, hn_not_XY⟩
    rcases Finset.mem_filter.mp hn_ge_filt with ⟨hnA, hn_ge⟩
    have hn_not_Y : n ∉ Y_set := fun hY ↦ hn_not_XY (Finset.mem_union_right _ hY)
    have hn_Icc : n ∈ Finset.Icc ⌈X₀⌉₊ N := Finset.mem_Icc.mpr
      ⟨Nat.ceil_le.mpr (hX₀_le_Nε.trans hn_ge), (Finset.mem_Icc.mp (hA_Icc hnA)).2⟩
    have hgood : ¬ ((ArithmeticFunction.cardDistinctFactors n : ℝ) < (99 / 100 : ℝ) * LL ∨
        (101 / 100 : ℝ) * LL ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ)) :=
      fun hbad ↦ hn_not_Y (Finset.mem_filter.mpr ⟨hn_Icc, hbad⟩)
    push Not at hgood
    exact ⟨(by linarith : (99 / 100 : ℝ) * LLM ≤ (99 / 100 : ℝ) * LL).trans hgood.1,
      hgood.2.le.trans (by linarith : (101 / 100 : ℝ) * LL ≤ 2 * LLM)⟩
  obtain ⟨S, hSAi', hS_rec⟩ := hcor Mi hMi_cor Ai'
    (fun n hn ↦ hAi_interval n (Finset.sdiff_subset hn)) hAi'_rec hAi'_prime hAi'_smooth hAi'_ω
  exact ⟨S, hSAi'.trans (Finset.sdiff_subset.trans hAi_A), hS_rec⟩

/-- **Quantitative reciprocal-sum threshold for unit fractions (all $N \ge 16$)**: there exists
$C > 0$ such that for every integer $N \ge 16$ and every $A \subseteq \{1, \dots, N\}$ satisfying
$R(A) \ge C \frac{\log\log\log N}{\log\log N} \log N$, there is a subset $S \subseteq A$ with
$R(S) = 1$. -/
theorem exists_const_forall_sixteen_le_exists_subset_recSum_eq_one :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N → ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N →
      C * (Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) *
        Real.log (N : ℝ) ≤ (recSum A : ℝ) →
      ∃ S ⊆ A, recSum S = 1 := by
  obtain ⟨C₀, hC₀, hev⟩ := exists_const_eventually_exists_subset_recSum_eq_one
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let f : ℕ → ℝ := fun N ↦
    (Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) * Real.log (N : ℝ)
  have hf_pos : ∀ {N : ℕ}, 16 ≤ N → 0 < f N := fun {N} hN ↦ by
    have hlll := log_log_log_pos_of_sixteen_le hN
    have hl_gt1 : 1 < Real.log (N : ℝ) :=
      lt_trans (by linarith [Real.exp_one_gt_d9]) (exp_one_lt_log_of_sixteen_le hN)
    have hll : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hl_gt1
    exact mul_pos (div_pos hlll hll) (zero_lt_one.trans hl_gt1)
  let g : ℕ → ℝ := fun N ↦ (Real.log (N : ℝ) + 2) / f N
  have hg_nn : ∀ N ∈ Finset.Ico 16 N₀, 0 ≤ g N := fun N hN ↦ by
    have h16 : 16 ≤ N := (Finset.mem_Ico.mp hN).1
    exact div_nonneg (add_nonneg (Real.log_natCast_nonneg N) zero_le_two) (hf_pos h16).le
  set C : ℝ := C₀ + ∑ N ∈ Finset.Ico 16 N₀, g N
  have hsum_nn : 0 ≤ ∑ N ∈ Finset.Ico 16 N₀, g N := Finset.sum_nonneg hg_nn
  refine ⟨C, add_pos_of_pos_of_nonneg hC₀ hsum_nn, fun N hN16 A hA hRA ↦ ?_⟩
  rcases le_or_gt N₀ N with hge | hlt
  · refine hN₀ N hge A hA ?_
    have hle : C₀ * f N ≤ C * f N := mul_le_mul_of_nonneg_right (by linarith) (hf_pos hN16).le
    simpa only [f, mul_assoc] using hle.trans (by simpa only [mul_assoc] using hRA)
  · exfalso
    have hmem : N ∈ Finset.Ico 16 N₀ := Finset.mem_Ico.mpr ⟨hN16, hlt⟩
    have hg_le_C : g N ≤ C :=
      (Finset.single_le_sum hg_nn hmem).trans (le_add_of_nonneg_left hC₀.le)
    have hlow : Real.log (N : ℝ) + 2 ≤ (recSum A : ℝ) := by
      have h1 : Real.log (N : ℝ) + 2 ≤ C * f N :=
        (div_le_iff₀ (hf_pos hN16)).mp hg_le_C
      exact h1.trans (by simpa only [f, mul_assoc] using hRA)
    have hhigh : (recSum A : ℝ) ≤ Real.log (N : ℝ) + 1 :=
      (cast_recSum_mono hA).trans (cast_recSum_Icc_one_le N)
    linarith

/-- **Upper bound on the extremal unit-fraction-avoiding reciprocal sum $\lambda(N)$**: there exists
$C > 0$ such that $\lambda(N) \le C \frac{\log\log\log N}{\log\log N} \log N$ for all sufficiently
large $N$. -/
theorem exists_const_eventually_maxUnitFracAvoid_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      maxUnitFracAvoid N ≤
        C * (Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) *
          Real.log (N : ℝ) := by
  obtain ⟨C, hC, hev⟩ := exists_const_eventually_exists_subset_recSum_eq_one
  refine ⟨C, hC, hev.mono fun N hN ↦ maxUnitFracAvoid_le_iff.mpr fun A hA havoid ↦ ?_⟩
  by_contra! hgt
  exact havoid ((hasUnitFracSubset_iff A).mpr (hN A hA hgt.le))

/-- **Two-sided asymptotic sandwich for $\lambda(N)$**: there exist constants $c > 0$ and $C > 0$
such that $c (\log\log N)^2 \le \lambda(N) \le C \frac{\log\log\log N}{\log\log N} \log N$ for all
sufficiently large $N$. -/
theorem exists_consts_eventually_maxUnitFracAvoid_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      c * (Real.log (Real.log (N : ℝ))) ^ 2 ≤ maxUnitFracAvoid N ∧
        maxUnitFracAvoid N ≤
          C * (Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) *
            Real.log (N : ℝ) := by
  obtain ⟨c, hc, hlo⟩ := exists_const_eventually_log_log_sq_le_maxUnitFracAvoid
  obtain ⟨C, hC, hhi⟩ := exists_const_eventually_maxUnitFracAvoid_le
  exact ⟨c, C, hc, hC, (hlo.and hhi).mono fun _ h ↦ h⟩

end QuantitativeThreshold

/-! ### Part 3: Erdős–Graham Density Criterion and Logarithmic-Density Consequence -/

section DensityCriterion

private lemma exists_finset_recSum_eq_one_of_one_div_step_set {A : Set ℕ} {D : ℕ}
    (hstep : ∀ F : Finset ℕ, ∃ S : Finset ℕ, (S : Set ℕ) ⊆ A \ (F : Set ℕ) ∧
      (∀ n ∈ S, 1 ≤ n) ∧ ∃ d ∈ Finset.Icc 1 D, recSum S = 1 / (d : ℚ)) :
    ∃ S : Finset ℕ, (S : Set ℕ) ⊆ A ∧ (∀ n ∈ S, 1 ≤ n) ∧ recSum S = 1 := by
  have hbuild : ∀ k : ℕ, ∃ (S_seq : ℕ → Finset ℕ) (d_seq : ℕ → ℕ),
      (∀ i < k, (S_seq i : Set ℕ) ⊆ A ∧ ∀ n ∈ S_seq i, 1 ≤ n) ∧
      ((Finset.range k : Set ℕ).PairwiseDisjoint S_seq) ∧
      (∀ i < k, d_seq i ∈ Finset.Icc 1 D ∧ recSum (S_seq i) = 1 / (d_seq i : ℚ)) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ ↦ ∅, fun _ ↦ 1, by simp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨S_seq, d_seq, hsub, hdisj, hd_mem⟩ := ih
      set U : Finset ℕ := (Finset.range k).biUnion S_seq
      obtain ⟨S_new, hS_new, hS_pos, d_new, hd_new, hrec_new⟩ := hstep U
      let S_seq' : ℕ → Finset ℕ := fun i ↦ if i = k then S_new else S_seq i
      let d_seq' : ℕ → ℕ := fun i ↦ if i = k then d_new else d_seq i
      have hdisj_new : ∀ i < k, Disjoint S_new (S_seq i) := fun i hi ↦
        Finset.disjoint_left.mpr fun x hx_new hxi ↦
          (hS_new hx_new).2 (Finset.mem_coe.mpr
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hxi⟩))
      refine ⟨S_seq', d_seq', fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
      · dsimp only [S_seq']; split_ifs with h
        · exact ⟨hS_new.trans Set.sdiff_subset, hS_pos⟩
        · exact hsub i (by omega)
      · intro i hi j hj hij
        have hi_lt : i < k + 1 := Finset.mem_range.mp hi
        have hj_lt : j < k + 1 := Finset.mem_range.mp hj
        change Disjoint (S_seq' i) (S_seq' j)
        dsimp only [S_seq']
        split_ifs with hik hjk
        · omega
        · exact hdisj_new j (by omega)
        · exact (hdisj_new i (by omega)).symm
        · exact hdisj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hij
      · dsimp only [S_seq', d_seq']; split_ifs with h
        · exact ⟨hd_new, hrec_new⟩
        · exact hd_mem i (by omega)
  set K : ℕ := D * D + 1
  obtain ⟨S_seq, d_seq, hsub, hdisj, hd_mem⟩ := hbuild K
  have hmaps : ∀ i ∈ Finset.range K, d_seq i ∈ Finset.Icc 1 D := fun i hi ↦
    (hd_mem i (Finset.mem_range.mp hi)).1
  have hex_d : ∃ d ∈ Finset.Icc 1 D,
      d ≤ ((Finset.range K).filter (fun i ↦ d_seq i = d)).card := by
    by_contra! hlt
    have hcard_eq := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_range] at hcard_eq
    have hsum_le : ∑ d ∈ Finset.Icc 1 D,
        ((Finset.range K).filter (fun i ↦ d_seq i = d)).card ≤
        ∑ _d ∈ Finset.Icc 1 D, D :=
      Finset.sum_le_sum fun d hd ↦ (hlt d hd).le.trans (Finset.mem_Icc.mp hd).2
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at hsum_le
    omega
  obtain ⟨d, hd, hd_card⟩ := hex_d
  obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hd_card
  refine ⟨J.biUnion S_seq, ?_, fun n hn ↦ ?_, ?_⟩
  · rw [Finset.coe_biUnion]
    exact Set.iUnion₂_subset fun i hi ↦
      (hsub i (Finset.mem_range.mp (Finset.mem_filter.mp (hJ_sub hi)).1)).1
  · rcases Finset.mem_biUnion.mp hn with ⟨i, hiJ, hni⟩
    exact (hsub i (Finset.mem_range.mp (Finset.mem_filter.mp (hJ_sub hiJ)).1)).2 n hni
  · exact recSum_biUnion_eq_one_of_card_eq (Finset.mem_Icc.mp hd).1
      (hdisj.subset fun i hi ↦ (Finset.mem_filter.mp (hJ_sub hi)).1) hJ_card fun i hi ↦ by
      rcases Finset.mem_filter.mp (hJ_sub hi) with ⟨hiK, hd_eq⟩
      rw [← hd_eq]
      exact (hd_mem i (Finset.mem_range.mp hiK)).2

private lemma exists_finset_recSum_eq_one_div_of_upperNaturalDensity_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ B : Set ℕ, δ ≤ Dynamics.upperNaturalDensity B →
      ∃ S : Finset ℕ, (S : Set ℕ) ⊆ B ∧ (∀ n ∈ S, 1 ≤ n) ∧
        ∃ d ∈ Finset.Icc 1 D, recSum S = 1 / (d : ℚ) := by
  obtain ⟨C_sieve, hC_sieve, hev_sieve⟩ := exists_card_sdiff_two_primes_four_lt_le
  obtain ⟨C_ω, hC_ω, hev_ω⟩ := exists_card_omega_bad_Icc_le
  set y : ℝ := max 2 (16 / δ)
  have hy_ge2 : 2 ≤ y := le_max_left _ _
  have hy_pos : 0 < y := by linarith
  have hy_ge16 : 16 / δ ≤ y := le_max_right _ _
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  set K_exp : ℝ := max 4 ((16 * C_sieve / δ) ^ (2 : ℕ))
  have hK_ge4 : 4 ≤ K_exp := le_max_left _ _
  have hK_ge_sq : (16 * C_sieve / δ) ^ (2 : ℕ) ≤ K_exp := le_max_right _ _
  set z : ℝ := y ^ K_exp
  have hz_gt_4y : 4 * y < z := by
    have hy4 : y ^ (4 : ℕ) ≤ z := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast hK_ge4)
    have h8 : 8 * y ≤ y ^ (4 : ℕ) := by
      have hfact : y ^ (4 : ℕ) - 8 * y = y * (y - 2) * (y ^ 2 + 2 * y + 4) := by ring
      have hnn : 0 ≤ y * (y - 2) * (y ^ 2 + 2 * y + 4) :=
        mul_nonneg (mul_nonneg hy_pos.le (by linarith)) (by positivity)
      linarith
    linarith
  have hz_ge1 : 1 ≤ z := by linarith
  have hratio_sieve : C_sieve * (Real.log y / Real.log z) ^ ((1 : ℝ) / 2) ≤ δ / 16 := by
    have hlogz : Real.log z = K_exp * Real.log y := Real.log_rpow hy_pos _
    have hdiv_eq : Real.log y / Real.log z = 1 / K_exp := by
      rw [hlogz]; field_simp [hlogy.ne']
    rw [hdiv_eq, ← Real.sqrt_eq_rpow]
    have hinv_le : 1 / K_exp ≤ (δ / (16 * C_sieve)) ^ (2 : ℕ) := by
      have h1 : 1 / ((16 * C_sieve / δ) ^ (2 : ℕ)) = (δ / (16 * C_sieve)) ^ (2 : ℕ) := by
        field_simp [hδ.ne', hC_sieve.ne']
      exact (one_div_le_one_div_of_le (by positivity) hK_ge_sq).trans_eq h1
    have hsqrt_le : Real.sqrt (1 / K_exp) ≤ δ / (16 * C_sieve) :=
      (Real.sqrt_le_sqrt hinv_le).trans_eq (Real.sqrt_sq (by positivity))
    calc C_sieve * Real.sqrt (1 / K_exp)
        ≤ C_sieve * (δ / (16 * C_sieve)) := mul_le_mul_of_nonneg_left hsqrt_le hC_sieve.le
      _ = δ / 16 := by field_simp [hC_sieve.ne']
  set D : ℕ := ⌊z⌋₊
  have hD_ge1 : 1 ≤ D := Nat.le_floor (by exact_mod_cast hz_ge1)
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hev_all := ((((((Filter.eventually_ge_atTop 16).and
    (hlog_top.eventually_ge_atTop (max 132 (max (z ^ (500 : ℝ)) ((y / 2) ^ (200 : ℝ)))))).and
    (hll_top.eventually_ge_atTop (max 12 (max (144 * 16 / δ) (16 * C_ω / δ))))).and
    (eventually_rpow_log_div_rpow_le (a := 0) (C := 16 / δ) zero_lt_one)).and
    hev_sieve).and hev_ω).and eventually_exists_subset_recSum_eq_one_div_mem_Icc
  refine ⟨D, hD_ge1, fun B hB_dens ↦ ?_⟩
  obtain ⟨seq, hmono, _, hlim⟩ := Dynamics.exists_strictMono_pos_tendsto_upperNaturalDensity_Icc B
  have hhalf_lt : δ / 2 < Dynamics.upperNaturalDensity B := by linarith
  have hev_seq := (hlim.eventually (lt_mem_nhds hhalf_lt)).and
    (hmono.tendsto_atTop.eventually hev_all)
  obtain ⟨idx, hB_gt, ⟨⟨⟨⟨⟨⟨hN16, hL_big⟩, hLL_big⟩, hrpow_small⟩, hsieveN⟩, hωN⟩, htechN⟩⟩ :=
    hev_seq.exists
  set N : ℕ := seq idx
  set L : ℝ := Real.log (N : ℝ)
  set LL : ℝ := Real.log L
  have hN_pos : (0 : ℝ) < N := by positivity
  have hL_ge132 : 132 ≤ L := (le_max_left _ _).trans hL_big
  have hL_pos : 0 < L := by linarith
  have hL_ge_z500 : z ^ (500 : ℝ) ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL_big)
  have hL_ge_y200 : (y / 2) ^ (200 : ℝ) ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hL_big)
  have hLL_ge12 : 12 ≤ LL := (le_max_left _ _).trans hLL_big
  have hLL_ge_pp : 144 * 16 / δ ≤ LL :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hLL_big)
  have hLL_ge_ω : 16 * C_ω / δ ≤ LL :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hLL_big)
  have hLL_pos : 0 < LL := by linarith
  have hz_le_500 : z ≤ L ^ ((1 : ℝ) / 500) := by
    have hz_eq : z = (z ^ (500 : ℝ)) ^ ((1 : ℝ) / 500) := by
      rw [← Real.rpow_mul (by positivity)]; norm_num
    exact hz_eq ▸ Real.rpow_le_rpow (by positivity) hL_ge_z500 (by norm_num)
  have hz_le_half : z ≤ L ^ ((1 : ℝ) / 2) :=
    hz_le_500.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  classical
  let B₀ : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ B)
  have hB₀_card : (δ / 2) * (N : ℝ) ≤ (B₀.card : ℝ) := by
    rw [← Dynamics.prefixCardIcc_eq_card_filter B N]
    exact ((lt_div_iff₀ hN_pos).mp hB_gt).le
  let E₁ : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ (n : ℝ) < (N : ℝ) ^ (1 - 1 / LL))
  let E₂ : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦
    ∃ q : ℕ, IsPrimePow q ∧ q ∣ n ∧ (N : ℝ) ^ (1 - 6 / LL) < (q : ℝ))
  let E₃ : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦
    (ArithmeticFunction.cardDistinctFactors n : ℝ) < (99 / 100 : ℝ) * LL ∨
    (101 / 100 : ℝ) * LL ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ))
  let E₄ : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ ¬ ∃ p₁ p₂ : ℕ,
    p₁.Prime ∧ p₂.Prime ∧ y ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ z ∧
    y ≤ (p₂ : ℝ) ∧ (p₂ : ℝ) ≤ z ∧ 4 * p₁ < p₂ ∧ p₁ ∣ n ∧ p₂ ∣ n)
  have hE₁_bd : (E₁.card : ℝ) ≤ (δ / 16) * (N : ℝ) := by
    have hsub : E₁ ⊆ Finset.Icc 1 ⌊(N : ℝ) ^ (1 - 1 / LL)⌋₊ := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hlt⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnIcc).1,
        (Nat.le_floor_iff (by positivity)).mpr hlt.le⟩
    have hcard : (E₁.card : ℝ) ≤ (N : ℝ) ^ (1 - 1 / LL) :=
      (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans
        (by rw [Nat.card_Icc, Nat.add_sub_cancel]))).trans (Nat.floor_le (by positivity))
    have hsplit : (N : ℝ) ^ (1 - 1 / LL) = (N : ℝ) * (N : ℝ) ^ (-1 / LL) := by
      calc (N : ℝ) ^ (1 - 1 / LL)
          = (N : ℝ) ^ ((1 : ℝ) + (-1 / LL)) := by congr 1; ring
        _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-1 / LL) := Real.rpow_add hN_pos _ _
        _ = (N : ℝ) * (N : ℝ) ^ (-1 / LL) := by rw [Real.rpow_one]
    have hinv_le : (N : ℝ) ^ (-1 / LL) ≤ δ / 16 := by
      have h1 : (16 / δ) ≤ (N : ℝ) ^ (1 / LL) := by simpa [Real.rpow_zero] using hrpow_small
      rw [neg_div, Real.rpow_neg hN_pos.le, inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by positivity) h1).trans_eq (by field_simp [hδ.ne'])
    rw [hsplit, mul_comm] at hcard
    exact hcard.trans (mul_le_mul_of_nonneg_right hinv_le hN_pos.le)
  have hE₂_bd : (E₂.card : ℝ) ≤ (δ / 16) * (N : ℝ) := by
    set Y_N : ℝ := (N : ℝ) ^ (1 - 6 / LL)
    let Q_N : Finset ℕ := (Finset.Ioc ⌊Y_N⌋₊ N).filter IsPrimePow
    have hcover : E₂ ⊆ Q_N.biUnion (fun q ↦ (Finset.Icc 1 N).filter (q ∣ ·)) := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, q, hpp, hqn, hq_gt⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnN⟩
      have hqN : q ≤ N := (Nat.le_of_dvd hn1 hqn).trans hnN
      have hq_fl : ⌊Y_N⌋₊ < q := by
        by_contra hle
        have : (q : ℝ) ≤ Y_N :=
          (by exact_mod_cast Nat.le_of_not_lt hle : (q : ℝ) ≤ (⌊Y_N⌋₊ : ℝ)).trans
            (Nat.floor_le (by positivity))
        linarith
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_fl, hqN⟩, hpp⟩,
        Finset.mem_filter.mpr ⟨hnIcc, hqn⟩⟩
    have hcard_nat : E₂.card ≤ ∑ q ∈ Q_N, (N / q) :=
      (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun q hq ↦
          card_filter_dvd_Icc_le N q (Finset.mem_filter.mp hq).2.pos))
    have hcard_real : (E₂.card : ℝ) ≤ (N : ℝ) * ∑ q ∈ Q_N, (1 / (q : ℝ)) := by
      refine (Nat.cast_le.mpr hcard_nat).trans ?_
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Finset.mem_filter.mp hq).2.pos
      rw [mul_one_div, le_div_iff₀ hq_pos]
      exact_mod_cast Nat.div_mul_le_self N q
    have hq_sum := sum_primePow_inv_gt_smooth_le hN16 hL_ge132 hLL_ge12
    have h144_le : 144 / LL ≤ δ / 16 := by
      rw [div_le_div_iff₀ hLL_pos (by norm_num)]
      have := (div_le_iff₀ hδ).mp hLL_ge_pp
      linarith
    calc (E₂.card : ℝ)
        ≤ (N : ℝ) * (144 / LL) := hcard_real.trans (mul_le_mul_of_nonneg_left hq_sum hN_pos.le)
      _ ≤ (N : ℝ) * (δ / 16) := mul_le_mul_of_nonneg_left h144_le hN_pos.le
      _ = (δ / 16) * (N : ℝ) := mul_comm _ _
  have hE₃_bd : (E₃.card : ℝ) ≤ (δ / 16) * (N : ℝ) := by
    have h1 : C_ω / LL ≤ δ / 16 := by
      rw [div_le_div_iff₀ hLL_pos (by norm_num)]
      have := (div_le_iff₀ hδ).mp hLL_ge_ω
      linarith
    have hE₃_eq : (E₃.card : ℝ) ≤ C_ω * (N : ℝ) / LL := by
      simpa only [E₃, LL, L, Finset.filter_congr_decidable] using hωN
    calc (E₃.card : ℝ)
        ≤ C_ω * (N : ℝ) / LL := hE₃_eq
      _ = (C_ω / LL) * (N : ℝ) := by ring
      _ ≤ (δ / 16) * (N : ℝ) := mul_le_mul_of_nonneg_right h1 hN_pos.le
  have hE₄_bd : (E₄.card : ℝ) ≤ (δ / 16) * (N : ℝ) := by
    have hE₄_eq : (E₄.card : ℝ) ≤
        C_sieve * (Real.log y / Real.log z) ^ ((1 : ℝ) / 2) * (N : ℝ) := by
      have hfilt : E₄ = @Finset.filter ℕ _ (Classical.decPred _) (Finset.Icc 1 N) :=
        congrArg (fun d ↦ @Finset.filter ℕ _ d (Finset.Icc 1 N)) (Subsingleton.elim _ _)
      exact hfilt ▸ hsieveN y z hy_ge2 hz_gt_4y hz_le_half
    exact hE₄_eq.trans (mul_le_mul_of_nonneg_right hratio_sieve hN_pos.le)
  let B_N : Finset ℕ := B₀ \ (((E₁ ∪ E₂) ∪ E₃) ∪ E₄)
  have hB₀_cover : B₀ ⊆ (((B_N ∪ E₁) ∪ E₂) ∪ E₃) ∪ E₄ := fun n hn ↦ by
    by_cases hE : n ∈ (((E₁ ∪ E₂) ∪ E₃) ∪ E₄)
    · rcases Finset.mem_union.mp hE with h123 | h4
      · rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _ h1)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h3)
      · exact Finset.mem_union_right _ h4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hn, hE⟩))))
  have hB₀_card_le : (B₀.card : ℝ) ≤
      (B_N.card : ℝ) + (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) + (E₄.card : ℝ) := by
    have hnat : B₀.card ≤ B_N.card + E₁.card + E₂.card + E₃.card + E₄.card :=
      (Finset.card_le_card hB₀_cover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _))
    exact_mod_cast hnat
  have hBN_card : (δ / 4) * (N : ℝ) ≤ (B_N.card : ℝ) := by linarith
  have hBN_Icc : B_N ⊆ Finset.Icc 1 N := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hBN_rec_δ : δ / 4 ≤ (recSum B_N : ℝ) := by
    have hdiv : δ / 4 ≤ (B_N.card : ℝ) / (N : ℝ) := (le_div_iff₀ hN_pos).mpr hBN_card
    exact hdiv.trans (card_div_le_recSum hBN_Icc one_pos).1
  have hBN_rec : 2 / y + L ^ (-(1 : ℝ) / 200) ≤ (recSum B_N : ℝ) := by
    have h4y : 4 / y ≤ δ / 4 := by
      rw [div_le_div_iff₀ hy_pos (by norm_num)]
      have := (div_le_iff₀ hδ).mp hy_ge16
      linarith
    have h200 : L ^ (-(1 : ℝ) / 200) ≤ 2 / y := by
      have hy2 : y / 2 ≤ L ^ ((1 : ℝ) / 200) := by
        have heq : y / 2 = ((y / 2) ^ (200 : ℝ)) ^ ((1 : ℝ) / 200) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
        exact heq ▸ Real.rpow_le_rpow (by positivity) hL_ge_y200 (by norm_num)
      rw [neg_div, Real.rpow_neg hL_pos.le, inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by positivity) hy2).trans_eq (by ring)
    have h22 : 2 / y + 2 / y = 4 / y := by ring
    linarith
  have hBN_mem : ∀ n ∈ B_N, (N : ℝ) ^ (1 - 1 / LL) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ) := fun n hn ↦ by
    rcases Finset.mem_sdiff.mp hn with ⟨hnB₀, hn_notE⟩
    have hnIcc := (Finset.mem_filter.mp hnB₀).1
    have hn_not1 : n ∉ E₁ := fun h1 ↦ hn_notE (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ h1)))
    have hge : ¬ (n : ℝ) < (N : ℝ) ^ (1 - 1 / LL) := fun hlt ↦
      hn_not1 (Finset.mem_filter.mpr ⟨hnIcc, hlt⟩)
    exact ⟨not_lt.mp hge, by exact_mod_cast (Finset.mem_Icc.mp hnIcc).2⟩
  have hBN_div : ∀ n ∈ B_N, ∃ d₁ d₂ : ℕ,
      d₁ ∣ n ∧ d₂ ∣ n ∧ y ≤ (d₁ : ℝ) ∧ 4 * d₁ ≤ d₂ ∧ (d₂ : ℝ) ≤ z := fun n hn ↦ by
    rcases Finset.mem_sdiff.mp hn with ⟨hnB₀, hn_notE⟩
    have hnIcc := (Finset.mem_filter.mp hnB₀).1
    have hn_not4 : n ∉ E₄ := fun h4 ↦ hn_notE (Finset.mem_union_right _ h4)
    have hex : ¬ ¬ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ y ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ z ∧
        y ≤ (p₂ : ℝ) ∧ (p₂ : ℝ) ≤ z ∧ 4 * p₁ < p₂ ∧ p₁ ∣ n ∧ p₂ ∣ n :=
      fun hnot ↦ hn_not4 (Finset.mem_filter.mpr ⟨hnIcc, hnot⟩)
    push Not at hex
    obtain ⟨p₁, p₂, _, _, hyp₁, _, _, hp₂z, h4lt, hp₁n, hp₂n⟩ := hex
    exact ⟨p₁, p₂, hp₁n, hp₂n, hyp₁, h4lt.le, hp₂z⟩
  have hBN_smooth : ∀ n ∈ B_N, ∀ q : ℕ, IsPrimePow q → q ∣ n →
      (q : ℝ) ≤ (N : ℝ) ^ (1 - 6 / LL) := fun n hn q hpp hqn ↦ by
    rcases Finset.mem_sdiff.mp hn with ⟨hnB₀, hn_notE⟩
    have hnIcc := (Finset.mem_filter.mp hnB₀).1
    have hn_not2 : n ∉ E₂ := fun h2 ↦ hn_notE (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ h2)))
    by_contra hgt
    exact hn_not2 (Finset.mem_filter.mpr ⟨hnIcc, q, hpp, hqn, not_le.mp hgt⟩)
  have hBN_ω : ∀ n ∈ B_N, (99 / 100 : ℝ) * LL ≤
        (ArithmeticFunction.cardDistinctFactors n : ℝ) ∧
      (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤ 2 * LL := fun n hn ↦ by
    rcases Finset.mem_sdiff.mp hn with ⟨hnB₀, hn_notE⟩
    have hnIcc := (Finset.mem_filter.mp hnB₀).1
    have hn_not3 : n ∉ E₃ := fun h3 ↦
      hn_notE (Finset.mem_union_left _ (Finset.mem_union_right _ h3))
    have hgood : ¬ ((ArithmeticFunction.cardDistinctFactors n : ℝ) < (99 / 100 : ℝ) * LL ∨
        (101 / 100 : ℝ) * LL ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ)) :=
      fun hbad ↦ hn_not3 (Finset.mem_filter.mpr ⟨hnIcc, hbad⟩)
    push Not at hgood
    exact ⟨hgood.1, hgood.2.le.trans (by linarith)⟩
  obtain ⟨S, hSBN, d, hyd, hdz, hS_rec⟩ := htechN y z B_N
    (by linarith) (by linarith) hz_le_500 hBN_mem hBN_rec hBN_div hBN_smooth hBN_ω
  refine ⟨S, fun n hn ↦ (Finset.mem_filter.mp (Finset.sdiff_subset (hSBN hn))).2,
    fun n hn ↦ (Finset.mem_Icc.mp (hBN_Icc (hSBN hn))).1,
    d, Finset.mem_Icc.mpr ⟨by exact_mod_cast (by linarith : (1 : ℝ) ≤ d), Nat.le_floor hdz⟩, hS_rec⟩

/-- **Erdős–Graham positive upper natural density theorem for unit fractions**: every subset
$A \subseteq \mathbb{N}$ of positive upper natural density ($\overline{d}(A) > 0$) contains a finite
subset $S \subseteq A$ of positive integers whose reciprocals sum to $1$. -/
theorem exists_finset_recSum_eq_one_of_upperNaturalDensity_pos {A : Set ℕ}
    (hA : 0 < Dynamics.upperNaturalDensity A) :
    ∃ S : Finset ℕ, (S : Set ℕ) ⊆ A ∧ (∀ n ∈ S, 1 ≤ n) ∧ recSum S = 1 := by
  obtain ⟨D, _, hstep⟩ := exists_finset_recSum_eq_one_div_of_upperNaturalDensity_ge hA
  refine exists_finset_recSum_eq_one_of_one_div_step_set (D := D) fun F ↦ ?_
  have hdens : Dynamics.upperNaturalDensity A ≤
      Dynamics.upperNaturalDensity (A \ (F : Set ℕ)) :=
    (Dynamics.upperNaturalDensity_diff_finite A F.finite_toSet).symm.le
  exact hstep (A \ (F : Set ℕ)) hdens

/-- **Positive asymptotic natural density criterion for unit fractions**: every subset
$A \subseteq \mathbb{N}$ having asymptotic natural density $d > 0$ contains a finite subset
$S \subseteq A$ of positive integers whose reciprocals sum to $1$. -/
theorem exists_finset_recSum_eq_one_of_hasAsymptoticDensity_pos {A : Set ℕ} {d : ℝ}
    (hA : ProbabilityTheory.HasAsymptoticDensity A d) (hd : 0 < d) :
    ∃ S : Finset ℕ, (S : Set ℕ) ⊆ A ∧ (∀ n ∈ S, 1 ≤ n) ∧ recSum S = 1 :=
  exists_finset_recSum_eq_one_of_upperNaturalDensity_pos
    (upperNaturalDensity_pos_of_hasAsymptoticDensity_pos hA hd)

/-- **Positive upper logarithmic density criterion for unit fractions**: every subset
$A \subseteq \mathbb{N}$ of positive upper logarithmic density ($\overline{\delta}(A) > 0$) contains
a finite subset $S \subseteq A$ of positive integers whose reciprocals sum to $1$. -/
theorem exists_finset_recSum_eq_one_of_upperLogarithmicDensity_pos {A : Set ℕ}
    (hA : 0 < upperLogarithmicDensity A) :
    ∃ S : Finset ℕ, (S : Set ℕ) ⊆ A ∧ (∀ n ∈ S, 1 ≤ n) ∧ recSum S = 1 :=
  exists_finset_recSum_eq_one_of_upperNaturalDensity_pos
    (pos_upperNaturalDensity_of_pos_upperLogarithmicDensity hA)

end DensityCriterion

/-! ### Part 4: Natural Density of $\{2, 3, \dots\}$ and Croot's Colouring Theorem -/

section ColouringTheorem

/-- The set $\{2, 3, \dots\}$ has asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_Ici_two :
    ProbabilityTheory.HasAsymptoticDensity (Set.Ici 2) 1 := by
  rw [PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc]
  have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / (N : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hset : Set.Ici 2 ∩ Set.Icc 1 N = ((Finset.Icc 2 N : Finset ℕ) : Set ℕ) := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, Finset.coe_Icc]
    exact ⟨fun ⟨h2, _, hN'⟩ ↦ ⟨h2, hN'⟩, fun ⟨h2, hN'⟩ ↦ ⟨h2, by omega, hN'⟩⟩
  have hcard : Dynamics.prefixCardIcc (Set.Ici 2) N = N - 1 := by
    rw [Dynamics.prefixCardIcc_def, hset, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [hcard, Nat.cast_sub hN, Nat.cast_one, sub_div, div_self hN_pos.ne']

/-- The set $\{2, 3, \dots\}$ has lower natural density $1$. -/
theorem lowerAsymptoticDensity_Ici_two_eq_one :
    ProbabilityTheory.lowerAsymptoticDensity (Set.Ici 2) = 1 :=
  hasAsymptoticDensity_Ici_two.lowerAsymptoticDensity_eq

/-- The set $\{2, 3, \dots\}$ has upper natural density $1$. -/
theorem upperNaturalDensity_Ici_two_eq_one : Dynamics.upperNaturalDensity (Set.Ici 2) = 1 :=
  hasAsymptoticDensity_Ici_two.upperNaturalDensity_eq

/-- **Croot's finite-colouring theorem for unit fractions**: for any colouring of $\mathbb{N}$ in
finitely many colours, there exists a finite monochromatic subset $S \subseteq \{2, 3, \dots\}$
whose reciprocals sum to $1$. -/
theorem exists_monochromatic_finset_recSum_eq_one {α : Type*} [Finite α] (c : ℕ → α) :
    ∃ a : α, ∃ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) ∧ (∀ n ∈ S, c n = a) ∧ recSum S = 1 := by
  cases nonempty_fintype α
  let f : α → Set ℕ := fun a ↦ {n : ℕ | 2 ≤ n ∧ c n = a}
  have hunion : Set.Ici 2 = ⋃ a ∈ (Finset.univ : Finset α), f a := by
    ext n; simp [f]
  have hsum_ge : 1 ≤ ∑ a ∈ (Finset.univ : Finset α), Dynamics.upperNaturalDensity (f a) := by
    calc (1 : ℝ) = Dynamics.upperNaturalDensity (Set.Ici 2) :=
          upperNaturalDensity_Ici_two_eq_one.symm
      _ = Dynamics.upperNaturalDensity (⋃ a ∈ (Finset.univ : Finset α), f a) := by rw [hunion]
      _ ≤ ∑ a ∈ (Finset.univ : Finset α), Dynamics.upperNaturalDensity (f a) :=
          upperNaturalDensity_biUnion_le Finset.univ f
  have hex_a : ∃ a : α, 0 < Dynamics.upperNaturalDensity (f a) := by
    by_contra! hle
    have hsum_le : ∑ a ∈ (Finset.univ : Finset α), Dynamics.upperNaturalDensity (f a) ≤ 0 :=
      Finset.sum_nonpos fun a _ ↦ hle a
    linarith
  obtain ⟨a, ha_pos⟩ := hex_a
  obtain ⟨S, hS_sub, _, hS_rec⟩ := exists_finset_recSum_eq_one_of_upperNaturalDensity_pos ha_pos
  exact ⟨a, S, fun n hn ↦ (hS_sub hn).1, fun n hn ↦ (hS_sub hn).2, hS_rec⟩

/-- **Croot's finite-colouring theorem on $\{2, 3, \dots\}$**: for any colouring of
`Set.Ici 2` in finitely many colours, there exists a finite monochromatic subset
$S \subseteq \{2, 3, \dots\}$ whose reciprocals sum to $1$. -/
theorem exists_monochromatic_finset_recSum_eq_one_on_Ici {α : Type*} [Finite α]
    (c : Set.Ici 2 → α) :
    ∃ a : α, ∃ S : Finset (Set.Ici 2), (∀ x ∈ S, c x = a) ∧
      ∑ x ∈ S, (1 / ((x : ℕ) : ℚ)) = 1 := by
  let c' : ℕ → α := fun n ↦
    if h : 2 ≤ n then c ⟨n, Set.mem_Ici.mpr h⟩ else c ⟨2, Set.mem_Ici.mpr le_rfl⟩
  obtain ⟨a, S₀, hS₀_ge2, hS₀_col, hS₀_rec⟩ := exists_monochromatic_finset_recSum_eq_one c'
  let e : {n // n ∈ S₀} ↪ Set.Ici 2 :=
    ⟨fun x ↦ ⟨x.1, Set.mem_Ici.mpr (hS₀_ge2 x.1 x.2)⟩,
      fun x₁ x₂ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  refine ⟨a, S₀.attach.map e, fun x hx ↦ ?_, ?_⟩
  · rcases Finset.mem_map.mp hx with ⟨⟨n, hn⟩, _, rfl⟩
    change c ⟨n, Set.mem_Ici.mpr (hS₀_ge2 n hn)⟩ = a
    have hcol := hS₀_col n hn
    dsimp only [c'] at hcol
    rwa [dite_eq_left_of_eq_true (eq_true (hS₀_ge2 n hn))] at hcol
  · rw [Finset.sum_map]
    change ∑ x ∈ S₀.attach, (1 / (x.1 : ℚ)) = 1
    rw [Finset.sum_attach S₀ (fun n : ℕ ↦ 1 / (n : ℚ)), ← recSum_def]
    exact hS₀_rec

end ColouringTheorem

end Papers.arxiv_2112_03726
