module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01302.BergelsonRuzsaQuant
public import Papers.arxiv_2108_01302.BohrNeighborhood
public import Papers.arxiv_2108_01302.Correspondence
public import Papers.arxiv_2108_01302.DynamicalPositivity
public import Papers.arxiv_2108_01302.DynamicalReduction
public import Papers.arxiv_2108_01302.HaarConvolution

import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Main Theorems: Reduction Lemma, Generalized Bogoliouboff, and Quantitative Bergelson–Ruzsa

Formalization of the main results of John T. Griesmer,
*Bohr neighborhoods in generalized difference sets*
(`BohrNhoodsGeneralDiffs.tex`, Section 1, lines 79–167):

1. **Lemma 1.8 (`\label{lem:Reduction}`)**: finite-group counterexample on `ZMod 5` and the sharp
   repaired `[Infinite G]` reduction to Haar multilinear convolutions.
2. **Theorem 1.3 (`\label{thm:GeneralBogoliouboff}`) & Remark 1.5**: Bohr neighborhoods in strict
   and full generalized difference sets (unconditional for all countable abelian groups `G`, finite
   or infinite), together with permutation-reordering invariance.
3. **Corollary 1.4**: Bohr neighborhoods in `d`-fold distinct sumsets inside `ℕ →₀ ZMod p` for
   odd primes `p ∣ d`.
4. **Remark 1.6(ii)**: containment `generalizedDiffSet ![p, 1, -1] A ⊆ A - A` in `ℕ →₀ ZMod p`.
5. **Theorem 1.2 (`\label{thm:BergelsonRuzsa}`)**: full quantitative Bergelson–Ruzsa theorem on
   `ℤ` with explicit rank `bergelsonRuzsaRank` and radius `bergelsonRuzsaRadius`, including the
   canonical `TopologicalAddGroup.ContainsBohrSetOfRank` form.
6. **Non-vacuity benchmarks**: joint instantiation on `ℤ` (even integers) and `ℕ →₀ ZMod 3`.

## Main declarations

* `not_exists_haarConv_reduction_finite`, `exists_haarConv_reduction_of_infinite`
* `isBohrNeighborhoodOfZero_strictGeneralizedDiffSet_of_infinite`,
  `isBohrNeighborhoodOfZero_generalizedDiffSet`,
  `isBohrNeighborhoodOfZero_strictGeneralizedDiffSet_of_exists_pair_infinite`,
  `isBohrNeighborhoodOfZero_generalizedDiffSet_of_exists_pair`
* `isBohrNeighborhoodOfZero_strictSumset_finsupp_zmod`
* `generalizedDiffSet_p_one_neg_one_subset_diff`
* `exists_bohrSet_bergelsonRuzsa_strict_int`, `exists_bohrSet_bergelsonRuzsa_int`,
  `containsBohrSetOfRank_bergelsonRuzsa_int`
* `benchmark_generalizedDiffSet_even_int`, `benchmark_strictSumset_finsupp_zmod3`

## Source correspondence

In `BohrNhoodsGeneralDiffs.tex`:

* `\label{thm:BergelsonRuzsa}` (lines 79–81):
  `exists_bohrSet_bergelsonRuzsa_strict_int`, `exists_bohrSet_bergelsonRuzsa_int`,
  `containsBohrSetOfRank_bergelsonRuzsa_int`.
* `\label{thm:GeneralBogoliouboff}` (lines 92–100):
  `isBohrNeighborhoodOfZero_strictGeneralizedDiffSet_of_infinite`,
  `isBohrNeighborhoodOfZero_generalizedDiffSet`.
* Corollary 1.4 (lines 104–107):
  `isBohrNeighborhoodOfZero_strictSumset_finsupp_zmod`.
* Remark 1.5 (line 114):
  `isBohrNeighborhoodOfZero_strictGeneralizedDiffSet_of_exists_pair_infinite`,
  `isBohrNeighborhoodOfZero_generalizedDiffSet_of_exists_pair`.
* Remark 1.6(ii) (line 121):
  `generalizedDiffSet_p_one_neg_one_subset_diff`.
* `\label{lem:Reduction}` (lines 145–151):
  `not_exists_haarConv_reduction_finite`, `exists_haarConv_reduction_of_infinite`.

## Formalization notes

* `\label{lem:Reduction}` (`BohrNhoodsGeneralDiffs.tex`, lines 145–151):
  The lemma is stated for any countable abelian group `G` without assuming `[Infinite G]`.
  On finite `G = ZMod 5` with `m = 2`, `c = ![1, 2, 2]`, and `A = {0, 1}`, all hypotheses (1)–(3)
  of Theorem 1.3 hold and `folnerUpperBanachDensity A = 2 / 5 > 0`, yet NO compact Hausdorff
  abelian group `(K, mK)` with dense `ρ : ZMod 5 →+ K` and measurable `f' : K → [0, 1]` of
  integral `2 / 5` satisfies `2 • support(φ) ⊆ generalizedDiffSet c A`
  (`not_exists_haarConv_reduction_finite`). Adding `[Infinite G]` yields the sharp repaired
  reduction into `strictGeneralizedDiffSet c A` (`exists_haarConv_reduction_of_infinite`), while
  Theorem 1.3 itself holds unconditionally for both finite and infinite countable abelian groups
  (`isBohrNeighborhoodOfZero_generalizedDiffSet`).
-/

public section

noncomputable section

universe u

open Filter Finset Function MeasureTheory Set Topology
open scoped BigOperators ENNReal Pointwise symmDiff

namespace Papers.arxiv_2108_01302

/-! ### 1. Lemma 1.8: Finite-Group Counterexample and Sharp `[Infinite G]` Reduction -/

section ReductionLemma

private lemma folnerSeq_eventually_univ_of_finite {G : Type*} [AddCommGroup G] [Fintype G]
    {F : ℕ → Finset G} (hF : IsFolnerSeq F) :
    ∀ᶠ n in atTop, F n = Finset.univ := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hall : ∀ g : G, ∀ᶠ n in atTop,
      ((((F n : Set G) ∆ (g +ᵥ (F n : Set G))).ncard : ℝ) / ((F n).card : ℝ)) <
        1 / (Fintype.card G : ℝ) := fun g ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((isFolnerSeq_iff.mp hF).2 g)
      (1 / (Fintype.card G : ℝ)) (by positivity)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist
  have hfin : ∀ᶠ n in atTop, ∀ g : G,
      ((((F n : Set G) ∆ (g +ᵥ (F n : Set G))).ncard : ℝ) / ((F n).card : ℝ)) <
        1 / (Fintype.card G : ℝ) :=
    Filter.eventually_all.mpr hall
  filter_upwards [hfin] with n hn
  by_contra hne
  have hex_not : ∃ y : G, y ∉ F n := by
    by_contra hall_mem
    push Not at hall_mem
    exact hne (Finset.eq_univ_iff_forall.mpr hall_mem)
  obtain ⟨x, hx⟩ := hF.nonempty n
  obtain ⟨y, hy⟩ := hex_not
  have hy_mem : y ∈ (F n : Set G) ∆ ((y - x) +ᵥ (F n : Set G)) := by
    rw [Set.mem_symmDiff]
    right
    refine ⟨⟨x, hx, ?_⟩, hy⟩
    change (y - x) + x = y
    abel
  have hncard_ge : (1 : ℝ) ≤ (((F n : Set G) ∆ ((y - x) +ᵥ (F n : Set G))).ncard : ℝ) := by
    have hpos : 0 < ((F n : Set G) ∆ ((y - x) +ᵥ (F n : Set G))).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hy_mem⟩
    exact_mod_cast hpos
  have hFn_le : ((F n).card : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast Finset.card_le_univ (F n)
  have hFn_pos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (hF.card_pos n)
  have hge : 1 / (Fintype.card G : ℝ) ≤
      ((((F n : Set G) ∆ ((y - x) +ᵥ (F n : Set G))).ncard : ℝ) / ((F n).card : ℝ)) := by
    calc 1 / (Fintype.card G : ℝ)
        ≤ 1 / ((F n).card : ℝ) := one_div_le_one_div_of_le hFn_pos hFn_le
      _ ≤ (((F n : Set G) ∆ ((y - x) +ᵥ (F n : Set G))).ncard : ℝ) / ((F n).card : ℝ) :=
          div_le_div_of_nonneg_right hncard_ge hFn_pos.le
  linarith [hn (y - x)]

private lemma folnerUpperBanachDensity_eq_of_finite {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Set G) :
    folnerUpperBanachDensity A = (A.ncard : ℝ) / (Fintype.card G : ℝ) := by
  classical
  have hF_univ : IsFolnerSeq (fun _ : ℕ ↦ (Finset.univ : Finset G)) := by
    rw [isFolnerSeq_iff]
    refine ⟨fun _ ↦ ⟨0, Finset.mem_univ _⟩, fun g ↦ ?_⟩
    have hconst : (fun _ : ℕ ↦
        ((((Finset.univ : Finset G) : Set G) ∆ (g +ᵥ ((Finset.univ : Finset G) : Set G))).ncard :
          ℝ) / ((Finset.univ : Finset G).card : ℝ)) = fun _ ↦ (0 : ℝ) := by
      ext _
      have hv : g +ᵥ (Set.univ : Set G) = Set.univ := by
        ext x; simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_univ, true_and, iff_true]
        exact ⟨-g + x, add_neg_cancel_left g x⟩
      rw [Finset.coe_univ, hv, symmDiff_self, Set.bot_eq_empty, Set.ncard_empty, Nat.cast_zero,
        zero_div]
    rw [hconst]
    exact tendsto_const_nhds
  have hupper_eq : ∀ F : ℕ → Finset G, IsFolnerSeq F →
      folnerUpperDensity F A = (A.ncard : ℝ) / (Fintype.card G : ℝ) := by
    intro F hF
    rw [folnerUpperDensity_def]
    have hev : (fun n ↦ ((((F n : Set G) ∩ A).ncard : ℝ) / ((F n).card : ℝ))) =ᶠ[atTop]
        fun _ ↦ (A.ncard : ℝ) / (Fintype.card G : ℝ) := by
      filter_upwards [folnerSeq_eventually_univ_of_finite hF] with n hn
      rw [hn, Finset.coe_univ, Set.univ_inter, Finset.card_univ]
    rw [Filter.limsup_congr hev, Filter.limsup_const]
  refine le_antisymm ?_ ?_
  · rw [folnerUpperBanachDensity_def]
    refine csSup_le ⟨_, ⟨⟨fun _ ↦ Finset.univ, hF_univ⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨F, hF⟩, rfl⟩
    exact (hupper_eq F hF).le
  · rw [← hupper_eq _ hF_univ]
    exact hF_univ.folnerUpperDensity_le_folnerUpperBanachDensity A

private lemma haar_singleton_eq_inv_card {K : Type*} [AddCommGroup K] [Fintype K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (mK : Measure K) [mK.IsAddLeftInvariant] [IsProbabilityMeasure mK] (x : K) :
    mK {x} = (Fintype.card K : ℝ≥0∞)⁻¹ := by
  have hsame : ∀ y : K, mK {y} = mK {x} := fun y ↦ by
    have hpre : ((y - x) + ·) ⁻¹' {y} = {x} := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h
      · calc z = (y - x + z) - (y - x) := by abel
          _ = y - (y - x) := by rw [h]
          _ = x := by abel
      · subst h; abel
    rw [← hpre, measure_preimage_add]
  have hsum : (Fintype.card K : ℝ≥0∞) * mK {x} = 1 := by
    have h1 : (∑ y : K, mK {y}) = mK Set.univ := by
      rw [← measure_biUnion_finset (s := Finset.univ)
        (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ measurableSet_singleton a)]
      congr 1; ext y; simp
    simp_rw [hsame, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, measure_univ] at h1
    exact h1
  have hne0 : (Fintype.card K : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  have hnetop : (Fintype.card K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc mK {x} = (Fintype.card K : ℝ≥0∞)⁻¹ * ((Fintype.card K : ℝ≥0∞) * mK {x}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    _ = (Fintype.card K : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]

private lemma integral_eq_avg_of_finite_haar {K : Type*} [AddCommGroup K] [Fintype K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (mK : Measure K) [mK.IsAddLeftInvariant] [IsProbabilityMeasure mK] (g : K → ℝ) :
    ∫ k : K, g k ∂mK = ((Fintype.card K : ℝ)⁻¹) * ∑ k : K, g k := by
  rw [integral_fintype (Integrable.of_finite), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Measure.real, haar_singleton_eq_inv_card mK k, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]

/-- **Finite-group counterexample for Lemma 1.8 (`\label{lem:Reduction}`)**: on `G = ZMod 5`,
`m = 2`, `c = ![1, 2, 2]`, and `A = {0, 1}`, all hypotheses (1)–(3) of Theorem 1.3 hold and
`folnerUpperBanachDensity A = 2 / 5 > 0`, yet NO compact Hausdorff abelian group `(K, mK)` with
dense homomorphism `ρ : ZMod 5 →+ K` and measurable `f' : K → [0, 1]` satisfying
`∫ f' ∂mK = folnerUpperBanachDensity A` has
`(c 2 • ·) '' support (haarMultilinearConv mK ρ c (fun _ ↦ f')) ⊆ generalizedDiffSet c A`. -/
theorem not_exists_haarConv_reduction_finite :
    ¬ ∀ {G : Type} [AddCommGroup G] [Countable G] {m : ℕ}, 2 ≤ m →
        ∀ (c : Fin (m + 1) → ℤ) (A : Set G),
          (AddMonoid.exponent G : ℤ) ∣ ∑ i, c i →
          (∀ i, (zsmulAddGroupHom (c i) : G →+ G).range.FiniteIndex) →
          (zsmulAddGroupHom (c ⟨m - 1, by omega⟩ + c (Fin.last m)) : G →+ G).range.FiniteIndex →
          0 < folnerUpperBanachDensity A →
          ∃ (K : Type) (_ : AddCommGroup K) (_ : TopologicalSpace K)
            (_ : IsTopologicalAddGroup K) (_ : CompactSpace K) (_ : T2Space K)
            (_ : MeasurableSpace K) (_ : BorelSpace K)
            (mK : Measure K) (_ : mK.IsAddHaarMeasure)
            (_ : IsProbabilityMeasure mK) (ρ : G →+ K) (f' : K → ℝ),
            DenseRange ρ ∧ Measurable f' ∧ (∀ k, f' k ∈ Set.Icc (0 : ℝ) 1) ∧
            (∫ k, f' k ∂mK = folnerUpperBanachDensity A) ∧
            ((c (Fin.last m) • ·) ''
              Function.support (haarMultilinearConv mK ρ c (fun _ ↦ f'))) ⊆
              generalizedDiffSet c A := by
  intro hall
  let c : Fin 3 → ℤ := ![1, 2, 2]
  let A : Set (ZMod 5) := {0, 1}
  have hdiv : (AddMonoid.exponent (ZMod 5) : ℤ) ∣ ∑ i : Fin 3, c i := by
    have hsum : ∑ i : Fin 3, c i = (5 : ℕ) := by decide
    rw [hsum]; norm_cast
    exact AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr (by decide)
  have hA_dens : folnerUpperBanachDensity A = 2 / 5 := by
    rw [folnerUpperBanachDensity_eq_of_finite, ZMod.card]
    have hnc : A.ncard = 2 := by
      rw [show A = ({0, 1} : Set (ZMod 5)) from rfl,
        Set.ncard_pair (by decide : (0 : ZMod 5) ≠ 1)]
    rw [hnc]; norm_num
  have hA_pos : 0 < folnerUpperBanachDensity A := by rw [hA_dens]; norm_num
  obtain ⟨K, _, _, _, _, _, _, _, mK, _, _, ρ, f', hρ, _, hf'_Icc, hf'_int, hsub⟩ :=
    hall (G := ZMod 5) (m := 2) (by omega) c A hdiv (fun _ ↦ inferInstance) inferInstance hA_pos
  have hrange_fin : (Set.range ρ).Finite := Set.finite_range ρ
  have hrange_univ : Set.range ρ = Set.univ := by
    rw [← hρ.closure_range, hrange_fin.isClosed.closure_eq]
  have hρ_surj : Function.Surjective ρ := Set.range_eq_univ.mp hrange_univ
  have _ : Finite K := Finite.of_surjective ρ hρ_surj
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hcard_dvd : Fintype.card K ∣ 5 := by
    have hcard_eq : Fintype.card (ZMod 5 ⧸ ρ.ker) = Fintype.card K :=
      Fintype.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ρ hρ_surj).toEquiv
    rw [← hcard_eq]
    have hdvd_nat : Nat.card (ZMod 5 ⧸ ρ.ker) ∣ Nat.card (ZMod 5) := by
      have heq := AddSubgroup.card_mul_index ρ.ker
      refine ⟨Nat.card ρ.ker, ?_⟩
      rw [mul_comm, ← AddSubgroup.index, heq]
    simpa only [Nat.card_eq_fintype_card, ZMod.card] using hdvd_nat
  have hcard_cases : Fintype.card K = 1 ∨ Fintype.card K = 5 :=
    (Nat.dvd_prime Nat.prime_five).mp hcard_dvd
  have hdiff_zero : ∀ x ∈ generalizedDiffSet c A, x = 0 := by
    intro x hx
    rw [mem_generalizedDiffSet_iff] at hx
    rcases hx with ⟨a, ha, hinj, -⟩ | rfl
    · exfalso
      have hcard : (Finset.univ : Finset (Fin 3)).card ≤ ({0, 1} : Finset (ZMod 5)).card :=
        Finset.card_le_card_of_injOn a (fun i _ ↦ by simpa [A] using ha i)
          (fun _ _ _ _ h ↦ hinj h)
      revert hcard; decide
    · rfl
  rcases hcard_cases with hcard1 | hcard5
  · have _ : Subsingleton K := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have hf'_val : f' 0 = 2 / 5 := by
      have h := integral_eq_avg_of_finite_haar mK f'
      have huniv : (Finset.univ : Finset K) = {0} := by ext k; simp [Subsingleton.elim k 0]
      rw [hcard1, huniv, Finset.sum_singleton] at h
      simpa [hf'_int, hA_dens] using h.symm
    have hconv_pos : 0 < haarMultilinearConv mK ρ c (fun _ ↦ f') (1 : ZMod 5) := by
      rw [haarMultilinearConv_def]
      have hconst : ∀ (s : Fin 2 → K) (k : K),
          f' (k + ρ 1 - ∑ i : Fin 2, c i.castSucc • s i) *
            ∏ i : Fin 2, f' (k + c (Fin.last 2) • s i) = (2 / 5 : ℝ) ^ 3 := fun s k ↦ by
        rw [Fin.prod_univ_two]
        have h1 : k + ρ 1 - ∑ i : Fin 2, c i.castSucc • s i = 0 := Subsingleton.elim _ _
        have h2 : k + c (Fin.last 2) • s 0 = 0 := Subsingleton.elim _ _
        have h3 : k + c (Fin.last 2) • s 1 = 0 := Subsingleton.elim _ _
        rw [h1, h2, h3, hf'_val]; ring
      simp_rw [hconst, integral_const, probReal_univ, one_smul]
      norm_num
    have hmem : (2 : ZMod 5) ∈ generalizedDiffSet c A :=
      hsub ⟨1, hconv_pos.ne', by simp [c]⟩
    have h20 := hdiff_zero 2 hmem
    revert h20; decide
  · have hsum_f' : ∑ k : K, f' k = 2 := by
      have h := integral_eq_avg_of_finite_haar mK f'
      rw [hf'_int, hA_dens, hcard5] at h
      linarith
    have hex_pair : ∃ x₁ x₂ : K, x₁ ≠ x₂ ∧ 0 < f' x₁ ∧ 0 < f' x₂ := by
      have hex₁ : ∃ x₁ : K, 0 < f' x₁ := by
        by_contra hall0; push Not at hall0
        have h0 : ∑ k : K, f' k = 0 :=
          Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall0 k) (hf'_Icc k).1
        linarith
      rcases hex₁ with ⟨x₁, hx₁⟩
      by_contra hall2; push Not at hall2
      have hrest : ∑ k ∈ Finset.univ.erase x₁, f' k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hne : x₁ ≠ k := (Finset.ne_of_mem_erase hk).symm
        exact le_antisymm (hall2 x₁ k hne hx₁) (hf'_Icc k).1
      have hle1 : ∑ k : K, f' k ≤ 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₁), hrest, add_zero]
        exact (hf'_Icc x₁).2
      linarith
    rcases hex_pair with ⟨x₁, x₂, hx12, hfx₁, hfx₂⟩
    have h5_zero : ∀ z : K, (5 : ℤ) • z = 0 := fun z ↦ by
      obtain ⟨w, rfl⟩ := hρ_surj z
      rw [← map_zsmul]
      have hw : (5 : ℤ) • w = 0 := by
        change ((5 : ℕ) : ℤ) • w = 0
        rw [natCast_zsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rw [hw, map_zero]
    let s₂ : K := (3 : ℤ) • (x₂ - x₁)
    have h2s₂ : (2 : ℤ) • s₂ = x₂ - x₁ := by
      dsimp only [s₂]
      rw [← mul_smul]
      have h6 : (2 : ℤ) * 3 = 5 + 1 := by norm_num
      rw [h6, add_smul, h5_zero, one_zsmul, zero_add]
    obtain ⟨t, ht_eq⟩ := hρ_surj (x₂ - x₁)
    have ht_ne : t ≠ 0 := by
      intro ht0; subst ht0; rw [map_zero] at ht_eq
      exact hx12 (sub_eq_zero.mp ht_eq.symm).symm
    have h2t_ne : c (Fin.last 2) • t ≠ 0 := by
      intro h0
      have h2t : (2 : ZMod 5) * t = 0 := by simpa [c] using h0
      have hunit : (3 : ZMod 5) * ((2 : ZMod 5) * t) = 0 := by rw [h2t, mul_zero]
      have h32 : (3 : ZMod 5) * 2 = 1 := by decide
      rw [← mul_assoc, h32, one_mul] at hunit
      exact ht_ne hunit
    have hconv_pos : 0 < haarMultilinearConv mK ρ c (fun _ ↦ f') t := by
      rw [haarMultilinearConv_def]
      let μ₂ : Measure (Fin 2 → K) := Measure.pi fun _ : Fin 2 ↦ mK
      have hμ₂_sing : μ₂ {![0, s₂]} = (25 : ℝ≥0∞)⁻¹ := by
        have hset : ({![0, s₂]} : Set (Fin 2 → K)) =
            Set.univ.pi (fun i : Fin 2 ↦ ({(![0, s₂] : Fin 2 → K) i} : Set K)) := by
          ext s; simp only [Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff]
        rw [hset, Measure.pi_pi, Fin.prod_univ_two, haar_singleton_eq_inv_card mK,
          haar_singleton_eq_inv_card mK, hcard5]
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      have hinner_nn : ∀ s : Fin 2 → K,
          0 ≤ ∫ k : K, f' (k + ρ t - ∑ i : Fin 2, c i.castSucc • s i) *
            ∏ i : Fin 2, f' (k + c (Fin.last 2) • s i) ∂mK := fun s ↦
        integral_nonneg fun k ↦
          mul_nonneg (hf'_Icc _).1 (Finset.prod_nonneg fun _ _ ↦ (hf'_Icc _).1)
      have hinner_pos :
          0 < ∫ k : K, f' (k + ρ t - ∑ i : Fin 2, c i.castSucc • (![0, s₂] : Fin 2 → K) i) *
            ∏ i : Fin 2, f' (k + c (Fin.last 2) • (![0, s₂] : Fin 2 → K) i) ∂mK := by
        rw [integral_eq_avg_of_finite_haar mK, hcard5]
        refine mul_pos (by norm_num) ?_
        refine Finset.sum_pos'
          (fun k _ ↦ mul_nonneg (hf'_Icc _).1 (Finset.prod_nonneg fun _ _ ↦ (hf'_Icc _).1))
          ⟨x₁, Finset.mem_univ _, ?_⟩
        rw [Fin.sum_univ_two, Fin.prod_univ_two]
        have h1 : x₁ + ρ t - (c (0 : Fin 2).castSucc • (0 : K) +
            c (1 : Fin 2).castSucc • s₂) = x₁ := by
          have hc0 : c (0 : Fin 2).castSucc = 1 := rfl
          have hc1 : c (1 : Fin 2).castSucc = 2 := rfl
          rw [hc0, hc1, smul_zero, zero_add, h2s₂, ht_eq]; abel
        have h2 : x₁ + c (Fin.last 2) • (0 : K) = x₁ := by simp
        have h3 : x₁ + c (Fin.last 2) • s₂ = x₂ := by
          have hc2 : c (Fin.last 2) = 2 := rfl
          rw [hc2, h2s₂]; abel
        change 0 < f' (x₁ + ρ t - (c (0 : Fin 2).castSucc • (0 : K) +
            c (1 : Fin 2).castSucc • s₂)) *
          (f' (x₁ + c (Fin.last 2) • (0 : K)) * f' (x₁ + c (Fin.last 2) • s₂))
        rw [h1, h2, h3]
        exact mul_pos hfx₁ (mul_pos hfx₁ hfx₂)
      rw [integral_fintype (Integrable.of_finite)]
      refine Finset.sum_pos' (fun s _ ↦ smul_nonneg measureReal_nonneg (hinner_nn s))
        ⟨![0, s₂], Finset.mem_univ _, ?_⟩
      rw [smul_eq_mul]
      refine mul_pos ?_ hinner_pos
      rw [Measure.real, hμ₂_sing, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    have hmem : c (Fin.last 2) • t ∈ generalizedDiffSet c A :=
      hsub ⟨t, hconv_pos.ne', rfl⟩
    exact h2t_ne (hdiff_zero _ hmem)

/-- **Sharp repaired Lemma 1.8 (`\label{lem:Reduction}`)**: for any infinite countable abelian group
`G`, `m ≥ 1`, integer weights `c : Fin (m + 1) → ℤ` satisfying hypotheses (1)–(3) of Theorem 1.3,
and any `A : Set G`, there exist a compact metrizable abelian group `(K, mK)`, a dense-image
homomorphism `ρ : G →+ K`, and a measurable `f' : K → [0, 1]` with
`∫ z, f' z ∂mK = folnerUpperBanachDensity A` such that
`(c (Fin.last m) • ·) '' Function.support (haarMultilinearConv mK ρ c (fun _ ↦ f'))`
is contained in `strictGeneralizedDiffSet c A` (and hence in `generalizedDiffSet c A`). -/
theorem exists_haarConv_reduction_of_infinite {G : Type u} [AddCommGroup G] [Countable G]
    [Infinite G] {m : ℕ} (hm : 1 ≤ m) (c : Fin (m + 1) → ℤ)
    (hc_fin : ∀ i : Fin (m + 1), (zsmulAddGroupHom (c i) : G →+ G).range.FiniteIndex)
    (hc_pair : (zsmulAddGroupHom (c ⟨m - 1, by omega⟩ + c (Fin.last m)) :
      G →+ G).range.FiniteIndex)
    (hc_div : (AddMonoid.exponent G : ℤ) ∣ ∑ i : Fin (m + 1), c i)
    (A : Set G) :
    ∃ (K : Type u) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (_ : SecondCountableTopology K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (_ : MeasurableAdd₂ K)
      (mK : Measure K) (_ : mK.IsAddHaarMeasure) (_ : IsProbabilityMeasure mK)
      (ρ : G →+ K) (f' : K → ℝ),
      DenseRange ρ ∧
      Measurable f' ∧
      (∀ z, f' z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫ z, f' z ∂mK = folnerUpperBanachDensity A) ∧
      ((c (Fin.last m) • ·) '' Function.support (haarMultilinearConv mK ρ c (fun _ ↦ f'))) ⊆
        strictGeneralizedDiffSet c A := by
  obtain ⟨X, _, μ, _, _, _, _, f, hf_meas, hf_Icc, hf_int, hcorr⟩ :=
    exists_ergodic_convDensity_ge A c
  obtain ⟨K, instGrp, instTop, instTopGrp, instComp, instT2, instSC, instMeas, instBorel,
    instMeasAdd, mK, instHaar, instProb, ρ, f', hρ, hf'_meas, hf'_Icc, hf'_int, hlim⟩ :=
    exists_kronecker_iteratedFolnerLimit_const μ hm c hc_fin hc_pair f hf_meas hf_Icc
  obtain ⟨F, hF⟩ := exists_isFolnerSeq G
  refine ⟨K, instGrp, instTop, instTopGrp, instComp, instT2, instSC, instMeas, instBorel,
    instMeasAdd, mK, instHaar, instProb, ρ, f', hρ, hf'_meas, hf'_Icc, hf'_int.trans hf_int, ?_⟩
  refine Subset.trans (Set.image_mono ?_)
    (zsmul_convDensitySet_subset_strictGeneralizedDiffSet hc_div)
  intro t ht
  rw [Function.mem_support] at ht
  have hpos : 0 < haarMultilinearConv mK ρ c (fun _ ↦ f') t :=
    lt_of_le_of_ne (haarMultilinearConv_nonneg mK ρ c (fun _ z ↦ (hf'_Icc z).1) t) ht.symm
  obtain ⟨g, hg_pos, hg_inj⟩ := exists_dynamicalCorr_pos_of_iteratedFolnerLimit_pos hm hc_fin
    hc_pair hF (fun g ↦ dynamicalCorr_mem_Icc μ c (fun _ x ↦ hf_Icc x) g t) (hlim hF t) hpos
  rw [dynamicalCorr_def] at hg_pos
  exact mem_convDensitySet_iff.mpr ⟨g, hg_pos.trans_le (hcorr g t), hg_inj⟩

end ReductionLemma

/-! ### 2. Theorem 1.3 (Generalized Bogoliouboff) and Remark 1.5 Reordering -/

section MainBogoliouboff

/-- **Strict Generalized Bogoliouboff Theorem (`\label{thm:GeneralBogoliouboff}`) on infinite
countable abelian groups**: for `1 ≤ m` (generalizing `m ≥ 2` / `d ≥ 3`), integer weights `c`
satisfying (1)–(3), and `A ⊆ G` with `0 < folnerUpperBanachDensity A`, the strict generalized
difference set `strictGeneralizedDiffSet c A` (mutually distinct summands, without adjoining `0`)
is a Bohr neighborhood of `0`. -/
theorem isBohrNeighborhoodOfZero_strictGeneralizedDiffSet_of_infinite {G : Type u}
    [AddCommGroup G] [Countable G] [Infinite G] [TopologicalSpace G] [DiscreteTopology G]
    {m : ℕ} (hm : 1 ≤ m) {c : Fin (m + 1) → ℤ}
    (hc_fin : ∀ i : Fin (m + 1), (zsmulAddGroupHom (c i) : G →+ G).range.FiniteIndex)
    (hc_pair : (zsmulAddGroupHom (c ⟨m - 1, by omega⟩ + c (Fin.last m)) :
      G →+ G).range.FiniteIndex)
    (hc_div : (AddMonoid.exponent G : ℤ) ∣ ∑ i : Fin (m + 1), c i)
    {A : Set G} (hA : 0 < folnerUpperBanachDensity A) :
    IsBohrNeighborhoodOfZero (strictGeneralizedDiffSet c A) := by
  obtain ⟨K, _, _, _, _, _, _, _, _, _, mK, _, _, ρ, f', _, hf'_meas, hf'_Icc, hf'_int, hsub⟩ :=
    exists_haarConv_reduction_of_infinite hm c hc_fin hc_pair hc_div A
  have huap := isUniformlyAlmostPeriodic_haarMultilinearConv mK ρ c (f := fun _ ↦ f')
    (fun _ ↦ hf'_meas) (fun _ ↦ hf'_Icc)
  have hzero_pos : 0 < haarMultilinearConv mK ρ c (fun _ ↦ f') 0 :=
    haarMultilinearConv_zero_pos mK ρ c hf'_meas hf'_Icc (hf'_int.symm ▸ hA)
  have hbohr_supp : IsBohrNeighborhoodOfZero
      (Function.support (haarMultilinearConv mK ρ c (fun _ ↦ f'))) :=
    isBohrNeighborhoodOfZero_support_of_isUniformlyAlmostPeriodic huap hzero_pos
  exact (isBohrNeighborhoodOfZero_zsmul_of_finiteIndex hbohr_supp (hc_fin (Fin.last m))).mono hsub

/-- **Theorem 1.3 (`\label{thm:GeneralBogoliouboff}`) — unconditional for all countable abelian
groups (finite or infinite)**: for `1 ≤ m`, integer weights `c : Fin (m + 1) → ℤ` satisfying
(1) every `c i • G` has finite index, (2) `(c (m - 1) + c m) • G` has finite index, and
(3) `(AddMonoid.exponent G : ℤ) ∣ ∑ i, c i`, and every `A ⊆ G` with `0 < d*(A)`,
`generalizedDiffSet c A` is a Bohr neighborhood of `0` in `G`. -/
theorem isBohrNeighborhoodOfZero_generalizedDiffSet {G : Type u}
    [AddCommGroup G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    {m : ℕ} (hm : 1 ≤ m) {c : Fin (m + 1) → ℤ}
    (hc_fin : ∀ i : Fin (m + 1), (zsmulAddGroupHom (c i) : G →+ G).range.FiniteIndex)
    (hc_pair : (zsmulAddGroupHom (c ⟨m - 1, by omega⟩ + c (Fin.last m)) :
      G →+ G).range.FiniteIndex)
    (hc_div : (AddMonoid.exponent G : ℤ) ∣ ∑ i : Fin (m + 1), c i)
    {A : Set G} (hA : 0 < folnerUpperBanachDensity A) :
    IsBohrNeighborhoodOfZero (generalizedDiffSet c A) := by
  by_cases hinf : Infinite G
  · exact (isBohrNeighborhoodOfZero_strictGeneralizedDiffSet_of_infinite hm hc_fin hc_pair
      hc_div hA).mono (strictGeneralizedDiffSet_subset_generalizedDiffSet c A)
  · have _ : Finite G := not_infinite_iff_finite.mp hinf
    exact isBohrNeighborhoodOfZero_singleton_zero_of_finite.mono
      (Set.singleton_subset_iff.mpr (zero_mem_generalizedDiffSet c A))

private lemma exists_perm_pair_last {m : ℕ} (hm : 1 ≤ m) {i j : Fin (m + 1)} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (m + 1)), σ ⟨m - 1, by omega⟩ = i ∧ σ (Fin.last m) = j := by
  let u : Fin (m + 1) := ⟨m - 1, by omega⟩
  let v : Fin (m + 1) := Fin.last m
  have huv : u ≠ v := by
    intro h; have hv := congrArg Fin.val h; simp [u, v] at hv; omega
  let σ₁ : Equiv.Perm (Fin (m + 1)) := Equiv.swap v j
  let i' : Fin (m + 1) := σ₁.symm i
  have hi'v : i' ≠ v := by
    intro h
    have := congrArg σ₁ h
    simp only [i', σ₁, Equiv.apply_symm_apply, Equiv.swap_apply_left] at this
    exact hij this
  let σ₂ : Equiv.Perm (Fin (m + 1)) := Equiv.swap u i'
  refine ⟨σ₂.trans σ₁, ?_, ?_⟩
  · change σ₁ (σ₂ u) = i
    rw [show σ₂ u = i' from Equiv.swap_apply_left u i', Equiv.apply_symm_apply]
  · change σ₁ (σ₂ v) = j
    rw [show σ₂ v = v from Equiv.swap_apply_of_ne_of_ne huv.symm hi'v.symm,
      Equiv.swap_apply_left]

/-- **Remark 1.5 reordering (strict, infinite `G`)**: replacing hypothesis (2) by the existence of
any pair `i ≠ j` with `(c i + c j) • G` of finite index still yields
`IsBohrNeighborhoodOfZero (strictGeneralizedDiffSet c A)`. -/
theorem isBohrNeighborhoodOfZero_strictGeneralizedDiffSet_of_exists_pair_infinite {G : Type u}
    [AddCommGroup G] [Countable G] [Infinite G] [TopologicalSpace G] [DiscreteTopology G]
    {m : ℕ} (hm : 1 ≤ m) {c : Fin (m + 1) → ℤ}
    (hc_fin : ∀ i : Fin (m + 1), (zsmulAddGroupHom (c i) : G →+ G).range.FiniteIndex)
    (hc_pair : ∃ i j : Fin (m + 1), i ≠ j ∧
      (zsmulAddGroupHom (c i + c j) : G →+ G).range.FiniteIndex)
    (hc_div : (AddMonoid.exponent G : ℤ) ∣ ∑ i : Fin (m + 1), c i)
    {A : Set G} (hA : 0 < folnerUpperBanachDensity A) :
    IsBohrNeighborhoodOfZero (strictGeneralizedDiffSet c A) := by
  rcases hc_pair with ⟨i, j, hij, hpair⟩
  obtain ⟨σ, hσu, hσv⟩ := exists_perm_pair_last hm hij
  rw [← strictGeneralizedDiffSet_comp_equiv c A σ]
  refine isBohrNeighborhoodOfZero_strictGeneralizedDiffSet_of_infinite hm
    (fun k ↦ hc_fin (σ k)) ?_ ?_ hA
  · simpa only [Function.comp_apply, hσu, hσv] using hpair
  · simpa only [Equiv.sum_comp σ c] using hc_div

/-- **Remark 1.5 reordering (unconditional)**: replacing hypothesis (2) by the existence of any
pair `i ≠ j` with `(c i + c j) • G` of finite index yields
`IsBohrNeighborhoodOfZero (generalizedDiffSet c A)` for all countable abelian groups `G`. -/
theorem isBohrNeighborhoodOfZero_generalizedDiffSet_of_exists_pair {G : Type u}
    [AddCommGroup G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    {m : ℕ} (hm : 1 ≤ m) {c : Fin (m + 1) → ℤ}
    (hc_fin : ∀ i : Fin (m + 1), (zsmulAddGroupHom (c i) : G →+ G).range.FiniteIndex)
    (hc_pair : ∃ i j : Fin (m + 1), i ≠ j ∧
      (zsmulAddGroupHom (c i + c j) : G →+ G).range.FiniteIndex)
    (hc_div : (AddMonoid.exponent G : ℤ) ∣ ∑ i : Fin (m + 1), c i)
    {A : Set G} (hA : 0 < folnerUpperBanachDensity A) :
    IsBohrNeighborhoodOfZero (generalizedDiffSet c A) := by
  rcases hc_pair with ⟨i, j, hij, hpair⟩
  obtain ⟨σ, hσu, hσv⟩ := exists_perm_pair_last hm hij
  rw [← generalizedDiffSet_comp_equiv c A σ]
  refine isBohrNeighborhoodOfZero_generalizedDiffSet hm (fun k ↦ hc_fin (σ k)) ?_ ?_ hA
  · simpa only [Function.comp_apply, hσu, hσv] using hpair
  · simpa only [Equiv.sum_comp σ c] using hc_div

end MainBogoliouboff

/-! ### 3. Corollary 1.4 and Remark 1.6(ii) on `ℕ →₀ ZMod p` -/

section FinsuppZModCorollaries

/-- **Corollary 1.4 (`BohrNhoodsGeneralDiffs.tex`, lines 104–107)**: for an odd prime `p`, positive
multiple `d` of `p`, and `A ⊆ ℕ →₀ ZMod p` with `0 < folnerUpperBanachDensity A`, the strict
`d`-fold sumset `{a₁ + ⋯ + a_d : a_i ∈ A mutually distinct}` is a Bohr neighborhood of `0`. -/
theorem isBohrNeighborhoodOfZero_strictSumset_finsupp_zmod {p : ℕ} (hp : Nat.Prime p)
    (hodd : Odd p) {d : ℕ} (hd_pos : 0 < d) (hpd : p ∣ d)
    [TopologicalSpace (ℕ →₀ ZMod p)] [DiscreteTopology (ℕ →₀ ZMod p)]
    {A : Set (ℕ →₀ ZMod p)} (hA : 0 < folnerUpperBanachDensity A) :
    IsBohrNeighborhoodOfZero (strictGeneralizedDiffSet (fun _ : Fin d ↦ (1 : ℤ)) A) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  have hd3 : 3 ≤ d := hp3.trans (Nat.le_of_dvd hd_pos hpd)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hm : 1 ≤ m := by omega
  have _ : Infinite (ℕ →₀ ZMod p) := by
    refine Infinite.of_injective (fun n : ℕ ↦ Finsupp.single n (1 : ZMod p)) fun n₁ n₂ heq ↦ ?_
    have h1 : (1 : ZMod p) ≠ 0 := by
      have _ : Fact (Nat.Prime p) := ⟨hp⟩
      exact one_ne_zero
    by_contra hne
    have h0 : Finsupp.single n₁ (1 : ZMod p) n₁ = Finsupp.single n₂ (1 : ZMod p) n₁ :=
      congrFun (congrArg DFunLike.coe heq) n₁
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h0
    exact h1 h0
  have hp_nsmul : ∀ v : ℕ →₀ ZMod p, p • v = 0 := fun v ↦ by
    ext n
    simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply,
      nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hc_fin : ∀ i : Fin (m + 1),
      (zsmulAddGroupHom (1 : ℤ) : (ℕ →₀ ZMod p) →+ (ℕ →₀ ZMod p)).range.FiniteIndex := by
    intro _
    have htop : (zsmulAddGroupHom (1 : ℤ) : (ℕ →₀ ZMod p) →+ (ℕ →₀ ZMod p)).range = ⊤ := by
      rw [eq_top_iff]; intro v _; exact ⟨v, by simp⟩
    rw [htop]; infer_instance
  have hc_pair :
      (zsmulAddGroupHom ((1 : ℤ) + 1) : (ℕ →₀ ZMod p) →+ (ℕ →₀ ZMod p)).range.FiniteIndex := by
    rcases hodd with ⟨k, hk⟩
    have htop :
        (zsmulAddGroupHom ((1 : ℤ) + 1) : (ℕ →₀ ZMod p) →+ (ℕ →₀ ZMod p)).range = ⊤ := by
      rw [eq_top_iff]; intro v _
      refine ⟨(k + 1) • v, ?_⟩
      change ((1 : ℤ) + 1) • ((k + 1) • v) = v
      have h2 : ((1 : ℤ) + 1) • ((k + 1) • v) = (p + 1) • v := by
        rw [show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by norm_num, natCast_zsmul, ← mul_smul]
        congr 1; omega
      rw [h2, add_smul, hp_nsmul v, one_smul, zero_add]
    rw [htop]; infer_instance
  have hc_div : (AddMonoid.exponent (ℕ →₀ ZMod p) : ℤ) ∣ ∑ _i : Fin (m + 1), (1 : ℤ) := by
    have hexp_dvd : AddMonoid.exponent (ℕ →₀ ZMod p) ∣ p :=
      AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr hp_nsmul
    have hsum : ∑ _i : Fin (m + 1), (1 : ℤ) = ((m + 1 : ℕ) : ℤ) := by simp
    rw [hsum]
    exact_mod_cast hexp_dvd.trans hpd
  exact isBohrNeighborhoodOfZero_strictGeneralizedDiffSet_of_infinite hm hc_fin hc_pair hc_div hA

/-- Characterization of the strict generalized difference set for coefficients `![1, -1]` as the
set of differences `a - b` of distinct elements `a, b ∈ A`. -/
theorem strictGeneralizedDiffSet_one_neg_one_eq_diff_ne {G : Type*} [AddCommGroup G] (A : Set G) :
    strictGeneralizedDiffSet ![1, -1] A = {x : G | ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ x = a - b} := by
  ext x
  simp only [mem_strictGeneralizedDiffSet_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, hinj, rfl⟩
    refine ⟨f 0, hf 0, f 1, hf 1, hinj.ne (by decide), ?_⟩
    rw [Fin.sum_univ_two]
    change (1 : ℤ) • f 0 + (-1 : ℤ) • f 1 = f 0 - f 1
    rw [one_zsmul, neg_one_zsmul, sub_eq_add_neg]
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    refine ⟨![a, b], ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ha
      · exact hb
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hab
      · exact absurd hij.symm hab
      · rfl
    · rw [Fin.sum_univ_two]
      change a - b = (1 : ℤ) • a + (-1 : ℤ) • b
      rw [one_zsmul, neg_one_zsmul, sub_eq_add_neg]

/-- Identity identifying the generalized difference set `generalizedDiffSet ![1, -1] A` with the
difference set `A - A` whenever `A` is nonempty. -/
theorem generalizedDiffSet_one_neg_one_eq_diff {G : Type*} [AddCommGroup G] {A : Set G}
    (hA : A.Nonempty) :
    generalizedDiffSet ![1, -1] A = {x : G | ∃ a ∈ A, ∃ b ∈ A, x = a - b} := by
  ext x
  rw [mem_generalizedDiffSet_iff, strictGeneralizedDiffSet_one_neg_one_eq_diff_ne]
  simp only [mem_ofPred_eq]
  constructor
  · rintro (⟨a, ha, b, hb, -, rfl⟩ | rfl)
    · exact ⟨a, ha, b, hb, rfl⟩
    · rcases hA with ⟨a₀, ha₀⟩
      exact ⟨a₀, ha₀, a₀, ha₀, (sub_self a₀).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    by_cases hab : a = b
    · subst hab
      exact Or.inr (sub_self a)
    · exact Or.inl ⟨a, ha, b, hb, hab, rfl⟩

/-- **Remark 1.6(ii) containment (`BohrNhoodsGeneralDiffs.tex`, line 121)**: in `ℕ →₀ ZMod p`, for
`c = ![(p : ℤ), 1, -1]` and any nonempty `A`, `generalizedDiffSet c A ⊆ A - A`. -/
theorem generalizedDiffSet_p_one_neg_one_subset_diff {p : ℕ}
    {A : Set (ℕ →₀ ZMod p)} (hA : A.Nonempty) :
    generalizedDiffSet ![(p : ℤ), 1, -1] A ⊆ {x | ∃ a ∈ A, ∃ b ∈ A, x = a - b} := by
  intro x hx
  rw [mem_generalizedDiffSet_iff] at hx
  rcases hx with ⟨a, ha, -, rfl⟩ | rfl
  · refine ⟨a 1, ha 1, a 2, ha 2, ?_⟩
    rw [Fin.sum_univ_three]
    have hp0 : (p : ℤ) • a 0 = 0 := by
      rw [natCast_zsmul]
      ext n
      simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply,
        nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    change (p : ℤ) • a 0 + (1 : ℤ) • a 1 + (-1 : ℤ) • a 2 = a 1 - a 2
    rw [hp0, one_zsmul, neg_one_zsmul, zero_add, sub_eq_add_neg]
  · rcases hA with ⟨a₀, ha₀⟩
    exact ⟨a₀, ha₀, a₀, ha₀, (sub_self a₀).symm⟩

end FinsuppZModCorollaries

/-! ### 4. Theorem 1.2: Full Quantitative Bergelson–Ruzsa Theorem on `ℤ` -/

section BergelsonRuzsaInt

private lemma finiteIndex_zsmul_int {k : ℤ} (hk : k ≠ 0) :
    (zsmulAddGroupHom k : ℤ →+ ℤ).range.FiniteIndex := by
  let H : AddSubgroup ℤ := (zsmulAddGroupHom k : ℤ →+ ℤ).range
  have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  let q : Fin k.natAbs → ℤ ⧸ H := fun i ↦ QuotientAddGroup.mk (i : ℤ)
  have hsurj : Function.Surjective q := fun x ↦ by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    let m : ℤ := k.natAbs
    have hm_pos : 0 < m := Int.natCast_pos.mpr hkpos
    let r : ℤ := z % m
    have hr_nn : 0 ≤ r := Int.emod_nonneg z hm_pos.ne'
    have hr_lt : r < m := Int.emod_lt_of_pos z hm_pos
    refine ⟨⟨r.toNat, by omega⟩, ?_⟩
    dsimp [q]; symm; rw [QuotientAddGroup.eq, Int.toNat_of_nonneg hr_nn]
    have hdiv : -z + r = -(m * (z / m)) := by have := Int.mul_ediv_add_emod z m; omega
    rw [hdiv]
    refine H.neg_mem ?_
    rcases Int.natAbs_eq k with hpos | hneg_k
    · exact ⟨z / m, by
        change k • (z / m) = m * (z / m)
        rw [zsmul_eq_mul, Int.cast_id]; dsimp only [m]; rw [← hpos]⟩
    · exact ⟨-(z / m), by
        change k • (-(z / m)) = m * (z / m)
        rw [zsmul_eq_mul, Int.cast_id]; dsimp only [m]; nth_rw 1 [hneg_k]; ring⟩
  have _ : Finite (ℤ ⧸ H) := Finite.of_surjective q hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient

private lemma haarMultilinearConv_three_eq_tripleHaarConv {K : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableAdd₂ K] (mK : Measure K) [IsProbabilityMeasure mK]
    (ρ : ℤ →+ K) (r s t : ℤ) {f' : K → ℝ} (hf'_meas : Measurable f')
    (hf'_Icc : ∀ z, f' z ∈ Set.Icc (0 : ℝ) 1) (n : ℤ) :
    haarMultilinearConv mK ρ ![r, s, t] (fun _ ↦ f') n = tripleHaarConv mK f' r s t (ρ n) := by
  have hsucc := haarMultilinearConv_succ mK ρ (d := 1) ![r, s, t]
    (f := fun _ ↦ f') (fun _ ↦ hf'_meas) zero_le_one
    (fun _ z ↦ by rw [abs_of_nonneg (hf'_Icc z).1]; exact (hf'_Icc z).2) n
  let e1 : (Fin 1 → K) ≃ᵐ K := MeasurableEquiv.funUnique (Fin 1) K
  have hmp1 : MeasurePreserving e1 (Measure.pi fun _ : Fin 1 ↦ mK) mK :=
    measurePreserving_funUnique mK (Fin 1)
  have hinner_s : ∀ s₂ : K,
      (∫ u : Fin 1 → K, ∫ k : K,
          f' (k + ρ n - (∑ i : Fin 1, (![r, s, t] : Fin 3 → ℤ) i.castSucc.castSucc • u i) -
              (![r, s, t] : Fin 3 → ℤ) (Fin.last 1).castSucc • s₂) *
            (∏ i : Fin 1, f' (k + (![r, s, t] : Fin 3 → ℤ) (Fin.last 2) • u i)) *
            f' (k + (![r, s, t] : Fin 3 → ℤ) (Fin.last 2) • s₂) ∂mK
          ∂(Measure.pi fun _ : Fin 1 ↦ mK)) =
      ∫ s₁ : K, ∫ k : K,
        f' (k + t • s₁) * f' (k + t • s₂) * f' (k + ρ n - r • s₁ - s • s₂) ∂mK ∂mK := by
    intro s₂
    rw [← hmp1.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
    simp only [e1, MeasurableEquiv.funUnique_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Finset.prod_singleton]
    have hc0 : (![r, s, t] : Fin 3 → ℤ) (0 : Fin 1).castSucc.castSucc = r := rfl
    have hc1 : (![r, s, t] : Fin 3 → ℤ) (Fin.last 1).castSucc = s := rfl
    have hc2 : (![r, s, t] : Fin 3 → ℤ) (Fin.last 2) = t := rfl
    rw [hc0, hc1, hc2]
    ring
  rw [hsucc]
  simp_rw [hinner_s]
  have h3_Icc : ∀ s₂ s₁ k : K,
      f' (k + t • s₁) * f' (k + t • s₂) * f' (k + ρ n - r • s₁ - s • s₂) ∈ Set.Icc (0 : ℝ) 1 :=
    fun s₂ s₁ k ↦
      ⟨mul_nonneg (mul_nonneg (hf'_Icc _).1 (hf'_Icc _).1) (hf'_Icc _).1, by
        have h12 : f' (k + t • s₁) * f' (k + t • s₂) ≤ 1 := by
          nlinarith [(hf'_Icc (k + t • s₁)).1, (hf'_Icc (k + t • s₁)).2,
            (hf'_Icc (k + t • s₂)).1, (hf'_Icc (k + t • s₂)).2]
        nlinarith [mul_nonneg (hf'_Icc (k + t • s₁)).1 (hf'_Icc (k + t • s₂)).1,
          (hf'_Icc (k + ρ n - r • s₁ - s • s₂)).1, (hf'_Icc (k + ρ n - r • s₁ - s • s₂)).2]⟩
  have hswap1 : ∀ s₂ : K,
      (∫ s₁ : K, ∫ k : K,
        f' (k + t • s₁) * f' (k + t • s₂) * f' (k + ρ n - r • s₁ - s • s₂) ∂mK ∂mK) =
      ∫ k : K, ∫ s₁ : K,
        f' (k + t • s₁) * f' (k + t • s₂) * f' (k + ρ n - r • s₁ - s • s₂) ∂mK ∂mK := by
    intro s₂
    refine integral_integral_swap ?_
    have hm : Measurable (fun p : K × K ↦
        f' (p.2 + t • p.1) * f' (p.2 + t • s₂) * f' (p.2 + ρ n - r • p.1 - s • s₂)) :=
      ((hf'_meas.comp (measurable_snd.add
          ((continuous_zsmul t).measurable.comp measurable_fst))).mul
        (hf'_meas.comp (measurable_snd.add measurable_const))).mul
        (hf'_meas.comp (((measurable_snd.add measurable_const).sub
          ((continuous_zsmul r).measurable.comp measurable_fst)).sub measurable_const))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      change ‖f' (p.2 + t • p.1) * f' (p.2 + t • s₂) *
        f' (p.2 + ρ n - r • p.1 - s • s₂)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (h3_Icc s₂ p.1 p.2).1]
      exact (h3_Icc s₂ p.1 p.2).2)
  simp_rw [hswap1]
  have houter_int : Integrable (fun p : K × K ↦ ∫ s₁ : K,
      f' (p.2 + t • s₁) * f' (p.2 + t • p.1) * f' (p.2 + ρ n - r • s₁ - s • p.1) ∂mK)
      (mK.prod mK) := by
    have hm : Measurable (fun q : (K × K) × K ↦
        f' (q.1.2 + t • q.2) * f' (q.1.2 + t • q.1.1) *
          f' (q.1.2 + ρ n - r • q.2 - s • q.1.1)) :=
      ((hf'_meas.comp (measurable_fst.snd.add
          ((continuous_zsmul t).measurable.comp measurable_snd))).mul
        (hf'_meas.comp (measurable_fst.snd.add
          ((continuous_zsmul t).measurable.comp measurable_fst.fst)))).mul
        (hf'_meas.comp (((measurable_fst.snd.add measurable_const).sub
          ((continuous_zsmul r).measurable.comp measurable_snd)).sub
          ((continuous_zsmul s).measurable.comp measurable_fst.fst)))
    have hsm := hm.stronglyMeasurable.integral_prod_right' (ν := mK)
    refine Integrable.of_bound hsm.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun s₁ ↦ (h3_Icc p.1 s₁ p.2).1)]
    calc ∫ s₁ : K, f' (p.2 + t • s₁) * f' (p.2 + t • p.1) *
            f' (p.2 + ρ n - r • s₁ - s • p.1) ∂mK
        ≤ ∫ _s₁ : K, (1 : ℝ) ∂mK :=
          integral_mono_of_nonneg (Eventually.of_forall fun s₁ ↦ (h3_Icc p.1 s₁ p.2).1)
            (integrable_const _) (Eventually.of_forall fun s₁ ↦ (h3_Icc p.1 s₁ p.2).2)
      _ = 1 := by simp
  rw [integral_integral_swap houter_int, tripleHaarConv_def]
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  refine integral_integral_swap ?_
  have hm : Measurable (fun p : K × K ↦
      f' (k + t • p.2) * f' (k + t • p.1) * f' (k + ρ n - r • p.2 - s • p.1)) :=
    ((hf'_meas.comp (measurable_const.add
        ((continuous_zsmul t).measurable.comp measurable_snd))).mul
      (hf'_meas.comp (measurable_const.add
        ((continuous_zsmul t).measurable.comp measurable_fst)))).mul
      (hf'_meas.comp ((measurable_const.sub
        ((continuous_zsmul r).measurable.comp measurable_snd)).sub
        ((continuous_zsmul s).measurable.comp measurable_fst)))
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
    change ‖f' (k + t • p.2) * f' (k + t • p.1) *
      f' (k + ρ n - r • p.2 - s • p.1)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (h3_Icc p.1 p.2 k).1]
    exact (h3_Icc p.1 p.2 k).2)

/-- **Quantitative Bergelson–Ruzsa Theorem on `ℤ` (strict mutually distinct summands)**:
for nonzero `r, s, t : ℤ` with `r + s + t = 0` and `A : Set ℤ` with `0 < d*(A)`,
`strictGeneralizedDiffSet ![r, s, t] A` contains a Bohr neighborhood of `0` of explicit rank
`bergelsonRuzsaRank r s (d*(A))` and positive radius `bergelsonRuzsaRadius r s t (d*(A))`. -/
theorem exists_bohrSet_bergelsonRuzsa_strict_int {r s t : ℤ} (hr : r ≠ 0) (hs : s ≠ 0)
    (ht : t ≠ 0) (hrst : r + s + t = 0) {A : Set ℤ} (hA : 0 < folnerUpperBanachDensity A) :
    ∃ χ : Fin (bergelsonRuzsaRank r s (folnerUpperBanachDensity A)) →
        (Multiplicative ℤ →ₜ* Circle),
      bohrSet χ (bergelsonRuzsaRadius r s t (folnerUpperBanachDensity A)) ⊆
        strictGeneralizedDiffSet ![r, s, t] A := by
  let c : Fin 3 → ℤ := ![r, s, t]
  have hc_fin : ∀ i : Fin 3, (zsmulAddGroupHom (c i) : ℤ →+ ℤ).range.FiniteIndex := fun i ↦ by
    fin_cases i
    · exact finiteIndex_zsmul_int hr
    · exact finiteIndex_zsmul_int hs
    · exact finiteIndex_zsmul_int ht
  have hc_pair : (zsmulAddGroupHom (c ⟨2 - 1, by omega⟩ + c (Fin.last 2)) :
      ℤ →+ ℤ).range.FiniteIndex := by
    have hst : c ⟨2 - 1, by omega⟩ + c (Fin.last 2) = -r := by
      change s + t = -r; omega
    rw [hst]
    exact finiteIndex_zsmul_int (neg_ne_zero.mpr hr)
  have hc_div : (AddMonoid.exponent ℤ : ℤ) ∣ ∑ i : Fin 3, c i := by
    have hsum : ∑ i : Fin 3, c i = 0 := by rw [Fin.sum_univ_three]; exact hrst
    rw [hsum]; exact dvd_zero _
  obtain ⟨K, _, _, _, _, _, _, _, _, _, mK, _, _, ρ, f', hρ, hf'_meas, hf'_Icc, hf'_int, hsub⟩ :=
    exists_haarConv_reduction_of_infinite (G := ℤ) (m := 2) (by omega) c hc_fin hc_pair hc_div A
  obtain ⟨χ, hχ⟩ := exists_bohrSet_bergelsonRuzsa_of_tripleHaarConv mK hρ hr hs ht hrst
    hf'_meas hf'_Icc hA hf'_int.ge
  have hfun_eq : (fun n : ℤ ↦ tripleHaarConv mK f' r s t (ρ n)) =
      haarMultilinearConv mK ρ c (fun _ ↦ f') :=
    funext fun n ↦ (haarMultilinearConv_three_eq_tripleHaarConv mK ρ r s t hf'_meas hf'_Icc n).symm
  refine ⟨χ, hχ.trans ?_⟩
  rw [hfun_eq]
  exact hsub

/-- **Theorem 1.2 (`\label{thm:BergelsonRuzsa}`) — full quantitative Bergelson–Ruzsa theorem on
`ℤ`**: for nonzero `r, s, t : ℤ` with `r + s + t = 0` and `A : Set ℤ` with `0 < d*(A)`,
`{r * a₁ + s * a₂ + t * a₃ : a₁, a₂, a₃ ∈ A}` contains a Bohr neighborhood of `0` of explicit rank
`bergelsonRuzsaRank r s (d*(A))` and positive radius `bergelsonRuzsaRadius r s t (d*(A))`. -/
theorem exists_bohrSet_bergelsonRuzsa_int {r s t : ℤ} (hr : r ≠ 0) (hs : s ≠ 0)
    (ht : t ≠ 0) (hrst : r + s + t = 0) {A : Set ℤ} (hA : 0 < folnerUpperBanachDensity A) :
    ∃ χ : Fin (bergelsonRuzsaRank r s (folnerUpperBanachDensity A)) →
        (Multiplicative ℤ →ₜ* Circle),
      bohrSet χ (bergelsonRuzsaRadius r s t (folnerUpperBanachDensity A)) ⊆
        {z : ℤ | ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, z = r * a₁ + s * a₂ + t * a₃} := by
  obtain ⟨χ, hχ⟩ := exists_bohrSet_bergelsonRuzsa_strict_int hr hs ht hrst hA
  refine ⟨χ, hχ.trans fun z hz ↦ ?_⟩
  rcases hz with ⟨a, ha, -, rfl⟩
  refine ⟨a 0, ha 0, a 1, ha 1, a 2, ha 2, ?_⟩
  rw [Fin.sum_univ_three]
  simp

/-- **Theorem 1.2 (`\label{thm:BergelsonRuzsa}`) in canonical rank-and-radius Bohr form**:
for nonzero `r, s, t : ℤ` with `r + s + t = 0` and `A : Set ℤ` with
`0 < folnerUpperBanachDensity A`, the linear combination set
`{r * a₁ + s * a₂ + t * a₃ : a₁, a₂, a₃ ∈ A}` satisfies
`TopologicalAddGroup.ContainsBohrSetOfRank` with explicit rank
`bergelsonRuzsaRank r s (folnerUpperBanachDensity A)` and positive radius
`bergelsonRuzsaRadius r s t (folnerUpperBanachDensity A)`. -/
theorem containsBohrSetOfRank_bergelsonRuzsa_int {r s t : ℤ} (hr : r ≠ 0) (hs : s ≠ 0)
    (ht : t ≠ 0) (hrst : r + s + t = 0) {A : Set ℤ} (hA : 0 < folnerUpperBanachDensity A) :
    TopologicalAddGroup.ContainsBohrSetOfRank
      (bergelsonRuzsaRank r s (folnerUpperBanachDensity A))
      (bergelsonRuzsaRadius r s t (folnerUpperBanachDensity A))
      {z : ℤ | ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, z = r * a₁ + s * a₂ + t * a₃} :=
  containsBohrSetOfRank_iff_exists_bohrSet.mpr
    ⟨bergelsonRuzsaRadius_pos ht hA, exists_bohrSet_bergelsonRuzsa_int hr hs ht hrst hA⟩

end BergelsonRuzsaInt

/-! ### 5. Intended-Domain Joint Non-Vacuity Benchmarks -/

section Benchmarks

/-- Concrete benchmark on `ℤ`: for `A = {n : ℤ | Even n}` (`d*(A) = 1 / 2 > 0`) and
`c = ![1, 1, -2]`, both `isBohrNeighborhoodOfZero_generalizedDiffSet` and the quantitative
Bergelson–Ruzsa theorem `exists_bohrSet_bergelsonRuzsa_int` apply jointly. -/
theorem benchmark_generalizedDiffSet_even_int :
    IsBohrNeighborhoodOfZero (generalizedDiffSet ![1, 1, -2] {n : ℤ | Even n}) ∧
    ∃ χ : Fin (bergelsonRuzsaRank 1 1 (1 / 2)) → (Multiplicative ℤ →ₜ* Circle),
      bohrSet χ (bergelsonRuzsaRadius 1 1 (-2) (1 / 2)) ⊆
        {z : ℤ | ∃ a₁ ∈ ({n : ℤ | Even n} : Set ℤ), ∃ a₂ ∈ ({n : ℤ | Even n} : Set ℤ),
          ∃ a₃ ∈ ({n : ℤ | Even n} : Set ℤ), z = 1 * a₁ + 1 * a₂ + (-2) * a₃} := by
  have hdens : folnerUpperBanachDensity {n : ℤ | Even n} = 1 / 2 :=
    folnerUpperBanachDensity_even_int
  have hpos : 0 < folnerUpperBanachDensity {n : ℤ | Even n} := by rw [hdens]; norm_num
  have h1 : IsBohrNeighborhoodOfZero (generalizedDiffSet ![1, 1, -2] {n : ℤ | Even n}) := by
    refine isBohrNeighborhoodOfZero_generalizedDiffSet (G := ℤ) (m := 2) (by omega) ?_ ?_ ?_ hpos
    · intro i; fin_cases i
      · exact finiteIndex_zsmul_int (by decide)
      · exact finiteIndex_zsmul_int (by decide)
      · exact finiteIndex_zsmul_int (by decide)
    · exact finiteIndex_zsmul_int (k := 1 + (-2)) (by decide)
    · have hsum : ∑ i : Fin 3, (![1, 1, -2] : Fin 3 → ℤ) i = 0 := by decide
      rw [hsum]; exact dvd_zero _
  have h2 := exists_bohrSet_bergelsonRuzsa_int (r := 1) (s := 1) (t := -2)
    (by decide) (by decide) (by decide) (by norm_num) hpos
  rw [hdens] at h2
  exact ⟨h1, h2⟩

/-- Concrete benchmark on the infinite torsion group `ℕ →₀ ZMod 3` with the discrete topology: for
the coordinate-zero hyperplane `A = {v | v 0 = 0}` (`d*(A) = 1 / 3 > 0`), `p = 3`, `d = 3`,
Corollary 1.4 yields a Bohr neighborhood of `0` inside the strict 3-fold sumset. -/
theorem benchmark_strictSumset_finsupp_zmod3 :
    @IsBohrNeighborhoodOfZero (ℕ →₀ ZMod 3) _ ⊥
      (strictGeneralizedDiffSet (fun _ : Fin 3 ↦ (1 : ℤ))
        {v : ℕ →₀ ZMod 3 | v 0 = 0}) := by
  let _ : TopologicalSpace (ℕ →₀ ZMod 3) := ⊥
  have _ : DiscreteTopology (ℕ →₀ ZMod 3) := ⟨rfl⟩
  have hpos : 0 < folnerUpperBanachDensity {v : ℕ →₀ ZMod 3 | v 0 = 0} := by
    rw [folnerUpperBanachDensity_coordZero_finsupp 3]; norm_num
  exact isBohrNeighborhoodOfZero_strictSumset_finsupp_zmod Nat.prime_three ⟨1, by norm_num⟩
    (by norm_num) (dvd_refl 3) hpos

end Benchmarks

end Papers.arxiv_2108_01302

end
