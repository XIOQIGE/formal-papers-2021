module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Marcus, Jay Rosen, "Local and
   uniform moduli of continuity of chi--square processes", arXiv:2106.00542,
   https://arxiv.org/abs/2106.00542, DOI: https://doi.org/10.1214/22-ecp471. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00542.Defs

import PaperLib.Probability.GaussianTail.SudakovMinoration
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Remark 2.1 (`rem-2.1`): Stationary Increments Entail `(ovabs.3)`

This module formalizes Remark 2.1 (`rem-2.1`) of Marcus and Rosen (*Local and uniform moduli
of continuity of chi--square processes*, `arXiv:2106.00542`), proved unconditionally under
standard Lean axioms via finite Sudakov minoration
(`ProbabilityTheory.sudakov_minoration_pi_gaussianReal`) and dominated convergence: any centered
sample-continuous Gaussian process on `[0, 1]` with stationary increments comparable near `0` to
a monotone nondecreasing function satisfies
`lim_{x → 0⁺} supGaussianIncrementVar η P x * log (1 / x) = 0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2106_00542

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- **Remark 2.1 (`rem-2.1`)**: A centered sample-continuous Gaussian process on `[0, 1]` with
stationary increments `gaussianIncrementVar η P u v = ψ |u - v|` whose increment variance `ψ` is
comparable near `0` to a monotone nondecreasing function automatically satisfies the entropy
condition `(ovabs.3)`, i.e. `lim_{x → 0⁺} supGaussianIncrementVar η P x * log (1 / x) = 0`.
Proved unconditionally via finite Sudakov minoration and dominated convergence. -/
theorem stationaryIncrements_entails_ovabs3
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℝ → Ω → ℝ}
    (hη_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η t) P)
    (hη_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η t ω ∂P = 0)
    (hη_cont : ∀ ω, ContinuousOn (fun t ↦ η t ω) (Set.Icc (0 : ℝ) 1))
    (h_stat : ∃ ψ : ℝ → ℝ,
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        gaussianIncrementVar η P u v = ψ |u - v|) ∧
      ∃ δ₀ > 0, ∃ c > 0, ∃ C > 0, ∃ g : ℝ → ℝ,
        MonotoneOn g (Set.Ioc 0 δ₀) ∧
        ∀ x ∈ Set.Ioc 0 δ₀, c * g x ≤ ψ x ∧ ψ x ≤ C * g x) :
    Tendsto (fun x ↦ supGaussianIncrementVar η P x * Real.log (1 / x))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have : IsProbabilityMeasure P := hη_gauss.isProbabilityMeasure
  obtain ⟨ψ, hψ_eq, δ₀, hδ₀, c, hc, C, hC, g, hg_mono, hg_comp⟩ := h_stat
  let δ₁ : ℝ := min δ₀ 1
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀ zero_lt_one
  have hg_nonneg : ∀ {x : ℝ}, x ∈ Set.Ioc 0 δ₁ → 0 ≤ g x := fun {x} hx ↦ by
    have h1 := (hψ_eq x ⟨hx.1.le, hx.2.trans (min_le_right _ _)⟩ 0
      (Set.left_mem_Icc.mpr zero_le_one)).symm
    rw [sub_zero, abs_of_pos hx.1] at h1
    have hψ_nn : 0 ≤ ψ x := h1 ▸ gaussianIncrementVar_nonneg η P x 0
    nlinarith [(hg_comp x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩).2]
  have hsup_le_g : ∀ {x : ℝ}, x ∈ Set.Ioc 0 δ₁ →
      supGaussianIncrementVar η P x ≤ C * g x := by
    intro x hx
    rw [supGaussianIncrementVar_def]
    refine csSup_le ⟨0, 0, Set.left_mem_Icc.mpr zero_le_one, 0, Set.left_mem_Icc.mpr zero_le_one,
      by simpa using hx.1.le, (gaussianIncrementVar_self η P 0).symm⟩ ?_
    rintro r ⟨u, hu, v, hv, huv, rfl⟩
    rcases eq_or_ne u v with rfl | hne
    · rw [gaussianIncrementVar_self]; exact mul_nonneg hC.le (hg_nonneg hx)
    · have huv_mem : |u - v| ∈ Set.Ioc 0 δ₀ :=
        ⟨abs_pos.mpr (sub_ne_zero.mpr hne), huv.trans (hx.2.trans (min_le_left _ _))⟩
      have hx_mem : x ∈ Set.Ioc 0 δ₀ := ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
      calc gaussianIncrementVar η P u v = ψ |u - v| := hψ_eq u hu v hv
        _ ≤ C * g |u - v| := (hg_comp |u - v| huv_mem).2
        _ ≤ C * g x := mul_le_mul_of_nonneg_left (hg_mono huv_mem hx_mem huv) hC.le
  let M : ℝ → Ω → ℝ := fun δ ω ↦ sSup ((fun t ↦ |η t ω - η 0 ω|) '' Set.Icc 0 δ)
  have hM_int : ∀ δ ∈ Set.Ioc 0 (1 : ℝ), Integrable (M δ) P := fun δ hδ ↦
    (hη_gauss.borell_tis_mean_sup_abs_subset_Icc hη_mean hη_cont
      (fun _ (ht : _ ∈ Set.Icc 0 δ) ↦ ⟨ht.1, ht.2.trans hδ.2⟩)
      (Set.left_mem_Icc.mpr hδ.1.le)).1
  have hM1_int : Integrable (M 1) P := hM_int 1 ⟨zero_lt_one, le_rfl⟩
  have hM_bound : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᵐ ω ∂P, ‖M δ ω‖ ≤ M 1 ω := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hbdd1 : BddAbove ((fun t ↦ |η t ω - η 0 ω|) '' Set.Icc 0 1) :=
      isCompact_Icc.bddAbove_image ((hη_cont ω).sub continuousOn_const).abs
    have hM_nn : 0 ≤ M δ ω := (abs_nonneg _).trans
      (le_csSup (hbdd1.mono (Set.image_mono (Set.Icc_subset_Icc_right hδ.2.le)))
        ⟨0, Set.left_mem_Icc.mpr hδ.1.le, rfl⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg hM_nn]
    exact csSup_le_csSup hbdd1 ⟨|η 0 ω - η 0 ω|, 0, Set.left_mem_Icc.mpr hδ.1.le, rfl⟩
      (Set.image_mono (Set.Icc_subset_Icc_right hδ.2.le))
  have hM_pt : ∀ᵐ ω ∂P, Tendsto (fun δ ↦ M δ ω) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine Filter.Eventually.of_forall fun ω ↦ Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨r, hr, hr_prop⟩ := Metric.continuousWithinAt_iff.mp
      (hη_cont ω 0 (Set.left_mem_Icc.mpr zero_le_one)) (ε / 2) (half_pos hε)
    refine ⟨min r 1, lt_min hr zero_lt_one, fun δ hδ_pos hδ_ball ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ_ball
    have hδ_lt_r : δ < r := hδ_ball.trans_le (min_le_left r 1)
    have hδ_lt_1 : δ < 1 := hδ_ball.trans_le (min_le_right r 1)
    have hbdd : BddAbove ((fun t ↦ |η t ω - η 0 ω|) '' Set.Icc 0 δ) :=
      (isCompact_Icc.bddAbove_image ((hη_cont ω).sub continuousOn_const).abs).mono
        (Set.image_mono (Set.Icc_subset_Icc_right hδ_lt_1.le))
    have hM_nn : 0 ≤ M δ ω :=
      (abs_nonneg _).trans (le_csSup hbdd ⟨0, Set.left_mem_Icc.mpr hδ_pos.le, rfl⟩)
    have hM_le : M δ ω ≤ ε / 2 := csSup_le ⟨|η 0 ω - η 0 ω|, 0, Set.left_mem_Icc.mpr hδ_pos.le, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩
          have hval := hr_prop ⟨ht.1, ht.2.trans hδ_lt_1.le⟩ (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hδ_lt_r)
          rw [Real.dist_eq] at hval; exact hval.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hM_nn]
    exact hM_le.trans_lt (half_lt_self hε)
  have hM_int_ev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), AEStronglyMeasurable (M δ) P := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    exact (hM_int δ ⟨hδ.1, hδ.2.le⟩).aestronglyMeasurable
  have hM_mean_tend : Tendsto (fun δ ↦ ∫ ω, M δ ω ∂P) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (M 1) hM_int_ev hM_bound hM1_int
      hM_pt
  have hsudakov_bound : ∀ {δ x : ℝ}, 0 < δ → δ ≤ δ₁ → 0 < x → x ≤ min (δ / 2) ((δ / 2) ^ 2) →
      sudakovConst ^ 2 * (c * g x) * ((1 / 2) * Real.log (1 / x)) ≤ (∫ ω, M δ ω ∂P) ^ 2 := by
    intro δ x hδ_pos hδ_le hx_pos hx_le
    let n : ℕ := Nat.floor (δ / x)
    have hn_ge2 : 2 ≤ n := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hx_pos]
      have h2x : x ≤ δ / 2 := hx_le.trans (min_le_left _ _)
      have h2_eq : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2_eq]
      linarith
    have hn_pos : 0 < n := by omega
    have : NeZero n := ⟨hn_pos.ne'⟩
    let t : Fin n → ℝ := fun j ↦ (j : ℝ) * x
    have ht_mem : ∀ j : Fin n, t j ∈ Set.Icc 0 δ := fun j ↦
      ⟨mul_nonneg (Nat.cast_nonneg _) hx_pos.le,
        (mul_le_mul_of_nonneg_right ((Nat.cast_lt.mpr j.isLt).le.trans
          (Nat.floor_le (div_nonneg hδ_pos.le hx_pos.le))) hx_pos.le).trans_eq
          (div_mul_cancel₀ δ hx_pos.ne')⟩
    have ht_icc : ∀ j : Fin n, t j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
      ⟨(ht_mem j).1, (ht_mem j).2.trans (hδ_le.trans (min_le_right _ _))⟩
    let X : Fin n → Ω → ℝ := fun j ω ↦ η (t j) ω
    have hX_gauss : IsGaussianProcess X P := hη_gauss.comp_right fun j ↦ ⟨t j, ht_icc j⟩
    have hX_mean : ∀ j : Fin n, ∫ ω, X j ω ∂P = 0 := fun j ↦ hη_mean (t j) (ht_icc j)
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ cov[X i, X j; P]
    obtain ⟨hS_pos, hX_law⟩ := hX_gauss.map_toLp_eq_multivariateGaussian hX_mean
    let A : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S
    have hAA : A * Matrix.transpose A = S := Matrix.PosSemidef.sqrt_mul_transpose_sqrt hS_pos
    have hx_mem_δ1 : x ∈ Set.Ioc 0 δ₁ :=
      ⟨hx_pos, by linarith [hx_le.trans (min_le_left _ _)]⟩
    have hcg_nn : 0 ≤ c * g x := mul_nonneg hc.le (hg_nonneg hx_mem_δ1)
    have hsep : ∀ i j : Fin n, i ≠ j →
        (Real.sqrt (c * g x)) ^ 2 ≤ ∑ a : Fin n, (A i a - A j a) ^ 2 := by
      intro i j hij
      rw [Real.sq_sqrt hcg_nn]
      have h_eq_inc : ∑ a : Fin n, (A i a - A j a) ^ 2 = gaussianIncrementVar η P (t i) (t j) := by
        have hsum_exp : ∑ a : Fin n, (A i a - A j a) ^ 2 =
            (A * Matrix.transpose A) i i - 2 * (A * Matrix.transpose A) i j +
              (A * Matrix.transpose A) j j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
        rw [hsum_exp, hAA]
        have hS_ij : ∀ p q : Fin n, S p q = ∫ ω, X p ω * X q ω ∂P := fun p q ↦ by
          dsimp only [S]
          rw [Matrix.of_apply, covariance_eq_sub (hX_gauss.hasGaussianLaw_eval p).memLp_two
            (hX_gauss.hasGaussianLaw_eval q).memLp_two, hX_mean p, hX_mean q]
          simp [Pi.mul_apply]
        rw [hS_ij i i, hS_ij i j, hS_ij j j, gaussianIncrementVar_apply]
        have hi_int : Integrable (fun ω ↦ X i ω ^ 2) P :=
          (hX_gauss.hasGaussianLaw_eval i).memLp_two.integrable_sq
        have hj_int : Integrable (fun ω ↦ X j ω ^ 2) P :=
          (hX_gauss.hasGaussianLaw_eval j).memLp_two.integrable_sq
        have hij_int : Integrable (fun ω ↦ X i ω * X j ω) P :=
          (hX_gauss.hasGaussianLaw_eval i).memLp_two.integrable_mul
            (hX_gauss.hasGaussianLaw_eval j).memLp_two
        have hid : ∀ ω, (X i ω - X j ω) ^ 2 =
            X i ω ^ 2 - 2 * (X i ω * X j ω) + X j ω ^ 2 := fun _ ↦ by ring
        simp_rw [X] at hi_int hj_int hij_int hid ⊢
        simp_rw [hid]
        rw [integral_add (f := fun ω ↦ η (t i) ω ^ 2 - 2 * (η (t i) ω * η (t j) ω))
            (g := fun ω ↦ η (t j) ω ^ 2) (hi_int.sub (hij_int.const_mul 2)) hj_int,
          integral_sub (f := fun ω ↦ η (t i) ω ^ 2)
            (g := fun ω ↦ 2 * (η (t i) ω * η (t j) ω)) hi_int (hij_int.const_mul 2),
          integral_const_mul]
        simp [sq]
      rw [h_eq_inc, hψ_eq (t i) (ht_icc i) (t j) (ht_icc j)]
      have hdist_ge : x ≤ |t i - t j| := by
        dsimp only [t]; rw [← sub_mul, abs_mul, abs_of_pos hx_pos]
        have hne_nat : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
        have hnat_diff : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
          rcases lt_or_gt_of_ne hne_nat with hlt | hgt
          · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
            rw [abs_of_nonneg (by linarith)]; linarith
        exact le_mul_of_one_le_left hx_pos.le hnat_diff
      have hdist_le : |t i - t j| ≤ δ₀ := by
        have ⟨hi0, hiδ⟩ := ht_mem i
        have ⟨hj0, hjδ⟩ := ht_mem j
        exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (hδ_le.trans (min_le_left _ _))
      have hx_mem0 : x ∈ Set.Ioc 0 δ₀ := ⟨hx_pos, hx_mem_δ1.2.trans (min_le_left _ _)⟩
      have hdist_mem0 : |t i - t j| ∈ Set.Ioc 0 δ₀ := ⟨hx_pos.trans_le hdist_ge, hdist_le⟩
      exact (mul_le_mul_of_nonneg_left (hg_mono hx_mem0 hdist_mem0 hdist_ge) hc.le).trans
        (hg_comp |t i - t j| hdist_mem0).1
    have hsud := ProbabilityTheory.sudakov_minoration_pi_gaussianReal A
      (ε := Real.sqrt (c * g x)) hsep
    have hwidth_eq :
        ∫ g_vec, (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
          ∑ a : Fin n, A i a * g_vec a) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
        ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ X i ω) ∂P := by
      let ψ_sup : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Finset.univ.sup' Finset.univ_nonempty y
      have hψ_cont : Continuous ψ_sup :=
        Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
      let L_A := Matrix.toEuclideanCLM (𝕜 := ℝ) A
      have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.measurable
      let U : Finset (Fin n) := Finset.univ
      have hcomp_Lp : (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ X i ω)) =
          (WithLp.toLp 2 ∘ fun (y : U → ℝ) (i : Fin n) ↦
            y ⟨i, Finset.mem_univ i⟩) ∘ fun ω ↦ U.restrict (fun i ↦ X i ω) := by
        ext ω i; rfl
      have hY_aem : AEMeasurable (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ X i ω)) P := by
        rw [hcomp_Lp]
        exact (htoLp_meas.comp (measurable_pi_iff.mpr fun (i : Fin n) ↦
          measurable_pi_apply (⟨i, Finset.mem_univ i⟩ : U))).comp_aemeasurable
          (hX_gauss.hasGaussianLaw U).aemeasurable
      have h_rhs :
          ∫ ω, ψ_sup (WithLp.toLp 2 (fun i : Fin n ↦ X i ω)) ∂P =
            ∫ y, ψ_sup y ∂multivariateGaussian 0 S := by
        rw [← hX_law, integral_map hY_aem hψ_cont.aestronglyMeasurable]
      have h_mid :
          ∫ y, ψ_sup y ∂multivariateGaussian 0 S =
            ∫ z, ψ_sup (L_A z) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
        dsimp only [multivariateGaussian, A, L_A]
        rw [integral_map (by fun_prop) hψ_cont.aestronglyMeasurable]
        simp [zero_add]
      have h_lhs :
          ∫ z, ψ_sup (L_A z) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
            ∫ g_vec, ψ_sup (L_A (WithLp.toLp 2 g_vec))
              ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
        rw [← map_pi_eq_stdGaussian (ι := Fin n)]
        change ∫ z, (ψ_sup ∘ L_A) z
          ∂Measure.map (WithLp.toLp 2) (Measure.pi fun _ ↦ gaussianReal 0 1) = _
        rw [integral_map htoLp_meas.aemeasurable (hψ_cont.comp L_A.continuous).aestronglyMeasurable]
        rfl
      have h_coord : ∀ g_vec : Fin n → ℝ,
          ψ_sup (L_A (WithLp.toLp 2 g_vec)) =
            Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ ∑ a : Fin n, A i a * g_vec a :=
        fun g_vec ↦ Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦
          Matrix.toEuclideanCLM_apply_apply A (WithLp.toLp 2 g_vec) i
      simp_rw [h_coord] at h_lhs
      have h_rhs0 : ∀ ω, ψ_sup (WithLp.toLp 2 (fun i : Fin n ↦ X i ω)) =
          Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ X i ω := fun _ ↦ rfl
      simp_rw [h_rhs0] at h_rhs
      exact h_lhs.symm.trans (h_mid.symm.trans h_rhs.symm)
    let v_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ Var[X j; P]
    have hv_nn : 0 ≤ v_max := (variance_nonneg _ _).trans
      (Finset.le_sup' (fun j : Fin n ↦ Var[X j; P]) (Finset.mem_univ ⟨0, hn_pos⟩))
    have h_sup_int : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) P :=
      (hX_gauss.borell_tis_mean_finset_sup hX_mean Finset.univ_nonempty (Real.sqrt_nonneg v_max)
        fun i _ ↦ (Finset.le_sup' (fun j : Fin n ↦ Var[X j; P]) (Finset.mem_univ i)).trans_eq
          (Real.sq_sqrt hv_nn).symm).1
    have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
    have hη0_int : Integrable (η 0) P := (hη_gauss.hasGaussianLaw_eval ⟨0, h0_icc⟩).integrable
    have hwidth_le :
        ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ X i ω) ∂P ≤
          ∫ ω, M δ ω ∂P := by
      rw [show ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ X i ω) ∂P =
          ∫ ω, ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) - η 0 ω) ∂P from by
        rw [integral_sub h_sup_int hη0_int, hη_mean 0 h0_icc, sub_zero]]
      refine integral_mono (h_sup_int.sub hη0_int)
        (hM_int δ ⟨hδ_pos, hδ_le.trans (min_le_right _ _)⟩) fun ω ↦ ?_
      rw [sub_le_iff_le_add]
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      have hbdd_M : BddAbove ((fun u ↦ |η u ω - η 0 ω|) '' Set.Icc 0 δ) :=
        (isCompact_Icc.bddAbove_image ((hη_cont ω).sub continuousOn_const).abs).mono
          (Set.image_mono (Set.Icc_subset_Icc_right (hδ_le.trans (min_le_right _ _))))
      have hi_le := (le_abs_self _).trans (le_csSup hbdd_M ⟨t i, ht_mem i, rfl⟩)
      dsimp only [X]; linarith
    have hlog_half_le : (1 / 2 : ℝ) * Real.log (1 / x) ≤ Real.log (n : ℝ) := by
      have hlt_floor : δ / x < (n : ℝ) + 1 := Nat.lt_floor_add_one (δ / x)
      have hhalf_le_n : (δ / 2) / x ≤ (n : ℝ) := by
        have h1 : (δ / 2) / x = δ / x / 2 := by ring
        have h2 : 2 ≤ δ / x := by rw [le_div_iff₀ hx_pos]; linarith [hx_le.trans (min_le_left _ _)]
        linarith
      have hsq_le : 1 / x ≤ (n : ℝ) ^ 2 := by
        have h1 : 1 / x ≤ ((δ / 2) / x) ^ 2 := by
          have hx2 := hx_le.trans (min_le_right _ _)
          rw [div_pow, div_le_div_iff₀ hx_pos (sq_pos_of_pos hx_pos)]; nlinarith [sq_nonneg x]
        exact h1.trans (pow_le_pow_left₀ (by positivity) hhalf_le_n 2)
      have hlog2 := Real.log_le_log (one_div_pos.mpr hx_pos) hsq_le
      rw [Real.log_pow, Nat.cast_ofNat] at hlog2; linarith
    have hlog_n_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hprod_le : sudakovConst * Real.sqrt (c * g x) * Real.sqrt (Real.log (n : ℝ)) ≤
        ∫ ω, M δ ω ∂P := by
      simpa [Fintype.card_fin] using (hsud.trans_eq hwidth_eq).trans hwidth_le
    have hsq_prod : (sudakovConst * Real.sqrt (c * g x) * Real.sqrt (Real.log (n : ℝ))) ^ 2 ≤
        (∫ ω, M δ ω ∂P) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg sudakovConst_pos.le (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) hprod_le 2
    have hsq_eq : (sudakovConst * Real.sqrt (c * g x) * Real.sqrt (Real.log (n : ℝ))) ^ 2 =
        sudakovConst ^ 2 * (c * g x) * Real.log (n : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hcg_nn, Real.sq_sqrt hlog_n_nn]
    calc sudakovConst ^ 2 * (c * g x) * ((1 / 2) * Real.log (1 / x))
        ≤ sudakovConst ^ 2 * (c * g x) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_half_le (mul_nonneg (sq_nonneg _) hcg_nn)
      _ = (sudakovConst * Real.sqrt (c * g x) * Real.sqrt (Real.log (n : ℝ))) ^ 2 := hsq_eq.symm
      _ ≤ (∫ ω, M δ ω ∂P) ^ 2 := hsq_prod
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let K : ℝ := 2 * C / (c * sudakovConst ^ 2)
  have hK_pos : 0 < K :=
    div_pos (mul_pos zero_lt_two hC) (mul_pos hc (sq_pos_of_pos sudakovConst_pos))
  let ε' : ℝ := Real.sqrt (ε / (2 * K))
  have hε' : 0 < ε' := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨r₀, hr₀, hr₀_prop⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hM_mean_tend) ε' hε'
  let δ : ℝ := min (r₀ / 2) δ₁
  have hδ_pos : 0 < δ := lt_min (half_pos hr₀) hδ₁_pos
  have hδ_le : δ ≤ δ₁ := min_le_right _ _
  have hMδ_lt : (∫ ω, M δ ω ∂P) ^ 2 < ε' ^ 2 := by
    have hδ_lt_r₀ : dist δ 0 < r₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_left (r₀ / 2) δ₁).trans_lt (half_lt_self hr₀)
    have hdist := hr₀_prop hδ_pos hδ_lt_r₀
    rw [Real.dist_eq, sub_zero] at hdist
    exact sq_lt_sq' (by linarith [(abs_lt.mp hdist).1]) (by linarith [(abs_lt.mp hdist).2])
  have hε'_sq : K * ε' ^ 2 = ε / 2 := by
    dsimp only [ε']; rw [Real.sq_sqrt (by positivity)]
    have hK_ne : K ≠ 0 := hK_pos.ne'; field_simp
  refine ⟨min (δ / 2) ((δ / 2) ^ 2), by positivity, fun x hx_pos hx_ball ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx_ball
  have hx_le : x ≤ min (δ / 2) ((δ / 2) ^ 2) := hx_ball.le
  have hx_lt1 : x < 1 := (hx_le.trans (min_le_left _ _)).trans_lt
    (by linarith [hδ_le.trans (min_le_right δ₀ 1)])
  have hx_mem : x ∈ Set.Ioc 0 δ₁ := ⟨hx_pos, (hx_le.trans (min_le_left _ _)).trans (by linarith)⟩
  have hlog_pos : 0 < Real.log (1 / x) := Real.log_pos ((one_lt_div hx_pos).mpr hx_lt1)
  have hprod_nn : 0 ≤ supGaussianIncrementVar η P x * Real.log (1 / x) :=
    mul_nonneg (supGaussianIncrementVar_nonneg η P hx_pos.le) hlog_pos.le
  have hprod_lt : supGaussianIncrementVar η P x * Real.log (1 / x) < ε := by
    calc supGaussianIncrementVar η P x * Real.log (1 / x)
        ≤ (C * g x) * Real.log (1 / x) :=
          mul_le_mul_of_nonneg_right (hsup_le_g hx_mem) hlog_pos.le
      _ = K * (sudakovConst ^ 2 * (c * g x) * ((1 / 2) * Real.log (1 / x))) := by
          dsimp only [K]; have hsud_ne := sudakovConst_pos.ne'; field_simp
      _ ≤ K * (∫ ω, M δ ω ∂P) ^ 2 :=
          mul_le_mul_of_nonneg_left (hsudakov_bound hδ_pos hδ_le hx_pos hx_le) hK_pos.le
      _ < K * ε' ^ 2 := mul_lt_mul_of_pos_left hMδ_lt hK_pos
      _ = ε / 2 := hε'_sq
      _ < ε := half_lt_self hε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hprod_nn]
  exact hprod_lt

end Papers.arxiv_2106_00542
