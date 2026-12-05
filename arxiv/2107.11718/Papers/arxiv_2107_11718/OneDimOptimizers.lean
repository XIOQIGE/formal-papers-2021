module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2107_11718.Existence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Papers.arxiv_2107_11718.RadialPotentialHolder
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic

/-!
# One-Dimensional Two-Point Optimizers and Local vs. Global Minimality

This module formalizes Remark 3.3 (`main.tex`,
lines 934–941) on the centered two-point measure
$\mu_* := \frac{1}{2}(\delta_{-1/2} + \delta_{1/2}) = \sigma_{1/2}$ on $\mathbb{R}^1$
under standard Lean axioms:

* Explicit two-point Dirac representation of `sphericalShell 1 R` and its energy at $R = 1/2$.
* Definition and basic API for strict $d_\infty$-local minimizers (`IsStrictWInftyLocalMinimizer`).
* Remark 3.3(ii): for $(n, \beta) = (1, 2)$ and $2 < \alpha < 3$, $\mu_*$ is
  not a $d_\infty$-local minimizer on $\mathcal{P}_c^{ss}(\mathbb{R})$,
  $\mathcal{P}_c(\mathbb{R})$, or $\mathcal{P}_0(\mathbb{R})$, and hence not a global minimizer.
* Remark 3.3(iii): for all $\alpha > \beta > 2$ in dimension $n = 1$ (and in
  particular at $(\alpha, \beta, n) = (12/5, 21/10, 1)$), $\mu_*$ is a strict $d_\infty$-local
  minimizer on $\mathcal{P}_0(\mathbb{R})$, yet at $(\alpha, \beta, n) = (12/5, 21/10, 1)$ it is
  not a global minimizer on $\mathcal{P}(\mathbb{R})$ or $\mathcal{P}_0(\mathbb{R})$.

## Main declarations

* Explicit 1D spherical shell representation:
  `Papers.arxiv_2107_11718.uniformSphereMeasure_fin_one`,
  `Papers.arxiv_2107_11718.sphericalShell_one_eq_half_dirac`,
  `Papers.arxiv_2107_11718.half_e₀_mem_support_sphericalShell_half`,
  `Papers.arxiv_2107_11718.neg_half_e₀_mem_support_sphericalShell_half`,
  `Papers.arxiv_2107_11718.integral_sphericalShell_one`,
  `Papers.arxiv_2107_11718.potentialConv_sphericalShell_one`,
  `Papers.arxiv_2107_11718.interactionEnergy_sphericalShell_half`.
* Strict $d_\infty$-local minimizer predicate:
  `Papers.arxiv_2107_11718.IsStrictWInftyLocalMinimizer`,
  `Papers.arxiv_2107_11718.isStrictWInftyLocalMinimizer_def`,
  `Papers.arxiv_2107_11718.isStrictWInftyLocalMinimizer_iff`,
  `Papers.arxiv_2107_11718.isStrictWInftyLocalMinimizer_iff_exists_pos_real`,
  `Papers.arxiv_2107_11718.IsStrictWInftyLocalMinimizer.isWInftyLocalMinimizer`,
  `Papers.arxiv_2107_11718.IsStrictWInftyLocalMinimizer.mono`.
* Remark 3.3(ii):
  `Papers.arxiv_2107_11718.deriv_radialProfile_sphericalShell_half`,
  `Papers.arxiv_2107_11718.iteratedDeriv_two_radialProfile_sphericalShell_half`,
  `Papers.arxiv_2107_11718.not_isLocalMin_potentialConv_sphericalShell_half_of_Ioo_two_three`,
  `Papers.arxiv_2107_11718.not_isWInftyLocalMinimizer_ss_sphericalShell_half_of_Ioo_two_three`,
  `Papers.arxiv_2107_11718.not_isWInftyLocalMinimizer_pc_sphericalShell_half_of_Ioo_two_three`,
  `not_isWInftyLocalMinimizer_centered_sphericalShell_half_of_Ioo_two_three`,
  `Papers.arxiv_2107_11718.not_isGlobalMinimizer_sphericalShell_half_of_Ioo_two_three`,
  `Papers.arxiv_2107_11718.not_isGlobalMinimizer_centered_sphericalShell_half_of_Ioo_two_three`.
* Remark 3.3(iii):
  `isStrictWInftyLocalMinimizer_centered_sphericalShell_half_of_two_lt_beta`,
  `isStrictWInftyLocalMinimizer_centered_sphericalShell_half_twoPointFour_twoPointOne`,
  `Papers.arxiv_2107_11718.potentialConv_zero_lt_half_twoPointFour_twoPointOne`,
  `Papers.arxiv_2107_11718.not_isGlobalMinimizer_sphericalShell_half_twoPointFour_twoPointOne`,
  `not_isGlobalMinimizer_centered_sphericalShell_half_twoPointFour_twoPointOne`.

## Source correspondence

* `main.tex`: Remark 3.3 (lines 934–941).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11718

/-! ### Section 1: Explicit 1D spherical shell representation -/

section OneDimShell

private lemma norm_euclideanSpace_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0), sq_abs (x 0)]

private lemma norm_single_zero_one :
    ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
  simp

/-- On `sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`, `uniformSphereMeasure` is the equal-weight
two-point measure at `-e₀` and `e₀`. -/
theorem uniformSphereMeasure_fin_one :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let u_minus : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      ⟨-e₀, mem_sphere_zero_iff_norm.mpr (by simp [e₀])⟩
    let u_plus : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      ⟨e₀, mem_sphere_zero_iff_norm.mpr (by simp [e₀])⟩
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac u_minus + (1 / 2 : ℝ≥0∞) • Measure.dirac u_plus := by
  intro e₀ u_minus u_plus
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) := ⟨⟨e₀, 0, fun h ↦ by
    simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h⟩⟩
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))
  have hne : u_minus ≠ u_plus := fun h ↦ by
    have h0 := congrArg (fun u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
      (u : EuclideanSpace ℝ (Fin 1)) 0) h
    simp [u_minus, u_plus, e₀] at h0; linarith
  have huniv_eq : (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) =
      {u_minus, u_plus} := by
    ext u; simp only [mem_univ, mem_insert_iff, mem_singleton_iff, true_iff]
    have hnorm : |(u : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
      rw [← norm_euclideanSpace_fin_one]; exact norm_eq_of_mem_sphere u
    rcases (abs_eq zero_le_one).mp hnorm with h1 | hm1
    · right; ext i; fin_cases i; simp [u_plus, e₀, h1]
    · left; ext i; fin_cases i; simp [u_minus, e₀, hm1]
  let f : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := LinearIsometryEquiv.neg ℝ
  let g : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hg_meas : Measurable g := f.continuous.measurable.subtype_map _
  have hmap_neg : σ.map g = σ := f.map_uniformSphereMeasure
  have hpre : g ⁻¹' {u_minus} = {u_plus} := by
    ext u
    have hgu : (g u : EuclideanSpace ℝ (Fin 1)) = -(u : EuclideanSpace ℝ (Fin 1)) := rfl
    simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, hgu, u_minus, u_plus]
    exact ⟨fun h ↦ neg_inj.mp h, fun h ↦ congrArg Neg.neg h⟩
  have hsymm : σ {u_minus} = σ {u_plus} := by
    conv_lhs => rw [← hmap_neg, Measure.map_apply hg_meas (measurableSet_singleton u_minus), hpre]
  have hsum : σ {u_minus} + σ {u_plus} = 1 := by
    have hdisj : Disjoint ({u_minus} : Set _) {u_plus} := disjoint_singleton.mpr hne
    rw [← measure_union hdisj (measurableSet_singleton u_plus), singleton_union, ← huniv_eq,
      measure_univ]
  have hm_plus : σ {u_plus} = 1 / 2 := by
    have h2 : (2 : ℝ≥0∞) * σ {u_plus} = 1 := by
      rw [two_mul]; nth_rewrite 1 [← hsymm]; exact hsum
    exact (ENNReal.eq_div_iff (by norm_num) (by norm_num)).mpr h2
  have hm_minus : σ {u_minus} = 1 / 2 := hsymm.trans hm_plus
  ext A hA
  have hA_split : A = (A ∩ {u_minus}) ∪ (A ∩ {u_plus}) := by
    rw [← inter_union_distrib_left, singleton_union, ← huniv_eq, inter_univ]
  have hA_disj : Disjoint (A ∩ {u_minus}) (A ∩ {u_plus}) :=
    (disjoint_singleton.mpr hne).mono inter_subset_right inter_subset_right
  conv_lhs => rw [hA_split, measure_union hA_disj (hA.inter (measurableSet_singleton u_plus))]
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  · by_cases hu : u_minus ∈ A
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hu), hm_minus,
        Measure.dirac_apply' _ hA, Set.indicator_of_mem hu, Pi.one_apply, mul_one]
    · rw [inter_singleton_eq_empty.mpr hu, measure_empty,
        Measure.dirac_apply' _ hA, Set.indicator_of_notMem hu, mul_zero]
  · by_cases hu : u_plus ∈ A
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hu), hm_plus,
        Measure.dirac_apply' _ hA, Set.indicator_of_mem hu, Pi.one_apply, mul_one]
    · rw [inter_singleton_eq_empty.mpr hu, measure_empty,
        Measure.dirac_apply' _ hA, Set.indicator_of_notMem hu, mul_zero]

/-- Explicit two-point representation $\sigma_R = \frac{1}{2}(\delta_{-R e_0} + \delta_{R e_0})$
in dimension $n = 1$. -/
theorem sphericalShell_one_eq_half_dirac (R : ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    sphericalShell 1 R =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-(R • e₀)) + (1 / 2 : ℝ≥0∞) • Measure.dirac (R • e₀) := by
  intro e₀
  let φ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → EuclideanSpace ℝ (Fin 1) :=
    fun u ↦ R • (u : EuclideanSpace ℝ (Fin 1))
  have hφ : Measurable φ := (by fun_prop : Continuous φ).measurable
  rw [sphericalShell_eq_map_uniformSphereMeasure 1 R, uniformSphereMeasure_fin_one,
    Measure.map_add _ _ hφ, Measure.map_smul _ hφ.aemeasurable, Measure.map_smul _ hφ.aemeasurable,
    Measure.map_dirac' hφ, Measure.map_dirac' hφ]
  simp only [φ, smul_neg]
  rfl

/-- `(1 / 2 : ℝ) • EuclideanSpace.single 0 1` lies in `(sphericalShell 1 (1 / 2)).support`. -/
theorem half_e₀_mem_support_sphericalShell_half :
    ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∈
      (sphericalShell 1 (1 / 2)).support := by
  rw [support_sphericalShell 1 (by norm_num : (0 : ℝ) ≤ 1 / 2), mem_sphere_zero_iff_norm,
    norm_smul, Real.norm_of_nonneg (by norm_num), norm_single_zero_one, mul_one]

/-- `-(1 / 2 : ℝ) • EuclideanSpace.single 0 1` lies in `(sphericalShell 1 (1 / 2)).support`. -/
theorem neg_half_e₀_mem_support_sphericalShell_half :
    (-((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) ∈
      (sphericalShell 1 (1 / 2)).support := by
  rw [support_sphericalShell 1 (by norm_num : (0 : ℝ) ≤ 1 / 2), mem_sphere_zero_iff_norm,
    norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), norm_single_zero_one, mul_one]

/-- Bochner integral against `sphericalShell 1 R`. -/
theorem integral_sphericalShell_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (R : ℝ) (f : EuclideanSpace ℝ (Fin 1) → F) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ∫ x, f x ∂sphericalShell 1 R = (1 / 2 : ℝ) • f (-(R • e₀)) + (1 / 2 : ℝ) • f (R • e₀) := by
  intro e₀
  rw [sphericalShell_one_eq_half_dirac R,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num
  rfl

/-- Convolution potential of `interactionKernel α β` with `sphericalShell 1 R` in 1D. -/
theorem potentialConv_sphericalShell_one (α β R : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    potentialConv (interactionKernel α β) (sphericalShell 1 R) x =
      (1 / 2 : ℝ) * interactionKernel α β (x + R • e₀) +
        (1 / 2 : ℝ) * interactionKernel α β (x - R • e₀) := by
  intro e₀
  rw [potentialConv_apply, integral_sphericalShell_one]
  simp only [smul_eq_mul, sub_neg_eq_add]
  rfl

/-- Self-interaction energy of $\sigma_{1/2}$ on $\mathbb{R}^1$ for $0 < \beta < \alpha$. -/
theorem interactionEnergy_sphericalShell_half {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    interactionEnergy (interactionKernel (n := 1) α β) (sphericalShell 1 (1 / 2)) =
      (((1 / 4 : ℝ) * (1 / α - 1 / β)) : ℝ) := by
  have hα : 0 < α := hβ.trans hβα
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hint := ((hasCompactSupportMeasure_sphericalShell 1 (1 / 2)).hasFiniteAlphaMomentCentered α
    (isCentered_sphericalShell 1 (1 / 2))).integrable_interactionKernel hβ hβα.le
  rw [interactionEnergy_eq_integral_potentialConv hint, integral_sphericalShell_one]
  simp only [smul_eq_mul]
  have hV_neg : potentialConv (interactionKernel α β) (sphericalShell 1 (1 / 2))
      (-((1 / 2 : ℝ) • e₀)) = (1 / 2 : ℝ) * (1 / α - 1 / β) := by
    rw [potentialConv_sphericalShell_one]
    have h1 : -((1 / 2 : ℝ) • e₀) + (1 / 2 : ℝ) • e₀ = 0 := neg_add_cancel _
    have h2 : -((1 / 2 : ℝ) • e₀) - (1 / 2 : ℝ) • e₀ = -e₀ := by
      rw [← neg_add', ← two_smul ℝ, ← mul_smul]; norm_num
    rw [h1, h2, interactionKernel_zero_arg hα hβ, interactionKernel_apply, powerKernel_apply,
      powerKernel_apply, norm_neg, norm_single_zero_one, Real.one_rpow, Real.one_rpow]
    ring
  have hV_pos : potentialConv (interactionKernel α β) (sphericalShell 1 (1 / 2))
      ((1 / 2 : ℝ) • e₀) = (1 / 2 : ℝ) * (1 / α - 1 / β) := by
    rw [potentialConv_sphericalShell_one]
    have h1 : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₀ = e₀ := by
      rw [← two_smul ℝ, ← mul_smul]; norm_num
    have h2 : (1 / 2 : ℝ) • e₀ - (1 / 2 : ℝ) • e₀ = 0 := sub_self _
    rw [h1, h2, interactionKernel_zero_arg hα hβ, interactionKernel_apply, powerKernel_apply,
      powerKernel_apply, norm_single_zero_one, Real.one_rpow, Real.one_rpow]
    ring
  rw [hV_neg, hV_pos]
  congr 1; ring

end OneDimShell

/-! ### Section 2: Strict `$d_\infty$`-local minimizer predicate -/

section StrictWInftyLocalMinimizer

/-- Strict local minimizer predicate in the $d_\infty$-Wasserstein metric
(`TauCeti.wassersteinEDist ⊤`). -/
def IsStrictWInftyLocalMinimizer {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  μ ∈ S ∧ ∃ ε : ℝ≥0∞, 0 < ε ∧
    ∀ ν ∈ S, ν ≠ μ → TauCeti.wassersteinEDist ⊤ μ ν < ε →
      interactionEnergy W μ < interactionEnergy W ν

/-- Definitional expansion of `IsStrictWInftyLocalMinimizer`. -/
theorem isStrictWInftyLocalMinimizer_def {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (Measure (EuclideanSpace ℝ (Fin n)))) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsStrictWInftyLocalMinimizer W S μ ↔ μ ∈ S ∧ ∃ ε : ℝ≥0∞, 0 < ε ∧
      ∀ ν ∈ S, ν ≠ μ → TauCeti.wassersteinEDist ⊤ μ ν < ε →
        interactionEnergy W μ < interactionEnergy W ν := by
  rw [IsStrictWInftyLocalMinimizer]

/-- Equivalence characterizing `IsStrictWInftyLocalMinimizer`. -/
@[simp, grind =] theorem isStrictWInftyLocalMinimizer_iff {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsStrictWInftyLocalMinimizer W S μ ↔ μ ∈ S ∧ ∃ ε : ℝ≥0∞, 0 < ε ∧
      ∀ ν ∈ S, ν ≠ μ → TauCeti.wassersteinEDist ⊤ μ ν < ε →
        interactionEnergy W μ < interactionEnergy W ν := by
  rw [IsStrictWInftyLocalMinimizer]

/-- A strict `$d_\infty$`-local minimizer on `S` belongs to `S`. -/
theorem IsStrictWInftyLocalMinimizer.mem {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : IsStrictWInftyLocalMinimizer W S μ) : μ ∈ S := h.1

/-- Every strict `$d_\infty$`-local minimizer is a `$d_\infty$`-local minimizer. -/
theorem IsStrictWInftyLocalMinimizer.isWInftyLocalMinimizer {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : IsStrictWInftyLocalMinimizer W S μ) :
    IsWInftyLocalMinimizer W S μ := by
  obtain ⟨hμ, ε, hε, hmin⟩ := h
  rw [isWInftyLocalMinimizer_iff]
  refine ⟨hμ, ε, hε, fun ν hν hd ↦ ?_⟩
  by_cases hνμ : ν = μ
  · subst hνμ; exact le_rfl
  · exact (hmin ν hν hνμ hd).le

/-- Restriction of a strict `$d_\infty$`-local minimizer to a smaller admissible set. -/
theorem IsStrictWInftyLocalMinimizer.mono {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {S S' : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hsub : S' ⊆ S)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : IsStrictWInftyLocalMinimizer W S μ)
    (hμ : μ ∈ S') : IsStrictWInftyLocalMinimizer W S' μ :=
  ⟨hμ, let ⟨ε, hε, hmin⟩ := h.2; ⟨ε, hε, fun ν hν hne hd ↦ hmin ν (hsub hν) hne hd⟩⟩

/-- Real-radius characterization of `IsStrictWInftyLocalMinimizer`. -/
theorem isStrictWInftyLocalMinimizer_iff_exists_pos_real {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsStrictWInftyLocalMinimizer W S μ ↔ μ ∈ S ∧ ∃ r : ℝ, 0 < r ∧
      ∀ ν ∈ S, ν ≠ μ → TauCeti.wassersteinEDist ⊤ μ ν < ENNReal.ofReal r →
        interactionEnergy W μ < interactionEnergy W ν := by
  refine ⟨?_, fun ⟨hμ, r, hr, hmin⟩ ↦ ⟨hμ, ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr, hmin⟩⟩
  rintro ⟨hμ, ε, hε, hmin⟩; refine ⟨hμ, ?_⟩
  by_cases htop : ε = ⊤
  · subst htop
    exact ⟨1, zero_lt_one, fun ν hν hne hd ↦ hmin ν hν hne (hd.trans ENNReal.ofReal_lt_top)⟩
  · refine ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, fun ν hν hne hd ↦ hmin ν hν hne ?_⟩
    rwa [ENNReal.ofReal_toReal htop] at hd

end StrictWInftyLocalMinimizer

/-! ### Section 3: Instability of $\sigma_{1/2}$ for $(n, \beta) = (1, 2)$, $2 < \alpha < 3$ -/

section Remark33ii

/-- First radial derivative of `(W_{α,2} * σ_{1/2})(r e₀)` vanishes at `r = 1/2` for `α > 2`. -/
theorem deriv_radialProfile_sphericalShell_half {α : ℝ} (hα : 2 < α) :
    deriv (radialProfile α 2 (sphericalShell 1 (1 / 2)) (EuclideanSpace.single 0 1)) (1 / 2) =
      0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  rw [deriv_radialProfile_eq hα (isCentered_sphericalShell 1 (1 / 2))
      (hasCompactSupportMeasure_sphericalShell 1 (1 / 2)) norm_single_zero_one (1 / 2),
    integral_sphericalShell_one]
  simp only [smul_eq_mul]
  have h1 : ⟪-((1 / 2 : ℝ) • e₀), e₀⟫ = -(1 / 2 : ℝ) := by
    rw [inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_single_zero_one]
    norm_num
  have h2 : ⟪(1 / 2 : ℝ) • e₀, e₀⟫ = 1 / 2 := by
    rw [inner_smul_left, real_inner_self_eq_norm_sq, norm_single_zero_one]
    norm_num
  have h3 : ‖(1 / 2 : ℝ) • e₀ - -((1 / 2 : ℝ) • e₀)‖ = 1 := by
    rw [sub_neg_eq_add, ← two_smul ℝ, ← mul_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num), norm_single_zero_one]
    norm_num
  rw [h1, h2, h3, Real.one_rpow]
  ring

/-- Second radial derivative of `(W_{α,2} * σ_{1/2})(r e₀)` at `r = 1/2` equals `(α - 3) / 2`. -/
theorem iteratedDeriv_two_radialProfile_sphericalShell_half {α : ℝ} (hα : 2 < α) :
    iteratedDeriv 2 (radialProfile α 2 (sphericalShell 1 (1 / 2)) (EuclideanSpace.single 0 1))
      (1 / 2) = (α - 3) / 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  rw [iteratedDeriv_two_radialProfile_eq hα (hasCompactSupportMeasure_sphericalShell 1 (1 / 2))
      norm_single_zero_one (1 / 2),
    integral_sphericalShell_one]
  simp only [smul_eq_mul]
  have h1 : ⟪-((1 / 2 : ℝ) • e₀), e₀⟫ = -(1 / 2 : ℝ) := by
    rw [inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_single_zero_one]
    norm_num
  have h2 : ⟪(1 / 2 : ℝ) • e₀, e₀⟫ = 1 / 2 := by
    rw [inner_smul_left, real_inner_self_eq_norm_sq, norm_single_zero_one]
    norm_num
  have h3 : ‖(1 / 2 : ℝ) • e₀ - -((1 / 2 : ℝ) • e₀)‖ = 1 := by
    rw [sub_neg_eq_add, ← two_smul ℝ, ← mul_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num), norm_single_zero_one]
    norm_num
  have h4 : ‖(1 / 2 : ℝ) • e₀ - (1 / 2 : ℝ) • e₀‖ = 0 := by rw [sub_self, norm_zero]
  rw [h1, h2, h3, h4, Real.one_rpow, Real.one_rpow, Real.zero_rpow (by linarith : α - 2 ≠ 0)]
  ring

/-- For `2 < α < 3`, `(1 / 2 : ℝ) • e₀` is not a local minimum of
`potentialConv (interactionKernel α 2) (sphericalShell 1 (1 / 2))`. -/
theorem not_isLocalMin_potentialConv_sphericalShell_half_of_Ioo_two_three
    {α : ℝ} (hα2 : 2 < α) (hα3 : α < 3) :
    ¬ IsLocalMin (potentialConv (interactionKernel (n := 1) α 2) (sphericalShell 1 (1 / 2)))
      ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : ℝ → ℝ := radialProfile α 2 (sphericalShell 1 (1 / 2)) e₀
  have hcd : ContDiff ℝ 2 f :=
    contDiff_two_radialProfile_of_hasCompactSupportMeasure rfl hα2
      (hasCompactSupportMeasure_sphericalShell 1 (1 / 2)) norm_single_zero_one
  have hf_diff : ∀ x : ℝ, HasDerivAt f (deriv f x) x := fun x ↦
    (hcd.differentiable (by decide)).differentiableAt.hasDerivAt
  have hf'_diff : ∀ x : ℝ, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := fun x ↦ by
    have hd1 : HasDerivAt (iteratedDeriv 1 f) (deriv (iteratedDeriv 1 f) x) x :=
      ((contDiff_nat_iff_iteratedDeriv.mp hcd).2 1 (by decide) x).hasDerivAt
    rwa [← iteratedDeriv_succ, iteratedDeriv_one] at hd1
  have hf''_cont : Continuous (iteratedDeriv 2 f) :=
    (contDiff_nat_iff_iteratedDeriv.mp hcd).1 2 le_rfl
  have hf'_half : deriv f (1 / 2) = 0 := deriv_radialProfile_sphericalShell_half hα2
  have hf''_half : iteratedDeriv 2 f (1 / 2) = (α - 3) / 2 :=
    iteratedDeriv_two_radialProfile_sphericalShell_half hα2
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp hf''_cont.continuousAt (-(α - 3) / 4) (by linarith)
  intro hloc
  rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem] at hloc
  obtain ⟨U, hU, hle⟩ := hloc
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hU
  let r : ℝ := min (δ / 2) (ε / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hε_pos)
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hr_lt_ε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε_pos)
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope f (deriv f)
    (by linarith : (1 / 2 : ℝ) < 1 / 2 + r) (fun x _ ↦ (hf_diff x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hf_diff x)
  obtain ⟨d, hd_mem, hd_slope⟩ := exists_hasDerivAt_eq_slope (deriv f) (iteratedDeriv 2 f)
    hc_mem.1 (fun x _ ↦ (hf'_diff x).continuousAt.continuousWithinAt) (fun x _ ↦ hf'_diff x)
  have hd_neg : iteratedDeriv 2 f d < 0 := by
    have hd_dist : dist d (1 / 2) < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hd_mem.1, hd_mem.2, hc_mem.2]
    have hsub := hδ_ball hd_dist
    rw [Real.dist_eq, hf''_half, abs_lt] at hsub
    linarith
  have hfc_neg : deriv f c < 0 := by
    have h1 : deriv f c = iteratedDeriv 2 f d * (c - 1 / 2) := by
      rw [hf'_half, sub_zero] at hd_slope
      exact (div_eq_iff (sub_ne_zero.mpr hc_mem.1.ne')).mp hd_slope.symm
    rw [h1]
    exact mul_neg_of_neg_of_pos hd_neg (sub_pos.mpr hc_mem.1)
  have hfr_lt : f (1 / 2 + r) < f (1 / 2) := by
    have h1 : f (1 / 2 + r) - f (1 / 2) = deriv f c * r := by
      rw [show (1 / 2 + r) - (1 / 2 : ℝ) = r by ring] at hc_slope
      exact (div_eq_iff hr_pos.ne').mp hc_slope.symm
    linarith [mul_neg_of_neg_of_pos hfc_neg hr_pos]
  have hmemU : ((1 / 2 + r) • e₀) ∈ U := by
    apply hε_ball
    rw [mem_ball_iff_norm, ← sub_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      norm_single_zero_one]
    linarith
  have hle_r := hle ((1 / 2 + r) • e₀) hmemU
  rw [← radialProfile_apply, ← radialProfile_apply] at hle_r
  change f (1 / 2) ≤ f (1 / 2 + r) at hle_r
  linarith

/-- For $(n, \beta) = (1, 2)$ and $2 < \alpha < 3$, $\sigma_{1/2}$ is not a $d_\infty$-local
minimizer on $\mathcal{P}_c^{ss}(\mathbb{R})$. -/
theorem not_isWInftyLocalMinimizer_ss_sphericalShell_half_of_Ioo_two_three
    {α : ℝ} (hα2 : 2 < α) (hα3 : α < 3) :
    ¬ IsWInftyLocalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν} (sphericalShell 1 (1 / 2)) :=
  fun hmin ↦ not_isLocalMin_potentialConv_sphericalShell_half_of_Ioo_two_three hα2 hα3
    (hmin.isLocalMin_potentialConv_of_isSphericallySymmetric (by norm_num) hα2
      ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) half_e₀_mem_support_sphericalShell_half)

/-- For $(n, \beta) = (1, 2)$ and $2 < \alpha < 3$, $\sigma_{1/2}$ is not a $d_\infty$-local
minimizer on $\mathcal{P}_c(\mathbb{R})$. -/
theorem not_isWInftyLocalMinimizer_pc_sphericalShell_half_of_Ioo_two_three
    {α : ℝ} (hα2 : 2 < α) (hα3 : α < 3) :
    ¬ IsWInftyLocalMinimizer (interactionKernel (n := 1) α 2)
      {ν | HasCompactSupportMeasure ν} (sphericalShell 1 (1 / 2)) :=
  fun hmin ↦ not_isWInftyLocalMinimizer_ss_sphericalShell_half_of_Ioo_two_three hα2 hα3
    (IsWInftyLocalMinimizer.mono (S := {ν | HasCompactSupportMeasure ν})
      (S' := {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν})
      (fun _ h ↦ h.2) hmin
      ⟨isSphericallySymmetric_sphericalShell 1 (1 / 2),
        hasCompactSupportMeasure_sphericalShell 1 (1 / 2)⟩)

/-- For $(n, \beta) = (1, 2)$ and $2 < \alpha < 3$, $\sigma_{1/2}$ is not a $d_\infty$-local
minimizer on $\mathcal{P}_0(\mathbb{R})$. -/
theorem not_isWInftyLocalMinimizer_centered_sphericalShell_half_of_Ioo_two_three
    {α : ℝ} (hα2 : 2 < α) (hα3 : α < 3) :
    ¬ IsWInftyLocalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsCentered ν} (sphericalShell 1 (1 / 2)) :=
  fun hmin ↦ not_isWInftyLocalMinimizer_ss_sphericalShell_half_of_Ioo_two_three hα2 hα3
    (IsWInftyLocalMinimizer.mono (S := {ν | IsCentered ν})
      (S' := {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν})
      (fun _ h ↦ h.1.isCentered_of_hasCompactSupportMeasure h.2) hmin
      ⟨isSphericallySymmetric_sphericalShell 1 (1 / 2),
        hasCompactSupportMeasure_sphericalShell 1 (1 / 2)⟩)

/-- For $(n, \beta) = (1, 2)$ and $2 < \alpha < 3$, $\sigma_{1/2}$ is not a global minimizer on
$\mathcal{P}(\mathbb{R})$. -/
theorem not_isGlobalMinimizer_sphericalShell_half_of_Ioo_two_three
    {α : ℝ} (hα2 : 2 < α) (hα3 : α < 3) :
    ¬ IsGlobalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsProbabilityMeasure ν} (sphericalShell 1 (1 / 2)) :=
  fun hmin ↦ not_isWInftyLocalMinimizer_pc_sphericalShell_half_of_Ioo_two_three hα2 hα3
    ((IsGlobalMinimizer.mono (S := {ν | IsProbabilityMeasure ν})
      (S' := {ν | HasCompactSupportMeasure ν}) (fun _ h ↦ h.isProbabilityMeasure) hmin
      (hasCompactSupportMeasure_sphericalShell 1 (1 / 2))).isWInftyLocalMinimizer)

/-- For $(n, \beta) = (1, 2)$ and $2 < \alpha < 3$, $\sigma_{1/2}$ is not a global minimizer on
$\mathcal{P}_0(\mathbb{R})$. -/
theorem not_isGlobalMinimizer_centered_sphericalShell_half_of_Ioo_two_three
    {α : ℝ} (hα2 : 2 < α) (hα3 : α < 3) :
    ¬ IsGlobalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsCentered ν} (sphericalShell 1 (1 / 2)) :=
  fun hmin ↦ not_isWInftyLocalMinimizer_centered_sphericalShell_half_of_Ioo_two_three hα2 hα3
    hmin.isWInftyLocalMinimizer

end Remark33ii

/-! ### Section 4: Strict `$d_\infty$`-local minimality and non-global minimality for $\beta > 2$ -/

section Remark33iii

private lemma radialPotential_quad_lower_bound {α β : ℝ} (hβ : 2 < β) (hβα : β < α) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 / 4 ∧ ∀ s ∈ Icc (1 - 2 * δ₁) (1 + 2 * δ₁),
      radialPotential α β 1 + ((α - β) / 4) * (s - 1) ^ 2 ≤ radialPotential α β s := by
  have hα : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  let w2 : ℝ → ℝ := fun s ↦ (α - 1) * s ^ (α - 2) - (β - 1) * s ^ (β - 2)
  have hw2_cont : ContinuousAt w2 1 :=
    (((Real.continuousAt_rpow_const (1 : ℝ) (α - 2) (Or.inl one_ne_zero)).const_mul _).sub
      ((Real.continuousAt_rpow_const (1 : ℝ) (β - 2) (Or.inl one_ne_zero)).const_mul _))
  have hw2_one : w2 1 = α - β := by simp [w2]
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ :=
    Metric.continuousAt_iff.mp hw2_cont ((α - β) / 2) (by linarith)
  let δ₁ : ℝ := min (1 / 4) (r₁ / 3)
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
  have hδ₁_le : δ₁ ≤ 1 / 4 := min_le_left _ _
  have hδ₁_lt : 2 * δ₁ < r₁ := by linarith [min_le_right (1 / 4 : ℝ) (r₁ / 3)]
  let g1 : ℝ → ℝ := fun s ↦ (s ^ (α - 1) - s ^ (β - 1)) - ((α - β) / 2) * (s - 1)
  have hg1_deriv : ∀ s : ℝ, 0 < s → HasDerivAt g1 (w2 s - (α - β) / 2) s := fun s hs ↦ by
    have h1 := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hs.ne')).sub
      (Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl hs.ne'))
    have h2 : HasDerivAt (fun x : ℝ ↦ ((α - β) / 2) * (x - 1)) ((α - β) / 2) s := by
      simpa using ((hasDerivAt_id s).sub_const (1 : ℝ)).const_mul ((α - β) / 2)
    refine (h1.sub h2).congr_deriv ?_
    simp only [w2, show α - 1 - 1 = α - 2 by ring, show β - 1 - 1 = β - 2 by ring]
  have hg1_mono : MonotoneOn g1 (Icc (1 - 2 * δ₁) (1 + 2 * δ₁)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs ↦ (hg1_deriv s (by linarith [hs.1])).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg1_deriv s (by linarith [(interior_subset hs).1])).hasDerivWithinAt)
      (fun s hs ↦ ?_)
    have hs_mem := interior_subset hs
    have hdist : dist s 1 < r₁ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs_mem.1, hs_mem.2]
    have hsub := hr₁_ball hdist
    rw [Real.dist_eq, hw2_one, abs_lt] at hsub
    linarith
  have hg1_one : g1 1 = 0 := by simp [g1]
  let g0 : ℝ → ℝ := fun s ↦ radialPotential α β s - ((α - β) / 4) * (s - 1) ^ 2
  have hg0_deriv : ∀ s : ℝ, 0 < s → HasDerivAt g0 (g1 s) s := fun s hs ↦ by
    have h1 := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hs.ne')).div_const α).sub
      ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hs.ne')).div_const β)
    have h2 : HasDerivAt (fun x : ℝ ↦ ((α - β) / 4) * (x - 1) ^ 2)
        (((α - β) / 2) * (s - 1)) s := by
      have hd : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (2 * (s - 1)) s :=
        (((hasDerivAt_id s).sub_const (1 : ℝ)).fun_pow 2).congr_deriv (by simp)
      exact (hd.const_mul ((α - β) / 4)).congr_deriv (by ring)
    have heq : radialPotential α β = fun x : ℝ ↦ x ^ α / α - x ^ β / β := radialPotential_def α β
    rw [show g0 = fun x ↦ (x ^ α / α - x ^ β / β) - ((α - β) / 4) * (x - 1) ^ 2 by
      ext x; dsimp [g0]; rw [heq]]
    refine (h1.sub h2).congr_deriv ?_
    dsimp [g1]; field_simp [hα.ne', hβ0.ne']
  have h1_mem : (1 : ℝ) ∈ Icc (1 - 2 * δ₁) (1 + 2 * δ₁) := ⟨by linarith, by linarith⟩
  have hg0_right : MonotoneOn g0 (Icc 1 (1 + 2 * δ₁)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs ↦ (hg0_deriv s (by linarith [hs.1])).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg0_deriv s (by linarith [(interior_subset hs).1])).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs_mem := interior_subset hs
        rw [← hg1_one]
        exact hg1_mono h1_mem ⟨by linarith [hs_mem.1], hs_mem.2⟩ hs_mem.1)
  have hg0_left : AntitoneOn g0 (Icc (1 - 2 * δ₁) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs ↦ (hg0_deriv s (by linarith [hs.1])).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg0_deriv s (by linarith [(interior_subset hs).1])).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs_mem := interior_subset hs
        rw [← hg1_one]
        exact hg1_mono ⟨hs_mem.1, by linarith [hs_mem.2]⟩ h1_mem hs_mem.2)
  refine ⟨δ₁, hδ₁_pos, hδ₁_le, fun s hs ↦ ?_⟩
  have hle : g0 1 ≤ g0 s := by
    rcases le_total 1 s with h1s | hs1
    · exact hg0_right ⟨le_rfl, by linarith⟩ ⟨h1s, hs.2⟩ h1s
    · exact hg0_left ⟨hs.1, hs1⟩ ⟨by linarith, le_rfl⟩ hs1
  dsimp [g0] at hle
  linarith [show ((α - β) / 4) * ((1 : ℝ) - 1) ^ 2 = 0 by ring]

private lemma exists_small_delta_two_lt_beta {α β : ℝ} (hβ : 2 < β) (hβα : β < α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      (∀ s ∈ Icc (1 - 2 * δ) (1 + 2 * δ),
        radialPotential α β 1 + ((α - β) / 4) * (s - 1) ^ 2 ≤ radialPotential α β s) ∧
      (2 * δ) ^ (β - 2) / β < (α - β) / 8 := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hquad⟩ := radialPotential_quad_lower_bound hβ hβα
  let h : ℝ → ℝ := fun t ↦ (2 * t) ^ (β - 2) / β
  have hh_cont : ContinuousAt h 0 :=
    (((continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)).div_const
      β).continuousAt
  have hh_zero : h 0 = 0 := by simp [h, Real.zero_rpow (by linarith : β - 2 ≠ 0)]
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.continuousAt_iff.mp hh_cont ((α - β) / 8) (by linarith)
  let δ : ℝ := min δ₁ (r₂ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hr₂_pos)
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
  refine ⟨δ, hδ_pos, hδ_le_δ₁.trans hδ₁_le,
    fun s hs ↦ hquad s ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
  have hdist : dist δ 0 < r₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr₂_pos)
  have hsub := hr₂_ball hdist
  rw [Real.dist_eq, hh_zero, sub_zero, abs_of_nonneg
    (div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith))] at hsub
  exact hsub

private lemma dirac_eq_of_ae_eq {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {c : X} (h : ∀ᵐ x ∂ρ, x = c) :
    ρ = Measure.dirac c := by
  ext A hA
  by_cases hc : c ∈ A
  · have hcompl : ρ Aᶜ = 0 :=
      measure_mono_null (s := Aᶜ) (t := {x | ¬ x = c})
        (fun x hx hxc ↦ hx (hxc ▸ hc)) (ae_iff.mp h)
    have huniv := measure_add_measure_compl (μ := ρ) hA
    rw [hcompl, add_zero, measure_univ] at huniv
    rw [huniv, Measure.dirac_apply' _ hA, Set.indicator_of_mem hc, Pi.one_apply]
  · have hnull : ρ A = 0 :=
      measure_mono_null (s := A) (t := {x | ¬ x = c})
        (fun x hx hxc ↦ hc (hxc ▸ hx)) (ae_iff.mp h)
    rw [hnull, Measure.dirac_apply' _ hA, Set.indicator_of_notMem hc]

private lemma integrable_prod_of_hasCompactSupportMeasure {n : ℕ}
    {ρ₁ ρ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (hc₁ : HasCompactSupportMeasure ρ₁) (hc₂ : HasCompactSupportMeasure ρ₂)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    Integrable f (ρ₁.prod ρ₂) := by
  have := hc₁.isProbabilityMeasure
  have := hc₂.isProbabilityMeasure
  have hae : ∀ᵐ z ∂(ρ₁.prod ρ₂), z ∈ ρ₁.support ×ˢ ρ₂.support :=
    (Measure.ae_prod_iff_ae_ae
      (Measure.isClosed_support.measurableSet.prod Measure.isClosed_support.measurableSet)).mpr
      (hc₁.ae_mem_support.mono fun x hx ↦ hc₂.ae_mem_support.mono fun y hy ↦ ⟨hx, hy⟩)
  have hint := hf.continuousOn.integrableOn_compact
    (μ := ρ₁.prod ρ₂) (hc₁.isCompact_support.prod hc₂.isCompact_support)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hint

private lemma integral_sub_sq_prod_self {ρ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hc : HasCompactSupportMeasure ρ) :
    let m : ℝ := ∫ x, x 0 ∂ρ
    let V : ℝ := ∫ x, (x 0 - m) ^ 2 ∂ρ
    ∫ z, (z.1 0 - z.2 0) ^ 2 ∂(ρ.prod ρ) = 2 * V := by
  intro m V
  have := hc.isProbabilityMeasure
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ρ :=
    hc.integrable_continuous (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - m) ^ 2) ρ :=
    hc.integrable_continuous
      (((EuclideanSpace.proj (0 : Fin 1)).continuous.sub continuous_const).pow 2)
  have hint_m : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - m) ρ :=
    hint1.sub (integrable_const m)
  have hzero : ∫ x, (x 0 - m) ∂ρ = 0 := by
    rw [integral_sub hint1 (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  have hint_prod : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      (z.1 0 - z.2 0) ^ 2) (ρ.prod ρ) :=
    integrable_prod_of_hasCompactSupportMeasure hc hc
      ((((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst).sub
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd)).pow 2)
  rw [integral_prod _ hint_prod]
  have hinner (x : EuclideanSpace ℝ (Fin 1)) :
      ∫ y : EuclideanSpace ℝ (Fin 1), (x 0 - y 0) ^ 2 ∂ρ =
        (x 0 - m) ^ 2 + V := by
    have hpt : ∀ y : EuclideanSpace ℝ (Fin 1),
        (x 0 - y 0) ^ 2 = ((x 0 - m) ^ 2 + (y 0 - m) ^ 2) - 2 * (x 0 - m) * (y 0 - m) :=
      fun y ↦ by ring
    simp_rw [hpt]
    rw [integral_sub ((integrable_const _).fun_add hint2) (hint_m.const_mul _),
      integral_add (integrable_const _) hint2, integral_const, probReal_univ, one_smul,
      integral_const_mul, hzero, mul_zero, sub_zero]
  simp_rw [hinner]
  rw [integral_add hint2 (integrable_const V), integral_const, probReal_univ, one_smul]
  dsimp [V]; ring

private lemma integral_sub_sub_one_sq_prod {ρ₁ ρ₂ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hc₁ : HasCompactSupportMeasure ρ₁) (hc₂ : HasCompactSupportMeasure ρ₂) {m : ℝ}
    (hm : (∫ y, y 0 ∂ρ₂) - (∫ x, x 0 ∂ρ₁) - 1 = 2 * m) :
    let m₁ : ℝ := ∫ x, x 0 ∂ρ₁
    let m₂ : ℝ := ∫ y, y 0 ∂ρ₂
    let V₁ : ℝ := ∫ x, (x 0 - m₁) ^ 2 ∂ρ₁
    let V₂ : ℝ := ∫ y, (y 0 - m₂) ^ 2 ∂ρ₂
    ∫ z, (z.2 0 - z.1 0 - 1) ^ 2 ∂(ρ₁.prod ρ₂) = 4 * m ^ 2 + V₁ + V₂ := by
  intro m₁ m₂ V₁ V₂
  have := hc₁.isProbabilityMeasure
  have := hc₂.isProbabilityMeasure
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ρ₁ :=
    hc₁.integrable_continuous (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ρ₂ :=
    hc₂.integrable_continuous (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hintV1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - m₁) ^ 2) ρ₁ :=
    hc₁.integrable_continuous
      (((EuclideanSpace.proj (0 : Fin 1)).continuous.sub continuous_const).pow 2)
  have hintV2 : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - m₂) ^ 2) ρ₂ :=
    hc₂.integrable_continuous
      (((EuclideanSpace.proj (0 : Fin 1)).continuous.sub continuous_const).pow 2)
  have hint_m1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - m₁) ρ₁ :=
    hint1.sub (integrable_const m₁)
  have hint_m2 : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - m₂) ρ₂ :=
    hint2.sub (integrable_const m₂)
  have hzero1 : ∫ x, (x 0 - m₁) ∂ρ₁ = 0 := by
    rw [integral_sub hint1 (integrable_const m₁), integral_const, probReal_univ, one_smul, sub_self]
  have hzero2 : ∫ y, (y 0 - m₂) ∂ρ₂ = 0 := by
    rw [integral_sub hint2 (integrable_const m₂), integral_const, probReal_univ, one_smul, sub_self]
  have hint_prod : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      (z.2 0 - z.1 0 - 1) ^ 2) (ρ₁.prod ρ₂) :=
    integrable_prod_of_hasCompactSupportMeasure hc₁ hc₂
      (((((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd).sub
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst)).sub
          continuous_const).pow 2)
  rw [integral_prod _ hint_prod]
  have hinner (x : EuclideanSpace ℝ (Fin 1)) :
      ∫ y : EuclideanSpace ℝ (Fin 1), (y 0 - x 0 - 1) ^ 2 ∂ρ₂ =
        V₂ + (x 0 - m₁) ^ 2 + 4 * m ^ 2 - 4 * m * (x 0 - m₁) := by
    have hpt : ∀ y : EuclideanSpace ℝ (Fin 1),
        (y 0 - x 0 - 1) ^ 2 =
          ((y 0 - m₂) ^ 2 + ((x 0 - m₁) ^ 2 + 4 * m ^ 2 - 4 * m * (x 0 - m₁))) +
            (4 * m - 2 * (x 0 - m₁)) * (y 0 - m₂) := fun y ↦ by
      have hm_eq : m₂ - m₁ - 1 = 2 * m := hm
      calc (y 0 - x 0 - 1) ^ 2 = ((y 0 - m₂) - (x 0 - m₁) + (m₂ - m₁ - 1)) ^ 2 := by ring
        _ = ((y 0 - m₂) - (x 0 - m₁) + 2 * m) ^ 2 := by rw [hm_eq]
        _ = ((y 0 - m₂) ^ 2 + ((x 0 - m₁) ^ 2 + 4 * m ^ 2 - 4 * m * (x 0 - m₁))) +
              (4 * m - 2 * (x 0 - m₁)) * (y 0 - m₂) := by ring
    simp_rw [hpt]
    rw [integral_add (hintV2.fun_add (integrable_const _)) (hint_m2.const_mul _),
      integral_add hintV2 (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul, hzero2, mul_zero, add_zero]
    dsimp [V₂]; ring
  simp_rw [hinner]
  have houter : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      V₂ + (x 0 - m₁) ^ 2 + 4 * m ^ 2 - 4 * m * (x 0 - m₁)) =
      fun x ↦ ((V₂ + 4 * m ^ 2) + (x 0 - m₁) ^ 2) - 4 * m * (x 0 - m₁) := funext fun _ ↦ by ring
  rw [houter, integral_sub ((integrable_const _).fun_add hintV1) (hint_m1.const_mul _),
    integral_add (integrable_const _) hintV1, integral_const, probReal_univ, one_smul,
    integral_const_mul, hzero1, mul_zero, sub_zero]
  dsimp [V₁]; ring

private lemma integral_interactionKernel_prod_split {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    {ν ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hc₁ : HasCompactSupportMeasure ν₁) (hc₂ : HasCompactSupportMeasure ν₂)
    (hν : ν = (1 / 2 : ℝ≥0∞) • ν₁ + (1 / 2 : ℝ≥0∞) • ν₂) :
    ∫ z, interactionKernel α β (z.1 - z.2) ∂(ν.prod ν) =
      (1 / 4 : ℝ) * ∫ z, interactionKernel α β (z.1 - z.2) ∂(ν₁.prod ν₁) +
      (1 / 4 : ℝ) * ∫ z, interactionKernel α β (z.1 - z.2) ∂(ν₂.prod ν₂) +
      (1 / 2 : ℝ) * ∫ z, interactionKernel α β (z.1 - z.2) ∂(ν₁.prod ν₂) := by
  have := hc₁.isProbabilityMeasure
  have := hc₂.isProbabilityMeasure
  have hα : 0 < α := hβ.trans hβα
  let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun z ↦ interactionKernel α β (z.1 - z.2)
  have hf_cont : Continuous f :=
    (continuous_interactionKernel hα.le hβ.le).comp (continuous_fst.sub continuous_snd)
  have hint11 : Integrable f (ν₁.prod ν₁) :=
    integrable_prod_of_hasCompactSupportMeasure hc₁ hc₁ hf_cont
  have hint12 : Integrable f (ν₁.prod ν₂) :=
    integrable_prod_of_hasCompactSupportMeasure hc₁ hc₂ hf_cont
  have hint21 : Integrable f (ν₂.prod ν₁) :=
    integrable_prod_of_hasCompactSupportMeasure hc₂ hc₁ hf_cont
  have hint22 : Integrable f (ν₂.prod ν₂) :=
    integrable_prod_of_hasCompactSupportMeasure hc₂ hc₂ hf_cont
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • ν₁) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • ν₂) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩
  have hprod : ν.prod ν =
      (1 / 4 : ℝ≥0∞) • (ν₁.prod ν₁) + (1 / 4 : ℝ≥0∞) • (ν₁.prod ν₂) +
      ((1 / 4 : ℝ≥0∞) • (ν₂.prod ν₁) + (1 / 4 : ℝ≥0∞) • (ν₂.prod ν₂)) := by
    have hq : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 / 4 := by
      rw [one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    simp only [hν, Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_add, smul_smul, hq]
    abel
  have hswap : ∫ z, f z ∂(ν₂.prod ν₁) = ∫ z, f z ∂(ν₁.prod ν₂) := by
    rw [← integral_prod_swap f]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [f, Prod.swap]; rw [← neg_sub, interactionKernel_neg]
  change ∫ z, f z ∂(ν.prod ν) =
    (1 / 4 : ℝ) * ∫ z, f z ∂(ν₁.prod ν₁) + (1 / 4 : ℝ) * ∫ z, f z ∂(ν₂.prod ν₂) +
      (1 / 2 : ℝ) * ∫ z, f z ∂(ν₁.prod ν₂)
  rw [hprod,
    integral_add_measure ((hint11.smul_measure (by norm_num)).add_measure
        (hint12.smul_measure (by norm_num)))
      ((hint21.smul_measure (by norm_num)).add_measure (hint22.smul_measure (by norm_num))),
    integral_add_measure (hint11.smul_measure (by norm_num)) (hint12.smul_measure (by norm_num)),
    integral_add_measure (hint21.smul_measure (by norm_num)) (hint22.smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    hswap]
  have htoReal : ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4 := by
    rw [one_div, ENNReal.toReal_inv]; norm_num
  rw [htoReal, smul_eq_mul]
  ring

/-- For all $\alpha > \beta > 2$ in dimension $n = 1$, $\sigma_{1/2}$ is a strict $d_\infty$-local
minimizer on $\mathcal{P}_0(\mathbb{R})$. -/
theorem isStrictWInftyLocalMinimizer_centered_sphericalShell_half_of_two_lt_beta
    {α β : ℝ} (hβ : 2 < β) (hβα : β < α) :
    IsStrictWInftyLocalMinimizer (interactionKernel (n := 1) α β)
      {ν | IsCentered ν} (sphericalShell 1 (1 / 2)) := by
  have hβ0 : 0 < β := by linarith
  have hα : 0 < α := hβ0.trans hβα
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let xm : EuclideanSpace ℝ (Fin 1) := -((1 / 2 : ℝ) • e₀)
  let xp : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e₀
  let μ0 : Measure (EuclideanSpace ℝ (Fin 1)) := sphericalShell 1 (1 / 2)
  have hμ_eq : μ0 = (1 / 2 : ℝ≥0∞) • Measure.dirac xm + (1 / 2 : ℝ≥0∞) • Measure.dirac xp :=
    sphericalShell_one_eq_half_dirac (1 / 2)
  obtain ⟨δ, hδ_pos, hδ_le, hquad, hself_const⟩ := exists_small_delta_two_lt_beta hβ hβα
  rw [isStrictWInftyLocalMinimizer_iff_exists_pos_real]
  refine ⟨isCentered_sphericalShell 1 (1 / 2), δ, hδ_pos, fun ν hν_cent hν_ne hd_lt ↦ ?_⟩
  have : IsProbabilityMeasure μ0 := isProbabilityMeasure_sphericalShell 1 (1 / 2)
  have := hν_cent.isProbabilityMeasure
  obtain ⟨π, hπ_coup, hπ_ae⟩ :=
    (TauCeti.wassersteinEDist_top_le_iff μ0 ν ⟨μ0.prod ν, TauCeti.isCoupling_prod μ0 ν⟩).mp hd_lt.le
  let Bm : Set (EuclideanSpace ℝ (Fin 1)) := closedBall xm δ
  let Bp : Set (EuclideanSpace ℝ (Fin 1)) := closedBall xp δ
  have hB_disj : Disjoint Bm Bp := by
    rw [Set.disjoint_left]
    intro y hym hyp
    have hdist1 : ‖xp - xm‖ = 1 := by
      dsimp [xp, xm]; rw [sub_neg_eq_add, ← two_smul ℝ, ← mul_smul, norm_smul,
        Real.norm_of_nonneg (by norm_num), norm_single_zero_one]; norm_num
    have htri : ‖xp - xm‖ ≤ ‖xp - y‖ + ‖y - xm‖ := by
      calc ‖xp - xm‖ = ‖(xp - y) + (y - xm)‖ := by abel_nf
        _ ≤ ‖xp - y‖ + ‖y - xm‖ := norm_add_le _ _
    rw [norm_sub_rev xp y] at htri
    linarith [mem_closedBall_iff_norm.mp hym, mem_closedBall_iff_norm.mp hyp]
  have hae_fst : ∀ᵐ p ∂π, p.1 ∈ ({xm, xp} : Set _) := by
    have hpair_meas : MeasurableSet ({xm, xp} : Set _)ᶜ := by
      rw [← singleton_union]
      exact (isClosed_singleton.union isClosed_singleton).isOpen_compl.measurableSet
    have hnull : μ0 ({xm, xp} : Set _)ᶜ = 0 := by
      rw [hμ_eq, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ hpair_meas, Measure.dirac_apply' _ hpair_meas,
        Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp)]
      simp
    rw [← hπ_coup.fst_eq, Measure.fst_apply hpair_meas] at hnull
    exact mem_ae_iff.mpr hnull
  have hae_pair : ∀ᵐ p ∂π, (p.1 = xm ∧ p.2 ∈ Bm) ∨ (p.1 = xp ∧ p.2 ∈ Bp) := by
    filter_upwards [hae_fst, hπ_ae] with p hp1 hp2
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff hδ_pos.le] at hp2
    rcases hp1 with h1 | h1
    · left; refine ⟨h1, mem_closedBall_iff_norm.mpr ?_⟩; rwa [norm_sub_rev, ← h1]
    · right; refine ⟨h1, mem_closedBall_iff_norm.mpr ?_⟩; rwa [norm_sub_rev, ← h1]
  have hν_Bm : ν Bm = 1 / 2 := by
    have hpre : Prod.snd ⁻¹' Bm =ᵐ[π] Prod.fst ⁻¹' {xm} := by
      filter_upwards [hae_pair] with p hp
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hp2; rcases hp with ⟨h1, _⟩ | ⟨_, hp2'⟩
        · exact h1
        · exfalso; exact Set.disjoint_left.mp hB_disj hp2 hp2'
      · intro h1; rcases hp with ⟨_, hp2⟩ | ⟨h1', _⟩
        · exact hp2
        · exfalso; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (h1.symm.trans h1')
          simp [xm, xp, e₀] at h0; linarith
    rw [← hπ_coup.snd_eq, Measure.snd_apply isClosed_closedBall.measurableSet,
      measure_congr hpre, ← Measure.fst_apply (measurableSet_singleton xm),
      hπ_coup.fst_eq, hμ_eq, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton xm),
      Measure.dirac_apply' _ (measurableSet_singleton xm),
      Set.indicator_of_mem (mem_singleton xm), Set.indicator_of_notMem (by
        simp only [mem_singleton_iff]; intro h
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
        simp [xm, xp, e₀] at h0; linarith)]
    simp
  have hν_Bp : ν Bp = 1 / 2 := by
    have hpre : Prod.snd ⁻¹' Bp =ᵐ[π] Prod.fst ⁻¹' {xp} := by
      filter_upwards [hae_pair] with p hp
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hp2; rcases hp with ⟨_, hp2'⟩ | ⟨h1, _⟩
        · exfalso; exact Set.disjoint_left.mp hB_disj hp2' hp2
        · exact h1
      · intro h1; rcases hp with ⟨h1', _⟩ | ⟨_, hp2⟩
        · exfalso; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (h1.symm.trans h1')
          simp [xm, xp, e₀] at h0; linarith
        · exact hp2
    rw [← hπ_coup.snd_eq, Measure.snd_apply isClosed_closedBall.measurableSet,
      measure_congr hpre, ← Measure.fst_apply (measurableSet_singleton xp),
      hπ_coup.fst_eq, hμ_eq, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton xp),
      Measure.dirac_apply' _ (measurableSet_singleton xp),
      Set.indicator_of_notMem (by
        simp only [mem_singleton_iff]; intro h
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
        simp [xm, xp, e₀] at h0; linarith),
      Set.indicator_of_mem (mem_singleton xp)]
    simp
  have hν_compl : ν (Bm ∪ Bp)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (isClosed_closedBall.union isClosed_closedBall).measurableSet,
      measure_union hB_disj isClosed_closedBall.measurableSet, hν_Bm, hν_Bp]
    exact ENNReal.add_halves 1
  let νm : Measure (EuclideanSpace ℝ (Fin 1)) := (2 : ℝ≥0∞) • ν.restrict Bm
  let νp : Measure (EuclideanSpace ℝ (Fin 1)) := (2 : ℝ≥0∞) • ν.restrict Bp
  have hνm_prob : IsProbabilityMeasure νm := ⟨by
    rw [smul_apply, Measure.restrict_apply_univ, hν_Bm, smul_eq_mul, one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  have hνp_prob : IsProbabilityMeasure νp := ⟨by
    rw [smul_apply, Measure.restrict_apply_univ, hν_Bp, smul_eq_mul, one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  have hνm_supp : HasCompactSupportMeasure νm := by
    rw [hasCompactSupportMeasure_iff_exists_isCompact]
    refine ⟨hνm_prob, Bm, isCompact_closedBall _ _, ?_⟩
    rw [smul_apply, Measure.restrict_apply isClosed_closedBall.isOpen_compl.measurableSet,
      compl_inter_self, measure_empty, smul_zero]
  have hνp_supp : HasCompactSupportMeasure νp := by
    rw [hasCompactSupportMeasure_iff_exists_isCompact]
    refine ⟨hνp_prob, Bp, isCompact_closedBall _ _, ?_⟩
    rw [smul_apply, Measure.restrict_apply isClosed_closedBall.isOpen_compl.measurableSet,
      compl_inter_self, measure_empty, smul_zero]
  have hν_split : ν = (1 / 2 : ℝ≥0∞) • νm + (1 / 2 : ℝ≥0∞) • νp := by
    dsimp [νm, νp]
    rw [smul_smul, smul_smul, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
      one_smul, one_smul, ← Measure.restrict_union hB_disj isClosed_closedBall.measurableSet]
    have hrec := Measure.restrict_add_restrict_compl (μ := ν) (s := Bm ∪ Bp)
      (isClosed_closedBall.union isClosed_closedBall).measurableSet
    rw [Measure.restrict_eq_zero.mpr hν_compl, add_zero] at hrec
    exact hrec.symm
  have hν_supp : HasCompactSupportMeasure ν := by
    rw [hasCompactSupportMeasure_iff_exists_isCompact]
    exact ⟨inferInstance, Bm ∪ Bp,
      (isCompact_closedBall _ _).union (isCompact_closedBall _ _), hν_compl⟩
  let mm : ℝ := ∫ x, x 0 ∂νm
  let mp : ℝ := ∫ x, x 0 ∂νp
  let Vm : ℝ := ∫ x, (x 0 - mm) ^ 2 ∂νm
  let Vp : ℝ := ∫ x, (x 0 - mp) ^ 2 ∂νp
  have hm_sum : mm + mp = 0 := by
    have hid : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x) ν := hν_cent.integrable_id
    have h0 : ∫ x, x 0 ∂ν = 0 := by
      have hvec : (∫ x, x ∂ν) 0 = 0 := by rw [hν_cent.integral_eq_zero]; simp
      have hproj : ∫ x, x 0 ∂ν = (∫ x, x ∂ν) 0 :=
        (EuclideanSpace.proj (0 : Fin 1)).integral_comp_comm hid
      exact hproj.trans hvec
    have hint_m : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) νm :=
      hνm_supp.integrable_continuous (EuclideanSpace.proj (0 : Fin 1)).continuous
    have hint_p : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) νp :=
      hνp_supp.integrable_continuous (EuclideanSpace.proj (0 : Fin 1)).continuous
    have hsm : ∫ x, x 0 ∂((1 / 2 : ℝ≥0∞) • νm) = ((1 / 2 : ℝ≥0∞)).toReal • mm :=
      integral_smul_measure _ _
    have hsp : ∫ x, x 0 ∂((1 / 2 : ℝ≥0∞) • νp) = ((1 / 2 : ℝ≥0∞)).toReal • mp :=
      integral_smul_measure _ _
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by
      rw [one_div, ENNReal.toReal_inv]; norm_num
    rw [hν_split,
      integral_add_measure (hint_m.smul_measure (by norm_num))
        (hint_p.smul_measure (by norm_num)),
      hsm, hsp, hhalf, smul_eq_mul, smul_eq_mul] at h0
    linarith
  let m : ℝ := mp - 1 / 2
  have hm_diff : mp - mm - 1 = 2 * m := by dsimp [m]; linarith
  have hVm_nonneg : 0 ≤ Vm := integral_nonneg fun _ ↦ sq_nonneg _
  have hVp_nonneg : 0 ≤ Vp := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad_pos : 0 < 4 * m ^ 2 + Vm + Vp := by
    have hge : 0 ≤ 4 * m ^ 2 + Vm + Vp := by positivity
    refine lt_of_le_of_ne hge fun heq ↦ hν_ne ?_
    have hm0 : m = 0 := by nlinarith [sq_nonneg m]
    have hVm0 : Vm = 0 := by nlinarith [sq_nonneg m]
    have hVp0 : Vp = 0 := by nlinarith [sq_nonneg m]
    have hae_m : ∀ᵐ x ∂νm, x = xm := by
      have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hνm_supp.integrable_continuous
          (((EuclideanSpace.proj (0 : Fin 1)).continuous.sub continuous_const).pow 2))).mp hVm0
      refine hae_sq.mono fun x hx ↦ ?_
      have hx0 : x 0 = mm := sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
      have hmm_eq : mm = -(1 / 2 : ℝ) := by dsimp [m] at hm0; linarith
      ext i; fin_cases i; simp [xm, e₀, hx0, hmm_eq]
    have hae_p : ∀ᵐ x ∂νp, x = xp := by
      have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hνp_supp.integrable_continuous
          (((EuclideanSpace.proj (0 : Fin 1)).continuous.sub continuous_const).pow 2))).mp hVp0
      refine hae_sq.mono fun x hx ↦ ?_
      have hx0 : x 0 = mp := sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
      have hmp_eq : mp = 1 / 2 := by dsimp [m] at hm0; linarith
      ext i; fin_cases i; simp [xp, e₀, hx0, hmp_eq]
    have := hνm_prob; have := hνp_prob
    rw [hν_split, dirac_eq_of_ae_eq hae_m, dirac_eq_of_ae_eq hae_p, ← hμ_eq]
  have hae_Bm : ∀ᵐ x ∂νm, x ∈ Bm := by
    change Bm ∈ ae νm
    rw [mem_ae_iff, smul_apply,
      Measure.restrict_apply isClosed_closedBall.isOpen_compl.measurableSet,
      compl_inter_self, measure_empty, smul_zero]
  have hae_Bp : ∀ᵐ x ∂νp, x ∈ Bp := by
    change Bp ∈ ae νp
    rw [mem_ae_iff, smul_apply,
      Measure.restrict_apply isClosed_closedBall.isOpen_compl.measurableSet,
      compl_inter_self, measure_empty, smul_zero]
  have hself_bound : ∀ {ρ : Measure (EuclideanSpace ℝ (Fin 1))} {c : EuclideanSpace ℝ (Fin 1)},
      HasCompactSupportMeasure ρ → (∀ᵐ x ∂ρ, x ∈ closedBall c δ) →
      -((2 * δ) ^ (β - 2) / β) * ∫ z, (z.1 0 - z.2 0) ^ 2 ∂(ρ.prod ρ) ≤
        ∫ z, interactionKernel α β (z.1 - z.2) ∂(ρ.prod ρ) := fun {ρ c} hρ hae_c ↦ by
    have := hρ.isProbabilityMeasure
    have hae_prod : ∀ᵐ z ∂(ρ.prod ρ), z.1 ∈ closedBall c δ ∧ z.2 ∈ closedBall c δ :=
      (Measure.ae_prod_iff_ae_ae
        ((isClosed_closedBall.measurableSet.preimage measurable_fst).inter
          (isClosed_closedBall.measurableSet.preimage measurable_snd))).mpr
        (hae_c.mono fun x hx ↦ hae_c.mono fun y hy ↦ ⟨hx, hy⟩)
    have hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (z.1 0 - z.2 0) ^ 2) (ρ.prod ρ) :=
      integrable_prod_of_hasCompactSupportMeasure hρ hρ
        ((((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst).sub
          ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd)).pow 2)
    have hint_W : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        interactionKernel α β (z.1 - z.2)) (ρ.prod ρ) :=
      integrable_prod_of_hasCompactSupportMeasure hρ hρ
        ((continuous_interactionKernel hα.le hβ0.le).comp (continuous_fst.sub continuous_snd))
    rw [← integral_const_mul]
    refine integral_mono_ae (hint_sq.const_mul _) hint_W (hae_prod.mono fun z ⟨hz1, hz2⟩ ↦ ?_)
    dsimp only
    have hnorm_le : ‖z.1 - z.2‖ ≤ 2 * δ := by
      calc ‖z.1 - z.2‖ = ‖(z.1 - c) + (c - z.2)‖ := by abel_nf
        _ ≤ ‖z.1 - c‖ + ‖c - z.2‖ := norm_add_le _ _
        _ ≤ δ + δ := by
            rw [norm_sub_rev c z.2]
            exact add_le_add (mem_closedBall_iff_norm.mp hz1) (mem_closedBall_iff_norm.mp hz2)
        _ = 2 * δ := by ring
    have hpow_le : ‖z.1 - z.2‖ ^ β ≤ (2 * δ) ^ (β - 2) * (z.1 0 - z.2 0) ^ 2 := by
      have hsplit : ‖z.1 - z.2‖ ^ β = ‖z.1 - z.2‖ ^ (β - 2) * ‖z.1 - z.2‖ ^ 2 := by
        rw [← Real.rpow_natCast ‖z.1 - z.2‖ 2, ← Real.rpow_add' (norm_nonneg _) (by linarith)]
        congr 1; norm_num
      have hsq : ‖z.1 - z.2‖ ^ 2 = (z.1 0 - z.2 0) ^ 2 := by
        rw [norm_euclideanSpace_fin_one, PiLp.sub_apply, sq_abs]
      rw [hsplit, hsq]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by linarith)) (sq_nonneg _)
    rw [interactionKernel_apply, powerKernel_apply, powerKernel_apply]
    have hnonneg : 0 ≤ ‖z.1 - z.2‖ ^ α / α :=
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hα.le
    have hdiv := div_le_div_of_nonneg_right hpow_le hβ0.le
    linarith [show -((2 * δ) ^ (β - 2) / β) * (z.1 0 - z.2 0) ^ 2 =
      -((2 * δ) ^ (β - 2) * (z.1 0 - z.2 0) ^ 2 / β) by ring]
  have hImm : -((2 * δ) ^ (β - 2) / β) * (2 * Vm) ≤
      ∫ z, interactionKernel α β (z.1 - z.2) ∂(νm.prod νm) := by
    rw [← integral_sub_sq_prod_self hνm_supp]
    exact hself_bound hνm_supp hae_Bm
  have hIpp : -((2 * δ) ^ (β - 2) / β) * (2 * Vp) ≤
      ∫ z, interactionKernel α β (z.1 - z.2) ∂(νp.prod νp) := by
    rw [← integral_sub_sq_prod_self hνp_supp]
    exact hself_bound hνp_supp hae_Bp
  have hImp : (1 / α - 1 / β) + ((α - β) / 4) * (4 * m ^ 2 + Vm + Vp) ≤
      ∫ z, interactionKernel α β (z.1 - z.2) ∂(νm.prod νp) := by
    have := hνm_prob; have := hνp_prob
    have hae_prod : ∀ᵐ z ∂(νm.prod νp), z.1 ∈ Bm ∧ z.2 ∈ Bp :=
      (Measure.ae_prod_iff_ae_ae
        ((isClosed_closedBall.measurableSet.preimage measurable_fst).inter
          (isClosed_closedBall.measurableSet.preimage measurable_snd))).mpr
        (hae_Bm.mono fun x hx ↦ hae_Bp.mono fun y hy ↦ ⟨hx, hy⟩)
    have hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (z.2 0 - z.1 0 - 1) ^ 2) (νm.prod νp) :=
      integrable_prod_of_hasCompactSupportMeasure hνm_supp hνp_supp
        (((((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd).sub
          ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst)).sub
            continuous_const).pow 2)
    have hint_W : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        interactionKernel α β (z.1 - z.2)) (νm.prod νp) :=
      integrable_prod_of_hasCompactSupportMeasure hνm_supp hνp_supp
        ((continuous_interactionKernel hα.le hβ0.le).comp (continuous_fst.sub continuous_snd))
    have hlin : ∫ z, ((1 / α - 1 / β) + ((α - β) / 4) * (z.2 0 - z.1 0 - 1) ^ 2) ∂(νm.prod νp) =
        (1 / α - 1 / β) + ((α - β) / 4) * (4 * m ^ 2 + Vm + Vp) := by
      rw [integral_add (integrable_const _) (hint_sq.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_sub_sub_one_sq_prod hνm_supp hνp_supp hm_diff]
    rw [← hlin]
    refine integral_mono_ae ((integrable_const _).fun_add (hint_sq.const_mul _)) hint_W
      (hae_prod.mono fun z ⟨hz1, hz2⟩ ↦ ?_)
    dsimp only
    have hx1 : |z.1 0 - (-(1 / 2 : ℝ))| ≤ δ := by
      simpa [Bm, xm, e₀, norm_euclideanSpace_fin_one] using mem_closedBall_iff_norm.mp hz1
    have hy1 : |z.2 0 - (1 / 2 : ℝ)| ≤ δ := by
      simpa [Bp, xp, e₀, norm_euclideanSpace_fin_one] using mem_closedBall_iff_norm.mp hz2
    have hx_bd := abs_le.mp hx1
    have hy_bd := abs_le.mp hy1
    let s : ℝ := z.2 0 - z.1 0
    have hs_mem : s ∈ Icc (1 - 2 * δ) (1 + 2 * δ) :=
      ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hs_pos : 0 < s := by linarith [hs_mem.1]
    have hnorm_eq : ‖z.1 - z.2‖ = s := by
      rw [norm_euclideanSpace_fin_one, PiLp.sub_apply, abs_sub_comm, abs_of_pos hs_pos]
    rw [interactionKernel_eq_radialPotential, hnorm_eq]
    have hq := hquad s hs_mem
    have hw1 : radialPotential α β 1 = 1 / α - 1 / β := by simp [radialPotential_apply]
    rwa [hw1] at hq
  rw [interactionEnergy_sphericalShell_half hβ0 hβα,
    interactionEnergy_of_integrable
      ((hν_supp.hasFiniteAlphaMomentCentered α hν_cent).integrable_interactionKernel hβ0 hβα.le),
    EReal.coe_lt_coe_iff, integral_interactionKernel_prod_split hβ0 hβα hνm_supp hνp_supp hν_split]
  have hself_sum :
      (1 / 4 : ℝ) * (-((2 * δ) ^ (β - 2) / β) * (2 * Vm)) +
        (1 / 4 : ℝ) * (-((2 * δ) ^ (β - 2) / β) * (2 * Vp)) ≥
      -((α - β) / 16) * (Vm + Vp) := by
    have h1 : (1 / 4 : ℝ) * (-((2 * δ) ^ (β - 2) / β) * (2 * Vm)) +
        (1 / 4 : ℝ) * (-((2 * δ) ^ (β - 2) / β) * (2 * Vp)) =
        -((2 * δ) ^ (β - 2) / β) * ((Vm + Vp) / 2) := by ring
    rw [h1]
    nlinarith [hself_const, hVm_nonneg, hVp_nonneg]
  nlinarith [hImm, hIpp, hImp, hself_sum, hquad_pos, sub_pos.mpr hβα]

/-- At $(\alpha, \beta, n) = (12/5, 21/10, 1)$, $\sigma_{1/2}$ is a strict $d_\infty$-local
minimizer on $\mathcal{P}_0(\mathbb{R})$. -/
theorem isStrictWInftyLocalMinimizer_centered_sphericalShell_half_twoPointFour_twoPointOne :
    IsStrictWInftyLocalMinimizer (interactionKernel (n := 1) (12 / 5) (21 / 10))
      {ν | IsCentered ν} (sphericalShell 1 (1 / 2)) :=
  isStrictWInftyLocalMinimizer_centered_sphericalShell_half_of_two_lt_beta
    (by norm_num) (by norm_num)

/-- At $(\alpha, \beta, n) = (12/5, 21/10, 1)$, $(W_{2.4, 2.1} * \sigma_{1/2})(0) <
(W_{2.4, 2.1} * \sigma_{1/2})(e_0 / 2)$, violating the global Euler–Lagrange condition. -/
theorem potentialConv_zero_lt_half_twoPointFour_twoPointOne :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let μ := sphericalShell 1 (1 / 2)
    potentialConv (interactionKernel (12 / 5) (21 / 10)) μ 0 <
      potentialConv (interactionKernel (12 / 5) (21 / 10)) μ ((1 / 2 : ℝ) • e₀) := by
  intro e₀ μ
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_one
  rw [potentialConv_sphericalShell_one, potentialConv_sphericalShell_one]
  have h1 : (0 : EuclideanSpace ℝ (Fin 1)) + (1 / 2 : ℝ) • e₀ = (1 / 2 : ℝ) • e₀ := zero_add _
  have h2 : (0 : EuclideanSpace ℝ (Fin 1)) - (1 / 2 : ℝ) • e₀ = -((1 / 2 : ℝ) • e₀) := zero_sub _
  have h3 : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₀ = e₀ := by
    rw [← two_smul ℝ, ← mul_smul]; norm_num
  have h4 : (1 / 2 : ℝ) • e₀ - (1 / 2 : ℝ) • e₀ = 0 := sub_self _
  rw [h1, h2, h3, h4, interactionKernel_neg,
    interactionKernel_zero_arg (by norm_num) (by norm_num)]
  simp only [interactionKernel_apply, powerKernel_apply, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), he₀, mul_one,
    Real.one_rpow]
  set u : ℝ := (2 : ℝ) ^ (1 / 10 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have hu10 : u ^ 10 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hu_gt : (107 / 100 : ℝ) < u := by
    have hpow : (107 / 100 : ℝ) ^ 10 < u ^ 10 := by rw [hu10]; norm_num
    exact lt_of_pow_lt_pow_left₀ 10 hu_pos.le hpow
  have hu_lt : u < (108 / 100 : ℝ) := by
    have hpow : u ^ 10 < (108 / 100 : ℝ) ^ 10 := by rw [hu10]; norm_num
    exact lt_of_pow_lt_pow_left₀ 10 (by norm_num) hpow
  have h24 : (1 / 2 : ℝ) ^ (12 / 5 : ℝ) = (u ^ 24)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h21 : (1 / 2 : ℝ) ^ (21 / 10 : ℝ) = (u ^ 21)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h24, h21]
  have hu24_pos : 0 < u ^ 24 := pow_pos hu_pos 24
  have hu21_ne : u ^ 21 ≠ 0 := (pow_pos hu_pos 21).ne'
  rw [← sub_pos]
  suffices hmul : 0 < (84 * u ^ 24) *
      (((1 / 2 : ℝ) * (1 / (12 / 5) - 1 / (21 / 10)) + (1 / 2) * 0) -
        ((1 / 2) * ((u ^ 24)⁻¹ / (12 / 5) - (u ^ 21)⁻¹ / (21 / 10)) +
          (1 / 2) * ((u ^ 24)⁻¹ / (12 / 5) - (u ^ 21)⁻¹ / (21 / 10)))) from
    pos_of_mul_pos_right hmul (by positivity)
  have hident : (84 * u ^ 24) *
      (((1 / 2 : ℝ) * (1 / (12 / 5) - 1 / (21 / 10)) + (1 / 2) * 0) -
        ((1 / 2) * ((u ^ 24)⁻¹ / (12 / 5) - (u ^ 21)⁻¹ / (21 / 10)) +
          (1 / 2) * ((u ^ 24)⁻¹ / (12 / 5) - (u ^ 21)⁻¹ / (21 / 10)))) =
      40 * u ^ 3 - (35 + 10 * u ^ 4) := by
    have hinv24 : (u ^ 24)⁻¹ * u ^ 24 = 1 := inv_mul_cancel₀ hu24_pos.ne'
    have hinv21 : (u ^ 21)⁻¹ * u ^ 24 = u ^ 3 := by
      rw [show u ^ 24 = u ^ 21 * u ^ 3 by ring, ← mul_assoc, inv_mul_cancel₀ hu21_ne, one_mul]
    have hu24_eq : u ^ 24 = 4 * u ^ 4 := by
      calc u ^ 24 = (u ^ 10) ^ 2 * u ^ 4 := by ring
        _ = 4 * u ^ 4 := by rw [hu10]; ring
    calc (84 * u ^ 24) *
          (((1 / 2 : ℝ) * (1 / (12 / 5) - 1 / (21 / 10)) + (1 / 2) * 0) -
            ((1 / 2) * ((u ^ 24)⁻¹ / (12 / 5) - (u ^ 21)⁻¹ / (21 / 10)) +
              (1 / 2) * ((u ^ 24)⁻¹ / (12 / 5) - (u ^ 21)⁻¹ / (21 / 10))))
        = 40 * ((u ^ 21)⁻¹ * u ^ 24) - 35 * ((u ^ 24)⁻¹ * u ^ 24) - (5 / 2) * u ^ 24 := by ring
      _ = 40 * u ^ 3 - (35 + 10 * u ^ 4) := by rw [hinv21, hinv24, hu24_eq]; ring
  rw [hident]
  have hu3 : (107 / 100 : ℝ) ^ 3 < u ^ 3 := pow_lt_pow_left₀ hu_gt (by norm_num) (by decide)
  have hu4 : u ^ 4 < (108 / 100 : ℝ) ^ 4 := pow_lt_pow_left₀ hu_lt hu_pos.le (by decide)
  linarith

/-- At $(\alpha, \beta, n) = (12/5, 21/10, 1)$, $\sigma_{1/2}$ is not a global minimizer on
$\mathcal{P}(\mathbb{R})$. -/
theorem not_isGlobalMinimizer_sphericalShell_half_twoPointFour_twoPointOne :
    ¬ IsGlobalMinimizer (interactionKernel (n := 1) (12 / 5) (21 / 10))
      {ν | IsProbabilityMeasure ν} (sphericalShell 1 (1 / 2)) := by
  intro hmin
  have hEL := hmin.isMinOn_potentialConv (by norm_num) (by norm_num)
    ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) half_e₀_mem_support_sphericalShell_half
  have hle : potentialConv (interactionKernel (n := 1) (12 / 5) (21 / 10))
    (sphericalShell 1 (1 / 2)) ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) ≤
    potentialConv (interactionKernel (n := 1) (12 / 5) (21 / 10))
      (sphericalShell 1 (1 / 2)) 0 := hEL (mem_univ _)
  linarith [potentialConv_zero_lt_half_twoPointFour_twoPointOne]

/-- At $(\alpha, \beta, n) = (12/5, 21/10, 1)$, $\sigma_{1/2}$ is not a global minimizer on
$\mathcal{P}_0(\mathbb{R})$. -/
theorem not_isGlobalMinimizer_centered_sphericalShell_half_twoPointFour_twoPointOne :
    ¬ IsGlobalMinimizer (interactionKernel (n := 1) (12 / 5) (21 / 10))
      {ν | IsCentered ν} (sphericalShell 1 (1 / 2)) := by
  intro hmin_c
  obtain ⟨μ_min, hmin_all, hc_min, -, -, -⟩ :=
    exists_centered_isGlobalMinimizer_interactionKernel (n := 1) (α := 12 / 5) (β := 21 / 10)
      (by norm_num) (by norm_num)
  have heq : interactionEnergy (interactionKernel (n := 1) (12 / 5) (21 / 10))
      (sphericalShell 1 (1 / 2)) =
      interactionEnergy (interactionKernel (n := 1) (12 / 5) (21 / 10)) μ_min :=
    le_antisymm (hmin_c.le hc_min) (hmin_all.le (isProbabilityMeasure_sphericalShell 1 (1 / 2)))
  exact not_isGlobalMinimizer_sphericalShell_half_twoPointFour_twoPointOne
    (isGlobalMinimizer_iff.mpr
      ⟨isProbabilityMeasure_sphericalShell 1 (1 / 2), fun ν hν ↦ heq ▸ hmin_all.le hν⟩)

end Remark33iii

end Papers.arxiv_2107_11718
