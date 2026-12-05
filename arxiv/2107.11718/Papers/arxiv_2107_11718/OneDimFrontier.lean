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

public import Papers.arxiv_2107_11718.OneDimOptimizers
public import Papers.arxiv_2107_11718.RadialPotential
public import Papers.arxiv_2107_11718.LopesConvexity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2107_11718.PotentialRegularity
import Papers.arxiv_2107_11718.QuarticEndpoint
import Papers.arxiv_2107_11718.SimplexFrontier

/-!
# One-Dimensional Global and Local Minimizers on the Frontier $\beta = 2$, $\alpha \ge 3$

This module completes the one-dimensional ($n = 1$, $\beta = 2$) classification of energy
minimizers and $d_\infty$-local minimizers for `main.tex`
(Corollary `\ref{C:abc}`(c),(d),(e) and Remark `\ref{1D references}`(i)), unifying the frontier
regime $\alpha \ge 3$ with the instability results for $2 < \alpha < 3$ in
`Papers.«arxiv-2107.11718».OneDimOptimizers` under standard Lean axioms:

* Exact 1D shell critical-radius characterization:
  `Papers.«arxiv-2107.11718».optimalShellRadius_one_alt`.
* One-dimensional unit regular simplex measures equal translates of `sphericalShell 1 (1 / 2)`:
  `Papers.«arxiv-2107.11718».isUnitSimplexUniform_fin_one_iff`.
* Corollary `\ref{C:abc}`(e) and Remark `\ref{1D references}`(i): for $\alpha > 3$,
  `sphericalShell 1 (1 / 2)` is the unique $d_\infty$-local minimizer on
  $\mathcal{P}_c^{ss}(\mathbb{R})$ (`isWInftyLocalMinimizer_ss_fin_one_iff`).
* Corollary `\ref{C:abc}`(c),(d) and Remark `\ref{1D references}`(i): for all $\alpha \ge 3$
  (including the endpoint $(\alpha, \beta, n) = (3, 2, 1)$ proved by continuity as
  $\alpha \searrow 3$ and Lopes convexity uniqueness, $3 < \alpha < 4$, $\alpha = 4$, and
  $\alpha > 4$), `sphericalShell 1 (1 / 2)` is the unique centered global minimizer
  (`isGlobalMinimizer_centered_fin_one_iff_eq_sphericalShell_half`), all probability global
  minimizers are its translates
  (`isGlobalMinimizer_prob_fin_one_iff_exists_translate_sphericalShell_half`,
  `isGlobalMinimizer_prob_three_two_fin_one_iff_exists_translate_sphericalShell_half`), and
  `sphericalShell 1 (1 / 2)` is a strict $d_\infty$-local minimizer on $\mathcal{P}_0(\mathbb{R})$
  (`isStrictWInftyLocalMinimizer_centered_sphericalShell_half_of_three_le`).
* Threshold equivalences for $\alpha > 2$ unifying `OneDimOptimizers` and `OneDimFrontier`.

## Main declarations

* `Papers.«arxiv-2107.11718».optimalShellRadius_one_alt`,
  `Papers.«arxiv-2107.11718».isUnitSimplexUniform_fin_one_iff`,
  `Papers.«arxiv-2107.11718».isWInftyLocalMinimizer_ss_fin_one_iff`,
  `Papers.«arxiv-2107.11718».isGlobalMinimizer_centered_fin_one_iff_eq_sphericalShell_half`,
  `isGlobalMinimizer_prob_fin_one_iff_exists_translate_sphericalShell_half`,
  `isGlobalMinimizer_prob_three_two_fin_one_iff_exists_translate_sphericalShell_half`,
  `isStrictWInftyLocalMinimizer_centered_sphericalShell_half_of_three_le`,
  `isStrictWInftyLocalMinimizer_ss_sphericalShell_half_of_three_le`,
  `Papers.«arxiv-2107.11718».isGlobalMinimizer_centered_sphericalShell_half_iff_three_le`,
  `Papers.«arxiv-2107.11718».isGlobalMinimizer_prob_sphericalShell_half_iff_three_le`,
  `Papers.«arxiv-2107.11718».isWInftyLocalMinimizer_centered_sphericalShell_half_iff_three_le`,
  `isStrictWInftyLocalMinimizer_centered_sphericalShell_half_iff_three_le`.

## Source correspondence

* `main.tex`: Corollary `\ref{C:abc}`(c),(d),(e) (lines 635–639,
  916–931) and Remark `\ref{1D references}`(i) (lines 934–941).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11718

/-! ### Section 1: One-dimensional shell geometry, critical radius, and simplices -/

section OneDimGeometry

private lemma norm_euclideanSpace_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0), sq_abs (x 0)]

private lemma norm_single_zero_one :
    ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
  simp

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma isSphericallySymmetric_of_map_neg_fin_one
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} (hneg : μ.map (fun x ↦ -x) = μ) :
    IsSphericallySymmetric μ := by
  rw [isSphericallySymmetric_iff]
  intro U
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  have he₀_norm : |(U e₀) 0| = 1 := by
    rw [← norm_euclideanSpace_fin_one, U.norm_map, norm_single_zero_one]
  rcases (abs_eq zero_le_one).mp he₀_norm with h1 | hm1
  · have hUe₀ : U e₀ = e₀ := by
      ext i; fin_cases i; simp [e₀, h1]
    have hUid : (U : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) = id := by
      ext x
      have hx : x = x 0 • e₀ := by ext i; fin_cases i; simp [e₀]
      conv_lhs => rw [hx, map_smul, hUe₀, ← hx]
      rfl
    rw [hUid, Measure.map_id]
  · have hUe₀ : U e₀ = -e₀ := by
      ext i; fin_cases i; simp [e₀, hm1]
    have hUneg : (U : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) = fun x ↦ -x := by
      ext x
      have hx : x = x 0 • e₀ := by ext i; fin_cases i; simp [e₀]
      conv_lhs => rw [hx, map_smul, hUe₀, smul_neg, ← hx]
    rw [hUneg, hneg]

private lemma measure_eq_two_dirac_of_compl_sphere_fin_one
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} {R : ℝ} (hR : 0 < R)
    (hsphere : μ (sphere (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ = 0) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
    μ = μ {-(R • e₀)} • Measure.dirac (-(R • e₀)) + μ {R • e₀} • Measure.dirac (R • e₀) := by
  intro e₀
  let xm : EuclideanSpace ℝ (Fin 1) := -(R • e₀)
  let xp : EuclideanSpace ℝ (Fin 1) := R • e₀
  have hne : xm ≠ xp := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [xm, xp, e₀] at h0; linarith
  have hsphere_eq : sphere (0 : EuclideanSpace ℝ (Fin 1)) R = {xm, xp} := by
    ext x
    simp only [mem_sphere_zero_iff_norm, norm_euclideanSpace_fin_one, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · intro h
      rcases (abs_eq hR.le).mp h with hpos | hneg
      · right; ext i; fin_cases i; simp [xp, e₀, hpos]
      · left; ext i; fin_cases i; simp [xm, e₀, hneg]
    · rintro (rfl | rfl)
      · simp [xm, e₀, abs_of_pos hR]
      · simp [xp, e₀, abs_of_pos hR]
  have hcompl : μ ({xm, xp} : Set (EuclideanSpace ℝ (Fin 1)))ᶜ = 0 := by
    rwa [← hsphere_eq]
  ext A hA
  have hA_split : A = (A ∩ {xm}) ∪ (A ∩ {xp}) ∪ (A \ {xm, xp}) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_singleton_iff, Set.mem_sdiff, mem_insert_iff]
    tauto
  have hA_disj1 : Disjoint (A ∩ {xm}) (A ∩ {xp}) :=
    (disjoint_singleton.mpr hne).mono inter_subset_right inter_subset_right
  have hA_disj2 : Disjoint ((A ∩ {xm}) ∪ (A ∩ {xp})) (A \ {xm, xp}) := by
    rw [Set.disjoint_left]
    rintro x (⟨_, rfl⟩ | ⟨_, rfl⟩) ⟨_, hx⟩
    · exact hx (Or.inl rfl)
    · exact hx (Or.inr rfl)
  have hnull : μ (A \ {xm, xp}) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) hcompl
  have hdiff_meas : MeasurableSet ({xm, xp} : Set (EuclideanSpace ℝ (Fin 1))) :=
    (measurableSet_singleton xm).union (measurableSet_singleton xp)
  conv_lhs => rw [hA_split, measure_union hA_disj2 (hA.diff hdiff_meas), hnull, add_zero,
    measure_union hA_disj1 (hA.inter (measurableSet_singleton xp))]
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  · by_cases hx : xm ∈ A
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hx),
        Measure.dirac_apply' _ hA, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    · rw [inter_singleton_eq_empty.mpr hx, measure_empty,
        Measure.dirac_apply' _ hA, Set.indicator_of_notMem hx, mul_zero]
  · by_cases hx : xp ∈ A
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hx),
        Measure.dirac_apply' _ hA, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    · rw [inter_singleton_eq_empty.mpr hx, measure_empty,
        Measure.dirac_apply' _ hA, Set.indicator_of_notMem hx, mul_zero]

private lemma eq_sphericalShell_of_isSphericallySymmetric_compl_sphere_fin_one
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} (hss : IsSphericallySymmetric μ)
    [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 < R)
    (hsphere : μ (sphere (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ = 0) :
    μ = sphericalShell 1 R := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  let xm : EuclideanSpace ℝ (Fin 1) := -(R • e₀)
  let xp : EuclideanSpace ℝ (Fin 1) := R • e₀
  have hdecomp := measure_eq_two_dirac_of_compl_sphere_fin_one hR hsphere
  have hsymm : μ {xm} = μ {xp} := by
    conv_lhs => rw [← hss.map_neg_eq_self,
      Measure.map_apply measurable_neg (measurableSet_singleton xm)]
    have hpre : (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x) ⁻¹' {xm} = {xp} := by
      ext x; simp [xm, xp]
    rw [hpre]
  have huniv : μ {xm} + μ {xp} = 1 := by
    have hu := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 1)) ↦ ν univ) hdecomp
    simpa [measure_univ] using hu.symm
  have hxp : μ {xp} = 1 / 2 := by
    have h2 : (2 : ℝ≥0∞) * μ {xp} = 1 := by
      rw [two_mul]; nth_rewrite 1 [← hsymm]; exact huniv
    exact (ENNReal.eq_div_iff (by norm_num) (by norm_num)).mpr h2
  have hxm : μ {xm} = 1 / 2 := hsymm.trans hxp
  rw [hdecomp, hxm, hxp, ← sphericalShell_one_eq_half_dirac R]

private lemma eq_sphericalShell_half_of_isCentered_compl_sphere_fin_one
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} (hc : IsCentered μ)
    (hsphere : μ (sphere (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))ᶜ = 0) :
    μ = sphericalShell 1 (1 / 2) := by
  have := hc.isProbabilityMeasure
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  let xm : EuclideanSpace ℝ (Fin 1) := -((1 / 2 : ℝ) • e₀)
  let xp : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e₀
  have hdecomp := measure_eq_two_dirac_of_compl_sphere_fin_one (by norm_num : (0 : ℝ) < 1 / 2)
    hsphere
  have huniv : μ {xm} + μ {xp} = 1 := by
    have hu := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 1)) ↦ ν univ) hdecomp
    simpa [xm, xp, e₀, measure_univ] using hu.symm
  have huniv_real : (μ {xm}).toReal + (μ {xp}).toReal = 1 := by
    have hr := congrArg ENNReal.toReal huniv
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hr
    exact hr
  have hint0 : ∫ x, x 0 ∂μ = 0 := by
    have h1 : ∫ x, (EuclideanSpace.proj (0 : Fin 1)) x ∂μ =
        (EuclideanSpace.proj (0 : Fin 1)) (∫ x, x ∂μ) :=
      (EuclideanSpace.proj (0 : Fin 1)).integral_comp_comm hc.integrable_id
    rwa [hc.integral_eq_zero, map_zero] at h1
  have hint_eval : ∫ x, x 0 ∂μ =
      (μ {xm}).toReal * (-(1 / 2 : ℝ)) + (μ {xp}).toReal * (1 / 2 : ℝ) := by
    conv_lhs => rw [hdecomp]
    have hm1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
        (μ {xm} • Measure.dirac xm) :=
      (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)
    have hm2 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
        (μ {xp} • Measure.dirac xp) :=
      (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)
    rw [integral_add_measure hm1 hm2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    simp [xm, xp, e₀]
  have hreal_eq : (μ {xm}).toReal = (μ {xp}).toReal := by linarith
  have hxp_real : (μ {xp}).toReal = 1 / 2 := by linarith
  have hxm_real : (μ {xm}).toReal = 1 / 2 := by linarith
  have hxp : μ {xp} = 1 / 2 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {xp}), hxp_real,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hxm : μ {xm} = 1 / 2 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {xm}), hxm_real,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [hdecomp, hxm, hxp, ← sphericalShell_one_eq_half_dirac (1 / 2)]

/-- Exact 1D spherical shell first-derivative condition (`\eqref{Rab}` for $n = 1$): for
$\alpha > 2$ and $R > 0$, `deriv (radialProfile α 2 (sphericalShell 1 R) e₀) R = 0 ↔ R = 1 / 2`. -/
theorem optimalShellRadius_one_alt {α R : ℝ} (hα : 2 < α) (hR : 0 < R) :
    deriv (radialProfile α 2 (sphericalShell 1 R) (EuclideanSpace.single 0 1)) R = 0 ↔
      R = 1 / 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  rw [deriv_radialProfile_eq hα (isCentered_sphericalShell 1 R)
      (hasCompactSupportMeasure_sphericalShell 1 R) norm_single_zero_one R,
    integral_sphericalShell_one]
  simp only [smul_eq_mul]
  have h1 : ⟪-(R • e₀), e₀⟫ = -R := by
    rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_single_zero_one]
    ring
  have h2 : ⟪R • e₀, e₀⟫ = R := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_single_zero_one]
    ring
  have h3 : ‖R • e₀ - -(R • e₀)‖ = 2 * R := by
    rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), norm_single_zero_one, mul_one]
  rw [h1, h2, h3, sub_self, zero_mul, mul_zero, add_zero]
  have heq : (1 / 2 : ℝ) * ((R - -R) * (2 * R) ^ (α - 2)) - R =
      R * ((2 * R) ^ (α - 2) - 1) := by ring
  rw [heq, mul_eq_zero, or_iff_right hR.ne', sub_eq_zero]
  have h2R_pos : 0 < 2 * R := by positivity
  have hα2_pos : 0 < α - 2 := sub_pos.mpr hα
  constructor
  · intro hpow
    rcases lt_trichotomy (2 * R) 1 with hlt | heq1 | hgt
    · have := Real.rpow_lt_one h2R_pos.le hlt hα2_pos
      linarith
    · linarith
    · exact absurd hpow (ne_of_gt (Real.one_lt_rpow hgt hα2_pos))
  · rintro rfl
    norm_num

/-- In dimension $n = 1$, a probability measure is uniform on the vertices of a unit regular
1-simplex iff it is a translate of `sphericalShell 1 (1 / 2)`. -/
theorem isUnitSimplexUniform_fin_one_iff {μ : Measure (EuclideanSpace ℝ (Fin 1))} :
    IsUnitSimplexUniform μ ↔
      ∃ a : EuclideanSpace ℝ (Fin 1), μ = (sphericalShell 1 (1 / 2)).map (· + a) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  have hhalf_eq : (((1 : ℕ) : ℝ≥0∞) + 1)⁻¹ = 1 / 2 := by
    rw [Nat.cast_one, one_div]; norm_num
  have hmap_eq : ∀ a : EuclideanSpace ℝ (Fin 1),
      (sphericalShell 1 (1 / 2)).map (· + a) =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-((1 / 2 : ℝ) • e₀) + a) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 / 2 : ℝ) • e₀ + a) := fun a ↦ by
    have ha : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x + a) := measurable_add_const a
    rw [sphericalShell_one_eq_half_dirac (1 / 2), Measure.map_add _ _ ha,
      Measure.map_smul _ ha.aemeasurable, Measure.map_smul _ ha.aemeasurable,
      Measure.map_dirac' ha, Measure.map_dirac' ha]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := isUnitSimplexUniform_iff.mp h
    let a : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • (x 0 + x 1)
    have hnorm : |x 0 0 - x 1 0| = 1 := by
      simpa [norm_euclideanSpace_fin_one, PiLp.sub_apply] using hx 0 1 (by decide)
    have hsum : (((1 : ℕ) : ℝ≥0∞) + 1)⁻¹ • ∑ i : Fin 2, Measure.dirac (x i) =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (x 0) + (1 / 2 : ℝ≥0∞) • Measure.dirac (x 1) := by
      rw [Fin.sum_univ_two, hhalf_eq, smul_add]
    refine ⟨a, ?_⟩
    rw [hsum, hmap_eq a]
    rcases (abs_eq zero_le_one).mp hnorm with h1 | hm1
    · have hx0 : x 0 = (1 / 2 : ℝ) • e₀ + a := by
        ext i; fin_cases i; simp [a, e₀]; linarith
      have hx1 : x 1 = -((1 / 2 : ℝ) • e₀) + a := by
        ext i; fin_cases i; simp [a, e₀]; linarith
      rw [hx0, hx1, add_comm]
    · have hx0 : x 0 = -((1 / 2 : ℝ) • e₀) + a := by
        ext i; fin_cases i; simp [a, e₀]; linarith
      have hx1 : x 1 = (1 / 2 : ℝ) • e₀ + a := by
        ext i; fin_cases i; simp [a, e₀]; linarith
      rw [hx0, hx1]
  · rintro ⟨a, rfl⟩
    refine IsUnitSimplexUniform.map_add_const ?_ a
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![-((1 / 2 : ℝ) • e₀), (1 / 2 : ℝ) • e₀]
    refine isUnitSimplexUniform_iff.mpr ⟨x, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · rw [norm_euclideanSpace_fin_one]
        simp [x, e₀]; norm_num
      · rw [norm_euclideanSpace_fin_one]
        simp [x, e₀]; norm_num
      · exact absurd rfl hij
    · rw [Fin.sum_univ_two, hhalf_eq, smul_add, sphericalShell_one_eq_half_dirac (1 / 2)]
      simp [x, e₀]

end OneDimGeometry

/-! ### Section 2: Uniqueness of $d_\infty$-local minimizers on $\mathcal{P}_c^{ss}(\mathbb{R})$ -/

section OneDimLocalMinimizers

private lemma not_isLocalMin_of_deriv_eq_zero_of_iteratedDeriv_two_neg {f : ℝ → ℝ}
    (hcd : ContDiff ℝ 2 f) (hf0 : deriv f 0 = 0) (hf0'' : iteratedDeriv 2 f 0 < 0) :
    ¬ IsLocalMin f 0 := by
  have hf_diff : ∀ x : ℝ, HasDerivAt f (deriv f x) x := fun x ↦
    (hcd.differentiable (by decide)).differentiableAt.hasDerivAt
  have hf'_diff : ∀ x : ℝ, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := fun x ↦ by
    have hd1 : HasDerivAt (iteratedDeriv 1 f) (deriv (iteratedDeriv 1 f) x) x :=
      ((contDiff_nat_iff_iteratedDeriv.mp hcd).2 1 (by decide) x).hasDerivAt
    rwa [← iteratedDeriv_succ, iteratedDeriv_one] at hd1
  have hf''_cont : Continuous (iteratedDeriv 2 f) :=
    (contDiff_nat_iff_iteratedDeriv.mp hcd).1 2 le_rfl
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp hf''_cont.continuousAt (-(iteratedDeriv 2 f 0) / 2) (by linarith)
  intro hloc
  rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem] at hloc
  obtain ⟨U, hU, hle⟩ := hloc
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hU
  let r : ℝ := min (δ / 2) (ε / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hε_pos)
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hr_lt_ε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε_pos)
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope f (deriv f)
    hr_pos (fun x _ ↦ (hf_diff x).continuousAt.continuousWithinAt) (fun x _ ↦ hf_diff x)
  obtain ⟨d, hd_mem, hd_slope⟩ := exists_hasDerivAt_eq_slope (deriv f) (iteratedDeriv 2 f)
    hc_mem.1 (fun x _ ↦ (hf'_diff x).continuousAt.continuousWithinAt) (fun x _ ↦ hf'_diff x)
  have hd_neg : iteratedDeriv 2 f d < 0 := by
    have hd_dist : dist d 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hd_mem.1]
      exact hd_mem.2.trans (hc_mem.2.trans hr_lt_δ)
    have hsub := hδ_ball hd_dist
    rw [Real.dist_eq, abs_lt] at hsub
    linarith
  have hfc_neg : deriv f c < 0 := by
    have h1 : deriv f c = iteratedDeriv 2 f d * c := by
      rw [hf0, sub_zero, sub_zero] at hd_slope
      exact (div_eq_iff hc_mem.1.ne').mp hd_slope.symm
    rw [h1]
    exact mul_neg_of_neg_of_pos hd_neg hc_mem.1
  have hfr_lt : f r < f 0 := by
    have h1 : f r - f 0 = deriv f c * r := by
      rw [sub_zero] at hc_slope
      exact (div_eq_iff hr_pos.ne').mp hc_slope.symm
    linarith [mul_neg_of_neg_of_pos hfc_neg hr_pos]
  have hmemU : r ∈ U := by
    apply hε_ball
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact hr_lt_ε
  linarith [hle r hmemU]

private lemma iteratedDeriv_two_radialProfile_dirac_zero {α : ℝ} (hα : 2 < α)
    {e : EuclideanSpace ℝ (Fin 1)} (he : ‖e‖ = 1) :
    iteratedDeriv 2 (radialProfile α 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) e) 0 =
      -1 := by
  rw [iteratedDeriv_two_radialProfile_eq hα (hasCompactSupportMeasure_dirac 0) he 0]
  simp [Real.zero_rpow (by linarith : α - 2 ≠ 0)]

private lemma isWInftyLocalMinimizer_ss_fin_one_mp {α : ℝ} (hα : 3 < α)
    {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hmin : IsWInftyLocalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν} μ) :
    μ = sphericalShell 1 (1 / 2) := by
  have hss : IsSphericallySymmetric μ := hmin.mem.1
  have hc : HasCompactSupportMeasure μ := hmin.mem.2
  have := hc.isProbabilityMeasure
  have hmain : InMainRange 1 α 2 := inMainRange_iff.mpr ⟨rfl, Or.inr ⟨rfl, hα⟩⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  let f : ℝ → ℝ := radialProfile α 2 μ e₀
  have hcd2 : ContDiff ℝ 2 f :=
    contDiff_two_radialProfile_of_hasCompactSupportMeasure rfl hmain.two_lt_alpha hc
      norm_single_zero_one
  have hf0' : deriv f 0 = 0 := deriv_radialProfile_zero_at_zero hmain hss hc norm_single_zero_one
  have hderiv_support : ∀ x ∈ μ.support, deriv f (x 0) = 0 := fun x hx ↦ by
    have hfd : fderiv ℝ (potentialConv (interactionKernel (n := 1) α 2) μ) x = 0 :=
      hmin.fderiv_potentialConv_eq_zero_of_isSphericallySymmetric
        (by norm_num) (by linarith) x hx
    have hdiff_V : DifferentiableAt ℝ (potentialConv (interactionKernel (n := 1) α 2) μ) x :=
      differentiable_potentialConv_interactionKernel (by norm_num) (by linarith)
        (hc.integrable_norm_rpow (by linarith)) x
    have hx_eq : (x 0) • e₀ = x := by ext i; fin_cases i; simp [e₀]
    have hline : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ (x 0) :=
      ((hasDerivAt_id (x 0)).smul_const e₀).congr_deriv (one_smul ℝ e₀)
    have hcomp : HasDerivAt f ((fderiv ℝ (potentialConv (interactionKernel (n := 1) α 2) μ) x) e₀)
        (x 0) := by
      have hV := hdiff_V.hasFDerivAt
      nth_rewrite 2 [← hx_eq] at hV
      dsimp only [f]
      rw [radialProfile_def]
      exact hV.comp_hasDerivAt (x 0) hline
    rw [hcomp.deriv, hfd, zero_apply]
  have hf0'' : iteratedDeriv 2 f 0 < 0 := by
    by_contra hge
    rw [not_lt] at hge
    have hsc := strictConvexOn_univ_radialProfile_of_deriv2_nonneg hmain hss hc
      norm_single_zero_one hge
    have hmono := hsc.strictMonoOn_deriv fun x _ ↦
      (hcd2.differentiable (by decide)).differentiableAt
    have hsupp0 : μ.support ⊆ {(0 : EuclideanSpace ℝ (Fin 1))} := fun x hx ↦ by
      have hdx := hderiv_support x hx
      have hx0 : x 0 = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hmono (mem_univ _) (mem_univ _) hlt).ne (hdx.trans hf0'.symm)
        · exact (hmono (mem_univ _) (mem_univ _) hgt).ne (hf0'.trans hdx.symm)
      ext i; fin_cases i; exact hx0
    have hcompl0 : μ ({(0 : EuclideanSpace ℝ (Fin 1))})ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsupp0) hc.measure_compl_support
    have hμ_dirac : μ = Measure.dirac 0 := by
      ext A hA
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ A
      · have hsub : Aᶜ ⊆ ({(0 : EuclideanSpace ℝ (Fin 1))})ᶜ := fun x hx hmem ↦
          hx (mem_singleton_iff.mp hmem ▸ h0)
        have hAc : μ Aᶜ = 0 := measure_mono_null hsub hcompl0
        have huniv := measure_add_measure_compl (μ := μ) hA
        rw [hAc, add_zero, measure_univ] at huniv
        rw [huniv, Measure.dirac_apply' _ hA, Set.indicator_of_mem h0, Pi.one_apply]
      · have hsub : A ⊆ ({(0 : EuclideanSpace ℝ (Fin 1))})ᶜ := fun x hx hmem ↦
          h0 (mem_singleton_iff.mp hmem ▸ hx)
        have hA0 : μ A = 0 := measure_mono_null hsub hcompl0
        rw [hA0, Measure.dirac_apply' _ hA, Set.indicator_of_notMem h0]
    have hneg1 : iteratedDeriv 2 f 0 = -1 := by
      dsimp only [f]
      rw [hμ_dirac]
      exact iteratedDeriv_two_radialProfile_dirac_zero hmain.two_lt_alpha norm_single_zero_one
    linarith
  have hzero_not_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∉ μ.support := by
    intro h0_mem
    have hloc_V := hmin.isLocalMin_potentialConv_of_isSphericallySymmetric
      (by norm_num) (by linarith) 0 h0_mem
    have hloc_f : IsLocalMin f 0 := by
      have hcont : Tendsto (fun t : ℝ ↦ t • e₀) (𝓝 0) (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
        have hc0 : Continuous (fun t : ℝ ↦ t • e₀) := continuous_id.smul continuous_const
        simpa only [zero_smul] using hc0.tendsto 0
      rw [IsLocalMin, IsMinFilter] at hloc_V ⊢
      have hev := hcont.eventually hloc_V
      filter_upwards [hev] with t ht
      simpa [f, radialProfile_apply, zero_smul] using ht
    exact not_isLocalMin_of_deriv_eq_zero_of_iteratedDeriv_two_neg hcd2 hf0' hf0'' hloc_f
  obtain ⟨R, ⟨hR_pos, hR_deriv⟩, hR_uniq⟩ :=
    exists_unique_pos_deriv_radialProfile_eq_zero_of_deriv2_neg hmain hss hc
      norm_single_zero_one hf0''
  have hderiv_neg : ∀ t : ℝ, deriv f (-t) = -deriv f t := fun t ↦ by
    have hd : HasDerivAt f (deriv f (-t)) (-t) :=
      (hcd2.differentiable (by decide)).differentiableAt.hasDerivAt
    have hd_comp : HasDerivAt (fun s ↦ f (-s)) (-deriv f (-t)) t :=
      (hd.comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have heven : (fun s ↦ f (-s)) = f := funext fun s ↦ radialProfile_neg α 2 hss e₀ s
    rw [heven] at hd_comp
    have hdt : HasDerivAt f (deriv f t) t :=
      (hcd2.differentiable (by decide)).differentiableAt.hasDerivAt
    linarith [hd_comp.unique hdt]
  have hsphere : μ (sphere (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ = 0 := by
    refine measure_mono_null (compl_subset_compl.mpr ?_) hc.measure_compl_support
    intro x hx
    have hx_ne : x ≠ 0 := fun h0 ↦ hzero_not_mem (h0 ▸ hx)
    have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hx_ne (by ext i; fin_cases i; exact h0)
    have hdx_abs : deriv f |x 0| = 0 := by
      rcases le_total 0 (x 0) with hle | hle
      · rw [abs_of_nonneg hle]; exact hderiv_support x hx
      · rw [abs_of_nonpos hle, hderiv_neg, hderiv_support x hx, neg_zero]
    have hnorm_eq : |x 0| = R := hR_uniq |x 0| ⟨abs_pos.mpr hx0_ne, hdx_abs⟩
    rw [mem_sphere_zero_iff_norm, norm_euclideanSpace_fin_one, hnorm_eq]
  have hμ_shell : μ = sphericalShell 1 R :=
    eq_sphericalShell_of_isSphericallySymmetric_compl_sphere_fin_one hss hR_pos hsphere
  have hR_half : R = 1 / 2 := by
    rw [← optimalShellRadius_one_alt hmain.two_lt_alpha hR_pos]
    simpa [f, hμ_shell, e₀] using hR_deriv
  rw [hμ_shell, hR_half]

end OneDimLocalMinimizers

/-! ### Section 3: Global minimizers on $\mathcal{P}_0(\mathbb{R})$ and $\mathcal{P}(\mathbb{R})$
for $\alpha \ge 3$ -/

section OneDimGlobalMinimizers

private lemma eq_zero_of_isCentered_map_add {n : ℕ}
    {σ : Measure (EuclideanSpace ℝ (Fin n))} (hcσ : IsCentered σ)
    {a : EuclideanSpace ℝ (Fin n)} (hcμ : IsCentered (σ.map (· + a))) : a = 0 := by
  have := hcσ.isProbabilityMeasure
  have h0 := hcμ.integral_eq_zero
  rw [integral_map (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x)
      (measurable_add_const a).aemeasurable aestronglyMeasurable_id,
    integral_add (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x) hcσ.integrable_id
      (integrable_const a),
    hcσ.integral_eq_zero, integral_const, probReal_univ, one_smul, zero_add] at h0
  exact h0

private lemma isCentered_map_sub_of_interactionEnergy_lt_top {n : ℕ} {α : ℝ} (hα : 2 < α)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    (hlt : interactionEnergy (interactionKernel α 2) ν < ⊤) :
    let m : EuclideanSpace ℝ (Fin n) := ∫ y, y ∂ν
    IsCentered (ν.map (· - m)) ∧
      interactionEnergy (interactionKernel α 2) (ν.map (· - m)) =
        interactionEnergy (interactionKernel α 2) ν := by
  intro m
  have hα_int := integrable_norm_rpow_of_interactionEnergy_lt_top
    (by norm_num : (0 : ℝ) < 2) hα hlt
  have h1_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) ν := by
    simpa only [Real.rpow_one] using
      integrable_norm_rpow_of_le zero_le_one (by linarith : (1 : ℝ) ≤ α) hα_int
  have hid_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) ν :=
    (integrable_norm_iff aestronglyMeasurable_id).mp h1_int
  have hm_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x - m) :=
    continuous_id.sub continuous_const
  refine ⟨isCentered_iff.mpr ⟨isProbabilityMeasure_map_of_measurable hm_cont.measurable, ?_, ?_⟩,
    interactionEnergy_map_sub_right (measurable_interactionKernel α 2) ν m⟩
  · rw [integrable_map_measure continuous_norm.aestronglyMeasurable
      hm_cont.measurable.aemeasurable]
    refine (h1_int.add (integrable_const ‖m‖)).mono'
      (continuous_norm.comp hm_cont).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le x m
  · rw [integral_map (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x)
      hm_cont.measurable.aemeasurable aestronglyMeasurable_id,
      integral_sub hid_int (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]

private lemma isGlobalMinimizer_prob_sphericalShell_half_of_Ioo_three_four {α : ℝ}
    (hα3 : 3 < α) (hα4 : α < 4) :
    IsGlobalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsProbabilityMeasure ν} (sphericalShell 1 (1 / 2)) := by
  obtain ⟨μ₀, hmin₀, hc₀, hsupp₀, -, -⟩ :=
    exists_centered_isGlobalMinimizer_interactionKernel (n := 1) (α := α) (β := 2)
      (by norm_num) (by linarith)
  have := hc₀.isProbabilityMeasure
  let negIso := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 1))
  let μ₀_neg : Measure (EuclideanSpace ℝ (Fin 1)) := μ₀.map negIso
  have hc_neg : IsCentered μ₀_neg := hc₀.map_linearIsometryEquiv negIso
  have hmin_neg : IsGlobalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsProbabilityMeasure ν} μ₀_neg := by
    rw [isGlobalMinimizer_iff]
    refine ⟨hc_neg.isProbabilityMeasure, fun ν hν ↦ ?_⟩
    rw [interactionEnergy_interactionKernel_map_linearIsometryEquiv α 2 negIso μ₀]
    exact hmin₀.le hν
  obtain ⟨a, ha⟩ := exists_eq_map_add_of_isGlobalMinimizer_prob_interactionKernel
    (by linarith) hα4.le (by norm_num) le_rfl
    (by simp [Prod.ext_iff, hα4.ne]) (by simp [Prod.ext_iff]; linarith) hmin₀ hmin_neg
  have ha0 : a = 0 := eq_zero_of_isCentered_map_add hc₀ (ha ▸ hc_neg)
  subst ha0
  have hneg_eq : μ₀.map (fun x ↦ -x) = μ₀ := by
    have h1 : (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x) = ⇑negIso := rfl
    have h2 : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x + 0) = id := by ext x; simp
    rw [h1]
    change μ₀_neg = μ₀
    rw [ha, h2, Measure.map_id]
  have hss₀ : IsSphericallySymmetric μ₀ := isSphericallySymmetric_of_map_neg_fin_one hneg_eq
  have hloc₀ : IsWInftyLocalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν} μ₀ :=
    (hmin₀.mono (S' := {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν})
      (fun _ h ↦ h.2.isProbabilityMeasure) ⟨hss₀, hsupp₀⟩).isWInftyLocalMinimizer
  rwa [← isWInftyLocalMinimizer_ss_fin_one_mp hα3 hloc₀]

private lemma tendsto_integral_interactionKernel_seq_three
    {ρ : Measure (EuclideanSpace ℝ (Fin 1))} (hρ : HasCompactSupportMeasure ρ) :
    Tendsto (fun k : ℕ ↦
        ∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
          interactionKernel (n := 1) (3 + 1 / ((k : ℝ) + 2)) 2 (z.1 - z.2) ∂(ρ.prod ρ))
      atTop
      (𝓝 (∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        interactionKernel (n := 1) 3 2 (z.1 - z.2) ∂(ρ.prod ρ))) := by
  have := hρ.isProbabilityMeasure
  obtain ⟨R, hR, hsupp⟩ := hρ.exists_support_subset_closedBall
  let αseq : ℕ → ℝ := fun k ↦ 3 + 1 / ((k : ℝ) + 2)
  have hα_lim : Tendsto αseq atTop (𝓝 3) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [αseq] using tendsto_const_nhds.add h0
  let B : ℝ := max 1 (2 * R)
  have hB1 : 1 ≤ B := le_max_left _ _
  let M : ℝ := B ^ 4 / 3 + (2 * R) ^ 2 / 2
  have hae_prod : ∀ᵐ z ∂(ρ.prod ρ), z ∈ ρ.support ×ˢ ρ.support :=
    (Measure.ae_prod_iff_ae_ae
      (Measure.isClosed_support.measurableSet.prod Measure.isClosed_support.measurableSet)).mpr
      (hρ.ae_mem_support.mono fun x hx ↦ hρ.ae_mem_support.mono fun y hy ↦ ⟨hx, hy⟩)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun k ↦ ((continuous_interactionKernel (by positivity) zero_le_two).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
    (integrable_const M)
    (fun k ↦ hae_prod.mono fun z ⟨hz1, hz2⟩ ↦ ?_)
    (.of_forall fun z ↦ ?_)
  · have hnorm_le : ‖z.1 - z.2‖ ≤ 2 * R := by
      calc ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (mem_closedBall_zero_iff.mp (hsupp hz1))
            (mem_closedBall_zero_iff.mp (hsupp hz2))
        _ = 2 * R := by ring
    have hα3 : 3 < αseq k := by
      dsimp [αseq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    have hα4 : αseq k ≤ 4 := by
      dsimp [αseq]
      have hk : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
      linarith
    have hpow_a : ‖z.1 - z.2‖ ^ αseq k ≤ B ^ 4 := by
      calc ‖z.1 - z.2‖ ^ αseq k ≤ B ^ αseq k :=
            Real.rpow_le_rpow (norm_nonneg _) (hnorm_le.trans (le_max_right _ _)) (by linarith)
        _ ≤ B ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 hα4
        _ = B ^ 4 := by norm_cast
    have hpow_2 : ‖z.1 - z.2‖ ^ (2 : ℝ) ≤ (2 * R) ^ 2 := by
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [Real.norm_eq_abs, interactionKernel_apply, powerKernel_apply, powerKernel_apply]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by linarith)),
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) zero_le_two)]
    exact add_le_add (div_le_div₀ (by positivity) hpow_a (by norm_num) hα3.le)
      (div_le_div_of_nonneg_right hpow_2 zero_le_two)
  · have hcont : ContinuousAt (fun α : ℝ ↦ interactionKernel (n := 1) α 2 (z.1 - z.2)) 3 := by
      simp_rw [interactionKernel_apply, powerKernel_apply]
      exact ((Real.continuousAt_const_rpow' (a := ‖z.1 - z.2‖) (b := 3) (by norm_num)).div
        continuousAt_id (by norm_num)).sub continuousAt_const
    exact hcont.tendsto.comp hα_lim

private lemma isGlobalMinimizer_prob_sphericalShell_half_three_two :
    IsGlobalMinimizer (interactionKernel (n := 1) 3 2)
      {ν | IsProbabilityMeasure ν} (sphericalShell 1 (1 / 2)) := by
  let σ : Measure (EuclideanSpace ℝ (Fin 1)) := sphericalShell 1 (1 / 2)
  have hσ_supp : HasCompactSupportMeasure σ := hasCompactSupportMeasure_sphericalShell 1 (1 / 2)
  obtain ⟨μ₀, hmin₀, -, hsupp₀, -, -⟩ :=
    exists_centered_isGlobalMinimizer_interactionKernel (n := 1) (α := 3) (β := 2)
      (by norm_num) (by norm_num)
  have hμ₀_prob := hsupp₀.isProbabilityMeasure
  let αseq : ℕ → ℝ := fun k ↦ 3 + 1 / ((k : ℝ) + 2)
  have hseq_le : ∀ k : ℕ,
      ∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        interactionKernel (n := 1) (αseq k) 2 (z.1 - z.2) ∂(σ.prod σ) ≤
      ∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        interactionKernel (n := 1) (αseq k) 2 (z.1 - z.2) ∂(μ₀.prod μ₀) := fun k ↦ by
    have hα3 : 3 < αseq k := by
      dsimp [αseq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    have hα4 : αseq k < 4 := by
      dsimp [αseq]
      have hk : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
      linarith
    have hmin_k := isGlobalMinimizer_prob_sphericalShell_half_of_Ioo_three_four hα3 hα4
    have hint_σ := integrable_continuous_prod hσ_supp hσ_supp
      ((continuous_interactionKernel (α := αseq k) (by linarith) zero_le_two).comp
        (continuous_fst.sub continuous_snd))
    have hint_μ := integrable_continuous_prod hsupp₀ hsupp₀
      ((continuous_interactionKernel (α := αseq k) (by linarith) zero_le_two).comp
        (continuous_fst.sub continuous_snd))
    have hle := hmin_k.le hμ₀_prob
    rw [interactionEnergy_of_integrable hint_σ, interactionEnergy_of_integrable hint_μ,
      EReal.coe_le_coe_iff] at hle
    linarith
  have hlim_le := le_of_tendsto_of_tendsto' (tendsto_integral_interactionKernel_seq_three hσ_supp)
    (tendsto_integral_interactionKernel_seq_three hsupp₀) hseq_le
  have hint_σ3 := integrable_continuous_prod hσ_supp hσ_supp
    ((continuous_interactionKernel (α := 3) (by norm_num) zero_le_two).comp
      (continuous_fst.sub continuous_snd))
  have hint_μ3 := integrable_continuous_prod hsupp₀ hsupp₀
    ((continuous_interactionKernel (α := 3) (by norm_num) zero_le_two).comp
      (continuous_fst.sub continuous_snd))
  have hE_le : interactionEnergy (interactionKernel (n := 1) 3 2) σ ≤
      interactionEnergy (interactionKernel (n := 1) 3 2) μ₀ := by
    rw [interactionEnergy_of_integrable hint_σ3, interactionEnergy_of_integrable hint_μ3,
      EReal.coe_le_coe_iff]
    linarith
  exact isGlobalMinimizer_iff.mpr ⟨isProbabilityMeasure_sphericalShell 1 (1 / 2),
    fun ν hν ↦ hE_le.trans (hmin₀.le hν)⟩

/-- Classification of centered global minimizers in dimension $n = 1$ for $\beta = 2$ and all
$\alpha \ge 3$: `sphericalShell 1 (1 / 2)` is the unique centered global minimizer. -/
theorem isGlobalMinimizer_centered_fin_one_iff_eq_sphericalShell_half {α : ℝ} (hα : 3 ≤ α)
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} :
    IsGlobalMinimizer (interactionKernel (n := 1) α 2) {ν | IsCentered ν} μ ↔
      μ = sphericalShell 1 (1 / 2) := by
  have h_of_Ico : 3 ≤ α → α < 4 →
      (IsGlobalMinimizer (interactionKernel (n := 1) α 2) {ν | IsCentered ν} μ ↔
        μ = sphericalShell 1 (1 / 2)) := fun h3 h4 ↦ by
    have hprob_σ : IsGlobalMinimizer (interactionKernel (n := 1) α 2)
        {ν | IsProbabilityMeasure ν} (sphericalShell 1 (1 / 2)) := by
      rcases h3.eq_or_lt with rfl | h3lt
      · exact isGlobalMinimizer_prob_sphericalShell_half_three_two
      · exact isGlobalMinimizer_prob_sphericalShell_half_of_Ioo_three_four h3lt h4
    constructor
    · intro hmin
      have hc : IsCentered μ := hmin.mem
      have hprob_μ : IsGlobalMinimizer (interactionKernel (n := 1) α 2)
          {ν | IsProbabilityMeasure ν} μ :=
        isGlobalMinimizer_iff.mpr ⟨hc.isProbabilityMeasure, fun ν hν ↦
          (hmin.le (isCentered_sphericalShell 1 (1 / 2))).trans (hprob_σ.le hν)⟩
      obtain ⟨a, ha⟩ := exists_eq_map_add_of_isGlobalMinimizer_prob_interactionKernel
        (by linarith) h4.le (by norm_num) le_rfl
        (by simp [Prod.ext_iff, h4.ne]) (by simp [Prod.ext_iff]; linarith) hprob_σ hprob_μ
      have ha0 : a = 0 := eq_zero_of_isCentered_map_add (isCentered_sphericalShell 1 (1 / 2))
        (ha ▸ hc)
      simpa [ha0] using ha
    · rintro rfl
      exact hprob_σ.mono (S' := {ν | IsCentered ν}) (fun _ hc ↦ hc.isProbabilityMeasure)
        (isCentered_sphericalShell 1 (1 / 2))
  rcases lt_trichotomy α 4 with hlt4 | rfl | hgt4
  · exact h_of_Ico hα hlt4
  · have hsqrt : √(((1 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 2)) = 1 / 2 := by
      rw [Nat.cast_one, show (1 : ℝ) / (2 * 1 + 2) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    constructor
    · intro hmin
      have hc : IsCentered μ := hmin.mem
      have hsphere := ((isGlobalMinimizer_centered_four_two_iff hc).mp hmin).1
      rw [hsqrt] at hsphere
      exact eq_sphericalShell_half_of_isCentered_compl_sphere_fin_one hc hsphere
    · rintro rfl
      have hshell := (exists_centeredUnitSimplex_and_sphericalShell_four_two_min 1).2.1
      rwa [hsqrt] at hshell
  · rw [isGlobalMinimizer_centered_gt_four_two_iff_isUnitSimplexUniform hgt4,
      isUnitSimplexUniform_fin_one_iff]
    constructor
    · rintro ⟨⟨a, rfl⟩, hc⟩
      have ha0 : a = 0 := eq_zero_of_isCentered_map_add (isCentered_sphericalShell 1 (1 / 2)) hc
      simp [ha0]
    · rintro rfl
      exact ⟨⟨0, by simp⟩, isCentered_sphericalShell 1 (1 / 2)⟩

/-- Classification of probability global minimizers in dimension $n = 1$ for $\beta = 2$ and all
$\alpha \ge 3$: $\mu \in \mathcal{P}(\mathbb{R})$ minimizes $\mathcal{E}_{W_{\alpha,2}}$ iff
$\mu$ is a translate of `sphericalShell 1 (1 / 2)`. -/
theorem isGlobalMinimizer_prob_fin_one_iff_exists_translate_sphericalShell_half {α : ℝ}
    (hα : 3 ≤ α) {μ : Measure (EuclideanSpace ℝ (Fin 1))} :
    IsGlobalMinimizer (interactionKernel (n := 1) α 2) {ν | IsProbabilityMeasure ν} μ ↔
      ∃ a : EuclideanSpace ℝ (Fin 1), μ = (sphericalShell 1 (1 / 2)).map (· + a) := by
  have hα2 : 2 < α := by linarith
  constructor
  · intro hmin
    have : IsProbabilityMeasure μ := hmin.mem
    have hsupp := hmin.hasCompactSupportMeasure (by norm_num) hα2
    let m : EuclideanSpace ℝ (Fin 1) := ∫ y, y ∂μ
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 1)) := μ.map (· - m)
    have hμ₀_c : IsCentered μ₀ := hsupp.isCentered_map_sub_integral
    have hmin₀ : IsGlobalMinimizer (interactionKernel (n := 1) α 2) {ν | IsCentered ν} μ₀ := by
      refine isGlobalMinimizer_iff.mpr ⟨hμ₀_c, fun ν hν ↦ ?_⟩
      rw [interactionEnergy_map_sub_right (measurable_interactionKernel α 2) μ m]
      exact hmin.le hν.isProbabilityMeasure
    have hμ₀_eq : μ₀ = sphericalShell 1 (1 / 2) :=
      (isGlobalMinimizer_centered_fin_one_iff_eq_sphericalShell_half hα).mp hmin₀
    refine ⟨m, ?_⟩
    have hmap_back : μ₀.map (· + m) = μ := by
      dsimp only [μ₀]
      rw [Measure.map_map (measurable_add_const m) (measurable_sub_const m)]
      have hid : ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x + m) ∘ fun x ↦ x - m) = id := by
        ext x; simp [Function.comp_apply]
      rw [hid, Measure.map_id]
    rw [← hmap_back, hμ₀_eq]
  · rintro ⟨a, rfl⟩
    have := isProbabilityMeasure_sphericalShell 1 (1 / 2)
    have hprob : IsProbabilityMeasure ((sphericalShell 1 (1 / 2)).map (· + a)) :=
      isProbabilityMeasure_map_of_measurable (measurable_add_const a)
    have hσ_min : IsGlobalMinimizer (interactionKernel (n := 1) α 2)
        {ν | IsCentered ν} (sphericalShell 1 (1 / 2)) :=
      (isGlobalMinimizer_centered_fin_one_iff_eq_sphericalShell_half hα).mpr rfl
    refine isGlobalMinimizer_iff.mpr ⟨hprob, fun ν hν ↦ ?_⟩
    have : IsProbabilityMeasure ν := hν
    rw [interactionEnergy_map_add_right (measurable_interactionKernel α 2)
      (sphericalShell 1 (1 / 2)) a]
    by_cases htop : interactionEnergy (interactionKernel (n := 1) α 2) ν = ⊤
    · rw [htop]; exact le_top
    · have hlt : interactionEnergy (interactionKernel (n := 1) α 2) ν < ⊤ :=
        lt_top_iff_ne_top.mpr htop
      obtain ⟨hν₀_c, hE_eq⟩ := isCentered_map_sub_of_interactionEnergy_lt_top hα2 hlt
      exact (hσ_min.le hν₀_c).trans_eq hE_eq

/-- Endpoint classification at $(\alpha, \beta, n) = (3, 2, 1)$: $\mathcal{E}_{W_{3,2}}$ is
uniquely minimized on $\mathcal{P}(\mathbb{R})$ by `sphericalShell 1 (1 / 2)` and its
translates. -/
theorem isGlobalMinimizer_prob_three_two_fin_one_iff_exists_translate_sphericalShell_half
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} :
    IsGlobalMinimizer (interactionKernel (n := 1) 3 2) {ν | IsProbabilityMeasure ν} μ ↔
      ∃ a : EuclideanSpace ℝ (Fin 1), μ = (sphericalShell 1 (1 / 2)).map (· + a) :=
  isGlobalMinimizer_prob_fin_one_iff_exists_translate_sphericalShell_half le_rfl

end OneDimGlobalMinimizers

/-! ### Section 4: Strict $d_\infty$-local minimality and threshold unification for $\alpha > 2$ -/

section Unification

private lemma isStrictWInftyLocalMinimizer_of_unique_global {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hmin : IsGlobalMinimizer W S μ)
    (huniq : ∀ ν, IsGlobalMinimizer W S ν → ν = μ) :
    IsStrictWInftyLocalMinimizer W S μ := by
  refine isStrictWInftyLocalMinimizer_iff.mpr ⟨hmin.mem, 1, zero_lt_one, fun ν hν hne _ ↦ ?_⟩
  refine lt_of_le_of_ne (hmin.le hν) fun heq ↦ hne (huniq ν ?_)
  exact isGlobalMinimizer_iff.mpr ⟨hν, fun ρ hρ ↦ heq ▸ hmin.le hρ⟩

/-- For $n = 1$, $\beta = 2$, and all $\alpha > 3$, `sphericalShell 1 (1 / 2)` is the unique
$d_\infty$-local minimizer on $\mathcal{P}_c^{ss}(\mathbb{R})$. -/
theorem isWInftyLocalMinimizer_ss_fin_one_iff {α : ℝ} (hα : 3 < α)
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} :
    IsWInftyLocalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν} μ ↔
      μ = sphericalShell 1 (1 / 2) := by
  refine ⟨isWInftyLocalMinimizer_ss_fin_one_mp hα, ?_⟩
  rintro rfl
  have hglobal : IsGlobalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsCentered ν} (sphericalShell 1 (1 / 2)) :=
    (isGlobalMinimizer_centered_fin_one_iff_eq_sphericalShell_half hα.le).mpr rfl
  exact (hglobal.mono (S' := {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν})
    (fun _ h ↦ h.1.isCentered_of_hasCompactSupportMeasure h.2)
    ⟨isSphericallySymmetric_sphericalShell 1 (1 / 2),
      hasCompactSupportMeasure_sphericalShell 1 (1 / 2)⟩).isWInftyLocalMinimizer

/-- For $(n, \beta) = (1, 2)$ and all $\alpha \ge 3$, `sphericalShell 1 (1 / 2)` is a strict
$d_\infty$-local minimizer on $\mathcal{P}_0(\mathbb{R})$. -/
theorem isStrictWInftyLocalMinimizer_centered_sphericalShell_half_of_three_le {α : ℝ}
    (hα : 3 ≤ α) :
    IsStrictWInftyLocalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsCentered ν} (sphericalShell 1 (1 / 2)) :=
  isStrictWInftyLocalMinimizer_of_unique_global
    ((isGlobalMinimizer_centered_fin_one_iff_eq_sphericalShell_half hα).mpr rfl)
    fun _ hν ↦ (isGlobalMinimizer_centered_fin_one_iff_eq_sphericalShell_half hα).mp hν

/-- For $(n, \beta) = (1, 2)$ and all $\alpha \ge 3$, `sphericalShell 1 (1 / 2)` is a strict
$d_\infty$-local minimizer on $\mathcal{P}_c^{ss}(\mathbb{R})$. -/
theorem isStrictWInftyLocalMinimizer_ss_sphericalShell_half_of_three_le {α : ℝ}
    (hα : 3 ≤ α) :
    IsStrictWInftyLocalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν} (sphericalShell 1 (1 / 2)) :=
  (isStrictWInftyLocalMinimizer_centered_sphericalShell_half_of_three_le hα).mono
    (S' := {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν})
    (fun _ h ↦ h.1.isCentered_of_hasCompactSupportMeasure h.2)
    ⟨isSphericallySymmetric_sphericalShell 1 (1 / 2),
      hasCompactSupportMeasure_sphericalShell 1 (1 / 2)⟩

/-- Threshold unification on $\mathcal{P}_0(\mathbb{R})$ for $(n, \beta) = (1, 2)$ and
$\alpha > 2$: `sphericalShell 1 (1 / 2)` is a global minimizer iff $\alpha \ge 3$. -/
theorem isGlobalMinimizer_centered_sphericalShell_half_iff_three_le {α : ℝ} (hα : 2 < α) :
    IsGlobalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsCentered ν} (sphericalShell 1 (1 / 2)) ↔ 3 ≤ α := by
  refine ⟨fun hmin ↦ ?_, fun h3 ↦
    (isGlobalMinimizer_centered_fin_one_iff_eq_sphericalShell_half h3).mpr rfl⟩
  by_contra hlt
  exact not_isGlobalMinimizer_centered_sphericalShell_half_of_Ioo_two_three hα (lt_of_not_ge hlt)
    hmin

/-- Threshold unification on $\mathcal{P}(\mathbb{R})$ for $(n, \beta) = (1, 2)$ and
$\alpha > 2$: `sphericalShell 1 (1 / 2)` is a global minimizer iff $\alpha \ge 3$. -/
theorem isGlobalMinimizer_prob_sphericalShell_half_iff_three_le {α : ℝ} (hα : 2 < α) :
    IsGlobalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsProbabilityMeasure ν} (sphericalShell 1 (1 / 2)) ↔ 3 ≤ α := by
  refine ⟨fun hmin ↦ ?_, fun h3 ↦
    (isGlobalMinimizer_prob_fin_one_iff_exists_translate_sphericalShell_half h3).mpr
      ⟨0, by simp⟩⟩
  by_contra hlt
  exact not_isGlobalMinimizer_sphericalShell_half_of_Ioo_two_three hα (lt_of_not_ge hlt) hmin

/-- Threshold unification for $d_\infty$-local minimality on $\mathcal{P}_0(\mathbb{R})$ when
$(n, \beta) = (1, 2)$ and $\alpha > 2$: `sphericalShell 1 (1 / 2)` is a $d_\infty$-local
minimizer iff $\alpha \ge 3$. -/
theorem isWInftyLocalMinimizer_centered_sphericalShell_half_iff_three_le {α : ℝ} (hα : 2 < α) :
    IsWInftyLocalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsCentered ν} (sphericalShell 1 (1 / 2)) ↔ 3 ≤ α := by
  refine ⟨fun hmin ↦ ?_, fun h3 ↦
    (isStrictWInftyLocalMinimizer_centered_sphericalShell_half_of_three_le
      h3).isWInftyLocalMinimizer⟩
  by_contra hlt
  exact not_isWInftyLocalMinimizer_centered_sphericalShell_half_of_Ioo_two_three hα
    (lt_of_not_ge hlt) hmin

/-- Threshold unification for strict $d_\infty$-local minimality on $\mathcal{P}_0(\mathbb{R})$
when $(n, \beta) = (1, 2)$ and $\alpha > 2$: `sphericalShell 1 (1 / 2)` is a strict
$d_\infty$-local minimizer iff $\alpha \ge 3$. -/
theorem isStrictWInftyLocalMinimizer_centered_sphericalShell_half_iff_three_le {α : ℝ}
    (hα : 2 < α) :
    IsStrictWInftyLocalMinimizer (interactionKernel (n := 1) α 2)
      {ν | IsCentered ν} (sphericalShell 1 (1 / 2)) ↔ 3 ≤ α :=
  ⟨fun hmin ↦ (isWInftyLocalMinimizer_centered_sphericalShell_half_iff_three_le hα).mp
      hmin.isWInftyLocalMinimizer,
    isStrictWInftyLocalMinimizer_centered_sphericalShell_half_of_three_le⟩

end Unification

end Papers.arxiv_2107_11718
