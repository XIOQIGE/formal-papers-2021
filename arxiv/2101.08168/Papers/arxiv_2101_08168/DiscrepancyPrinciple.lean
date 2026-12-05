module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kindermann, "Optimal-order
   convergence of Nesterov acceleration for linear ill-posed problems", arXiv:2101.08168 (v1),
   https://arxiv.org/abs/2101.08168, DOI: https://doi.org/10.1088/1361-6420/abf5bc. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08168.ConvergenceAndRates

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.DiagonalMeasure

/-!
# Discrepancy Principle and Convergence Rates for Linear Nesterov Acceleration

Formalizes Section 3.3 of Stefan Kindermann, *Optimal-order convergence of Nesterov acceleration
for linear ill-posed problems* (`arXiv:2101.08168v1`,
`mainnest.tex`, lines 656–727): the discrepancy principle stopping
rule `\label{discprin}`, finite termination and specification, the spectral interpolation
inequality `[Ne17, (4.3)]`, the exact-data little-$o$ estimate `[Ne17, (4.4)]`, the stopping lower
bound, Theorem 5 (`\label{th:seven}`) in both optimal and suboptimal regimes (at the natural
generality `‖A† ∘L A‖ ≤ 1`), Remark 2 (`\label{rem2}`) threshold formulations, and a counterexample
refuting the literal lower bound at `k = k(δ)`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2101.08168»`:

* **Discrepancy principle**: `discrepancyStop`,
  `discrepancyStop_def`, `discrepancyStop_spec_of_exists`,
  `discrepancyStop_le_of_le`, `lt_discrepancyStop_norm_gt`,
  `discrepancyStop_terminates`, `discrepancyStop_spec`.
* **Spectral interpolation and lower bound**:
  `rpow_apply_eq_zero_of_mem_ker`,
  `rpow_starProjection_orthogonal_ker`,
  `isMinNormSolution_of_rpow_source`,
  `norm_apply_eq_norm_rpow_half`,
  `norm_nesterovIterate_apply_sub_le_interp`,
  `tendsto_norm_nesterovIterate_exact_discrepancy_div_nhds_zero`,
  `eventually_norm_nesterovIterate_exact_discrepancy_le`,
  `discrepancyStop_lower_bound`.
* **Theorem 5 (`\label{th:seven}`) and Remark 2 (`\label{rem2}`)**:
  `discrepancy_rate_optimal`,
  `discrepancy_rate_suboptimal`,
  `apriori_rate_optimal_of_beta_ge`,
  `discrepancy_rate_optimal_of_beta_ge`,
  `discrepancy_rate_suboptimal_of_beta_le`.

## Source correspondence

* Section 3.3 `\label{discprin}` (lines 656–664): `discrepancyStop`–`discrepancyStop_spec`.
* Section 3.3 `[Ne17, (4.3)]`–`[Ne17, (4.4)]` (lines 688–709):
  `norm_nesterovIterate_apply_sub_le_interp`–`discrepancyStop_lower_bound`.
* Section 3.3 Theorem 5 (`\label{th:seven}`, lines 666–686): `discrepancy_rate_optimal`,
  `discrepancy_rate_suboptimal` (generalized to `‖A† ∘L A‖ ≤ 1`).
* Section 3.3 Remark 2 (`\label{rem2}`, lines 719–727): `apriori_rate_optimal_of_beta_ge`,
  `discrepancy_rate_optimal_of_beta_ge`, `discrepancy_rate_suboptimal_of_beta_le`.

## Formalization Notes

* Theorem 5 Item 1 (line 675) states that the stopping index has order `\eqref{stopor}`
  (`δ^{-1/(μ+(β+1)/4+1)}`, line 609) rather than the true optimal-regime bound
  `δ^{-1/(2μ+1)}` (line 601); a counterexample on `\ell^2(\mathbb{N}, \mathbb{R})` is in
  `NumericalExamples` (`counterexample_discrepancy_item_one_stopor`).
* Theorem 5 proof (lines 697–698) states the discrepancy lower bound at `k = k(δ)`, where
  the discrepancy condition `≤ τ δ` holds; it holds at `k(δ) - 1` (`discrepancyStop_lower_bound`)
  and fails at `k(δ) = 1` on `\ell^2(\mathbb{N}, \mathbb{R})` (`not_discrepancy_lower_at_stop` in
  `NumericalExamples`).
* Theorem 5 (line 667) states `‖A^* A‖ < 1`, whereas the proof only uses `‖A^* A‖ ≤ 1`,
  which is attained with equality in Section 4 Example 1 (`NumericalExamples`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_08168

open ContinuousLinearMap Filter Topology
open scoped InnerProduct InnerProductSpace Polynomial

/-! ### 1. Discrepancy Principle Stopping Rule and Termination -/

section DiscrepancyDef

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- **Discrepancy principle stopping index**: the smallest iteration index
`k : ℕ` satisfying `‖A x_k(yδ) - yδ‖ ≤ τ * δ`, returning `0` if no such `k` exists. -/
def discrepancyStop (β : ℝ) (A : X →L[𝕜] Y) (yδ : Y) (τ δ : ℝ) : ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ k : ℕ,
      ‖A (nesterovIterate (nesterovAlpha β) A yδ k) - yδ‖ ≤ τ * δ
  then Nat.find h else 0

/-- Definitional expansion of `discrepancyStop`. -/
theorem discrepancyStop_def (β : ℝ) (A : X →L[𝕜] Y) (yδ : Y) (τ δ : ℝ) :
    discrepancyStop β A yδ τ δ =
      let _ := Classical.propDecidable
      if h : ∃ k : ℕ,
          ‖A (nesterovIterate (nesterovAlpha β) A yδ k) - yδ‖ ≤ τ * δ
      then Nat.find h else 0 := rfl

/-- When the discrepancy condition holds for some `k : ℕ`, `discrepancyStop` satisfies it. -/
theorem discrepancyStop_spec_of_exists {β : ℝ} {A : X →L[𝕜] Y} {yδ : Y} {τ δ : ℝ}
    (h : ∃ k : ℕ, ‖A (nesterovIterate (nesterovAlpha β) A yδ k) - yδ‖ ≤ τ * δ) :
    ‖A (nesterovIterate (nesterovAlpha β) A yδ
        (discrepancyStop β A yδ τ δ)) - yδ‖ ≤ τ * δ := by
  let _ := Classical.propDecidable
  rw [discrepancyStop_def]; dsimp only; split_ifs; exact Nat.find_spec h

/-- Minimality of `discrepancyStop`: any index `k` meeting the discrepancy condition bounds
`discrepancyStop` from above. -/
theorem discrepancyStop_le_of_le {β : ℝ} {A : X →L[𝕜] Y} {yδ : Y} {τ δ : ℝ} {k : ℕ}
    (hk : ‖A (nesterovIterate (nesterovAlpha β) A yδ k) - yδ‖ ≤ τ * δ) :
    discrepancyStop β A yδ τ δ ≤ k := by
  let _ := Classical.propDecidable
  rw [discrepancyStop_def]; dsimp only; split_ifs with h
  · exact Nat.find_min' h hk
  · exact absurd ⟨k, hk⟩ h

/-- Any iteration index strictly below `discrepancyStop` strictly violates the discrepancy
threshold. -/
theorem lt_discrepancyStop_norm_gt {β : ℝ} {A : X →L[𝕜] Y} {yδ : Y} {τ δ : ℝ} {k : ℕ}
    (hk : k < discrepancyStop β A yδ τ δ) :
    τ * δ < ‖A (nesterovIterate (nesterovAlpha β) A yδ k) - yδ‖ := by
  let _ := Classical.propDecidable
  rw [discrepancyStop_def] at hk; dsimp only at hk; split_ifs at hk with h
  · exact lt_of_not_ge (Nat.find_min h hk)
  · exact absurd hk (Nat.not_lt_zero k)

private lemma norm_adjoint_comp_self_adjoint (A : X →L[𝕜] Y) : ‖(A†)† ∘L A†‖ = ‖A† ∘L A‖ := by
  rw [norm_adjoint_comp_self, norm_adjoint_comp_self, adjoint.norm_map]

private lemma norm_apply_nesterovIterate_sub_le {β : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) (e : Y) (k : ℕ) :
    ‖A (nesterovIterate (nesterovAlpha β) A e k) - e‖ ≤ ‖e‖ := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 Y
  have hres := sub_apply_nesterovIterate_eq_cfc_restrictScalars (nesterovAlpha β) A e k
  dsimp only at hres
  have hspec : spectrum ℝ ((A ∘L A†).restrictScalars ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
    have h := spectrum_restrictScalars_adjoint_comp_self_subset
      ((norm_adjoint_comp_self_adjoint A).le.trans hA)
    simpa only [adjoint_adjoint] using h
  have hcfc : ‖cfc (nesterovResidualPoly (nesterovAlpha β) k).eval
      ((A ∘L A†).restrictScalars ℝ)‖ ≤ 1 :=
    norm_cfc_le zero_le_one fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact abs_eval_nesterovResidualPoly_le_one hβ k (hspec ht)
  rw [← norm_neg, neg_sub, hres]
  exact (le_opNorm _ e).trans (mul_le_of_le_one_left (norm_nonneg e) hcfc)

private lemma apply_nesterovIterate_sub_eq_adjoint_sub (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y)
    (k : ℕ) : A (nesterovIterate α A y k) - y = nesterovIterate α (A†) ((A†) y) k - y := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 Y
  have h1 := sub_apply_nesterovIterate_eq_cfc_restrictScalars α A y k
  have h2 := nesterovIterate_apply_sub_eq_neg_cfc_restrictScalars α (A†) y k
  dsimp only at h1 h2; rw [adjoint_adjoint] at h2; rw [← neg_sub y (A _), h1, h2]

private lemma tendsto_apply_nesterovIterate_exact {β : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) {y : Y} {x_dag : X} (hx : A x_dag = y) :
    Tendsto (fun k ↦ ‖A (nesterovIterate (nesterovAlpha β) A y k) - y‖)
      atTop (nhds 0) := by
  have hmin : IsMinNormSolution (A†) ((A†) y) y := by
    rw [isMinNormSolution_iff_mem_orthogonal_ker, (A†).orthogonal_ker, adjoint_adjoint]
    exact ⟨rfl, Submodule.le_topologicalClosure _ ⟨x_dag, hx⟩⟩
  exact (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_nesterovIterate_exact hβ
    ((norm_adjoint_comp_self_adjoint A).le.trans hA) hmin)).congr fun k ↦ by
    rw [apply_nesterovIterate_sub_eq_adjoint_sub]

private lemma apply_nesterovIterate_sub_split (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y yδ : Y) (k : ℕ) :
    A (nesterovIterate α A yδ k) - yδ =
      (A (nesterovIterate α A y k) - y) + (A (nesterovIterate α A (yδ - y) k) - (yδ - y)) := by
  have hy_split : yδ = y + (yδ - y) := (add_sub_cancel y yδ).symm
  conv_lhs => arg 1; arg 2; rw [hy_split, nesterovIterate_add]
  rw [map_add]; abel

/-- **Finite termination of the discrepancy principle**: for `-1 < β`, `‖A† ∘L A‖ ≤ 1`,
`A x_dag = y`, `‖yδ - y‖ ≤ δ`, `0 < δ`, and `1 < τ`, there exists `k : ℕ` satisfying
`‖A x_k(yδ) - yδ‖ ≤ τ * δ`. -/
theorem discrepancyStop_terminates {β : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1)
    {y yδ : Y} {x_dag : X} (hx : A x_dag = y) {τ δ : ℝ} (hδ : 0 < δ) (hτ : 1 < τ)
    (hyδ : ‖yδ - y‖ ≤ δ) :
    ∃ k : ℕ, ‖A (nesterovIterate (nesterovAlpha β) A yδ k) - yδ‖ ≤ τ * δ := by
  obtain ⟨k, hk⟩ := ((tendsto_apply_nesterovIterate_exact hβ hA hx).eventually
    (gt_mem_nhds (mul_pos (sub_pos.mpr hτ) hδ))).exists
  have h2 := (norm_apply_nesterovIterate_sub_le hβ hA (yδ - y) k).trans hyδ
  refine ⟨k, ?_⟩; rw [apply_nesterovIterate_sub_split _ A y yδ k]
  exact (norm_add_le _ _).trans ((add_le_add hk.le h2).trans_eq (by ring))

/-- Under the hypotheses of `discrepancyStop_terminates`, the iterate at `discrepancyStop`
satisfies the discrepancy inequality `‖A x_{k(δ)}^δ - yδ‖ ≤ τ * δ`. -/
theorem discrepancyStop_spec {β : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1)
    {y yδ : Y} {x_dag : X} (hx : A x_dag = y) {τ δ : ℝ} (hδ : 0 < δ) (hτ : 1 < τ)
    (hyδ : ‖yδ - y‖ ≤ δ) :
    ‖A (nesterovIterate (nesterovAlpha β) A yδ (discrepancyStop β A yδ τ δ)) - yδ‖ ≤
      τ * δ :=
  discrepancyStop_spec_of_exists (discrepancyStop_terminates hβ hA hx hδ hτ hyδ)

end DiscrepancyDef

/-! ### 2. Spectral Interpolation, Exact-Data Estimate, and Stopping Lower Bound -/

section SpectralInterpolation

private lemma mem_spectrum_complexifyL2_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT0 : 0 ≤ T)
    (z : spectrum ℂ T.complexifyL2) : z.1.im = 0 ∧ z.1.re ∈ spectrum ℝ T ∧ 0 ≤ z.1.re := by
  have hT : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT0).isSelfAdjoint
  have hTC : IsSelfAdjoint T.complexifyL2 := isSelfAdjoint_complexifyL2_iff.mpr hT
  have hre_mem : (z.1.re : ℂ) ∈ spectrum ℂ T.complexifyL2 := (hTC.mem_spectrum_eq_re z.2) ▸ z.2
  have hre : z.1.re ∈ spectrum ℝ T := by
    rwa [← spectrum_complexifyL2 hT, ← spectrum.algebraMap_mem_iff ℂ, RCLike.algebraMap_eq_ofReal]
  exact ⟨hTC.im_eq_zero_of_mem_spectrum z.2, hre, spectrum_nonneg_of_nonneg hT0 hre⟩

private lemma norm_cfc_sq_eq_integral_diagMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsSelfAdjoint T)
    {h : ℝ → ℝ} (hh : ContinuousOn h (spectrum ℝ T)) (u : E) :
    have _ := (isSelfAdjoint_complexifyL2_iff.mpr hT).isStarNormal
    ‖cfc h T u‖ ^ 2 =
      ∫ z : spectrum ℂ T.complexifyL2, (h z.1.re) ^ 2 ∂(T.complexifyL2.diagMeasure
        (WithLp.toLp 2 (TauCeti.Complexification.ofReal u))) := by
  have hTC : IsSelfAdjoint T.complexifyL2 := isSelfAdjoint_complexifyL2_iff.mpr hT
  have _ := hTC.isStarNormal
  let uC := WithLp.toLp 2 (TauCeti.Complexification.ofReal u)
  have hspec_re : ∀ z : ℂ, z ∈ spectrum ℂ T.complexifyL2 → z.re ∈ spectrum ℝ T := fun z hz ↦ by
    have hz_mem : (z.re : ℂ) ∈ spectrum ℂ T.complexifyL2 := (hTC.mem_spectrum_eq_re hz) ▸ hz
    rwa [← spectrum_complexifyL2 hT, ← spectrum.algebraMap_mem_iff ℂ, RCLike.algebraMap_eq_ofReal]
  let f : C(spectrum ℂ T.complexifyL2, ℂ) :=
    ⟨fun z ↦ (h z.1.re : ℂ), Complex.continuous_ofReal.comp
      (hh.comp_continuous (Complex.continuous_re.comp continuous_subtype_val)
        fun z ↦ hspec_re z.1 z.2)⟩
  have hcfc_eq : cfc (fun z : ℂ ↦ (h z.re : ℂ)) T.complexifyL2 = cfcHom hTC.isStarNormal f := by
    rw [cfc_apply (fun z : ℂ ↦ (h z.re : ℂ)) T.complexifyL2]; rfl
  calc ‖cfc h T u‖ ^ 2
      = ‖WithLp.toLp 2 (TauCeti.Complexification.ofReal (cfc h T u))‖ ^ 2 := by
        rw [WithLp.complexification_norm_toLp_ofReal]
    _ = ‖cfc (fun z : ℂ ↦ (h z.re : ℂ)) T.complexifyL2 uC‖ ^ 2 := by
        rw [← complexifyL2_toLp_ofReal, complexifyL2_cfc h T, cfc_real_eq_complex h hTC]
    _ = ∫ z : spectrum ℂ T.complexifyL2, ‖f z‖ ^ 2 ∂(T.complexifyL2.diagMeasure uC) := by
        rw [hcfc_eq, T.complexifyL2.integral_norm_sq_diagMeasure uC f]
    _ = ∫ z : spectrum ℂ T.complexifyL2, (h z.1.re) ^ 2 ∂(T.complexifyL2.diagMeasure uC) := by
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        change ‖(h z.1.re : ℂ)‖ ^ 2 = (h z.1.re) ^ 2
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma rpow_apply_eq_zero_of_apply_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT0 : 0 ≤ T) {μ : ℝ}
    (hμ : 0 < μ) {v : E} (hv : T v = 0) : (T ^ μ) v = 0 := by
  have hTsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT0).isSelfAdjoint
  have _ := (isSelfAdjoint_complexifyL2_iff.mpr hTsa).isStarNormal
  let vC := WithLp.toLp 2 (TauCeti.Complexification.ofReal v)
  have hcomp : CompactSpace (spectrum ℂ T.complexifyL2) :=
    isCompact_iff_compactSpace.mp (spectrum.isCompact T.complexifyL2)
  have hint_id : MeasureTheory.Integrable (fun z : spectrum ℂ T.complexifyL2 ↦ (z.1.re) ^ 2)
      (T.complexifyL2.diagMeasure vC) :=
    ((Complex.continuous_re.comp continuous_subtype_val).pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint0 : ∫ z : spectrum ℂ T.complexifyL2, (z.1.re) ^ 2 ∂(T.complexifyL2.diagMeasure vC) =
      0 := by
    have hsq := norm_cfc_sq_eq_integral_diagMeasure hTsa (continuousOn_id (s := spectrum ℝ T)) v
    dsimp only [id_eq] at hsq
    rw [cfc_id ℝ T hTsa, hv, norm_zero, zero_pow two_ne_zero] at hsq
    exact hsq.symm
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_id).mp hint0
  have hae_rpow : ∀ᵐ z : spectrum ℂ T.complexifyL2 ∂(T.complexifyL2.diagMeasure vC),
      (z.1.re ^ μ) ^ 2 = 0 := hae.mono fun z hz ↦ by
    rw [sq_eq_zero_iff.mp hz, Real.zero_rpow hμ.ne', zero_pow two_ne_zero]
  have hrpow_norm : ‖(T ^ μ) v‖ ^ 2 = 0 := by
    rw [CFC.rpow_eq_cfc_real hT0, norm_cfc_sq_eq_integral_diagMeasure hTsa
      (Real.continuous_rpow_const hμ.le).continuousOn v]
    exact MeasureTheory.integral_eq_zero_of_ae hae_rpow
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hrpow_norm)

private lemma nonneg_restrictScalars_adjoint_comp_self_local {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y] (A : X →L[𝕜] Y) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    0 ≤ (A† ∘L A).restrictScalars ℝ := by
  intro _; rw [nonneg_iff_isPositive, isPositive_def']
  exact ⟨isSelfAdjoint_restrictScalars_iff.2 (isPositive_adjoint_comp_self A).isSelfAdjoint,
    fun x ↦ (isPositive_adjoint_comp_self A).re_inner_nonneg_left x⟩

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- Positive fractional powers of `(A† ∘L A).restrictScalars ℝ` vanish on `A.ker`. -/
theorem rpow_apply_eq_zero_of_mem_ker (A : X →L[𝕜] Y) {μ : ℝ} (hμ : 0 < μ) {v : X}
    (hv : v ∈ A.ker) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    (((A† ∘L A).restrictScalars ℝ) ^ μ) v = 0 := by
  intro _
  have hv0 : ((A† ∘L A).restrictScalars ℝ) v = 0 := by
    have hAv : A v = 0 := hv
    change (A†) (A v) = 0
    rw [hAv, map_zero]
  exact rpow_apply_eq_zero_of_apply_eq_zero
    (nonneg_restrictScalars_adjoint_comp_self_local A) hμ hv0

/-- Projecting the source element `ω` orthogonally onto `A.kerᗮ` leaves `((A† ∘L A) ^ μ) ω`
unchanged for every `0 < μ`. -/
theorem rpow_starProjection_orthogonal_ker (A : X →L[𝕜] Y) {μ : ℝ} (hμ : 0 < μ) (ω : X) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    (((A† ∘L A).restrictScalars ℝ) ^ μ) (A.kerᗮ.starProjection ω) =
      (((A† ∘L A).restrictScalars ℝ) ^ μ) ω := by
  intro _
  have hkerClosed : IsClosed (A.ker : Set X) := isClosed_singleton.preimage A.continuous
  have _ : CompleteSpace A.ker := hkerClosed.completeSpace_coe
  rw [Submodule.starProjection_orthogonal_val, map_sub,
    rpow_apply_eq_zero_of_mem_ker A hμ (A.ker.starProjection_apply_mem ω), sub_zero]

/-- Any solution `x_dag` of `A x_dag = y` satisfying a positive power source condition
`x_dag = ((A† ∘L A).restrictScalars ℝ ^ μ) ω` (`0 < μ`) is automatically the minimum-norm
solution of `A x = y`. -/
theorem isMinNormSolution_of_rpow_source {A : X →L[𝕜] Y} {μ : ℝ} (hμ : 0 < μ) {y : Y}
    {x_dag ω : X} (hx : A x_dag = y)
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω) : IsMinNormSolution A y x_dag := by
  rw [isMinNormSolution_iff_mem_orthogonal_ker]
  refine ⟨hx, Submodule.mem_orthogonal_iff_re_inner_eq_zero'.mpr fun v hv ↦ ?_⟩
  let _ := InnerProductSpace.rclikeToReal 𝕜 X
  have hrpow_sa : IsSelfAdjoint (((A† ∘L A).restrictScalars ℝ) ^ μ) :=
    (nonneg_iff_isPositive.mp CFC.rpow_nonneg).isSelfAdjoint
  have hzero := rpow_apply_eq_zero_of_mem_ker A hμ hv
  dsimp only at hsrc hzero
  rw [hsrc, ← real_inner_eq_re_inner 𝕜, ← adjoint_inner_right, hrpow_sa.adjoint_eq, hzero,
    inner_zero_right]

/-- Energy identity `‖A v‖ = ‖((A† ∘L A).restrictScalars ℝ ^ (1 / 2 : ℝ)) v‖` for any
bounded linear operator `A : X →L[𝕜] Y`. -/
theorem norm_apply_eq_norm_rpow_half (A : X →L[𝕜] Y) (v : X) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    ‖A v‖ = ‖(((A† ∘L A).restrictScalars ℝ) ^ (1 / 2 : ℝ)) v‖ := by
  intro _
  have hT0 := nonneg_restrictScalars_adjoint_comp_self_local A
  have hsq : ‖(((A† ∘L A).restrictScalars ℝ) ^ (1 / 2 : ℝ)) v‖ ^ 2 = ‖A v‖ ^ 2 := by
    rw [← CFC.sqrt_eq_rpow, ← real_inner_self_eq_norm_sq, inner_sqrt_apply_sqrt_apply_eq_inner hT0,
      real_inner_eq_re_inner 𝕜]
    change RCLike.re ⟪(A†) (A v), v⟫_𝕜 = ‖A v‖ ^ 2
    rw [adjoint_inner_left, norm_sq_eq_re_inner (𝕜 := 𝕜)]
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).symm

private lemma cfc_rpow_half_mul_cfc_rpow_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT0 : 0 ≤ T)
    (r : ℝ → ℝ) (hr : ContinuousOn r (spectrum ℝ T)) {μ : ℝ} (hμ : 0 < μ) (u : E) :
    (T ^ (1 / 2 : ℝ)) (cfc r T ((T ^ μ) u)) = cfc (fun t : ℝ ↦ r t * t ^ (μ + 1 / 2)) T u := by
  have hc_half : ContinuousOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (spectrum ℝ T) :=
    (Real.continuous_rpow_const (by norm_num)).continuousOn
  have hc_μ : ContinuousOn (fun t : ℝ ↦ t ^ μ) (spectrum ℝ T) :=
    (Real.continuous_rpow_const hμ.le).continuousOn
  have hmul1 := (cfc_mul r (fun t : ℝ ↦ t ^ μ) T hr hc_μ).symm
  have hmul2 := (cfc_mul (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (fun t ↦ r t * t ^ μ) T hc_half
    (hr.mul hc_μ)).symm
  have hcongr : cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * (r t * t ^ μ)) T =
      cfc (fun t : ℝ ↦ r t * t ^ (μ + 1 / 2)) T := by
    refine cfc_congr fun t ht ↦ ?_
    rw [mul_left_comm, ← Real.rpow_add' (spectrum_nonneg_of_nonneg hT0 ht) (by linarith)]
    congr 2; ring
  rw [CFC.rpow_eq_cfc_real hT0, CFC.rpow_eq_cfc_real hT0, ← mul_apply_eq_comp (cfc r T), hmul1,
    ← mul_apply_eq_comp, hmul2, hcongr]

private lemma integral_sq_rpow_interp_le {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure ν] {r t : Ω → ℝ} (hr : Continuous r) (ht : Continuous t)
    (ht0 : ∀ z, 0 ≤ t z) {μ : ℝ} (hμ : 0 < μ) :
    ∫ z, (r z * t z ^ μ) ^ 2 ∂ν ≤
      (∫ z, (r z) ^ 2 ∂ν) ^ (1 / (2 * μ + 1)) *
        (∫ z, (r z * t z ^ (μ + 1 / 2)) ^ 2 ∂ν) ^ (2 * μ / (2 * μ + 1)) := by
  let f1 : Ω → ℝ := fun z ↦ (r z) ^ 2
  let f2 : Ω → ℝ := fun z ↦ (r z * t z ^ (μ + 1 / 2)) ^ 2
  let g : Ω → ℝ := fun z ↦ (r z * t z ^ μ) ^ 2
  have hf1_int : MeasureTheory.Integrable f1 ν :=
    (hr.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2_int : MeasureTheory.Integrable f2 ν :=
    ((hr.mul ((Real.continuous_rpow_const (by linarith)).comp ht)).pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_int : MeasureTheory.Integrable g ν :=
    ((hr.mul ((Real.continuous_rpow_const hμ.le).comp ht)).pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let w1 : ℝ := 1 / (2 * μ + 1)
  let w2 : ℝ := 2 * μ / (2 * μ + 1)
  have hw1 : 0 < w1 := by dsimp [w1]; positivity
  have hw2 : 0 < w2 := by dsimp [w2]; positivity
  have hw_sum : w1 + w2 = 1 := by
    have hne : 2 * μ + 1 ≠ 0 := by linarith
    dsimp [w1, w2]; rw [← add_div, add_comm 1 (2 * μ), div_self hne]
  by_cases h1 : ∫ z, f1 z ∂ν = 0
  · have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf1_int).mp h1
    have haeg : ∀ᵐ z ∂ν, g z = 0 := hae.mono fun z hz ↦ by
      have hrz : r z = 0 := sq_eq_zero_iff.mp hz
      dsimp only [g]; rw [hrz, zero_mul, sq, zero_mul]
    rw [MeasureTheory.integral_eq_zero_of_ae haeg, h1, Real.zero_rpow hw1.ne', zero_mul]
  · by_cases h2 : ∫ z, f2 z ∂ν = 0
    · have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf2_int).mp h2
      have haeg : ∀ᵐ z ∂ν, g z = 0 := hae.mono fun z hz ↦ by
        rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hz) with hr0 | hp0
        · dsimp only [g]; rw [hr0, zero_mul, sq, zero_mul]
        · have htz : t z = 0 := (Real.rpow_eq_zero (ht0 z) (by linarith)).mp hp0
          dsimp only [g]; rw [htz, Real.zero_rpow hμ.ne', mul_zero, sq, zero_mul]
      rw [MeasureTheory.integral_eq_zero_of_ae haeg, h2, Real.zero_rpow hw2.ne', mul_zero]
    · have hI1_pos : 0 < ∫ z, f1 z ∂ν :=
        lt_of_le_of_ne (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm h1)
      have hI2_pos : 0 < ∫ z, f2 z ∂ν :=
        lt_of_le_of_ne (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm h2)
      let D : ℝ := (∫ z, f1 z ∂ν) ^ w1 * (∫ z, f2 z ∂ν) ^ w2
      have hD_pos : 0 < D :=
        mul_pos (Real.rpow_pos_of_pos hI1_pos _) (Real.rpow_pos_of_pos hI2_pos _)
      have hpt : ∀ z : Ω, g z / D ≤ w1 * (f1 z / ∫ s, f1 s ∂ν) + w2 * (f2 z / ∫ s, f2 s ∂ν) :=
        fun z ↦ by
          refine (le_of_eq ?_).trans (Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le
            (div_nonneg (sq_nonneg (r z)) hI1_pos.le)
            (div_nonneg (sq_nonneg (r z * t z ^ (μ + 1 / 2))) hI2_pos.le) hw_sum)
          rw [Real.div_rpow (sq_nonneg _) hI1_pos.le, Real.div_rpow (sq_nonneg _) hI2_pos.le,
            div_mul_div_comm]
          congr 1
          have hf2_eq : (r z * t z ^ (μ + 1 / 2)) ^ 2 = t z ^ (2 * μ + 1) * f1 z := by
            rw [mul_pow, ← Real.rpow_natCast (t z ^ (μ + 1 / 2)) 2, ← Real.rpow_mul (ht0 z),
              mul_comm (t z ^ _)]
            congr 2; ring
          have hf1_comb : f1 z ^ w1 * f1 z ^ w2 = f1 z := by
            rw [← Real.rpow_add' (sq_nonneg _) (by rw [hw_sum]; norm_num), hw_sum, Real.rpow_one]
          have hpow_z : (t z ^ (2 * μ + 1)) ^ w2 = (t z ^ μ) ^ 2 := by
            rw [← Real.rpow_mul (ht0 z), ← Real.rpow_natCast (t z ^ μ) 2, ← Real.rpow_mul (ht0 z)]
            congr 1; dsimp [w2]; field_simp [show 2 * μ + 1 ≠ 0 by linarith]
          rw [hf2_eq, Real.mul_rpow (Real.rpow_nonneg (ht0 z) _) (sq_nonneg _), ← mul_assoc,
            mul_comm (f1 z ^ w1), mul_assoc, hf1_comb, hpow_z, mul_comm]
          dsimp only [g, f1]; ring
      have hint_le : (∫ z, g z ∂ν) / D ≤ 1 := by
        calc (∫ z, g z ∂ν) / D = ∫ z, g z / D ∂ν := (MeasureTheory.integral_div D g).symm
          _ ≤ ∫ z, (w1 * (f1 z / ∫ s, f1 s ∂ν) + w2 * (f2 z / ∫ s, f2 s ∂ν)) ∂ν :=
              MeasureTheory.integral_mono (hg_int.div_const D)
                (((hf1_int.div_const _).const_mul w1).add ((hf2_int.div_const _).const_mul w2)) hpt
          _ = w1 * ((∫ z, f1 z ∂ν) / ∫ s, f1 s ∂ν) + w2 * ((∫ z, f2 z ∂ν) / ∫ s, f2 s ∂ν) := by
              rw [MeasureTheory.integral_add ((hf1_int.div_const _).const_mul w1)
                  ((hf2_int.div_const _).const_mul w2),
                MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
                MeasureTheory.integral_div, MeasureTheory.integral_div]
          _ = 1 := by rw [div_self h1, div_self h2, mul_one, mul_one, hw_sum]
      exact (div_le_one hD_pos).mp hint_le

private lemma norm_cfc_rpow_interp_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT0 : 0 ≤ T)
    (r : ℝ → ℝ) (hr : Continuous r) {μ : ℝ} (hμ : 0 < μ) (u : E) :
    ‖cfc (fun t : ℝ ↦ r t * t ^ μ) T u‖ ≤
      ‖cfc r T u‖ ^ (1 / (2 * μ + 1)) *
        ‖cfc (fun t : ℝ ↦ r t * t ^ (μ + 1 / 2)) T u‖ ^ (2 * μ / (2 * μ + 1)) := by
  have hTsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT0).isSelfAdjoint
  have _ := (isSelfAdjoint_complexifyL2_iff.mpr hTsa).isStarNormal
  have hcomp : CompactSpace (spectrum ℂ T.complexifyL2) :=
    isCompact_iff_compactSpace.mp (spectrum.isCompact T.complexifyL2)
  let ν := T.complexifyL2.diagMeasure (WithLp.toLp 2 (TauCeti.Complexification.ofReal u))
  have hI1 := norm_cfc_sq_eq_integral_diagMeasure hTsa hr.continuousOn u
  have hI2 := norm_cfc_sq_eq_integral_diagMeasure hTsa (h := fun t : ℝ ↦ r t * t ^ (μ + 1 / 2))
    (hr.mul (Real.continuous_rpow_const (show (0 : ℝ) ≤ μ + 1 / 2 by linarith))).continuousOn u
  have hIg := norm_cfc_sq_eq_integral_diagMeasure hTsa (h := fun t : ℝ ↦ r t * t ^ μ)
    (hr.mul (Real.continuous_rpow_const hμ.le)).continuousOn u
  have hsq_bound := integral_sq_rpow_interp_le ν
    (r := fun z ↦ r z.1.re) (t := fun z ↦ z.1.re)
    (hr.comp (Complex.continuous_re.comp continuous_subtype_val))
    (Complex.continuous_re.comp continuous_subtype_val)
    (fun z ↦ (mem_spectrum_complexifyL2_nonneg hT0 z).2.2) hμ
  rw [← hI1, ← hI2, ← hIg] at hsq_bound
  have hsqrt := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Real.rpow_nonneg (sq_nonneg _) _)] at hsqrt
  have hsqrt_pow : ∀ a w : ℝ, 0 ≤ a → Real.sqrt ((a ^ 2) ^ w) = a ^ w := fun a w ha ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha, ← Real.rpow_mul ha]
    congr 1; push_cast; ring
  rwa [hsqrt_pow _ _ (norm_nonneg _), hsqrt_pow _ _ (norm_nonneg _)] at hsqrt

/-- **Spectral interpolation inequality**: under `0 < μ`, `A x_dag = y`, and
`x_dag = ((A† ∘L A).restrictScalars ℝ ^ μ) ω`, putting `ω_orth := A.kerᗮ.starProjection ω`,
`‖x_k(y) - x_dag‖ ≤ ‖r_k(A† A) ω_orth‖ ^ (1 / (2μ + 1)) * ‖A x_k(y) - y‖ ^ (2μ / (2μ + 1))`. -/
theorem norm_nesterovIterate_apply_sub_le_interp (β : ℝ) {A : X →L[𝕜] Y} {μ : ℝ} (hμ : 0 < μ)
    {y : Y} {x_dag ω : X} (hx : A x_dag = y)
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω) (k : ℕ) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    let T := (A† ∘L A).restrictScalars ℝ
    let ω_orth := A.kerᗮ.starProjection ω
    ‖nesterovIterate (nesterovAlpha β) A y k - x_dag‖ ≤
      ‖cfc (nesterovResidualPoly (nesterovAlpha β) k).eval T ω_orth‖ ^
          (1 / (2 * μ + 1)) *
        ‖A (nesterovIterate (nesterovAlpha β) A y k) - y‖ ^
          (2 * μ / (2 * μ + 1)) := by
  intro _ T ω_orth
  have hT0 : 0 ≤ T := nonneg_restrictScalars_adjoint_comp_self_local A
  let r : ℝ → ℝ := (nesterovResidualPoly (nesterovAlpha β) k).eval
  have hr_cont : Continuous r := Polynomial.continuous _
  have hω_src : x_dag = (T ^ μ) ω_orth := by
    dsimp only [T, ω_orth]; rw [rpow_starProjection_orthogonal_ker A hμ ω]; exact hsrc
  have herr_eq : ‖nesterovIterate (nesterovAlpha β) A y k - x_dag‖ =
      ‖cfc (fun t : ℝ ↦ r t * t ^ μ) T ω_orth‖ := by
    have hres := nesterovIterate_apply_sub_eq_neg_cfc_restrictScalars
      (nesterovAlpha β) A x_dag k
    dsimp only at hres; rw [← hx, hres, norm_neg, hω_src]
    exact congrArg norm (cfc_nesterovResidualPoly_mul_rpow_eq_cfc (nesterovAlpha β)
      A hμ k ω_orth)
  have hres_eq : ‖A (nesterovIterate (nesterovAlpha β) A y k) - y‖ =
      ‖cfc (fun t : ℝ ↦ r t * t ^ (μ + 1 / 2)) T ω_orth‖ := by
    have hres := nesterovIterate_apply_sub_eq_neg_cfc_restrictScalars
      (nesterovAlpha β) A x_dag k
    dsimp only at hres
    rw [← hx, ← map_sub, norm_apply_eq_norm_rpow_half A, hres, map_neg, norm_neg, hω_src]
    exact congrArg norm (cfc_rpow_half_mul_cfc_rpow_eq hT0 r hr_cont.continuousOn hμ ω_orth)
  rw [herr_eq, hres_eq]
  exact norm_cfc_rpow_interp_le hT0 r hr_cont hμ ω_orth

private lemma norm_apply_nesterovIterate_sub_at_stop_le {β : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) {y yδ : Y} {x_dag : X} (hx : A x_dag = y) {τ δ : ℝ}
    (hδ : 0 < δ) (hτ : 1 < τ) (hyδ : ‖yδ - y‖ ≤ δ) :
    ‖A (nesterovIterate (nesterovAlpha β) A y (discrepancyStop β A yδ τ δ)) - y‖ ≤
      (τ + 1) * δ := by
  let k := discrepancyStop β A yδ τ δ
  have hspec := discrepancyStop_spec hβ hA hx hδ hτ hyδ
  have h2 := (norm_apply_nesterovIterate_sub_le hβ hA (yδ - y) k).trans hyδ
  have hdecomp : A (nesterovIterate (nesterovAlpha β) A y k) - y =
      (A (nesterovIterate (nesterovAlpha β) A yδ k) - yδ) -
        (A (nesterovIterate (nesterovAlpha β) A (yδ - y) k) - (yδ - y)) := by
    rw [apply_nesterovIterate_sub_split _ A y yδ k]; abel
  rw [hdecomp]; exact (norm_sub_le _ _).trans ((add_le_add hspec h2).trans_eq (by ring))

private lemma eventually_le_discrepancyStop_of_forall_lt_ne {β : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) {y : Y} {x_dag : X} (hx : A x_dag = y) {τ : ℝ} (hτ : 1 < τ)
    {yδ : ℝ → Y} (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ) {N : ℕ}
    (hne : ∀ j < N, y - A (nesterovIterate (nesterovAlpha β) A y j) ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), N ≤ discrepancyStop β A (yδ δ) τ δ := by
  have hlt : ∀ j ∈ Finset.range N, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (τ + 1) * δ < ‖y - A (nesterovIterate (nesterovAlpha β) A y j)‖ := fun j hj ↦ by
    have htend : Tendsto (fun δ : ℝ ↦ (τ + 1) * δ) (𝓝[>] (0 : ℝ)) (nhds 0) := by
      simpa only [id_eq, mul_zero] using (tendsto_const_nhds (x := τ + 1)).mul
        (continuousWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ)))
    exact htend (gt_mem_nhds (norm_pos_iff.mpr (hne j (Finset.mem_range.mp hj))))
  filter_upwards [(eventually_all_finset (Finset.range N)).mpr hlt, hyδ,
    self_mem_nhdsWithin] with δ hδ_lt hδ_y (hδ_pos : 0 < δ)
  by_contra hN
  let k := discrepancyStop β A (yδ δ) τ δ
  have hspec := discrepancyStop_spec hβ hA hx hδ_pos hτ hδ_y
  have h2 := (norm_apply_nesterovIterate_sub_le hβ hA (yδ δ - y) k).trans hδ_y
  have hsplit : y - A (nesterovIterate (nesterovAlpha β) A y k) =
      -(A (nesterovIterate (nesterovAlpha β) A (yδ δ) k) - yδ δ) +
        (A (nesterovIterate (nesterovAlpha β) A (yδ δ - y) k) - (yδ δ - y)) := by
    rw [apply_nesterovIterate_sub_split _ A y (yδ δ) k]; abel
  have hnorm_le : ‖y - A (nesterovIterate (nesterovAlpha β) A y k)‖ ≤ (τ + 1) * δ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; exact (add_le_add hspec h2).trans_eq (by ring))
  exact not_lt_of_ge hnorm_le (hδ_lt _ (Finset.mem_range.mpr (lt_of_not_ge hN)))

/-- **Exact-data `o(δ^{2μ/(2μ + 1)})` estimate**: under `-1 < β`,
`‖A† ∘L A‖ ≤ 1`, `0 < μ`, `1 < τ`, `A x_dag = y`, `x_dag = ((A† ∘L A).restrictScalars ℝ ^ μ) ω`,
and `‖yδ δ - y‖ ≤ δ` eventually as `δ → 0⁺`, for `k δ := discrepancyStop β A (yδ δ) τ δ`,
`‖x_{k(δ)}(y) - x_dag‖ / δ ^ (2 * μ / (2 * μ + 1)) → 0` as `δ → 0⁺`. -/
theorem tendsto_norm_nesterovIterate_exact_discrepancy_div_nhds_zero {β μ τ : ℝ} (hβ : -1 < β)
    {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) (hμ : 0 < μ) (hτ : 1 < τ)
    {y : Y} {x_dag ω : X} (hx : A x_dag = y)
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω)
    {yδ : ℝ → Y} (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ) :
    Tendsto (fun δ ↦ ‖nesterovIterate (nesterovAlpha β) A y
        (discrepancyStop β A (yδ δ) τ δ) - x_dag‖ / δ ^ (2 * μ / (2 * μ + 1)))
      (𝓝[>] (0 : ℝ)) (nhds 0) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 X
  by_cases hex : ∃ m : ℕ, y - A (nesterovIterate (nesterovAlpha β) A y m) = 0
  · let _ := Classical.propDecidable
    let m₀ := Nat.find hex
    have hm₀ : y - A (nesterovIterate (nesterovAlpha β) A y m₀) = 0 := Nat.find_spec hex
    have hge := eventually_le_discrepancyStop_of_forall_lt_ne hβ hA hx hτ hyδ
      (fun j hj ↦ Nat.find_min hex hj)
    have hmin_xdag := isMinNormSolution_of_rpow_source hμ hx hsrc
    have hmin_m0 : IsMinNormSolution A y (nesterovIterate (nesterovAlpha β) A y m₀) :=
      (isMinNormSolution_iff_mem_orthogonal_ker A _ _).mpr ⟨(sub_eq_zero.mp hm₀).symm,
        nesterovIterate_mem_orthogonal_ker (nesterovAlpha β) A y m₀⟩
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hge, hyδ, self_mem_nhdsWithin] with δ hm₀_le hδ_y (hδ_pos : 0 < δ)
    have hle : discrepancyStop β A (yδ δ) τ δ ≤ m₀ := by
      refine discrepancyStop_le_of_le ?_
      rw [apply_nesterovIterate_sub_split _ A y (yδ δ) m₀,
        show A (nesterovIterate (nesterovAlpha β) A y m₀) - y = 0 from
          by rw [← neg_sub, hm₀, neg_zero], zero_add]
      exact ((norm_apply_nesterovIterate_sub_le hβ hA (yδ δ - y) m₀).trans hδ_y).trans
        (le_mul_of_one_le_left hδ_pos.le hτ.le)
    rw [le_antisymm hle hm₀_le, hmin_m0.unique hmin_xdag, sub_self, norm_zero, zero_div]
  · push Not at hex
    have hk_top : Tendsto (fun δ ↦ discrepancyStop β A (yδ δ) τ δ) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_atTop.mpr fun N ↦
        eventually_le_discrepancyStop_of_forall_lt_ne hβ hA hx hτ hyδ (fun j _ ↦ hex j)
    let ω_orth := A.kerᗮ.starProjection ω
    have hω_min : IsMinNormSolution A (A ω_orth) ω_orth :=
      (isMinNormSolution_iff_mem_orthogonal_ker A (A ω_orth) ω_orth).mpr
        ⟨rfl, A.kerᗮ.starProjection_apply_mem ω⟩
    have hω_tend : Tendsto (fun k : ℕ ↦ ‖cfc (nesterovResidualPoly
        (nesterovAlpha β) k).eval ((A† ∘L A).restrictScalars ℝ) ω_orth‖)
        atTop (nhds 0) := by
      refine (tendsto_iff_norm_sub_tendsto_zero.mp
        (tendsto_nesterovIterate_exact hβ hA hω_min)).congr fun k ↦ ?_
      have hres := nesterovIterate_apply_sub_eq_neg_cfc_restrictScalars
        (nesterovAlpha β) A ω_orth k
      dsimp only at hres; rw [hres, norm_neg]
    have hcomp_tend : Tendsto (fun δ ↦ (τ + 1) ^ (2 * μ / (2 * μ + 1)) *
        ‖cfc (nesterovResidualPoly (nesterovAlpha β)
            (discrepancyStop β A (yδ δ) τ δ)).eval
          ((A† ∘L A).restrictScalars ℝ) ω_orth‖ ^ (1 / (2 * μ + 1)))
        (𝓝[>] (0 : ℝ)) (nhds 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ ‖cfc (nesterovResidualPoly
          (nesterovAlpha β) k).eval ((A† ∘L A).restrictScalars ℝ) ω_orth‖ ^
            (1 / (2 * μ + 1))) atTop (nhds ((0 : ℝ) ^ (1 / (2 * μ + 1)))) :=
        (Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp hω_tend
      rw [Real.zero_rpow (by positivity)] at hpow
      simpa only [Function.comp_def, mul_zero] using
        (hpow.comp hk_top).const_mul ((τ + 1) ^ (2 * μ / (2 * μ + 1)))
    refine squeeze_zero' ?_ ?_ hcomp_tend
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg hδ.le _)
    · filter_upwards [hyδ, self_mem_nhdsWithin] with δ hδ_y (hδ : 0 < δ)
      have hinterp := norm_nesterovIterate_apply_sub_le_interp β hμ hx hsrc
        (discrepancyStop β A (yδ δ) τ δ)
      dsimp only at hinterp
      have hres_pow := Real.rpow_le_rpow (norm_nonneg _)
        (norm_apply_nesterovIterate_sub_at_stop_le hβ hA hx hδ hτ hδ_y)
        (by positivity : 0 ≤ 2 * μ / (2 * μ + 1))
      refine (div_le_iff₀ (Real.rpow_pos_of_pos hδ _)).mpr ?_
      calc ‖nesterovIterate (nesterovAlpha β) A y
              (discrepancyStop β A (yδ δ) τ δ) - x_dag‖
          ≤ ‖cfc (nesterovResidualPoly (nesterovAlpha β)
                (discrepancyStop β A (yδ δ) τ δ)).eval
              ((A† ∘L A).restrictScalars ℝ) ω_orth‖ ^ (1 / (2 * μ + 1)) *
              ((τ + 1) * δ) ^ (2 * μ / (2 * μ + 1)) :=
            hinterp.trans (mul_le_mul_of_nonneg_left hres_pow (Real.rpow_nonneg (norm_nonneg _) _))
        _ = _ := by rw [Real.mul_rpow (by linarith) hδ.le]; ring

/-- Asymptotic `O(δ^{2μ / (2μ + 1)})` bound following from the exact-data little-`o` estimate for
the Nesterov iterate stopped at the noisy discrepancy index. -/
theorem eventually_norm_nesterovIterate_exact_discrepancy_le {β μ τ : ℝ} (hβ : -1 < β)
    {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) (hμ : 0 < μ) (hτ : 1 < τ)
    {y : Y} {x_dag ω : X} (hx : A x_dag = y)
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω)
    {yδ : ℝ → Y} (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ) :
    ∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖nesterovIterate (nesterovAlpha β) A y (discrepancyStop β A (yδ δ) τ δ) - x_dag‖ ≤
        C * δ ^ (2 * μ / (2 * μ + 1)) := by
  have htend := tendsto_norm_nesterovIterate_exact_discrepancy_div_nhds_zero
    hβ hA hμ hτ hx hsrc hyδ
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [htend (gt_mem_nhds one_pos), self_mem_nhdsWithin] with δ h1 (hδ : 0 < δ)
  simpa only [one_mul] using ((div_lt_one (Real.rpow_pos_of_pos hδ _)).mp h1).le

/-- **Discrepancy stopping lower bound**: whenever `1 ≤ k = discrepancyStop β A yδ τ δ`, the
preceding index `m := k - 1` satisfies
`(τ - 1) * δ < ‖r_m((A† ∘L A).restrictScalars ℝ) ((A† ∘L A).restrictScalars ℝ ^ (μ + 1 / 2) ω)‖`. -/
theorem discrepancyStop_lower_bound {β μ τ δ : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) (hμ : 0 < μ) {y yδ : Y} {x_dag ω : X} (hx : A x_dag = y)
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω)
    (hyδ : ‖yδ - y‖ ≤ δ) (hk : 1 ≤ discrepancyStop β A yδ τ δ) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    let m := discrepancyStop β A yδ τ δ - 1
    (τ - 1) * δ <
      ‖cfc (nesterovResidualPoly (nesterovAlpha β) m).eval
          ((A† ∘L A).restrictScalars ℝ)
          ((((A† ∘L A).restrictScalars ℝ) ^ (μ + 1 / 2)) ω)‖ := by
  intro _ m
  have hgt := lt_discrepancyStop_norm_gt (Nat.sub_lt hk one_pos)
  have h2 := (norm_apply_nesterovIterate_sub_le hβ hA (yδ - y) m).trans hyδ
  have htri : ‖A (nesterovIterate (nesterovAlpha β) A yδ m) - yδ‖ ≤
      ‖A (nesterovIterate (nesterovAlpha β) A y m) - y‖ + δ := by
    rw [apply_nesterovIterate_sub_split _ A y yδ m]
    exact (norm_add_le _ _).trans (add_le_add le_rfl h2)
  have hlow : (τ - 1) * δ < ‖A (nesterovIterate (nesterovAlpha β) A y m) - y‖ := by
    linarith
  have hT0 := nonneg_restrictScalars_adjoint_comp_self_local A
  have hres := nesterovIterate_apply_sub_eq_neg_cfc_restrictScalars
    (nesterovAlpha β) A x_dag m
  dsimp only at hres hsrc
  rwa [← hx, ← map_sub, norm_apply_eq_norm_rpow_half A, hres, map_neg, norm_neg, hsrc,
    cfc_rpow_half_mul_cfc_rpow_eq hT0 _ (Polynomial.continuous _).continuousOn hμ ω,
    ← cfc_nesterovResidualPoly_mul_rpow_eq_cfc (nesterovAlpha β) A
      (by linarith) m ω] at hlow

end SpectralInterpolation

/-! ### 3. Theorem 5, Remark 2 Thresholds, and Proof Erratum -/

section TheoremFive

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

private lemma discrepancyStop_eventually_le_of_rpow_bound {β μ τ M q : ℝ} (hβ : -1 < β)
    {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) (hμ : 0 < μ) (hτ : 1 < τ) (hq : 0 < q)
    {y : Y} {x_dag ω : X} (hx : A x_dag = y)
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω)
    {yδ : ℝ → Y} (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ) (hM : 0 ≤ M)
    (hbound : ∀ m : ℕ, 1 ≤ m →
      let _ := InnerProductSpace.rclikeToReal 𝕜 X
      ‖cfc (nesterovResidualPoly (nesterovAlpha β) m).eval
          ((A† ∘L A).restrictScalars ℝ)
          ((((A† ∘L A).restrictScalars ℝ) ^ (μ + 1 / 2)) ω)‖ ≤ M * (m : ℝ) ^ (-q)) :
    ∃ Ck > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (discrepancyStop β A (yδ δ) τ δ : ℝ) ≤ Ck * δ ^ (-(1 / q)) := by
  let Ck : ℝ := max 2 (2 * (M / (τ - 1)) ^ (1 / q))
  refine ⟨Ck, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  filter_upwards [hyδ, Ioo_mem_nhdsGT zero_lt_one] with δ hδ_y hδ_mem
  have hδ_pos : 0 < δ := hδ_mem.1
  let k := discrepancyStop β A (yδ δ) τ δ
  by_cases hk1 : k ≤ 1
  · have h1_le : 1 ≤ δ ^ (-(1 / q)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      hδ_pos hδ_mem.2.le (neg_nonpos.mpr (one_div_nonneg.mpr hq.le))
    have hk_le2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk1.trans (by omega)
    exact (by nlinarith : (k : ℝ) ≤ 2 * δ ^ (-(1 / q))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ_pos.le _))
  · have hk2 : 2 ≤ k := Nat.lt_of_not_ge hk1
    let m : ℕ := k - 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlow := discrepancyStop_lower_bound hβ hA hμ hx hsrc hδ_y (by omega : 1 ≤ k)
    have hup := hbound m (by omega)
    dsimp only at hlow hup
    have hτ1 : 0 < τ - 1 := sub_pos.mpr hτ
    have hlt_M : (τ - 1) * δ < M * (m : ℝ) ^ (-q) := hlow.trans_le hup
    have hmpow : (m : ℝ) ^ q ≤ (M / (τ - 1)) * δ⁻¹ := by
      have hm_q_pos : 0 < (m : ℝ) ^ q := Real.rpow_pos_of_pos hm_pos q
      rw [Real.rpow_neg hm_pos.le] at hlt_M
      have h1 : (m : ℝ) ^ q * ((τ - 1) * δ) ≤ M :=
        ((mul_le_mul_of_nonneg_left hlt_M.le hm_q_pos.le).trans_eq
          (by rw [mul_comm _ (M * _), mul_assoc, inv_mul_cancel₀ hm_q_pos.ne', mul_one])).trans_eq'
          (by ring)
      have h2 : (m : ℝ) ^ q ≤ M / ((τ - 1) * δ) := (le_div_iff₀ (mul_pos hτ1 hδ_pos)).mpr h1
      simpa only [div_eq_mul_inv, mul_inv, mul_assoc] using h2
    have hm_le : (m : ℝ) ≤ (M / (τ - 1)) ^ (1 / q) * δ ^ (-(1 / q)) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hm_pos.le q) hmpow
        (by positivity : 0 ≤ 1 / q)
      rw [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one,
        Real.mul_rpow (div_nonneg hM hτ1.le) (inv_nonneg.mpr hδ_pos.le),
        Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le] at h1
      simpa only [neg_div, one_div] using h1
    have hk_le_2m : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * m)
    calc (k : ℝ) ≤ 2 * ((M / (τ - 1)) ^ (1 / q) * δ ^ (-(1 / q))) := hk_le_2m.trans (by gcongr)
      _ ≤ Ck * δ ^ (-(1 / q)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ_pos.le _)

private lemma discrepancy_error_of_stop_bound {β μ τ p_stop p_err Ck : ℝ} (hβ : -1 < β)
    {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) (hμ : 0 < μ) (hτ : 1 < τ)
    {y : Y} {x_dag ω : X} (hx : A x_dag = y)
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω)
    {yδ : ℝ → Y} (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ)
    (hp_rel : 1 - p_stop = p_err) (hp_cmp : p_err ≤ 2 * μ / (2 * μ + 1))
    (hk_ub : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (discrepancyStop β A (yδ δ) τ δ : ℝ) ≤ Ck * δ ^ (-p_stop)) (hCk : 0 < Ck) :
    ∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖nesterovIterate (nesterovAlpha β) A (yδ δ)
          (discrepancyStop β A (yδ δ) τ δ) - x_dag‖ ≤ C * δ ^ p_err := by
  obtain ⟨C_ex, hC_ex, hex_ub⟩ :=
    eventually_norm_nesterovIterate_exact_discrepancy_le hβ hA hμ hτ hx hsrc hyδ
  refine ⟨Real.sqrt 2 * Ck + C_ex, by positivity, ?_⟩
  filter_upwards [hyδ, hk_ub, hex_ub, Ioo_mem_nhdsGT zero_lt_one] with δ hδ_y hkδ hexδ hδ_mem
  have hδ_pos : 0 < δ := hδ_mem.1
  let k := discrepancyStop β A (yδ δ) τ δ
  have hstab : ‖nesterovIterate (nesterovAlpha β) A (yδ δ) k -
      nesterovIterate (nesterovAlpha β) A y k‖ ≤ Real.sqrt 2 * Ck * δ ^ p_err := by
    have hexp : δ ^ (-p_stop) * δ = δ ^ p_err := by
      nth_rw 2 [← Real.rpow_one δ]; rw [← Real.rpow_add hδ_pos, ← hp_rel]; congr 1; ring
    calc ‖nesterovIterate (nesterovAlpha β) A (yδ δ) k -
            nesterovIterate (nesterovAlpha β) A y k‖
        ≤ Real.sqrt 2 * (k : ℝ) * δ := norm_sub_nesterovIterate_le hβ hA hδ_y k
      _ ≤ Real.sqrt 2 * (Ck * δ ^ (-p_stop)) * δ := by gcongr
      _ = Real.sqrt 2 * Ck * (δ ^ (-p_stop) * δ) := by ring
      _ = Real.sqrt 2 * Ck * δ ^ p_err := by rw [hexp]
  have happ : ‖nesterovIterate (nesterovAlpha β) A y k - x_dag‖ ≤ C_ex * δ ^ p_err :=
    hexδ.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_mem.2.le hp_cmp) hC_ex.le)
  calc ‖nesterovIterate (nesterovAlpha β) A (yδ δ) k - x_dag‖
      = ‖(nesterovIterate (nesterovAlpha β) A (yδ δ) k -
            nesterovIterate (nesterovAlpha β) A y k) +
          (nesterovIterate (nesterovAlpha β) A y k - x_dag)‖ := by congr 1; abel
    _ ≤ ‖nesterovIterate (nesterovAlpha β) A (yδ δ) k -
            nesterovIterate (nesterovAlpha β) A y k‖ +
          ‖nesterovIterate (nesterovAlpha β) A y k - x_dag‖ := norm_add_le _ _
    _ ≤ (Real.sqrt 2 * Ck + C_ex) * δ ^ p_err := by linarith

/-- **Optimal-order discrepancy convergence rate**:
under `-1 < β`, `‖A† ∘L A‖ ≤ 1`, `0 < μ`, `μ + 1 / 2 ≤ (β + 1) / 4`, `1 < τ`, `A x_dag = y`,
`x_dag = ((A† ∘L A).restrictScalars ℝ ^ μ) ω`, and `‖yδ δ - y‖ ≤ δ` eventually as `δ → 0⁺`,
the discrepancy stopping index `k δ := discrepancyStop β A (yδ δ) τ δ` satisfies
`k(δ) ≤ Ck δ ^ (-(1 / (2μ + 1)))` and `‖x_{k(δ)}^{yδ δ} - x_dag‖ ≤ C δ ^ (2μ / (2μ + 1))`. -/
theorem discrepancy_rate_optimal {β μ τ : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) (hμ : 0 < μ) (hμβ : μ + 1 / 2 ≤ (β + 1) / 4) (hτ : 1 < τ)
    {y : Y} {x_dag ω : X} (hx : A x_dag = y)
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω)
    {yδ : ℝ → Y} (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ) :
    (∃ Ck > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (discrepancyStop β A (yδ δ) τ δ : ℝ) ≤ Ck * δ ^ (-(1 / (2 * μ + 1)))) ∧
      (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha β) A (yδ δ)
            (discrepancyStop β A (yδ δ) τ δ) - x_dag‖ ≤
          C * δ ^ (2 * μ / (2 * μ + 1))) := by
  have hM : 0 ≤ nesterovOptimalRateConst β (μ + 1 / 2) * ‖ω‖ :=
    mul_nonneg (nesterovOptimalRateConst_pos β (μ + 1 / 2)).le (norm_nonneg ω)
  obtain ⟨Ck, hCk, hk_ub⟩ := discrepancyStop_eventually_le_of_rpow_bound hβ hA hμ hτ
    (by linarith : 0 < 2 * μ + 1) hx hsrc hyδ hM fun m hm ↦ by
    have hopt := norm_cfc_nesterovResidualPoly_mul_rpow_le_optimal hβ hA
      (by linarith : 0 < μ + 1 / 2) hμβ hm ω
    simpa only [mul_assoc, mul_comm ‖ω‖, show -(2 * (μ + 1 / 2)) = -(2 * μ + 1) by ring] using hopt
  have hne : 2 * μ + 1 ≠ 0 := by linarith
  have hp_rel : 1 - 1 / (2 * μ + 1) = 2 * μ / (2 * μ + 1) := by
    calc 1 - 1 / (2 * μ + 1) = (2 * μ + 1) / (2 * μ + 1) - 1 / (2 * μ + 1) := by rw [div_self hne]
      _ = 2 * μ / (2 * μ + 1) := by rw [← sub_div]; congr 1; ring
  exact ⟨⟨Ck, hCk, hk_ub⟩,
    discrepancy_error_of_stop_bound hβ hA hμ hτ hx hsrc hyδ hp_rel le_rfl hk_ub hCk⟩

/-- **Suboptimal-order discrepancy convergence rate**:
under `-1 < β`, `‖A† ∘L A‖ ≤ 1`, `0 < μ`, `(β + 1) / 4 ≤ μ + 1 / 2`, `1 < τ`, `A x_dag = y`,
`x_dag = ((A† ∘L A).restrictScalars ℝ ^ μ) ω`, and `‖yδ δ - y‖ ≤ δ` eventually as `δ → 0⁺`,
the discrepancy stopping index `k δ := discrepancyStop β A (yδ δ) τ δ` satisfies
`k(δ) ≤ Ck δ ^ (-(1 / (1 / 2 + μ + (β + 1) / 4)))` and
`‖x_{k(δ)}^{yδ δ} - x_dag‖ ≤ C δ ^ ((μ + (β + 1) / 4 - 1 / 2) / (μ + (β + 1) / 4 + 1 / 2))`. -/
theorem discrepancy_rate_suboptimal {β μ τ : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) (hμ : 0 < μ) (hμβ : (β + 1) / 4 ≤ μ + 1 / 2) (hτ : 1 < τ)
    {y : Y} {x_dag ω : X} (hx : A x_dag = y)
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω)
    {yδ : ℝ → Y} (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ) :
    (∃ Ck > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (discrepancyStop β A (yδ δ) τ δ : ℝ) ≤
        Ck * δ ^ (-(1 / (1 / 2 + μ + (β + 1) / 4)))) ∧
      (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha β) A (yδ δ)
            (discrepancyStop β A (yδ δ) τ δ) - x_dag‖ ≤
          C * δ ^ ((μ + (β + 1) / 4 - 1 / 2) / (μ + (β + 1) / 4 + 1 / 2))) := by
  rcases eq_or_lt_of_le hμβ with heq | hlt
  · have hopt := discrepancy_rate_optimal hβ hA hμ heq.ge hτ hx hsrc hyδ
    have he1 : 1 / 2 + μ + (β + 1) / 4 = 2 * μ + 1 := by linarith
    have he2 : (μ + (β + 1) / 4 - 1 / 2) / (μ + (β + 1) / 4 + 1 / 2) = 2 * μ / (2 * μ + 1) := by
      rw [heq]; ring
    simpa only [he1, he2] using hopt
  · have hq_pos : 0 < 1 / 2 + μ + (β + 1) / 4 := by linarith
    have hM : 0 ≤ nesterovSuboptimalRateConst β (μ + 1 / 2) * ‖ω‖ :=
      mul_nonneg (nesterovSuboptimalRateConst_pos β (μ + 1 / 2)).le (norm_nonneg ω)
    obtain ⟨Ck, hCk, hk_ub⟩ := discrepancyStop_eventually_le_of_rpow_bound hβ hA hμ hτ
      hq_pos hx hsrc hyδ hM fun m hm ↦ by
      have hsub := norm_cfc_nesterovResidualPoly_mul_rpow_le_suboptimal hβ hA hlt hm ω
      simpa only [mul_assoc, mul_comm ‖ω‖,
        show -(μ + 1 / 2 + (β + 1) / 4) = -(1 / 2 + μ + (β + 1) / 4) by ring] using hsub
    have hq_ne2 : μ + (β + 1) / 4 + 1 / 2 ≠ 0 := by linarith
    have hp_rel : 1 - 1 / (1 / 2 + μ + (β + 1) / 4) =
        (μ + (β + 1) / 4 - 1 / 2) / (μ + (β + 1) / 4 + 1 / 2) := by
      calc 1 - 1 / (1 / 2 + μ + (β + 1) / 4)
          = (μ + (β + 1) / 4 + 1 / 2) / (μ + (β + 1) / 4 + 1 / 2) -
              1 / (μ + (β + 1) / 4 + 1 / 2) := by
            rw [div_self hq_ne2, show 1 / 2 + μ + (β + 1) / 4 = μ + (β + 1) / 4 + 1 / 2 by ring]
        _ = (μ + (β + 1) / 4 - 1 / 2) / (μ + (β + 1) / 4 + 1 / 2) := by
            rw [← sub_div]; congr 1; ring
    have hp_cmp : (μ + (β + 1) / 4 - 1 / 2) / (μ + (β + 1) / 4 + 1 / 2) ≤ 2 * μ / (2 * μ + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    exact ⟨⟨Ck, hCk, hk_ub⟩,
      discrepancy_error_of_stop_bound hβ hA hμ hτ hx hsrc hyδ hp_rel hp_cmp hk_ub hCk⟩

/-- **A priori smoothness-threshold formulation**: `4 * μ - 1 ≤ β` (including the open regime
`4 * μ - 1 < β`) guarantees optimal-order a priori convergence `O(δ ^ (2 * μ / (2 * μ + 1)))`
whenever `k(δ)` has two-sided order `δ ^ (-(1 / (2 * μ + 1)))`, matching
`4 * μ - 1 ≤ β ↔ μ ≤ (β + 1) / 4`. -/
theorem apriori_rate_optimal_of_beta_ge {β μ c₁ c₂ : ℝ} (hβ : -1 < β)
    {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) (hμ : 0 < μ) (hreg : 4 * μ - 1 ≤ β)
    {y : Y} {x_dag ω : X} (hx : A x_dag = y)
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω)
    {yδ : ℝ → Y} (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ)
    (hc1 : 0 < c₁) (hc2 : 0 < c₂) {k : ℝ → ℕ}
    (hk : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      c₁ * δ ^ (-(1 / (2 * μ + 1))) ≤ (k δ : ℝ) ∧
        (k δ : ℝ) ≤ c₂ * δ ^ (-(1 / (2 * μ + 1)))) :
    (μ ≤ (β + 1) / 4 ↔ 4 * μ - 1 ≤ β) ∧
      ∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha β) A (yδ δ) (k δ) - x_dag‖ ≤
          C * δ ^ (2 * μ / (2 * μ + 1)) :=
  ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    apriori_rate_optimal hβ hA hμ (by linarith) hx hsrc hyδ hc1 hc2 hk⟩

/-- **Discrepancy optimal smoothness-threshold formulation**: `4 * μ + 1 ≤ β` (including the
strict regime `4 * μ + 1 < β`) guarantees optimal-order convergence `O(δ ^ (2 * μ / (2 * μ + 1)))`
under `discrepancyStop`, matching `4 * μ + 1 ≤ β ↔ μ + 1 / 2 ≤ (β + 1) / 4`. -/
theorem discrepancy_rate_optimal_of_beta_ge {β μ τ : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) (hμ : 0 < μ) (hreg : 4 * μ + 1 ≤ β) (hτ : 1 < τ)
    {y : Y} {x_dag ω : X} (hx : A x_dag = y)
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω)
    {yδ : ℝ → Y} (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ) :
    (μ + 1 / 2 ≤ (β + 1) / 4 ↔ 4 * μ + 1 ≤ β) ∧
      (∃ Ck > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (discrepancyStop β A (yδ δ) τ δ : ℝ) ≤ Ck * δ ^ (-(1 / (2 * μ + 1)))) ∧
      (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha β) A (yδ δ)
            (discrepancyStop β A (yδ δ) τ δ) - x_dag‖ ≤
          C * δ ^ (2 * μ / (2 * μ + 1))) :=
  ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    discrepancy_rate_optimal hβ hA hμ (by linarith) hτ hx hsrc hyδ⟩

/-- **Discrepancy suboptimal smoothness-threshold formulation**: when `β ≤ 4 * μ + 1` (in
particular `β < 4 * μ + 1`), `discrepancyStop` enters the semi-saturated regime
`(β + 1) / 4 ≤ μ + 1 / 2`. -/
theorem discrepancy_rate_suboptimal_of_beta_le {β μ τ : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) (hμ : 0 < μ) (hreg : β ≤ 4 * μ + 1) (hτ : 1 < τ)
    {y : Y} {x_dag ω : X} (hx : A x_dag = y)
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω)
    {yδ : ℝ → Y} (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ) :
    ((β + 1) / 4 ≤ μ + 1 / 2 ↔ β ≤ 4 * μ + 1) ∧
      (∃ Ck > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (discrepancyStop β A (yδ δ) τ δ : ℝ) ≤
          Ck * δ ^ (-(1 / (1 / 2 + μ + (β + 1) / 4)))) ∧
      (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha β) A (yδ δ)
            (discrepancyStop β A (yδ δ) τ δ) - x_dag‖ ≤
          C * δ ^ ((μ + (β + 1) / 4 - 1 / 2) / (μ + (β + 1) / 4 + 1 / 2))) :=
  ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    discrepancy_rate_suboptimal hβ hA hμ (by linarith) hτ hx hsrc hyδ⟩

end TheoremFive

end Papers.arxiv_2101_08168

end
