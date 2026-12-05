module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos A. Mountris, Leiting Dong, Yue
   Guan, Satya N. Atluri, Esther Pueyo, "Meshfree implementation of the cardiac monodomain model
   through the Fragile Points Method", arXiv:2111.06975, https://arxiv.org/abs/2111.06975.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Cardiac Monodomain Benchmark Specifications, Penalty Parameters, and Quantitative Results

Formalizes the mathematical problem specifications, relative conduction velocity error formula,
interior-penalty parameter evaluation on uniform/isotropic tissues, and machine-checked benchmark
tables from Section 3 of Mountris, Dong, Guan, Atluri, and Pueyo ("Meshfree implementation of
the cardiac monodomain model through the Fragile Points Method", arXiv:2111.06975).

## Main declarations

* **Conduction velocity relative error**: `relativeConductionError` together with self-zeroing,
  ratio characterization, absolute-error equivalence, monotonicity, and sign characterization.
* **Spatial box domains, diffusion tensors, and FPM penalty parameter**: `boxDomain` in
  `EuclideanSpace ℝ (Fin d)` (`IsOpen`, `Convex ℝ`, `Bornology.IsBounded`, `Nonempty`),
  `diffusionTensor` (symmetric positive definite for `0 < d₀`, `0 < ρ ≤ 1`),
  `meanDiagDiffusion`, `fpmPenalty`, uniform 2D/3D specializations, and `MonodomainBenchmark`.
* **2D ventricular tissue benchmark**: `ventri2dSpec`, nodal spacings and penalty parameters,
  positivity and tensor positive definiteness, exact 2D penalty evaluations for `p ∈ {1, 2, 5, 10}`,
  and reported summary discrepancy bounds.
* **2D atrial tissue with acetylcholine (ACh)**: `atria2dSpec`, concentration schedule, exact 2D
  penalty evaluation, and verified APD shortening range/FEM-agreement bounds.
* **3D Niederer cuboid benchmark**: `cuboid3dBenchmark`, stimulus cube inclusion, exact 3D penalty
  evaluation, complete FPM and FEM activation time tables (`cuboidFPMTime`, `cuboidFEMTime`), and
  machine-checked ratio, relative-increase, monotonicity, and refinement-accuracy comparisons.
* **3D biventricular infarction model and execution times**: mesh and layer-ratio invariants,
  basal/apical mean LAT comparisons, and complete execution-time tables with monotonicity and
  overhead bounds.

## Source correspondence

* `main.tex`:
  - `\label{eq:diffusion_tensor}`, `\label{eq:eta}`: `diffusionTensor`, `meanDiagDiffusion`,
    `fpmPenalty`, `fpmPenalty_uniform_two`, `fpmPenalty_uniform_three`.
  - `\label{eq:rel_error}`: `relativeConductionError` and its algebraic/order properties.
  - `\label{subsec:ventri2d}`: `ventri2dSpec`, `ventri2d_penalty_eq`, `ventri2d_penalty_values`.
  - `\label{subsec:atria2d}`: `atria2dSpec`, `atria2dAChConcentrations`,
    `atria2d_apdShortening_range_and_litBound`, `atria2d_fem_apdShortening_bound_of_fpm_diff`.
  - `\label{subsec:cuboid}`, `\label{tab:bench}`: `cuboid3dBenchmark`, `cuboid3dStimRegion`,
    `cuboidFPMTime`, `cuboidFEMTime`, `cuboid_p7_ratios_and_relative_increases`,
    `cuboid_fpm_le_fem_all`, `cuboid_fpm_refinement_diff_le_fem`,
    `cuboid_fpm_refinement_relErr_le_fem`.
  - `\label{subsec:pacing}`, `\label{tab:times}`: `biventriMeshNodes`, `biventriMeshElements`,
    `biventriEndoRatio`, `biventriMidRatio`, `biventriEpiRatio`, `ventri2dFEMExecTime`,
    `ventri2dFPMExecTime`, `atria2dFEMExecTime`, `atria2dFPMExecTime`, `cuboidFEMExecTime`,
    `cuboidFPMExecTime`, `biventriFEMExecTime`, `biventriFPMExecTime`.

## Formalization Notes

None for the mathematical specifications and numerical data formalized in this module. Notice
that in the prose discussion of the 3D cuboid benchmark (`subsec:cuboid`), the authors write that
FEM activation time at `P7` is `×2.37 larger` at `h = 0.5` mm (`98` ms) than at `h = 0.1` mm
(`29` ms), while for FPM (`36` ms vs `24` ms) they write `×1.5`. The exact relative increase for
FEM is `(98 - 29) / 29 = 69 / 29 ≈ 2.3793` (and the ratio is `98 / 29 ≈ 3.3793`), whereas the
FPM ratio is `36 / 24 = 3 / 2 = 1.5` (with relative increase `1 / 2`); both exact rational
identities are proved in `cuboid_p7_ratios_and_relative_increases`.
-/

@[expose] public section

namespace Papers.arxiv_2111_06975

open scoped BigOperators

/-! ### 1. Conduction Velocity Relative Error -/

section RelativeError

/-- Relative error `(cvApprox - cvExact) / cvExact` of an approximate conduction velocity
`cvApprox` with respect to a reference conduction velocity `cvExact`. -/
noncomputable def relativeConductionError (cvApprox cvExact : ℝ) : ℝ :=
  (cvApprox - cvExact) / cvExact

/-- Definitional unfolding of `relativeConductionError`. -/
theorem relativeConductionError_def (cvApprox cvExact : ℝ) :
    relativeConductionError cvApprox cvExact = (cvApprox - cvExact) / cvExact := rfl

/-- The relative error of `cv` with respect to itself vanishes. -/
@[simp, grind =]
theorem relativeConductionError_self (cv : ℝ) : relativeConductionError cv cv = 0 := by
  simp [relativeConductionError]

/-- Representation `relativeConductionError cvApprox cvExact = cvApprox / cvExact - 1` when
`cvExact ≠ 0`. -/
theorem relativeConductionError_eq_div_sub_one {cvApprox cvExact : ℝ} (hcv : cvExact ≠ 0) :
    relativeConductionError cvApprox cvExact = cvApprox / cvExact - 1 := by
  rw [relativeConductionError_def, sub_div, div_self hcv]

/-- Shifted ratio identity `relativeConductionError cvApprox cvExact + 1 = cvApprox / cvExact` when
`cvExact ≠ 0`. -/
theorem relativeConductionError_add_one {cvApprox cvExact : ℝ} (hcv : cvExact ≠ 0) :
    relativeConductionError cvApprox cvExact + 1 = cvApprox / cvExact := by
  rw [relativeConductionError_eq_div_sub_one hcv, sub_add_cancel]

/-- For nonzero reference `cvExact`, the relative error vanishes iff `cvApprox = cvExact`. -/
theorem relativeConductionError_eq_zero_iff {cvApprox cvExact : ℝ} (hcv : cvExact ≠ 0) :
    relativeConductionError cvApprox cvExact = 0 ↔ cvApprox = cvExact := by
  rw [relativeConductionError_def, div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hcv, fun h ↦ Or.inl h⟩

/-- Strict absolute relative-error bound for positive reference conduction velocity `cvExact`. -/
theorem abs_relativeConductionError_lt_iff {cvApprox cvExact ε : ℝ} (hcv : 0 < cvExact) :
    |relativeConductionError cvApprox cvExact| < ε ↔ |cvApprox - cvExact| < ε * cvExact := by
  rw [relativeConductionError_def, abs_div, abs_of_pos hcv, div_lt_iff₀ hcv]

/-- Non-strict absolute relative-error bound for positive reference conduction velocity
`cvExact`. -/
theorem abs_relativeConductionError_le_iff {cvApprox cvExact ε : ℝ} (hcv : 0 < cvExact) :
    |relativeConductionError cvApprox cvExact| ≤ ε ↔ |cvApprox - cvExact| ≤ ε * cvExact := by
  rw [relativeConductionError_def, abs_div, abs_of_pos hcv, div_le_iff₀ hcv]

/-- Monotonicity of `relativeConductionError` in `cvApprox` when `0 < cvExact`. -/
theorem relativeConductionError_mono {cvApprox₁ cvApprox₂ cvExact : ℝ} (hcv : 0 < cvExact)
    (h : cvApprox₁ ≤ cvApprox₂) :
    relativeConductionError cvApprox₁ cvExact ≤ relativeConductionError cvApprox₂ cvExact :=
  div_le_div_of_nonneg_right (sub_le_sub_right h cvExact) hcv.le

/-- Strict monotonicity of `relativeConductionError` in `cvApprox` when `0 < cvExact`. -/
theorem relativeConductionError_strictMono {cvApprox₁ cvApprox₂ cvExact : ℝ} (hcv : 0 < cvExact)
    (h : cvApprox₁ < cvApprox₂) :
    relativeConductionError cvApprox₁ cvExact < relativeConductionError cvApprox₂ cvExact :=
  div_lt_div_of_pos_right (sub_lt_sub_right h cvExact) hcv

/-- Negative sign characterization: for `0 < cvExact`, the relative error is strictly negative iff
`cvApprox < cvExact`. -/
theorem relativeConductionError_neg_iff {cvApprox cvExact : ℝ} (hcv : 0 < cvExact) :
    relativeConductionError cvApprox cvExact < 0 ↔ cvApprox < cvExact := by
  rw [relativeConductionError_def, div_neg_iff, sub_lt_zero, sub_pos]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd hcv h1.2.asymm) (fun h2 ↦ h2.1), fun h ↦ Or.inr ⟨h, hcv⟩⟩

/-- Positive sign characterization: for `0 < cvExact`, the relative error is strictly positive iff
`cvExact < cvApprox`. -/
theorem relativeConductionError_pos_iff {cvApprox cvExact : ℝ} (hcv : 0 < cvExact) :
    0 < relativeConductionError cvApprox cvExact ↔ cvExact < cvApprox := by
  rw [relativeConductionError_def, div_pos_iff, sub_pos, sub_lt_zero]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ absurd hcv h2.2.asymm), fun h ↦ Or.inl ⟨h, hcv⟩⟩

/-- Nonpositive sign characterization: for `0 < cvExact`, the relative error is `≤ 0` iff
`cvApprox ≤ cvExact`. -/
theorem relativeConductionError_nonpos_iff {cvApprox cvExact : ℝ} (hcv : 0 < cvExact) :
    relativeConductionError cvApprox cvExact ≤ 0 ↔ cvApprox ≤ cvExact := by
  rw [← not_lt, relativeConductionError_pos_iff hcv, not_lt]

/-- Nonnegative sign characterization: for `0 < cvExact`, the relative error is `≥ 0` iff
`cvExact ≤ cvApprox`. -/
theorem relativeConductionError_nonneg_iff {cvApprox cvExact : ℝ} (hcv : 0 < cvExact) :
    0 ≤ relativeConductionError cvApprox cvExact ↔ cvExact ≤ cvApprox := by
  rw [← not_lt, relativeConductionError_neg_iff hcv, not_lt]

end RelativeError

/-! ### 2. Euclidean Box Domains, Diffusion Tensors, and Penalty Parameter -/

section DomainsAndTensors

/-- Open rectangular tissue domain `∏ i, (0, lengths i)` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def boxDomain {d : ℕ} (lengths : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  EuclideanSpace.equiv (Fin d) ℝ ⁻¹' Set.pi Set.univ (fun i ↦ Set.Ioo 0 (lengths i))

/-- Definitional unfolding of `boxDomain`. -/
theorem boxDomain_def {d : ℕ} (lengths : Fin d → ℝ) :
    boxDomain lengths =
      EuclideanSpace.equiv (Fin d) ℝ ⁻¹' Set.pi Set.univ (fun i ↦ Set.Ioo 0 (lengths i)) := rfl

/-- Coordinatewise membership characterization for `boxDomain`. -/
@[simp, grind =]
theorem mem_boxDomain_iff {d : ℕ} (lengths : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ boxDomain lengths ↔ ∀ i : Fin d, 0 < x i ∧ x i < lengths i := by
  simp [boxDomain, Set.mem_preimage, Set.mem_pi, Set.mem_Ioo]

/-- Every `boxDomain lengths` is an open subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_boxDomain {d : ℕ} (lengths : Fin d → ℝ) : IsOpen (boxDomain lengths) :=
  (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous

/-- Every `boxDomain lengths` is a convex subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem convex_boxDomain {d : ℕ} (lengths : Fin d → ℝ) : Convex ℝ (boxDomain lengths) :=
  (convex_pi fun i _ ↦ convex_Ioo 0 (lengths i)).linear_preimage
    (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap

/-- Every `boxDomain lengths` is a bounded subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_boxDomain {d : ℕ} (lengths : Fin d → ℝ) :
    Bornology.IsBounded (boxDomain lengths) := by
  have hpi : Bornology.IsBounded (Set.pi Set.univ fun i : Fin d ↦ Set.Ioo 0 (lengths i)) :=
    Bornology.isBounded_pi.mpr (Or.inr fun i ↦ Metric.isBounded_Ioo 0 (lengths i))
  have himg := ((EuclideanSpace.equiv (Fin d) ℝ).symm :
    (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).lipschitzWith.isBounded_image hpi
  exact himg.subset fun x hx ↦ ⟨EuclideanSpace.equiv (Fin d) ℝ x, by simpa [boxDomain] using hx,
    (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply x⟩

/-- `boxDomain lengths` is nonempty iff every side length is strictly positive. -/
theorem nonempty_boxDomain_iff {d : ℕ} (lengths : Fin d → ℝ) :
    (boxDomain lengths).Nonempty ↔ ∀ i : Fin d, 0 < lengths i := by
  refine ⟨fun ⟨x, hx⟩ i ↦ let h := (mem_boxDomain_iff lengths x).mp hx i; h.1.trans h.2,
    fun hlen ↦ ⟨WithLp.toLp 2 (fun i ↦ lengths i / 2), (mem_boxDomain_iff lengths _).mpr fun i ↦
      ⟨half_pos (hlen i), half_lt_self (hlen i)⟩⟩⟩

/-- Monodomain anisotropic diffusion tensor `D = d₀ ((1 - ρ) f ⊗ f + ρ I)` in dimension `d`. -/
def diffusionTensor {d : ℕ} (d₀ ρ : ℝ) (f : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ d₀ * ((1 - ρ) * (f i * f j) + if i = j then ρ else 0)

/-- Definitional unfolding of `diffusionTensor`. -/
theorem diffusionTensor_def {d : ℕ} (d₀ ρ : ℝ) (f : EuclideanSpace ℝ (Fin d)) :
    diffusionTensor d₀ ρ f =
      Matrix.of fun i j ↦ d₀ * ((1 - ρ) * (f i * f j) + if i = j then ρ else 0) := rfl

/-- Entrywise evaluation of `diffusionTensor`. -/
@[simp, grind =]
theorem diffusionTensor_apply {d : ℕ} (d₀ ρ : ℝ) (f : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    diffusionTensor d₀ ρ f i j = d₀ * ((1 - ρ) * (f i * f j) + if i = j then ρ else 0) := rfl

/-- `diffusionTensor d₀ ρ f` is symmetric (Hermitian over `ℝ`). -/
theorem diffusionTensor_isHermitian {d : ℕ} (d₀ ρ : ℝ) (f : EuclideanSpace ℝ (Fin d)) :
    (diffusionTensor d₀ ρ f).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, diffusionTensor_apply, eq_comm]
  ring

/-- `diffusionTensor d₀ ρ f` is positive definite whenever `0 < d₀`, `0 < ρ`, and `ρ ≤ 1`. -/
theorem diffusionTensor_posDef {d : ℕ} {d₀ ρ : ℝ} (hd₀ : 0 < d₀) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (f : EuclideanSpace ℝ (Fin d)) : (diffusionTensor d₀ ρ f).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (diffusionTensor_isHermitian d₀ ρ f) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ Matrix.mulVec (diffusionTensor d₀ ρ f) x =
      d₀ * ((1 - ρ) * (∑ i : Fin d, f i * x i) ^ 2 + ρ * ∑ i : Fin d, x i ^ 2) := by
    have hsplit : star x ⬝ᵥ Matrix.mulVec (diffusionTensor d₀ ρ f) x =
        (∑ i : Fin d, ∑ j : Fin d, x i * (d₀ * ((1 - ρ) * (f i * f j))) * x j) +
          (∑ i : Fin d, ∑ j : Fin d, x i * (d₀ * if i = j then ρ else 0) * x j) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, diffusionTensor_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcross : (∑ i : Fin d, ∑ j : Fin d, x i * (d₀ * ((1 - ρ) * (f i * f j))) * x j) =
        d₀ * ((1 - ρ) * (∑ i : Fin d, f i * x i) ^ 2) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hdiag : (∑ i : Fin d, ∑ j : Fin d, x i * (d₀ * if i = j then ρ else 0) * x j) =
        d₀ * (ρ * ∑ i : Fin d, x i ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : (∑ j : Fin d, x i * (d₀ * if i = j then ρ else 0) * x j) =
          ∑ j : Fin d, if i = j then x i * (d₀ * ρ) * x j else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      rw [hterm, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsplit, hcross, hdiag, mul_add]
  have hx_ne : ∃ i : Fin d, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hx_ne
  have hsum_pos : 0 < ∑ i : Fin d, x i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  rw [hquad]
  exact mul_pos hd₀ (add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hρ₁) (sq_nonneg _)) (mul_pos hρ₀ hsum_pos))

/-- Mean value `(∑ i, D i i) / d` of the diagonal entries of a `d × d` diffusion tensor `D`. -/
noncomputable def meanDiagDiffusion {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ i : Fin d, D i i) / d

/-- Definitional unfolding of `meanDiagDiffusion`. -/
theorem meanDiagDiffusion_def {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) :
    meanDiagDiffusion D = (∑ i : Fin d, D i i) / d := rfl

/-- Exact mean diagonal diffusivity `d₀ * (1 + ((d : ℝ) - 1) * ρ) / d` for a unit fiber vector
`‖f‖ = 1` in dimension `d`. -/
theorem meanDiagDiffusion_diffusionTensor {d : ℕ} (d₀ ρ : ℝ)
    {f : EuclideanSpace ℝ (Fin d)} (hf : ‖f‖ = 1) :
    meanDiagDiffusion (diffusionTensor d₀ ρ f) = d₀ * (1 + ((d : ℝ) - 1) * ρ) / d := by
  have hnormsq : ∑ i : Fin d, f i ^ 2 = 1 := by
    simpa [EuclideanSpace.real_norm_sq_eq, hf] using (EuclideanSpace.real_norm_sq_eq f).symm
  rw [meanDiagDiffusion_def]
  have hsum : ∑ i : Fin d, diffusionTensor d₀ ρ f i i = d₀ * (1 + ((d : ℝ) - 1) * ρ) := by
    simp only [diffusionTensor_apply, ↓reduceIte, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsq : ∑ i : Fin d, f i * f i = 1 := by
      simpa [sq] using hnormsq
    rw [hsq]
    ring
  rw [hsum]

/-- Two-dimensional specialization: for a unit fiber vector `f` in `EuclideanSpace ℝ (Fin 2)`,
`meanDiagDiffusion (diffusionTensor d₀ ρ f) = d₀ * (1 + ρ) / 2`. -/
theorem meanDiagDiffusion_diffusionTensor_two (d₀ ρ : ℝ) {f : EuclideanSpace ℝ (Fin 2)}
    (hf : ‖f‖ = 1) :
    meanDiagDiffusion (diffusionTensor d₀ ρ f) = d₀ * (1 + ρ) / 2 := by
  have h := meanDiagDiffusion_diffusionTensor (d := 2) d₀ ρ hf
  norm_num at h ⊢
  exact h

/-- Three-dimensional specialization: for a unit fiber vector `f` in `EuclideanSpace ℝ (Fin 3)`,
`meanDiagDiffusion (diffusionTensor d₀ ρ f) = d₀ * (1 + 2 * ρ) / 3`. -/
theorem meanDiagDiffusion_diffusionTensor_three (d₀ ρ : ℝ) {f : EuclideanSpace ℝ (Fin 3)}
    (hf : ‖f‖ = 1) :
    meanDiagDiffusion (diffusionTensor d₀ ρ f) = d₀ * (1 + 2 * ρ) / 3 := by
  have h := meanDiagDiffusion_diffusionTensor (d := 3) d₀ ρ hf
  norm_num at h ⊢
  exact h

/-- FPM interior-penalty parameter `η = p * (∑ i ∈ s, vol i * dBar i) / (∑ i ∈ s, vol i)`. -/
noncomputable def fpmPenalty (p : ℝ) {ι : Type*} (s : Finset ι) (vol dBar : ι → ℝ) : ℝ :=
  p * (∑ i ∈ s, vol i * dBar i) / (∑ i ∈ s, vol i)

/-- Definitional unfolding of `fpmPenalty`. -/
theorem fpmPenalty_def (p : ℝ) {ι : Type*} (s : Finset ι) (vol dBar : ι → ℝ) :
    fpmPenalty p s vol dBar = p * (∑ i ∈ s, vol i * dBar i) / (∑ i ∈ s, vol i) := rfl

/-- When the support-domain mean diagonal diffusivity is constant (`dBar i = c`) and total cell
volume is nonzero, `fpmPenalty p s vol dBar = p * c`. -/
theorem fpmPenalty_eq_mul_of_const {p c : ℝ} {ι : Type*} {s : Finset ι} {vol dBar : ι → ℝ}
    (hvol : ∑ i ∈ s, vol i ≠ 0) (hdBar : ∀ i ∈ s, dBar i = c) :
    fpmPenalty p s vol dBar = p * c := by
  rw [fpmPenalty_def]
  have hsum : ∑ i ∈ s, vol i * dBar i = (∑ i ∈ s, vol i) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hdBar i hi]
  rw [hsum, mul_div_assoc, mul_div_cancel_left₀ c hvol]

/-- Positive-cell-volume form: for a nonempty support `s` with `0 < vol i` and constant `dBar = c`,
`fpmPenalty p s vol dBar = p * c`. -/
theorem fpmPenalty_eq_mul_of_const_of_pos {p c : ℝ} {ι : Type*} {s : Finset ι} {vol dBar : ι → ℝ}
    (hs : s.Nonempty) (hvol : ∀ i ∈ s, 0 < vol i) (hdBar : ∀ i ∈ s, dBar i = c) :
    fpmPenalty p s vol dBar = p * c :=
  fpmPenalty_eq_mul_of_const (Finset.sum_pos hvol hs).ne' hdBar

/-- Strict positivity of `fpmPenalty` on nonempty supports with positive cell volumes, positive
penalty coefficient, and positive mean diagonal diffusivities. -/
theorem fpmPenalty_pos {p : ℝ} {ι : Type*} {s : Finset ι} {vol dBar : ι → ℝ}
    (hp : 0 < p) (hs : s.Nonempty) (hvol : ∀ i ∈ s, 0 < vol i) (hdBar : ∀ i ∈ s, 0 < dBar i) :
    0 < fpmPenalty p s vol dBar := by
  rw [fpmPenalty_def]
  have hnum : 0 < ∑ i ∈ s, vol i * dBar i :=
    Finset.sum_pos (fun i hi ↦ mul_pos (hvol i hi) (hdBar i hi)) hs
  have hden : 0 < ∑ i ∈ s, vol i := Finset.sum_pos hvol hs
  exact div_pos (mul_pos hp hnum) hden

/-- Exact 2D uniform/isotropic tissue penalty formula `η = p * d₀ * (1 + ρ) / 2` when cells in the
nonempty support have positive volume. -/
theorem fpmPenalty_uniform_two {p d₀ ρ : ℝ} {f : EuclideanSpace ℝ (Fin 2)} (hf : ‖f‖ = 1)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {vol : ι → ℝ} (hvol : ∀ i ∈ s, 0 < vol i) :
    fpmPenalty p s vol (fun _ ↦ meanDiagDiffusion (diffusionTensor d₀ ρ f)) =
      p * d₀ * (1 + ρ) / 2 := by
  rw [fpmPenalty_eq_mul_of_const_of_pos hs hvol (fun _ _ ↦ rfl),
    meanDiagDiffusion_diffusionTensor_two d₀ ρ hf]
  ring

/-- Exact 3D uniform/isotropic tissue penalty formula `η = p * d₀ * (1 + 2 * ρ) / 3` when cells in
the nonempty support have positive volume. -/
theorem fpmPenalty_uniform_three {p d₀ ρ : ℝ} {f : EuclideanSpace ℝ (Fin 3)} (hf : ‖f‖ = 1)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {vol : ι → ℝ} (hvol : ∀ i ∈ s, 0 < vol i) :
    fpmPenalty p s vol (fun _ ↦ meanDiagDiffusion (diffusionTensor d₀ ρ f)) =
      p * d₀ * (1 + 2 * ρ) / 3 := by
  rw [fpmPenalty_eq_mul_of_const_of_pos hs hvol (fun _ _ ↦ rfl),
    meanDiagDiffusion_diffusionTensor_three d₀ ρ hf]
  ring

/-- Specification of a cardiac monodomain spatial-box benchmark problem in `d` dimensions. -/
structure MonodomainBenchmark (d : ℕ) where
  /-- Rectangular tissue side lengths in each coordinate direction. -/
  lengths : Fin d → ℝ
  /-- Cardiac fiber orientation vector in `EuclideanSpace ℝ (Fin d)`. -/
  fiber : EuclideanSpace ℝ (Fin d)
  /-- Longitudinal diffusion coefficient along the fiber direction. -/
  d₀ : ℝ
  /-- Transverse-to-longitudinal conductivity ratio. -/
  ρ : ℝ
  /-- FPM interior-penalty coefficient. -/
  p : ℝ
  /-- Time integration step size. -/
  dt : ℝ
  /-- Total simulation duration when explicitly prescribed (`none` if run to full activation). -/
  tTotal : Option ℝ
  /-- Periodic stimulus frequency. -/
  freq : ℝ
  /-- Individual stimulus pulse duration. -/
  td : ℝ

/-- Open spatial box domain associated with a `MonodomainBenchmark d`. -/
noncomputable def MonodomainBenchmark.domain {d : ℕ} (s : MonodomainBenchmark d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  boxDomain s.lengths

/-- Definitional unfolding of `MonodomainBenchmark.domain`. -/
theorem MonodomainBenchmark.domain_def {d : ℕ} (s : MonodomainBenchmark d) :
    s.domain = boxDomain s.lengths := rfl

/-- Diffusion tensor associated with a `MonodomainBenchmark d`. -/
def MonodomainBenchmark.diffusion {d : ℕ} (s : MonodomainBenchmark d) : Matrix (Fin d) (Fin d) ℝ :=
  diffusionTensor s.d₀ s.ρ s.fiber

/-- Definitional unfolding of `MonodomainBenchmark.diffusion`. -/
theorem MonodomainBenchmark.diffusion_def {d : ℕ} (s : MonodomainBenchmark d) :
    s.diffusion = diffusionTensor s.d₀ s.ρ s.fiber := rfl

/-- Positivity and unit-fiber regularity predicate for a `MonodomainBenchmark d`. -/
def MonodomainBenchmark.HasPositiveParameters {d : ℕ} (s : MonodomainBenchmark d) : Prop :=
  (∀ i : Fin d, 0 < s.lengths i) ∧ ‖s.fiber‖ = 1 ∧ 0 < s.d₀ ∧ 0 < s.ρ ∧ s.ρ ≤ 1 ∧
    0 < s.p ∧ 0 < s.dt ∧ (∀ t ∈ s.tTotal, 0 < t) ∧ 0 < s.freq ∧ 0 < s.td

/-- Any `MonodomainBenchmark d` satisfying `HasPositiveParameters` has a nonempty open bounded
convex spatial domain and a symmetric positive definite diffusion tensor. -/
theorem MonodomainBenchmark.domain_and_diffusion_wellPosed {d : ℕ} {s : MonodomainBenchmark d}
    (hs : s.HasPositiveParameters) :
    s.domain.Nonempty ∧ IsOpen s.domain ∧ Convex ℝ s.domain ∧ Bornology.IsBounded s.domain ∧
      s.diffusion.PosDef := by
  refine ⟨(nonempty_boxDomain_iff s.lengths).mpr hs.1, isOpen_boxDomain s.lengths,
    convex_boxDomain s.lengths, isBounded_boxDomain s.lengths, ?_⟩
  exact diffusionTensor_posDef hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 s.fiber

end DomainsAndTensors

/-! ### 3. Section 3.1: 2D Ventricular Tissue Benchmark -/

section Ventricular2D

/-- Side lengths `[4, 4]` (cm) for the 2D human ventricular tissue benchmark. -/
def ventri2dLengths : Fin 2 → ℝ := ![4, 4]

/-- Fiber direction `e₀` (parallel to the x-axis) for the 2D ventricular tissue benchmark. -/
noncomputable def ventri2dFiber : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- Specification of the 2D human ventricular tissue benchmark (`4 × 4` cm, `d₀ = 0.0013` cm²/ms,
`ρ = 0.15`, `dt = 0.1` ms, `tTotal = 3` s, `freq = 1` Hz, `td = 1` ms) parameterized by penalty
coefficient `p`. -/
noncomputable def ventri2dSpec (p : ℝ) : MonodomainBenchmark 2 where
  lengths := ventri2dLengths
  fiber := ventri2dFiber
  d₀ := 13 / 10000
  ρ := 3 / 20
  p := p
  dt := 1 / 10
  tTotal := some 3
  freq := 1
  td := 1

/-- Tested nodal discretizations `ℓ ∈ {0.25, 0.5, 1, 2}` (mm) in the 2D ventricular benchmark. -/
def ventri2dSpacingsMm : Fin 4 → ℚ := ![1 / 4, 1 / 2, 1, 2]

/-- Dense FEM reference discretization `ℓ = 0.1` (mm) used for `CV_e` in the convergence study. -/
def ventri2dDenseSpacingMm : ℚ := 1 / 10

/-- Tested penalty coefficients `p ∈ {1, 2, 5, 10}` in the 2D ventricular benchmark. -/
def ventri2dPenalties : Fin 4 → ℚ := ![1, 2, 5, 10]

/-- `ventri2dSpacingsMm` is strictly increasing and strictly positive. -/
theorem ventri2dSpacingsMm_props :
    StrictMono ventri2dSpacingsMm ∧ ∀ i : Fin 4, 0 < ventri2dSpacingsMm i := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [ventri2dSpacingsMm] <;> norm_num
  · fin_cases i <;> simp [ventri2dSpacingsMm]

/-- `ventri2dPenalties` is strictly increasing and strictly positive. -/
theorem ventri2dPenalties_props :
    StrictMono ventri2dPenalties ∧ ∀ i : Fin 4, 0 < ventri2dPenalties i := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [ventri2dPenalties] <;> norm_num
  · fin_cases i <;> simp [ventri2dPenalties]

/-- `ventri2dFiber` has unit Euclidean norm. -/
theorem norm_ventri2dFiber : ‖ventri2dFiber‖ = 1 := by
  have h : ‖ventri2dFiber‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [ventri2dFiber]
  nlinarith [norm_nonneg ventri2dFiber]

/-- `ventri2dSpec p` satisfies all positivity and unit-fiber conditions whenever `0 < p`. -/
theorem ventri2dSpec_hasPositiveParameters {p : ℝ} (hp : 0 < p) :
    (ventri2dSpec p).HasPositiveParameters := by
  refine ⟨fun i ↦ ?_, norm_ventri2dFiber, by norm_num [ventri2dSpec], by norm_num [ventri2dSpec],
    by norm_num [ventri2dSpec], hp, by norm_num [ventri2dSpec], fun t ht ↦ ?_,
    by norm_num [ventri2dSpec], by norm_num [ventri2dSpec]⟩
  · fin_cases i <;> norm_num [ventri2dSpec, ventri2dLengths]
  · simp only [ventri2dSpec, Option.mem_def, Option.some.injEq] at ht; linarith

/-- For `0 < p`, `ventri2dSpec p` has a nonempty open bounded convex domain and positive definite
diffusion tensor. -/
theorem ventri2dSpec_wellPosed {p : ℝ} (hp : 0 < p) :
    (ventri2dSpec p).domain.Nonempty ∧ IsOpen (ventri2dSpec p).domain ∧
      Convex ℝ (ventri2dSpec p).domain ∧ Bornology.IsBounded (ventri2dSpec p).domain ∧
      (ventri2dSpec p).diffusion.PosDef :=
  MonodomainBenchmark.domain_and_diffusion_wellPosed (ventri2dSpec_hasPositiveParameters hp)

/-- Exact mean diagonal diffusivity `299 / 400000` cm²/ms for the 2D ventricular benchmark. -/
theorem ventri2d_meanDiagDiffusion (p : ℝ) :
    meanDiagDiffusion (ventri2dSpec p).diffusion = 299 / 400000 := by
  rw [MonodomainBenchmark.diffusion, ventri2dSpec]; dsimp only
  rw [meanDiagDiffusion_diffusionTensor_two _ _ norm_ventri2dFiber]; norm_num

/-- Exact 2D uniform penalty parameter `η = p * (299 / 400000)` cm²/ms for the 2D ventricular
benchmark on any nonempty support with positive cell volumes. -/
theorem ventri2d_penalty_eq (p : ℝ) {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {vol : ι → ℝ} (hvol : ∀ i ∈ s, 0 < vol i) :
    fpmPenalty p s vol (fun _ ↦ meanDiagDiffusion (ventri2dSpec p).diffusion) =
      p * (299 / 400000) := by
  rw [MonodomainBenchmark.diffusion, ventri2dSpec]; dsimp only
  rw [fpmPenalty_uniform_two norm_ventri2dFiber hs hvol]; ring

/-- Concrete exact 2D ventricular penalty parameters for `p ∈ {1, 2, 5, 10}`. -/
theorem ventri2d_penalty_values {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {vol : ι → ℝ}
    (hvol : ∀ i ∈ s, 0 < vol i) :
    fpmPenalty 1 s vol (fun _ ↦ meanDiagDiffusion (ventri2dSpec 1).diffusion) = 299 / 400000 ∧
    fpmPenalty 2 s vol (fun _ ↦ meanDiagDiffusion (ventri2dSpec 2).diffusion) = 299 / 200000 ∧
    fpmPenalty 5 s vol (fun _ ↦ meanDiagDiffusion (ventri2dSpec 5).diffusion) = 299 / 80000 ∧
    fpmPenalty 10 s vol (fun _ ↦ meanDiagDiffusion (ventri2dSpec 10).diffusion) = 299 / 40000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [ventri2d_penalty_eq _ hs hvol] <;> norm_num

/-- Reported maximum and minimum FPM-vs-FEM percentage differences in `CV` and `APD_90` in the 2D
ventricular tissue study: `7.1% ≤ 116.9%` for `CV`, and `0.0% ≤ 2.7%` for `APD_90`. -/
def ventri2dMinCVPercentDiff : ℚ := 71 / 10

/-- Maximum FPM-vs-FEM percentage difference in `CV` (`116.9%`, at `ℓ = 2` mm, `p = 10`). -/
def ventri2dMaxCVPercentDiff : ℚ := 1169 / 10

/-- Minimum FPM-vs-FEM percentage difference in `APD_90` (`0.0%`, at `ℓ = 0.25` mm, `p = 1`). -/
def ventri2dMinAPD90PercentDiff : ℚ := 0

/-- Maximum FPM-vs-FEM percentage difference in `APD_90` (`2.7%`, at `ℓ = 2` mm, `p = 10`). -/
def ventri2dMaxAPD90PercentDiff : ℚ := 27 / 10

/-- Ordering of the reported minimum and maximum percentage differences in the 2D ventricular
benchmark. -/
theorem ventri2d_reported_percentDiff_bounds :
    0 ≤ ventri2dMinCVPercentDiff ∧ ventri2dMinCVPercentDiff < ventri2dMaxCVPercentDiff ∧
      0 ≤ ventri2dMinAPD90PercentDiff ∧
      ventri2dMinAPD90PercentDiff < ventri2dMaxAPD90PercentDiff := by
  norm_num [ventri2dMinCVPercentDiff, ventri2dMaxCVPercentDiff,
    ventri2dMinAPD90PercentDiff, ventri2dMaxAPD90PercentDiff]

end Ventricular2D

/-! ### 4. Section 3.2: 2D Atrial Tissue with Acetylcholine (ACh) -/

section Atrial2D

/-- Specification of the 2D human atrial tissue benchmark (`4 × 4` cm, `d₀ = 0.0035` cm²/ms,
`ρ = 0.5`, `p = 1`, `dt = 0.05` ms, `tTotal = 3` s, `freq = 1` Hz, `td = 1` ms). -/
noncomputable def atria2dSpec : MonodomainBenchmark 2 where
  lengths := ventri2dLengths
  fiber := ventri2dFiber
  d₀ := 35 / 10000
  ρ := 1 / 2
  p := 1
  dt := 1 / 20
  tTotal := some 3
  freq := 1
  td := 1

/-- Uniform nodal spacing `ℓ = 0.25` (mm) used in the 2D atrial ACh benchmark. -/
def atria2dSpacingMm : ℚ := 1 / 4

/-- Tested acetylcholine concentrations `C_ACh ∈ {0.02, 0.04, 0.06, 0.08, 0.10}` (μM). -/
def atria2dAChConcentrations : Fin 5 → ℚ := ![1 / 50, 2 / 50, 3 / 50, 4 / 50, 5 / 50]

/-- `atria2dAChConcentrations` is strictly increasing and lies in `[1/50, 1/10]`. -/
theorem atria2dAChConcentrations_props :
    StrictMono atria2dAChConcentrations ∧
      ∀ i : Fin 5, 1 / 50 ≤ atria2dAChConcentrations i ∧ atria2dAChConcentrations i ≤ 1 / 10 := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [atria2dAChConcentrations] <;> norm_num
  · fin_cases i <;> norm_num [atria2dAChConcentrations]

/-- `atria2dSpec` satisfies all positivity and unit-fiber conditions. -/
theorem atria2dSpec_hasPositiveParameters : atria2dSpec.HasPositiveParameters := by
  refine ⟨fun i ↦ ?_, norm_ventri2dFiber, by norm_num [atria2dSpec], by norm_num [atria2dSpec],
    by norm_num [atria2dSpec], by norm_num [atria2dSpec], by norm_num [atria2dSpec],
    fun t ht ↦ ?_, by norm_num [atria2dSpec], by norm_num [atria2dSpec]⟩
  · fin_cases i <;> norm_num [atria2dSpec, ventri2dLengths]
  · simp only [atria2dSpec, Option.mem_def, Option.some.injEq] at ht; linarith

/-- `atria2dSpec` has a nonempty open bounded convex domain and positive definite diffusion
tensor. -/
theorem atria2dSpec_wellPosed :
    atria2dSpec.domain.Nonempty ∧ IsOpen atria2dSpec.domain ∧
      Convex ℝ atria2dSpec.domain ∧ Bornology.IsBounded atria2dSpec.domain ∧
      atria2dSpec.diffusion.PosDef :=
  MonodomainBenchmark.domain_and_diffusion_wellPosed atria2dSpec_hasPositiveParameters

/-- Exact mean diagonal diffusivity `21 / 8000` cm²/ms for the 2D atrial benchmark. -/
theorem atria2d_meanDiagDiffusion :
    meanDiagDiffusion atria2dSpec.diffusion = 21 / 8000 := by
  rw [MonodomainBenchmark.diffusion, atria2dSpec]; dsimp only
  rw [meanDiagDiffusion_diffusionTensor_two _ _ norm_ventri2dFiber]; norm_num

/-- Exact 2D uniform penalty parameter `η = 21 / 8000` cm²/ms (`p = 1`) for the 2D atrial
benchmark on any nonempty support with positive cell volumes. -/
theorem atria2d_penalty_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {vol : ι → ℝ}
    (hvol : ∀ i ∈ s, 0 < vol i) :
    fpmPenalty atria2dSpec.p s vol (fun _ ↦ meanDiagDiffusion atria2dSpec.diffusion) =
      21 / 8000 := by
  rw [MonodomainBenchmark.diffusion, atria2dSpec]; dsimp only
  rw [fpmPenalty_uniform_two norm_ventri2dFiber hs hvol]; norm_num

/-- Minimum FPM APD shortening (`19` ms at `C_ACh = 0.02` μM) in the 2D atrial tissue study. -/
def atria2dAPDShorteningMin : ℚ := 19

/-- Maximum FPM APD shortening (`38` ms at `C_ACh = 0.10` μM) in the 2D atrial tissue study. -/
def atria2dAPDShorteningMax : ℚ := 38

/-- Reported maximum FPM-vs-FEM difference (`2` ms) for ACh-induced APD shortening. -/
def atria2dAPDShorteningDiffBound : ℚ := 2

/-- Literature upper bound (`40` ms) for APD shortening at `C_ACh = 0.10` μM. -/
def atria2dAPDShorteningLitBound : ℚ := 40

/-- Every monotone APD shortening profile across the five tested ACh concentrations with endpoints
`19` ms and `38` ms satisfies `19 ≤ ΔAPD i ≤ 38` and `ΔAPD i < 40`. -/
theorem atria2d_apdShortening_range_and_litBound {deltaAPD : Fin 5 → ℝ}
    (hmono : Monotone deltaAPD) (hmin : deltaAPD 0 = (atria2dAPDShorteningMin : ℝ))
    (hmax : deltaAPD 4 = (atria2dAPDShorteningMax : ℝ)) (i : Fin 5) :
    (atria2dAPDShorteningMin : ℝ) ≤ deltaAPD i ∧
      deltaAPD i ≤ (atria2dAPDShorteningMax : ℝ) ∧
      deltaAPD i < (atria2dAPDShorteningLitBound : ℝ) := by
  have hlo : (atria2dAPDShorteningMin : ℝ) ≤ deltaAPD i := hmin ▸ hmono (Fin.zero_le i)
  have hhi : deltaAPD i ≤ (atria2dAPDShorteningMax : ℝ) := hmax ▸ hmono (Fin.le_last i)
  have hlit : (atria2dAPDShorteningMax : ℝ) < (atria2dAPDShorteningLitBound : ℝ) := by
    norm_num [atria2dAPDShorteningMax, atria2dAPDShorteningLitBound]
  exact ⟨hlo, hhi, lt_of_le_of_lt hhi hlit⟩

/-- Combining the FPM APD shortening range `[19, 38]` ms with the reported FEM agreement bound
`|ΔAPD_FPM - ΔAPD_FEM| ≤ 2` ms confines FEM APD shortening to `[17, 40]` ms. -/
theorem atria2d_fem_apdShortening_bound_of_fpm_diff {deltaFPM deltaFEM : Fin 5 → ℝ}
    (hrange : ∀ i : Fin 5,
      (atria2dAPDShorteningMin : ℝ) ≤ deltaFPM i ∧
        deltaFPM i ≤ (atria2dAPDShorteningMax : ℝ))
    (hdiff : ∀ i : Fin 5, |deltaFPM i - deltaFEM i| ≤ (atria2dAPDShorteningDiffBound : ℝ))
    (i : Fin 5) :
    (17 : ℝ) ≤ deltaFEM i ∧ deltaFEM i ≤ (atria2dAPDShorteningLitBound : ℝ) := by
  have h1 := (hrange i).1
  have h2 := (hrange i).2
  have hd := abs_le.mp (hdiff i)
  norm_num [atria2dAPDShorteningMin, atria2dAPDShorteningMax, atria2dAPDShorteningDiffBound,
    atria2dAPDShorteningLitBound] at h1 h2 hd ⊢
  exact ⟨by linarith, by linarith⟩

end Atrial2D

/-! ### 5. Section 3.3: 3D Niederer Cuboid Benchmark and Table `tab:bench` -/

section Cuboid3D

/-- Cuboid tissue side lengths `[3, 7, 20]` (mm) in the 3D Niederer benchmark. -/
def cuboid3dLengths : Fin 3 → ℝ := ![3, 7, 20]

/-- Fiber direction `e₂` (parallel to the Z-axis) in the 3D Niederer cuboid benchmark. -/
noncomputable def cuboid3dFiber : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

/-- Specification of the 3D cuboid verification benchmark (`3 × 7 × 20` mm, `d₀ = 0.00115` cm²/ms,
`ρ = 0.12`, `p = 1`, `dt = 0.1` ms, `freq = 1` Hz, `td = 2` ms). -/
noncomputable def cuboid3dBenchmark : MonodomainBenchmark 3 where
  lengths := cuboid3dLengths
  fiber := cuboid3dFiber
  d₀ := 115 / 100000
  ρ := 3 / 25
  p := 1
  dt := 1 / 10
  tTotal := none
  freq := 1
  td := 2

/-- Side lengths `[3/2, 3/2, 3/2]` (mm) of the stimulus cube at corner `P1`. -/
noncomputable def cuboid3dStimLengths : Fin 3 → ℝ := ![3 / 2, 3 / 2, 3 / 2]

/-- Closed stimulus cubic region `[0, 3/2]^3` (mm) located at corner `P1` of the 3D cuboid. -/
noncomputable def cuboid3dStimRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  EuclideanSpace.equiv (Fin 3) ℝ ⁻¹' Set.pi Set.univ (fun i ↦ Set.Icc 0 (cuboid3dStimLengths i))

/-- Stimulus amplitude `50` (mA) applied on `cuboid3dStimRegion`. -/
def cuboid3dStimAmplitudeMa : ℚ := 50

/-- Tested nodal discretizations `h ∈ {0.5, 0.2, 0.1}` (mm) in the 3D cuboid benchmark. -/
def cuboid3dSpacingsMm : Fin 3 → ℚ := ![1 / 2, 1 / 5, 1 / 10]

/-- `cuboid3dSpacingsMm` is strictly decreasing and strictly positive. -/
theorem cuboid3dSpacingsMm_props :
    StrictAnti cuboid3dSpacingsMm ∧ ∀ i : Fin 3, 0 < cuboid3dSpacingsMm i := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [cuboid3dSpacingsMm] <;> norm_num
  · fin_cases i <;> simp [cuboid3dSpacingsMm]

/-- `cuboid3dFiber` has unit Euclidean norm. -/
theorem norm_cuboid3dFiber : ‖cuboid3dFiber‖ = 1 := by
  have h : ‖cuboid3dFiber‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [cuboid3dFiber]
  nlinarith [norm_nonneg cuboid3dFiber]

/-- `cuboid3dBenchmark` satisfies all positivity and unit-fiber conditions. -/
theorem cuboid3dBenchmark_hasPositiveParameters : cuboid3dBenchmark.HasPositiveParameters := by
  refine ⟨fun i ↦ ?_, norm_cuboid3dFiber, by norm_num [cuboid3dBenchmark],
    by norm_num [cuboid3dBenchmark], by norm_num [cuboid3dBenchmark],
    by norm_num [cuboid3dBenchmark], by norm_num [cuboid3dBenchmark],
    fun t ht ↦ ?_, by norm_num [cuboid3dBenchmark], by norm_num [cuboid3dBenchmark]⟩
  · fin_cases i <;> norm_num [cuboid3dBenchmark, cuboid3dLengths]
  · simp [cuboid3dBenchmark] at ht

/-- `cuboid3dBenchmark` has a nonempty open bounded convex domain and positive definite diffusion
tensor. -/
theorem cuboid3dBenchmark_wellPosed :
    cuboid3dBenchmark.domain.Nonempty ∧ IsOpen cuboid3dBenchmark.domain ∧
      Convex ℝ cuboid3dBenchmark.domain ∧ Bornology.IsBounded cuboid3dBenchmark.domain ∧
      cuboid3dBenchmark.diffusion.PosDef :=
  MonodomainBenchmark.domain_and_diffusion_wellPosed cuboid3dBenchmark_hasPositiveParameters

/-- Exact mean diagonal diffusivity `713 / 1500000` cm²/ms for the 3D cuboid benchmark. -/
theorem cuboid3d_meanDiagDiffusion :
    meanDiagDiffusion cuboid3dBenchmark.diffusion = 713 / 1500000 := by
  rw [MonodomainBenchmark.diffusion, cuboid3dBenchmark]; dsimp only
  rw [meanDiagDiffusion_diffusionTensor_three _ _ norm_cuboid3dFiber]; norm_num

/-- Exact 3D uniform penalty parameter `η = 713 / 1500000` cm²/ms (`p = 1`) for the 3D cuboid
benchmark on any nonempty support with positive cell volumes. -/
theorem cuboid3d_penalty_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {vol : ι → ℝ}
    (hvol : ∀ i ∈ s, 0 < vol i) :
    fpmPenalty cuboid3dBenchmark.p s vol (fun _ ↦ meanDiagDiffusion cuboid3dBenchmark.diffusion) =
      713 / 1500000 := by
  rw [MonodomainBenchmark.diffusion, cuboid3dBenchmark]; dsimp only
  rw [fpmPenalty_uniform_three norm_cuboid3dFiber hs hvol]; norm_num

/-- The open interior `(0, 3/2)^3` of the stimulus cube lies inside `cuboid3dBenchmark.domain`, and
the closed stimulus cube `[0, 3/2]^3` lies inside the closed cuboid `[0, 3] × [0, 7] × [0, 20]`. -/
theorem cuboid3dStimRegion_inclusions :
    boxDomain cuboid3dStimLengths ⊆ cuboid3dBenchmark.domain ∧
      cuboid3dStimRegion ⊆
        EuclideanSpace.equiv (Fin 3) ℝ ⁻¹'
          Set.pi Set.univ (fun i ↦ Set.Icc 0 (cuboid3dBenchmark.lengths i)) := by
  have hle : ∀ i : Fin 3, cuboid3dStimLengths i ≤ cuboid3dBenchmark.lengths i := fun i ↦ by
    fin_cases i <;> norm_num [cuboid3dStimLengths, cuboid3dBenchmark, cuboid3dLengths]
  refine ⟨fun x hx ↦ (mem_boxDomain_iff _ x).mpr fun i ↦
      ⟨((mem_boxDomain_iff _ x).mp hx i).1, ((mem_boxDomain_iff _ x).mp hx i).2.trans_le (hle i)⟩,
    fun x hx i _ ↦ ⟨(hx i (Set.mem_univ i)).1, (hx i (Set.mem_univ i)).2.trans (hle i)⟩⟩

/-- FPM activation times (ms) in the 3D cuboid benchmark for spacings `h ∈ {0.5, 0.2, 0.1}` mm
(row indices `0, 1, 2`) at points `P1..P8, C` (column indices `0..8`). -/
def cuboidFPMTime : Fin 3 → Fin 9 → ℚ
  | 0 => ![1, 40, 10, 40, 33, 53, 36, 54, 25]
  | 1 => ![1, 30, 8, 31, 22, 39, 25, 40, 19]
  | 2 => ![1, 29, 7, 30, 22, 37, 24, 38, 18]

/-- FEM activation times (ms) in the 3D cuboid benchmark for spacings `h ∈ {0.5, 0.2, 0.1}` mm
(row indices `0, 1, 2`) at points `P1..P8, C` (column indices `0..8`). -/
def cuboidFEMTime : Fin 3 → Fin 9 → ℚ
  | 0 => ![1, 49, 22, 58, 94, 109, 98, 111, 54]
  | 1 => ![1, 31, 11, 35, 35, 51, 39, 54, 25]
  | 2 => ![1, 29, 8, 31, 27, 41, 29, 43, 20]

/-- All recorded FPM and FEM cuboid activation times are strictly positive (`≥ 1` ms). -/
theorem cuboid_times_pos :
    ∀ i : Fin 3, ∀ j : Fin 9, 1 ≤ cuboidFPMTime i j ∧ 1 ≤ cuboidFEMTime i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [cuboidFPMTime, cuboidFEMTime]

/-- Exact coarse-to-fine comparisons at `P7` (index `6`):
- FEM ratio `98 / 29 > 2` (specifically in `(3.37, 3.38)`) and relative increase
  `(98 - 29) / 29 = 69 / 29 ∈ (2.37, 2.38)`;
- FPM ratio `36 / 24 = 3 / 2` (`1.5`) and relative increase `(36 - 24) / 24 = 1 / 2`. -/
theorem cuboid_p7_ratios_and_relative_increases :
    cuboidFEMTime 0 6 / cuboidFEMTime 2 6 = 98 / 29 ∧
    (2 : ℚ) < cuboidFEMTime 0 6 / cuboidFEMTime 2 6 ∧
    (337 / 100 : ℚ) < cuboidFEMTime 0 6 / cuboidFEMTime 2 6 ∧
    cuboidFEMTime 0 6 / cuboidFEMTime 2 6 < 338 / 100 ∧
    (cuboidFEMTime 0 6 - cuboidFEMTime 2 6) / cuboidFEMTime 2 6 = 69 / 29 ∧
    (237 / 100 : ℚ) < (cuboidFEMTime 0 6 - cuboidFEMTime 2 6) / cuboidFEMTime 2 6 ∧
    (cuboidFEMTime 0 6 - cuboidFEMTime 2 6) / cuboidFEMTime 2 6 < 238 / 100 ∧
    cuboidFPMTime 0 6 / cuboidFPMTime 2 6 = 3 / 2 ∧
    (cuboidFPMTime 0 6 - cuboidFPMTime 2 6) / cuboidFPMTime 2 6 = 1 / 2 := by
  norm_num [cuboidFEMTime, cuboidFPMTime]

/-- At the coarsest spacing `h = 0.5` mm (row `0`), FPM activation time is at most FEM activation
time at every evaluation point, and strictly smaller at `P2..P8, C`. -/
theorem cuboid_fpm_le_fem_coarse :
    (∀ j : Fin 9, cuboidFPMTime 0 j ≤ cuboidFEMTime 0 j) ∧
      (∀ j : Fin 9, 0 < j.val → cuboidFPMTime 0 j < cuboidFEMTime 0 j) := by
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · fin_cases j <;> norm_num [cuboidFPMTime, cuboidFEMTime]
  · fin_cases j <;> simp_all [cuboidFPMTime, cuboidFEMTime] <;> norm_num

/-- Across every tested spacing `h ∈ {0.5, 0.2, 0.1}` mm and all evaluation points `P1..P8, C`,
FPM activation times never exceed FEM activation times. -/
theorem cuboid_fpm_le_fem_all :
    ∀ i : Fin 3, ∀ j : Fin 9, cuboidFPMTime i j ≤ cuboidFEMTime i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [cuboidFPMTime, cuboidFEMTime]

/-- Both FPM and FEM activation times are monotone increasing with spacing coarsening
(`t(0.1) ≤ t(0.2) ≤ t(0.5)`) across all 9 evaluation points. -/
theorem cuboid_monotone_in_spacing :
    ∀ j : Fin 9,
      cuboidFPMTime 2 j ≤ cuboidFPMTime 1 j ∧ cuboidFPMTime 1 j ≤ cuboidFPMTime 0 j ∧
      cuboidFEMTime 2 j ≤ cuboidFEMTime 1 j ∧ cuboidFEMTime 1 j ≤ cuboidFEMTime 0 j := by
  intro j; fin_cases j <;> norm_num [cuboidFPMTime, cuboidFEMTime]

/-- At every evaluation point `P1..P8, C`, the discretization step change `|t(0.2) - t(0.1)|` for
FPM is at most that for FEM (and strictly smaller at `P2..P8, C`). -/
theorem cuboid_fpm_refinement_diff_le_fem :
    (∀ j : Fin 9,
      |cuboidFPMTime 1 j - cuboidFPMTime 2 j| ≤ |cuboidFEMTime 1 j - cuboidFEMTime 2 j|) ∧
    (∀ j : Fin 9, 0 < j.val →
      |cuboidFPMTime 1 j - cuboidFPMTime 2 j| < |cuboidFEMTime 1 j - cuboidFEMTime 2 j|) := by
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · fin_cases j <;> norm_num [cuboidFPMTime, cuboidFEMTime]
  · fin_cases j <;> simp_all [cuboidFPMTime, cuboidFEMTime] <;> norm_num

/-- At every evaluation point `P1..P8, C`, the relative change `|(t(0.2) - t(0.1)) / t(0.1)|`
between `h = 0.2` mm and `h = 0.1` mm is smaller for FPM than for FEM (strictly at `P2..P8, C`). -/
theorem cuboid_fpm_refinement_relErr_le_fem :
    ∀ j : Fin 9,
      |relativeConductionError (cuboidFPMTime 1 j : ℝ) (cuboidFPMTime 2 j : ℝ)| ≤
        |relativeConductionError (cuboidFEMTime 1 j : ℝ) (cuboidFEMTime 2 j : ℝ)| := by
  intro j; rw [relativeConductionError_def, relativeConductionError_def]
  fin_cases j <;> norm_num [cuboidFPMTime, cuboidFEMTime]

/-- At the distal points `P5..P8` (indices `4..7`), the coarse-to-fine ratio `t(0.5) / t(0.1)` is
at most `3 / 2` for FPM, whereas it exceeds `5 / 2` for FEM. -/
theorem cuboid_p5_to_p8_coarse_ratio (j : Fin 9) (hj₁ : 4 ≤ j.val) (hj₂ : j.val ≤ 7) :
    cuboidFPMTime 0 j / cuboidFPMTime 2 j ≤ 3 / 2 ∧
      5 / 2 < cuboidFEMTime 0 j / cuboidFEMTime 2 j := by
  fin_cases j <;> simp_all [cuboidFPMTime, cuboidFEMTime] <;> norm_num

end Cuboid3D

/-! ### 6. Section 3.4: 3D Biventricular Infarction Model and Execution Times -/

section BiventricularAndTimings

/-- Number of nodes (`70521`) in the 3D porcine biventricular tetrahedral mesh. -/
def biventriMeshNodes : ℕ := 70521

/-- Number of tetrahedral elements (`311150`) in the 3D porcine biventricular mesh. -/
def biventriMeshElements : ℕ := 311150

/-- Endocardial cell fraction (`50% = 1/2`) in the 3D biventricular model. -/
def biventriEndoRatio : ℚ := 1 / 2

/-- Midmyocardial cell fraction (`20% = 1/5`) in the 3D biventricular model. -/
def biventriMidRatio : ℚ := 1 / 5

/-- Epicardial cell fraction (`30% = 3/10`) in the 3D biventricular model. -/
def biventriEpiRatio : ℚ := 3 / 10

/-- The endocardium:midmyocardium:epicardium partition satisfies `50:20:30` and sums to `1`. -/
theorem biventriTissueRatio_props :
    biventriEndoRatio + biventriMidRatio + biventriEpiRatio = 1 ∧
      biventriEndoRatio = 50 / 100 ∧ biventriMidRatio = 20 / 100 ∧
      biventriEpiRatio = 30 / 100 := by
  norm_num [biventriEndoRatio, biventriMidRatio, biventriEpiRatio]

/-- FPM penalty coefficient `p = 1.5 = 3/2` used in the 3D biventricular simulation. -/
def biventriPenalty : ℚ := 3 / 2

/-- Mean basal-pacing local activation time (ms) for FPM (`170` ms). -/
def biventriBasalMeanLAT_FPM : ℚ := 170

/-- Mean basal-pacing local activation time (ms) for FEM (`173` ms). -/
def biventriBasalMeanLAT_FEM : ℚ := 173

/-- Mean apical-pacing local activation time (ms) for FPM (`151` ms). -/
def biventriApicalMeanLAT_FPM : ℚ := 151

/-- Mean apical-pacing local activation time (ms) for FEM (`148` ms). -/
def biventriApicalMeanLAT_FEM : ℚ := 148

/-- Quantitative mean LAT comparisons: FPM and FEM differ by `3` ms (`< 2.1%` relative) for both
basal and apical pacing, and apical pacing produces shorter mean LAT than basal pacing. -/
theorem biventriMeanLAT_comparisons :
    |biventriBasalMeanLAT_FPM - biventriBasalMeanLAT_FEM| = 3 ∧
    |biventriApicalMeanLAT_FPM - biventriApicalMeanLAT_FEM| = 3 ∧
    |relativeConductionError (biventriBasalMeanLAT_FPM : ℝ) (biventriBasalMeanLAT_FEM : ℝ)| <
      1 / 50 ∧
    |relativeConductionError (biventriApicalMeanLAT_FPM : ℝ) (biventriApicalMeanLAT_FEM : ℝ)| <
      1 / 48 ∧
    biventriApicalMeanLAT_FPM < biventriBasalMeanLAT_FPM ∧
    biventriApicalMeanLAT_FEM < biventriBasalMeanLAT_FEM := by
  rw [relativeConductionError_def, relativeConductionError_def]
  norm_num [biventriBasalMeanLAT_FPM, biventriBasalMeanLAT_FEM,
    biventriApicalMeanLAT_FPM, biventriApicalMeanLAT_FEM]

/-- FEM execution times (min) for the 2D ventricular tissue benchmark across spacings
`ℓ ∈ {2, 1, 0.5, 0.25}` mm (indices `0..3`, coarsest to finest). -/
def ventri2dFEMExecTime : Fin 4 → ℚ := ![87 / 100, 152 / 100, 370 / 100, 1233 / 100]

/-- FPM execution times (min) for the 2D ventricular tissue benchmark by spacing
`ℓ ∈ {2, 1, 0.5, 0.25}` mm (row index) and penalty `p ∈ {1, 2, 5, 10}` (column index). -/
def ventri2dFPMExecTime : Fin 4 → Fin 4 → ℚ
  | 0 => ![90 / 100, 95 / 100, 88 / 100, 84 / 100]
  | 1 => ![159 / 100, 163 / 100, 151 / 100, 151 / 100]
  | 2 => ![365 / 100, 377 / 100, 376 / 100, 421 / 100]
  | 3 => ![1246 / 100, 1247 / 100, 1498 / 100, 1726 / 100]

/-- Acetylcholine concentrations `0.00, 0.02, 0.04, 0.06, 0.08, 0.10` (μM) in the timing table. -/
def atria2dAChExecConcentrations : Fin 6 → ℚ := ![0, 1 / 50, 2 / 50, 3 / 50, 4 / 50, 5 / 50]

/-- FEM execution times (min) for the 2D atrial tissue benchmark across ACh concentrations. -/
def atria2dFEMExecTime : Fin 6 → ℚ :=
  ![1304 / 100, 1382 / 100, 1326 / 100, 1362 / 100, 1462 / 100, 1326 / 100]

/-- FPM execution times (min) for the 2D atrial tissue benchmark across ACh concentrations. -/
def atria2dFPMExecTime : Fin 6 → ℚ :=
  ![1521 / 100, 1549 / 100, 1542 / 100, 1467 / 100, 1593 / 100, 1461 / 100]

/-- FEM execution times (min) for the 3D cuboid benchmark across `ℓ ∈ {0.5, 0.2, 0.1}` mm. -/
def cuboidFEMExecTime : Fin 3 → ℚ := ![35 / 100, 294 / 100, 2790 / 100]

/-- FPM execution times (min) for the 3D cuboid benchmark across `ℓ ∈ {0.5, 0.2, 0.1}` mm. -/
def cuboidFPMExecTime : Fin 3 → ℚ := ![38 / 100, 326 / 100, 2925 / 100]

/-- FEM execution times (min) for the 3D biventricular model (index `0` = basal, `1` = apical). -/
def biventriFEMExecTime : Fin 2 → ℚ := ![937 / 100, 915 / 100]

/-- FPM execution times (min) for the 3D biventricular model (index `0` = basal, `1` = apical). -/
def biventriFPMExecTime : Fin 2 → ℚ := ![1152 / 100, 1146 / 100]

/-- All execution times recorded across the four numerical benchmarks are strictly positive. -/
theorem tableTimes_pos :
    (∀ i : Fin 4, 0 < ventri2dFEMExecTime i) ∧
    (∀ i j : Fin 4, 0 < ventri2dFPMExecTime i j) ∧
    (∀ i : Fin 6, 0 < atria2dFEMExecTime i ∧ 0 < atria2dFPMExecTime i) ∧
    (∀ i : Fin 3, 0 < cuboidFEMExecTime i ∧ 0 < cuboidFPMExecTime i) ∧
    (∀ i : Fin 2, 0 < biventriFEMExecTime i ∧ 0 < biventriFPMExecTime i) := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> norm_num [ventri2dFEMExecTime]
  · fin_cases i <;> fin_cases j <;> norm_num [ventri2dFPMExecTime]
  · fin_cases i <;> norm_num [atria2dFEMExecTime, atria2dFPMExecTime]
  · fin_cases i <;> norm_num [cuboidFEMExecTime, cuboidFPMExecTime]
  · fin_cases i <;> norm_num [biventriFEMExecTime, biventriFPMExecTime]

/-- In the 2D ventricular tissue benchmark, FEM execution time and FPM execution time (for every
penalty `p ∈ {1, 2, 5, 10}`) strictly increase under nodal refinement (`ℓ = 2` to `0.25` mm). -/
theorem ventri2d_execTime_strictMono_refinement :
    StrictMono ventri2dFEMExecTime ∧ ∀ j : Fin 4, StrictMono (fun i ↦ ventri2dFPMExecTime i j) := by
  refine ⟨fun a b hab ↦ ?_, fun j a b hab ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all [ventri2dFEMExecTime] <;> norm_num
  · fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp_all [ventri2dFPMExecTime] <;> norm_num

/-- At the finest 2D ventricular spacing `ℓ = 0.25` mm (row `3`), FPM execution time strictly
increases across `p ∈ {1, 2, 5, 10}`, and in particular `t_FPM(p = 1) < t_FPM(p = 10)`. -/
theorem ventri2d_finest_execTime_strictMono_penalty :
    StrictMono (ventri2dFPMExecTime 3) ∧
      ventri2dFPMExecTime 3 0 < ventri2dFPMExecTime 3 3 := by
  refine ⟨fun a b hab ↦ ?_, by norm_num [ventri2dFPMExecTime]⟩
  fin_cases a <;> fin_cases b <;> simp_all [ventri2dFPMExecTime] <;> norm_num

/-- In the 2D atrial ACh benchmark, FPM execution times exceed FEM times by at most `2.17` min
(less than `17%` overhead across all concentrations). -/
theorem atria2d_execTime_bounds :
    ∀ i : Fin 6,
      atria2dFEMExecTime i < atria2dFPMExecTime i ∧
      atria2dFPMExecTime i - atria2dFEMExecTime i ≤ 217 / 100 ∧
      atria2dFPMExecTime i / atria2dFEMExecTime i < 117 / 100 := by
  intro i; fin_cases i <;> norm_num [atria2dFEMExecTime, atria2dFPMExecTime]

/-- In the 3D cuboid benchmark, both FEM and FPM execution times strictly increase under mesh
refinement, and FPM overhead relative to FEM remains below `11%` across all spacings (and below
`5%` at `h = 0.1` mm). -/
theorem cuboid_execTime_bounds :
    StrictMono cuboidFEMExecTime ∧ StrictMono cuboidFPMExecTime ∧
    (∀ i : Fin 3, cuboidFEMExecTime i < cuboidFPMExecTime i ∧
      cuboidFPMExecTime i / cuboidFEMExecTime i < 111 / 100) ∧
    cuboidFPMExecTime 2 / cuboidFEMExecTime 2 < 105 / 100 := by
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_, fun i ↦ ?_, by
    norm_num [cuboidFPMExecTime, cuboidFEMExecTime]⟩
  · fin_cases a <;> fin_cases b <;> simp_all [cuboidFEMExecTime] <;> norm_num
  · fin_cases a <;> fin_cases b <;> simp_all [cuboidFPMExecTime] <;> norm_num
  · fin_cases i <;> norm_num [cuboidFPMExecTime, cuboidFEMExecTime]

/-- In the 3D biventricular infarction benchmark, apical pacing runs faster than basal pacing for
both FEM and FPM, and FPM overhead relative to FEM remains below `26%`. -/
theorem biventri_execTime_bounds :
    biventriFEMExecTime 1 < biventriFEMExecTime 0 ∧
    biventriFPMExecTime 1 < biventriFPMExecTime 0 ∧
    ∀ i : Fin 2, biventriFEMExecTime i < biventriFPMExecTime i ∧
      biventriFPMExecTime i / biventriFEMExecTime i < 126 / 100 := by
  refine ⟨by norm_num [biventriFEMExecTime], by norm_num [biventriFPMExecTime], fun i ↦ ?_⟩
  fin_cases i <;> norm_num [biventriFEMExecTime, biventriFPMExecTime]

end BiventricularAndTimings

end Papers.arxiv_2111_06975
