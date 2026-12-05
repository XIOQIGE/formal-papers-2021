module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher L Duston, "Metrics on End-Periodic Manifolds as Models for Dark Matter",
arXiv:2109.00477 (v1), https://arxiv.org/abs/2109.00477.
Original paper copyright (c) 2021 Christopher L Duston, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2109_00477.ExoticFLRW

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Anisotropic Matter Models, Conservation Laws, and Energy Conditions for Exotic FLRW

Formalization of Section 5 (``, lines 167–299) of arXiv:2109.00477v1
on canonical 4-dimensional Lorentzian manifolds (`ContMDiffNondegenerateMetric`,
`IsLorentzianMetric 3`, `einsteinOp`, `divBilin`, `WeakEnergyCondition`) under standard Lean
axioms:

* **Hawking–Ellis Type I stress-energy tensor** (``, lines 170–176):
  mixed diagonal operator `flrwStressOp` (`diag(-T₀(t,r), T₁(t,r), T₂(t,r), T₂(t,r))`) and
  index-lowered `(0, 2)` bilinear form field `flrwStressBilin`
  (`diag(T₀, ½ a(t)² T₁, a(t)² r² T₂, a(t)² r² sin² θ T₂)`), together with exact metric
  compatibility `exoticFLRWMetric_flrwStressOp`.
* **Intrinsic covariant divergence vs. displayed `eq:DivT`** (lines 182–186):
  `flrw_divBilin_eq_true` computes the true Levi-Civita divergence `divBilin` of
  `flrwStressBilin` (`-(∂_t T₀ + (ȧ/a)(3 T₀ + T₁ + 2 T₂))` for `k = 0`,
  `∂_r T₁ + (2/r)(T₁ - T₂)` for `k = 1`, and `0` for `k = 2, 3`),
  `flrw_idealFluid_divBilin_zero_deriv_rad_eq_zero` proves that isotropic pressure `T₁ = T₂`
  forces `∂_r T₁ = 0` (`T₁` independent of `r`), and `flrw_divBilin_scaled_T0_eq_paperDivT`
  proves that scaling `T₀` by `½ a(t)²` reproduces the paper's displayed `dt` coefficient.
* **Intrinsic Einstein field equations vs. displayed `eq:E00`–`eq:E22`** (lines 189–198):
  `flrw_einstein_eq_kappa_stress_iff` characterizes `einsteinOp g x = κ • flrwStressOp ... x`
  by the three coupled PDEs (matching `eq:E11` and `eq:E22` verbatim and exhibiting the same
  `½ a(t)²` factor on `T₀` in `eq:E00`).
* **Displayed separable solution and WEC violation** (``–``,
  lines 204–298): `flrwPaperSolA`, `flrwPaperSolR0`, `flrwPaperSolR1`, `flrwPaperSolT0Small`,
  `flrwPaperSolT1Small`, `flrwPaperSolT2Small`, and composites `flrwPaperSolT0`,
  `flrwPaperSolT1`, `flrwPaperSolT2` (at `C₁ = -½ K k₁²`) satisfy all displayed PDEs
  (`flrwPaperSol_solves_paper_system`), establish `T₀ > 0 ↔ k₁² < 3 r²`
  (`flrwPaperSolT0_pos_iff`), `T₀ + T₁ > 0` for `t ≥ 0` on `0 < r < k₁, √2 < C₂ < √6`
  (`flrwPaperSol_T0_add_T1_pos_of_nonneg_time`), `T₀ + T₂ < 0` at large time
  (`flrwPaperSol_T0_add_T2_neg_large_time`), and violate `WeakEnergyCondition` on `flrwDomain`
  (`flrwPaperSol_violates_wec`).
* **Repaired true physical solution and WEC satisfaction**: `flrwTrueSolT0`
  (`= ½ a(t)² flrwPaperSolT0`) solves both the **true** intrinsic Einstein equation
  `einsteinOp g x = κ • flrwStressOp ... x` and **true** Levi-Civita conservation
  `g.divBilin g.leviCivitaConnection T x = 0`, and satisfies `WeakEnergyCondition` globally
  on the nonempty open Lorentzian spacetime `flrwPhysicalDomain k₁` (`k₁² < 2 r²`,
  `flrwTrueSol_selfConsistent_wec_model`).

## Main declarations

* `Papers.arxiv_2109_00477.flrwStressDiag`, `Papers.arxiv_2109_00477.flrwStressBilin`,
  `Papers.arxiv_2109_00477.flrwStressOp`,
  `Papers.arxiv_2109_00477.exoticFLRWMetric_flrwStressOp`
* `Papers.arxiv_2109_00477.flrw_divBilin_eq_true`,
  `Papers.arxiv_2109_00477.flrw_idealFluid_divBilin_zero_deriv_rad_eq_zero`,
  `Papers.arxiv_2109_00477.flrw_divBilin_scaled_T0_eq_paperDivT`
* `Papers.arxiv_2109_00477.flrw_einstein_eq_kappa_stress_iff`,
  `Papers.arxiv_2109_00477.flrw_weakEnergyCondition_iff`
* `Papers.arxiv_2109_00477.flrwPaperSol_solves_paper_system`,
  `Papers.arxiv_2109_00477.flrwPaperSolT0_pos_iff`,
  `Papers.arxiv_2109_00477.flrwPaperSol_T0_add_T1`,
  `Papers.arxiv_2109_00477.flrwPaperSol_T0_add_T1_pos_of_nonneg_time`,
  `Papers.arxiv_2109_00477.flrwPaperSol_T0_add_T2`,
  `Papers.arxiv_2109_00477.flrwPaperSol_violates_wec`
* `Papers.arxiv_2109_00477.flrwTrueSolT0`,
  `Papers.arxiv_2109_00477.flrwTrueSol_einsteinOp_eq`,
  `Papers.arxiv_2109_00477.flrwTrueSol_divBilin_eq_zero`,
  `Papers.arxiv_2109_00477.flrwTrueSol_selfConsistent_wec_model`
-/

public section

namespace Papers.arxiv_2109_00477

open Bundle Filter Function LinearMap Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Hawking–Ellis Type I Stress-Energy Tensor and Mixed Operator -/

section StressEnergyTensor

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private lemma flrw_mem {z : Fin 4 → ℝ} (hz : z ∈ flrwDomain) :
    z 0 ∈ Ioo 0 1 ∧ 0 < z 1 ∧ z 2 ∈ Ioo 0 Real.pi :=
  (mem_flrwDomain z).mp hz

private abbrev coordProj (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

private def trCoordProj : (Fin 4 → ℝ) →L[ℝ] (ℝ × ℝ) :=
  (coordProj 0).prod (coordProj 1)

/-- Mixed diagonal components `(-T₀(t,r), T₁(t,r), T₂(t,r), T₂(t,r))` of the Hawking–Ellis
Type I anisotropic stress-energy tensor `T^μ_ν` in `(t, r, θ, φ)` coordinates. -/
def flrwStressMixedDiag (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-T0 (x 0) (x 1), T1 (x 0) (x 1), T2 (x 0) (x 1), T2 (x 0) (x 1)]

@[simp] theorem flrwStressMixedDiag_zero (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwStressMixedDiag T0 T1 T2 x 0 = -T0 (x 0) (x 1) := by rfl
@[simp] theorem flrwStressMixedDiag_one (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwStressMixedDiag T0 T1 T2 x 1 = T1 (x 0) (x 1) := by rfl
@[simp] theorem flrwStressMixedDiag_two (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwStressMixedDiag T0 T1 T2 x 2 = T2 (x 0) (x 1) := by rfl
@[simp] theorem flrwStressMixedDiag_three (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwStressMixedDiag T0 T1 T2 x 3 = T2 (x 0) (x 1) := by rfl

/-- Covariant `(0, 2)` diagonal entries `(T₀, ½ a² T₁, a² r² T₂, a² r² sin² θ T₂)` obtained by
lowering `flrwStressMixedDiag` with the exotic FLRW metric `flrwDiag a (1/2) x`. -/
def flrwStressDiag (a : ℝ → ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![T0 (x 0) (x 1), (1 / 2) * (a (x 0)) ^ 2 * T1 (x 0) (x 1),
    (a (x 0)) ^ 2 * (x 1) ^ 2 * T2 (x 0) (x 1),
    (a (x 0)) ^ 2 * (x 1) ^ 2 * (Real.sin (x 2)) ^ 2 * T2 (x 0) (x 1)]

@[simp] theorem flrwStressDiag_zero (a : ℝ → ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwStressDiag a T0 T1 T2 x 0 = T0 (x 0) (x 1) := by rfl
@[simp] theorem flrwStressDiag_one (a : ℝ → ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwStressDiag a T0 T1 T2 x 1 = (1 / 2) * (a (x 0)) ^ 2 * T1 (x 0) (x 1) := by rfl
@[simp] theorem flrwStressDiag_two (a : ℝ → ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwStressDiag a T0 T1 T2 x 2 = (a (x 0)) ^ 2 * (x 1) ^ 2 * T2 (x 0) (x 1) := by rfl
@[simp] theorem flrwStressDiag_three (a : ℝ → ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwStressDiag a T0 T1 T2 x 3 =
      (a (x 0)) ^ 2 * (x 1) ^ 2 * (Real.sin (x 2)) ^ 2 * T2 (x 0) (x 1) := by rfl

/-- Exact index-lowering relation `T_{ii} = g_{ii} T^i_i` against `flrwDiag a (1/2) x`. -/
theorem flrwStressDiag_eq_mul_mixed (a : ℝ → ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ)
    (i : Fin 4) :
    flrwStressDiag a T0 T1 T2 x i =
      flrwDiag a (1 / 2) x i * flrwStressMixedDiag T0 T1 T2 x i := by
  fin_cases i <;> simp

/-- Coordinate `4 × 4` matrix `Matrix.diagonal (flrwStressDiag a T0 T1 T2 x)` of `T_{μν}`. -/
def flrwStressMatrix (a : ℝ → ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (flrwStressDiag a T0 T1 T2 x)

/-- Unfolding lemma for `flrwStressMatrix`. -/
theorem flrwStressMatrix_def (a : ℝ → ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwStressMatrix a T0 T1 T2 x = Matrix.diagonal (flrwStressDiag a T0 T1 T2 x) := by
  rfl

/-- Smoothness of `flrwStressMatrix` on any open `U ⊆ flrwDomain`. -/
theorem contDiffOn_flrwStressMatrix {U : Opens (Fin 4 → ℝ)}
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ flrwDomain)
    {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    {T0 T1 T2 : ℝ → ℝ → ℝ}
    (hT0 : ContDiffOn ℝ ∞ (Function.uncurry T0) (Ioo 0 1 ×ˢ Ioi 0))
    (hT1 : ContDiffOn ℝ ∞ (Function.uncurry T1) (Ioo 0 1 ×ˢ Ioi 0))
    (hT2 : ContDiffOn ℝ ∞ (Function.uncurry T2) (Ioo 0 1 ×ˢ Ioi 0))
    (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ flrwStressMatrix a T0 T1 T2 x i j) U := by
  have htr : MapsTo trCoordProj U (Ioo 0 1 ×ˢ Ioi 0) := fun x hx ↦
    ⟨(flrw_mem (hU hx)).1, (flrw_mem (hU hx)).2.1⟩
  have hcT0 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T0 (x 0) (x 1)) U :=
    hT0.comp trCoordProj.contDiff.contDiffOn htr
  have hcT1 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T1 (x 0) (x 1)) U :=
    hT1.comp trCoordProj.contDiff.contDiffOn htr
  have hcT2 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T2 (x 0) (x 1)) U :=
    hT2.comp trCoordProj.contDiff.contDiffOn htr
  have hca : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ a (x 0)) U :=
    ha.comp (coordProj 0).contDiff.contDiffOn fun x hx ↦ (flrw_mem (hU hx)).1
  have hcr : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1) U := (coordProj 1).contDiff.contDiffOn
  have hcs : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sin (x 2)) U :=
    Real.contDiff_sin.contDiffOn.comp (coordProj 2).contDiff.contDiffOn (mapsTo_univ _ _)
  refine contDiffOn_diag_matrix U (flrwStressDiag a T0 T1 T2) (fun k ↦ ?_) i j
  fin_cases k
  · exact hcT0
  · exact (contDiffOn_const.mul (hca.pow 2)).mul hcT1
  · exact ((hca.pow 2).mul (hcr.pow 2)).mul hcT2
  · exact (((hca.pow 2).mul (hcr.pow 2)).mul (hcs.pow 2)).mul hcT2

/-- Smooth `(0, 2)` stress-energy tensor field `T_{μν}` on an open chart submanifold
`U ⊆ flrwDomain`. -/
def flrwStressBilinOn (U : Opens (Fin 4 → ℝ)) (hU : (U : Set (Fin 4 → ℝ)) ⊆ flrwDomain)
    (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (T0 T1 T2 : ℝ → ℝ → ℝ)
    (hT0 : ContDiffOn ℝ ∞ (Function.uncurry T0) (Ioo 0 1 ×ˢ Ioi 0))
    (hT1 : ContDiffOn ℝ ∞ (Function.uncurry T1) (Ioo 0 1 ×ˢ Ioi 0))
    (hT2 : ContDiffOn ℝ ∞ (Function.uncurry T2) (Ioo 0 1 ×ˢ Ioi 0)) :
    Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ);
      ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ),
      fun x : U ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ⟯ :=
  coordBilin4 U (flrwStressMatrix a T0 T1 T2)
    (contDiffOn_flrwStressMatrix hU ha hT0 hT1 hT2)

/-- Unfolding lemma for `flrwStressBilinOn`. -/
theorem flrwStressBilinOn_def (U : Opens (Fin 4 → ℝ)) (hU : (U : Set (Fin 4 → ℝ)) ⊆ flrwDomain)
    (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1)) (T0 T1 T2 : ℝ → ℝ → ℝ)
    (hT0 : ContDiffOn ℝ ∞ (Function.uncurry T0) (Ioo 0 1 ×ˢ Ioi 0))
    (hT1 : ContDiffOn ℝ ∞ (Function.uncurry T1) (Ioo 0 1 ×ˢ Ioi 0))
    (hT2 : ContDiffOn ℝ ∞ (Function.uncurry T2) (Ioo 0 1 ×ˢ Ioi 0)) :
    flrwStressBilinOn U hU a ha T0 T1 T2 hT0 hT1 hT2 =
      coordBilin4 U (flrwStressMatrix a T0 T1 T2)
        (contDiffOn_flrwStressMatrix hU ha hT0 hT1 hT2) := by
  rfl

/-- Smooth `(0, 2)` stress-energy tensor field `T_{μν}` on `flrwDomain`. -/
def flrwStressBilin (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (T0 T1 T2 : ℝ → ℝ → ℝ)
    (hT0 : ContDiffOn ℝ ∞ (Function.uncurry T0) (Ioo 0 1 ×ˢ Ioi 0))
    (hT1 : ContDiffOn ℝ ∞ (Function.uncurry T1) (Ioo 0 1 ×ˢ Ioi 0))
    (hT2 : ContDiffOn ℝ ∞ (Function.uncurry T2) (Ioo 0 1 ×ˢ Ioi 0)) :
    Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ);
      ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ),
      fun x : flrwDomain ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ⟯ :=
  flrwStressBilinOn flrwDomain Subset.rfl a ha T0 T1 T2 hT0 hT1 hT2

/-- Unfolding lemma for `flrwStressBilin`. -/
theorem flrwStressBilin_def (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (T0 T1 T2 : ℝ → ℝ → ℝ)
    (hT0 : ContDiffOn ℝ ∞ (Function.uncurry T0) (Ioo 0 1 ×ˢ Ioi 0))
    (hT1 : ContDiffOn ℝ ∞ (Function.uncurry T1) (Ioo 0 1 ×ˢ Ioi 0))
    (hT2 : ContDiffOn ℝ ∞ (Function.uncurry T2) (Ioo 0 1 ×ˢ Ioi 0)) :
    flrwStressBilin a ha T0 T1 T2 hT0 hT1 hT2 =
      flrwStressBilinOn flrwDomain Subset.rfl a ha T0 T1 T2 hT0 hT1 hT2 := by
  rfl

/-- Mixed `(1, 1)` stress-energy tensor operator `T^μ_ν` on `T_x U`, diagonal in the coordinate
frame `(∂_t, ∂_r, ∂_θ, ∂_φ)` with eigenvalues `(-T₀, T₁, T₂, T₂)`. -/
def flrwStressOp (U : Opens (Fin 4 → ℝ)) (T0 T1 T2 : ℝ → ℝ → ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  (coordBasis U x).constr ℝ fun j ↦
    flrwStressMixedDiag T0 T1 T2 x.1 j • coordFrameVec U x j

/-- Action of `flrwStressOp` on the coordinate basis vector `∂_j`. -/
@[simp]
theorem flrwStressOp_coordFrameVec (U : Opens (Fin 4 → ℝ)) (T0 T1 T2 : ℝ → ℝ → ℝ)
    (x : U) (j : Fin 4) :
    flrwStressOp U T0 T1 T2 x (coordFrameVec U x j) =
      flrwStressMixedDiag T0 T1 T2 x.1 j • coordFrameVec U x j := by
  rw [flrwStressOp, ← coordBasis_apply U x j, Module.Basis.constr_basis]
  rw [coordBasis_apply]

/-- Coordinate matrix representation of `flrwStressOp` in `coordBasis U x`. -/
theorem coordBasis_repr_flrwStressOp (U : Opens (Fin 4 → ℝ)) (T0 T1 T2 : ℝ → ℝ → ℝ)
    (x : U) (j i : Fin 4) :
    (coordBasis U x).repr (flrwStressOp U T0 T1 T2 x (coordFrameVec U x j)) i =
      if i = j then flrwStressMixedDiag T0 T1 T2 x.1 i else 0 := by
  rw [flrwStressOp_coordFrameVec, map_smul, Finsupp.smul_apply, smul_eq_mul,
    coordBasis_repr_coordFrameVec]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Exotic FLRW metric restricted to any open submanifold `U ⊆ flrwDomain`. -/
def exoticFLRWMetricOn (U : Opens (Fin 4 → ℝ)) (hU : (U : Set (Fin 4 → ℝ)) ⊆ flrwDomain)
    (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1)) (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) :=
  coordDiagMetric U (flrwDiag a (1 / 2))
    (fun i ↦ (contDiffOn_flrwDiag ha (1 / 2) i).mono hU)
    (fun x hx ↦ flrwDiag_ne_zero ha_pos (by norm_num) x (hU hx))

/-- Unfolding lemma for `exoticFLRWMetricOn`. -/
theorem exoticFLRWMetricOn_def (U : Opens (Fin 4 → ℝ)) (hU : (U : Set (Fin 4 → ℝ)) ⊆ flrwDomain)
    (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1)) (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) :
    exoticFLRWMetricOn U hU a ha ha_pos =
      coordDiagMetric U (flrwDiag a (1 / 2))
        (fun i ↦ (contDiffOn_flrwDiag ha (1 / 2) i).mono hU)
        (fun x hx ↦ flrwDiag_ne_zero ha_pos (by norm_num) x (hU hx)) := by
  rfl

/-- `exoticFLRWMetricOn` has Lorentzian signature `(3, 1)` (`IsLorentzianMetric 3`). -/
theorem isLorentzianMetric_exoticFLRWMetricOn (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ flrwDomain)
    (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1)) (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) :
    TauCeti.Manifold.IsLorentzianMetric 3 (exoticFLRWMetricOn U hU a ha ha_pos) := by
  rw [exoticFLRWMetricOn_def]
  refine isLorentzianMetric_coordDiagMetric U (flrwDiag a (1 / 2))
    (fun i ↦ (contDiffOn_flrwDiag ha (1 / 2) i).mono hU)
    (fun _ _ ↦ by simp) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hat := ha_pos (x 0) (flrw_mem (hU hx)).1; simp only [flrwDiag_one]; positivity
  · have hat := ha_pos (x 0) (flrw_mem (hU hx)).1; have hr := (flrw_mem (hU hx)).2.1
    simp only [flrwDiag_two]; positivity
  · have hat := ha_pos (x 0) (flrw_mem (hU hx)).1; have hr := (flrw_mem (hU hx)).2.1
    have hs := Real.sin_pos_of_pos_of_lt_pi (flrw_mem (hU hx)).2.2.1 (flrw_mem (hU hx)).2.2.2
    simp only [flrwDiag_three]; positivity

/-- Intrinsic index-lowering compatibility `g_x(T(u), v) = T_{μν}(u, v)` between `flrwStressOp`
and `flrwStressBilin` on `flrwDomain`. -/
theorem exoticFLRWMetric_flrwStressOp (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) (T0 T1 T2 : ℝ → ℝ → ℝ)
    (hT0 : ContDiffOn ℝ ∞ (Function.uncurry T0) (Ioo 0 1 ×ˢ Ioi 0))
    (hT1 : ContDiffOn ℝ ∞ (Function.uncurry T1) (Ioo 0 1 ×ˢ Ioi 0))
    (hT2 : ContDiffOn ℝ ∞ (Function.uncurry T2) (Ioo 0 1 ×ˢ Ioi 0))
    (x : flrwDomain) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    exoticFLRWMetric a ha ha_pos x (flrwStressOp flrwDomain T0 T1 T2 x u) v =
      flrwStressBilin a ha T0 T1 T2 hT0 hT1 hT2 x u v := by
  let L₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →ₗ[ℝ] ℝ :=
    (exoticFLRWMetric a ha ha_pos x).toBilinForm.compLeft (flrwStressOp flrwDomain T0 T1 T2 x)
  let L₂ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →ₗ[ℝ] ℝ :=
    (flrwStressBilin a ha T0 T1 T2 hT0 hT1 hT2 x).toBilinForm
  have hg_frame (i j : Fin 4) :
      exoticFLRWMetric a ha ha_pos x (coordFrameVec flrwDomain x i)
        (coordFrameVec flrwDomain x j) = Matrix.diagonal (flrwDiag a (1 / 2) x.1) i j := by
    let evalAt (m : TauCeti.Manifold.ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := flrwDomain)) : ℝ :=
      m x (coordFrameVec flrwDomain x i) (coordFrameVec flrwDomain x j)
    exact (congrArg evalAt ((exoticFLRWMetric_def a ha ha_pos).trans
      (anisotropicFLRWMetric_eq_coordMetric a ha ha_pos (1 / 2) (by norm_num)))).trans
      (coordMetric_coordFrameVec _ _ _ _ _ x i j)
  have hT_frame (i j : Fin 4) :
      flrwStressBilin a ha T0 T1 T2 hT0 hT1 hT2 x (coordFrameVec flrwDomain x i)
        (coordFrameVec flrwDomain x j) = Matrix.diagonal (flrwStressDiag a T0 T1 T2 x.1) i j := by
    rw [flrwStressBilin_def, flrwStressBilinOn_def, coordBilin4_coordFrameVec, flrwStressMatrix_def]
  have heq : L₁ = L₂ := by
    refine (coordBasis flrwDomain x).ext fun i ↦ (coordBasis flrwDomain x).ext fun j ↦ ?_
    change exoticFLRWMetric a ha ha_pos x
        (flrwStressOp flrwDomain T0 T1 T2 x (coordBasis flrwDomain x i))
        (coordBasis flrwDomain x j) =
      flrwStressBilin a ha T0 T1 T2 hT0 hT1 hT2 x (coordBasis flrwDomain x i)
        (coordBasis flrwDomain x j)
    rw [coordBasis_apply, coordBasis_apply, flrwStressOp_coordFrameVec, map_smul, smul_apply,
      smul_eq_mul, hg_frame, hT_frame]
    by_cases hij : i = j
    · subst hij; simp [flrwStressDiag_eq_mul_mixed, mul_comm]
    · simp [hij]
  exact DFunLike.congr_fun (DFunLike.congr_fun heq u) v

/-- Intrinsic Type I equivalence for `WeakEnergyCondition` of `flrwStressBilinOn` against
`exoticFLRWMetricOn` on any open submanifold `U ⊆ flrwDomain`. -/
theorem flrw_weakEnergyCondition_iff (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ flrwDomain)
    (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1)) (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t)
    (T0 T1 T2 : ℝ → ℝ → ℝ)
    (hT0 : ContDiffOn ℝ ∞ (Function.uncurry T0) (Ioo 0 1 ×ˢ Ioi 0))
    (hT1 : ContDiffOn ℝ ∞ (Function.uncurry T1) (Ioo 0 1 ×ˢ Ioi 0))
    (hT2 : ContDiffOn ℝ ∞ (Function.uncurry T2) (Ioo 0 1 ×ˢ Ioi 0)) :
    WeakEnergyCondition (exoticFLRWMetricOn U hU a ha ha_pos)
        (flrwStressBilinOn U hU a ha T0 T1 T2 hT0 hT1 hT2) ↔
      ∀ x : U, 0 ≤ T0 (x.1 0) (x.1 1) ∧
        0 ≤ T0 (x.1 0) (x.1 1) + T1 (x.1 0) (x.1 1) ∧
        0 ≤ T0 (x.1 0) (x.1 1) + T2 (x.1 0) (x.1 1) := by
  rw [weakEnergyCondition_def]
  refine forall_congr' fun x ↦ ?_
  have hx := flrw_mem (hU x.2)
  have hat : 0 < a (x.1 0) := ha_pos (x.1 0) hx.1
  have hr : 0 < x.1 1 := hx.2.1
  have hs : 0 < Real.sin (x.1 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2
  have ha1 : 0 < (1 / 2 : ℝ) * (a (x.1 0)) ^ 2 := by positivity
  have ha2 : 0 < (a (x.1 0)) ^ 2 * (x.1 1) ^ 2 := by positivity
  have ha3 : 0 < (a (x.1 0)) ^ 2 * (x.1 1) ^ 2 * (Real.sin (x.1 2)) ^ 2 := by positivity
  let eqv := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x
  have hiff := weakEnergyCondition_diag_iff (a₀ := 1) (a₁ := (1 / 2) * (a (x.1 0)) ^ 2)
    (a₂ := (a (x.1 0)) ^ 2 * (x.1 1) ^ 2)
    (a₃ := (a (x.1 0)) ^ 2 * (x.1 1) ^ 2 * (Real.sin (x.1 2)) ^ 2)
    (T₀ := T0 (x.1 0) (x.1 1)) (T₁ := T1 (x.1 0) (x.1 1))
    (T₂ := T2 (x.1 0) (x.1 1)) (T₃ := T2 (x.1 0) (x.1 1))
    zero_lt_one ha1 ha2 ha3
  have hvec : (∀ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x,
      exoticFLRWMetricOn U hU a ha ha_pos x v v < 0 →
        0 ≤ flrwStressBilinOn U hU a ha T0 T1 T2 hT0 hT1 hT2 x v v) ↔
      ∀ w : Fin 4 → ℝ,
        -1 * (w 0) ^ 2 + (1 / 2 * (a (x.1 0)) ^ 2) * (w 1) ^ 2 +
          ((a (x.1 0)) ^ 2 * (x.1 1) ^ 2) * (w 2) ^ 2 +
          ((a (x.1 0)) ^ 2 * (x.1 1) ^ 2 * (Real.sin (x.1 2)) ^ 2) * (w 3) ^ 2 < 0 →
        0 ≤ 1 * T0 (x.1 0) (x.1 1) * (w 0) ^ 2 +
          (1 / 2 * (a (x.1 0)) ^ 2) * T1 (x.1 0) (x.1 1) * (w 1) ^ 2 +
          ((a (x.1 0)) ^ 2 * (x.1 1) ^ 2) * T2 (x.1 0) (x.1 1) * (w 2) ^ 2 +
          ((a (x.1 0)) ^ 2 * (x.1 1) ^ 2 * (Real.sin (x.1 2)) ^ 2) *
            T2 (x.1 0) (x.1 1) * (w 3) ^ 2 := by
    refine eqv.symm.surjective.forall.trans (forall_congr' fun w ↦ ?_)
    have hw : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x (eqv.symm w) :
        Fin 4 → ℝ) = w := eqv.apply_symm_apply w
    rw [exoticFLRWMetricOn_def, coordDiagMetric_apply, flrwStressBilinOn_def, coordBilin4_apply]
    dsimp only
    rw [hw]
    simp only [Fin.sum_univ_four, flrwStressMatrix_def, Matrix.diagonal_apply,
      flrwDiag_zero, flrwDiag_one, flrwDiag_two, flrwDiag_three,
      flrwStressDiag_zero, flrwStressDiag_one, flrwStressDiag_two, flrwStressDiag_three,
      ↓reduceIte, Fin.isValue, Fin.reduceEq]
    constructor <;> intro h hlt <;> [have := h (by linarith); have := h (by linarith)] <;> linarith
  rw [hvec, hiff, and_self]

end StressEnergyTensor

/-! ### 2. Intrinsic Covariant Divergence vs. Displayed `eq:DivT` -/

section CovariantDivergence

private lemma fderiv_single_of_hasDerivAt {F : (Fin 4 → ℝ) → ℝ} {z : Fin 4 → ℝ} (k : Fin 4)
    {d : ℝ} (hF : DifferentiableAt ℝ F z)
    (hd : HasDerivAt (fun s : ℝ ↦ F (z + s • Pi.single k 1)) d 0) :
    fderiv ℝ F z (Pi.single k 1) = d := by
  have hline : HasDerivAt (fun s : ℝ ↦ z + s • Pi.single k (1 : ℝ)) (Pi.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add z
  have hfF : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • Pi.single k (1 : ℝ)) := by
    simpa using hF.hasFDerivAt
  exact (hfF.comp_hasDerivAt 0 hline).unique hd

private lemma hasDerivAt_shift_zero {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) :
    HasDerivAt (fun s : ℝ ↦ f (x + s)) d 0 := by
  have hsh : HasDerivAt (fun s : ℝ ↦ x + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have hf' : HasDerivAt f d (x + 0) := by simpa using hf
  simpa [Function.comp_def] using hf'.comp (0 : ℝ) hsh

private lemma hasDerivAt_uncurry_fst {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo 0 1 ×ˢ Ioi 0))
    {t r : ℝ} (ht : t ∈ Ioo 0 1) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ F (t + s) r) (deriv (fun u ↦ F u r) t) 0 := by
  have hd_slice : DifferentiableAt ℝ (fun u : ℝ ↦ Function.uncurry F (u, r)) t := by
    have hp : DifferentiableAt ℝ (fun u : ℝ ↦ (u, r)) t :=
      differentiableAt_id.prodMk (differentiableAt_const r)
    exact ((hF.contDiffAt ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds
      (mk_mem_prod ht (mem_Ioi.mpr hr)))).differentiableAt (by simp)).comp t hp
  exact hasDerivAt_shift_zero hd_slice.hasDerivAt

private lemma hasDerivAt_uncurry_snd {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo 0 1 ×ˢ Ioi 0))
    {t r : ℝ} (ht : t ∈ Ioo 0 1) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ F t (r + s)) (deriv (fun u ↦ F t u) r) 0 := by
  have hd_slice : DifferentiableAt ℝ (fun u : ℝ ↦ Function.uncurry F (t, u)) r := by
    have hp : DifferentiableAt ℝ (fun u : ℝ ↦ (t, u)) r :=
      (differentiableAt_const t).prodMk differentiableAt_id
    exact ((hF.contDiffAt ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds
      (mk_mem_prod ht (mem_Ioi.mpr hr)))).differentiableAt (by simp)).comp r hp
  exact hasDerivAt_shift_zero hd_slice.hasDerivAt

private def flrwStressJetD1Pure (a0 a1 r s c t1 t2 dt0 dr0 dt1 dr1 dt2 dr2 : ℝ)
    (l i j : Fin 4) : ℝ :=
  if i = j then
    (![![dt0, dr0, 0, 0],
       ![a0 * a1 * t1 + (1 / 2) * a0 ^ 2 * dt1, (1 / 2) * a0 ^ 2 * dr1, 0, 0],
       ![(2 * a0 * a1 * t2 + a0 ^ 2 * dt2) * r ^ 2,
         (2 * r * t2 + r ^ 2 * dr2) * a0 ^ 2, 0, 0],
       ![(2 * a0 * a1 * t2 + a0 ^ 2 * dt2) * r ^ 2 * s ^ 2,
         (2 * r * t2 + r ^ 2 * dr2) * a0 ^ 2 * s ^ 2,
         2 * a0 ^ 2 * r ^ 2 * s * c * t2, 0] ] : Fin 4 → Fin 4 → ℝ) i l
  else 0

private lemma flrwStressMatJetD1_eq {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    {T0 T1 T2 : ℝ → ℝ → ℝ}
    (hT0 : ContDiffOn ℝ ∞ (Function.uncurry T0) (Ioo 0 1 ×ˢ Ioi 0))
    (hT1 : ContDiffOn ℝ ∞ (Function.uncurry T1) (Ioo 0 1 ×ˢ Ioi 0))
    (hT2 : ContDiffOn ℝ ∞ (Function.uncurry T2) (Ioo 0 1 ×ˢ Ioi 0))
    {z : Fin 4 → ℝ} (hz : z ∈ flrwDomain) (l i j : Fin 4) :
    matJetD1 (flrwStressMatrix a T0 T1 T2) z l i j =
      flrwStressJetD1Pure (a (z 0)) (deriv a (z 0)) (z 1) (Real.sin (z 2)) (Real.cos (z 2))
        (T1 (z 0) (z 1)) (T2 (z 0) (z 1))
        (deriv (fun u ↦ T0 u (z 1)) (z 0)) (deriv (fun u ↦ T0 (z 0) u) (z 1))
        (deriv (fun u ↦ T1 u (z 1)) (z 0)) (deriv (fun u ↦ T1 (z 0) u) (z 1))
        (deriv (fun u ↦ T2 u (z 1)) (z 0)) (deriv (fun u ↦ T2 (z 0) u) (z 1)) l i j := by
  rw [matJetD1_apply]
  have hzm := flrw_mem hz
  have hM : DifferentiableAt ℝ (fun y ↦ flrwStressMatrix a T0 T1 T2 y i j) z :=
    ((contDiffOn_flrwStressMatrix Subset.rfl ha hT0 hT1 hT2 i j).contDiffAt
      (flrwDomain.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have ha_s : HasDerivAt (fun s : ℝ ↦ a (z 0 + s)) (deriv a (z 0)) 0 :=
    hasDerivAt_shift_zero (((ha.contDiffAt (isOpen_Ioo.mem_nhds hzm.1)).differentiableAt
      (by simp)).hasDerivAt)
  have ha2_s : HasDerivAt (fun s : ℝ ↦ a (z 0 + s) ^ 2) (2 * a (z 0) * deriv a (z 0)) 0 := by
    refine (ha_s.pow 2).congr_deriv ?_; norm_num
  have hsh1 : HasDerivAt (fun s : ℝ ↦ z 1 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 1)
  have hr2_s : HasDerivAt (fun s : ℝ ↦ (z 1 + s) ^ 2) (2 * z 1) 0 := by
    refine (hsh1.pow 2).congr_deriv ?_; norm_num
  have hsin_s : HasDerivAt (fun s : ℝ ↦ Real.sin (z 2 + s)) (Real.cos (z 2)) 0 :=
    hasDerivAt_shift_zero (Real.hasDerivAt_sin (z 2))
  have hsin2_s : HasDerivAt (fun s : ℝ ↦ Real.sin (z 2 + s) ^ 2)
      (2 * Real.sin (z 2) * Real.cos (z 2)) 0 := by
    refine (hsin_s.pow 2).congr_deriv ?_; norm_num
  have ht0_t := hasDerivAt_uncurry_fst hT0 hzm.1 hzm.2.1
  have ht0_r := hasDerivAt_uncurry_snd hT0 hzm.1 hzm.2.1
  have ht1_t := hasDerivAt_uncurry_fst hT1 hzm.1 hzm.2.1
  have ht1_r := hasDerivAt_uncurry_snd hT1 hzm.1 hzm.2.1
  have ht2_t := hasDerivAt_uncurry_fst hT2 hzm.1 hzm.2.1
  have ht2_r := hasDerivAt_uncurry_snd hT2 hzm.1 hzm.2.1
  by_cases hij : i = j
  · subst hij
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      refine fderiv_single_of_hasDerivAt _ hM ?_ <;>
      simp only [flrwStressMatrix_def, Matrix.diagonal_apply_eq, Pi.add_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_one, mul_zero, add_zero, flrwStressDiag_zero,
        flrwStressDiag_one, flrwStressDiag_two, flrwStressDiag_three, flrwStressJetD1Pure,
        Matrix.cons_val, ↓reduceIte, Fin.isValue, Fin.reduceEq] <;>
      try exact hasDerivAt_const _ _
    · exact ht0_t
    · exact ht0_r
    · refine ((ha2_s.const_mul (1 / 2)).mul ht1_t).congr_deriv ?_; simp only [add_zero]; ring
    · refine (ht1_r.const_mul ((1 / 2) * a (z 0) ^ 2)).congr_deriv ?_; ring
    · refine ((ha2_s.mul_const (z 1 ^ 2)).mul ht2_t).congr_deriv ?_; simp only [add_zero]; ring
    · refine ((hr2_s.const_mul (a (z 0) ^ 2)).mul ht2_r).congr_deriv ?_; simp only [add_zero]; ring
    · refine (((ha2_s.mul_const (z 1 ^ 2)).mul_const (Real.sin (z 2) ^ 2)).mul ht2_t).congr_deriv
        ?_; simp only [add_zero]; ring
    · refine (((hr2_s.const_mul (a (z 0) ^ 2)).mul_const (Real.sin (z 2) ^ 2)).mul
        ht2_r).congr_deriv ?_; simp only [add_zero]; ring
    · refine ((hsin2_s.const_mul (a (z 0) ^ 2 * z 1 ^ 2)).mul_const (T2 (z 0) (z 1))).congr_deriv
        ?_; ring
  · simp [flrwStressMatrix_def, flrwStressJetD1Pure, hij]

private def flrwChrHalfPure (a0 a1 r s c : ℝ) (i j k : Fin 4) : ℝ :=
  (![![![0, 0, 0, 0], ![0, (1 / 2) * a0 * a1, 0, 0], ![0, 0, a0 * a1 * r ^ 2, 0],
       ![0, 0, 0, a0 * a1 * r ^ 2 * s ^ 2] ],
     ![![0, a1 / a0, 0, 0], ![a1 / a0, 0, 0, 0], ![0, 0, -2 * r, 0],
       ![0, 0, 0, -2 * r * s ^ 2] ],
     ![![0, 0, a1 / a0, 0], ![0, 0, 1 / r, 0], ![a1 / a0, 1 / r, 0, 0],
       ![0, 0, 0, -s * c] ],
     ![![0, 0, 0, a1 / a0], ![0, 0, 0, 1 / r], ![0, 0, 0, c / s],
       ![a1 / a0, 1 / r, c / s, 0] ] ] : Fin 4 → Fin 4 → Fin 4 → ℝ) k i j

private lemma flrwChristoffelVal_half_eq (a : ℝ → ℝ) (z : Fin 4 → ℝ) (i j k : Fin 4) :
    flrwChristoffelVal a (1 / 2) z i j k =
      flrwChrHalfPure (a (z 0)) (deriv a (z 0)) (z 1) (Real.sin (z 2)) (Real.cos (z 2)) i j k := by
  rw [flrwChristoffelVal_apply]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [flrwChrHalfPure, Matrix.cons_val, Fin.isValue] <;> ring

private lemma flrwDivPure_eq {a0 a1 r s c t0 t1 t2 dt0 dr0 dt1 dr1 dt2 dr2 : ℝ}
    (ha0 : a0 ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (k : Fin 4) :
    let gInv : Fin 4 → ℝ :=
      ![(-1)⁻¹, ((1 / 2) * a0 ^ 2)⁻¹, (a0 ^ 2 * r ^ 2)⁻¹, (a0 ^ 2 * r ^ 2 * s ^ 2)⁻¹]
    let tDiag : Fin 4 → ℝ :=
      ![t0, (1 / 2) * a0 ^ 2 * t1, a0 ^ 2 * r ^ 2 * t2, a0 ^ 2 * r ^ 2 * s ^ 2 * t2]
    let dT := flrwStressJetD1Pure a0 a1 r s c t1 t2 dt0 dr0 dt1 dr1 dt2 dr2
    let Γ := flrwChrHalfPure a0 a1 r s c;
    (∑ i : Fin 4, ∑ l : Fin 4, Matrix.diagonal gInv i l *
      (dT l i k - ∑ m : Fin 4, Γ l i m * Matrix.diagonal tDiag m k -
        ∑ m : Fin 4, Γ l k m * Matrix.diagonal tDiag i m)) =
      match k with
      | 0 => -(dt0 + (a1 / a0) * (3 * t0 + t1 + 2 * t2))
      | 1 => dr1 + (2 / r) * (t1 - t2)
      | 2 => 0
      | 3 => 0 := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, Matrix.diagonal_apply, flrwStressJetD1Pure, flrwChrHalfPure,
      Matrix.cons_val, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_mul, add_zero,
      zero_add, sub_zero] <;>
    field_simp [ha0, hr, hs] <;> ring

/-- **True intrinsic covariant divergence** `(∇ · T)_k` of `flrwStressBilinOn` with respect to
the Levi-Civita connection of `exoticFLRWMetricOn` on any open `U ⊆ flrwDomain`:
* `k = 0`: `-(∂_t T₀ + (ȧ / a) (3 T₀ + T₁ + 2 T₂))`
* `k = 1`: `∂_r T₁ + (2 / r) (T₁ - T₂)`
* `k = 2, 3`: `0`. -/
theorem flrw_divBilin_eq_true (U : Opens (Fin 4 → ℝ)) (hU : (U : Set (Fin 4 → ℝ)) ⊆ flrwDomain)
    (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1)) (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t)
    (T0 T1 T2 : ℝ → ℝ → ℝ)
    (hT0 : ContDiffOn ℝ ∞ (Function.uncurry T0) (Ioo 0 1 ×ˢ Ioi 0))
    (hT1 : ContDiffOn ℝ ∞ (Function.uncurry T1) (Ioo 0 1 ×ˢ Ioi 0))
    (hT2 : ContDiffOn ℝ ∞ (Function.uncurry T2) (Ioo 0 1 ×ˢ Ioi 0))
    (x : U) (k : Fin 4) :
    (exoticFLRWMetricOn U hU a ha ha_pos).divBilin
        (exoticFLRWMetricOn U hU a ha ha_pos).leviCivitaConnection
        (flrwStressBilinOn U hU a ha T0 T1 T2 hT0 hT1 hT2) x (coordFrameVec U x k) =
      match k with
      | 0 => -(deriv (fun s ↦ T0 s (x.1 1)) (x.1 0) +
          (deriv a (x.1 0) / a (x.1 0)) *
            (3 * T0 (x.1 0) (x.1 1) + T1 (x.1 0) (x.1 1) + 2 * T2 (x.1 0) (x.1 1)))
      | 1 => deriv (fun s ↦ T1 (x.1 0) s) (x.1 1) +
          (2 / x.1 1) * (T1 (x.1 0) (x.1 1) - T2 (x.1 0) (x.1 1))
      | 2 => 0
      | 3 => 0 := by
  have hx : x.1 ∈ flrwDomain := hU x.2
  have hxm := flrw_mem hx
  have hg : exoticFLRWMetricOn U hU a ha ha_pos =
      coordMetric U (fun y ↦ Matrix.diagonal (flrwDiag a (1 / 2) y))
        (contDiffOn_diag_matrix U (flrwDiag a (1 / 2))
          (fun i ↦ (contDiffOn_flrwDiag ha (1 / 2) i).mono hU))
        (fun _ _ ↦ Matrix.isSymm_diagonal _)
        (fun y hy ↦ det_diag_ne_zero _ (flrwDiag_ne_zero ha_pos (by norm_num) y (hU hy))) := by
    rw [exoticFLRWMetricOn_def, coordDiagMetric_def]
  have hdiv := divBilin_coordMetric_eq U
    (fun y ↦ Matrix.diagonal (flrwDiag a (1 / 2) y))
    (contDiffOn_diag_matrix U (flrwDiag a (1 / 2))
      (fun i ↦ (contDiffOn_flrwDiag ha (1 / 2) i).mono hU))
    (fun _ _ ↦ Matrix.isSymm_diagonal _)
    (fun y hy ↦ det_diag_ne_zero _ (flrwDiag_ne_zero ha_pos (by norm_num) y (hU hy)))
    (flrwStressMatrix a T0 T1 T2)
    (contDiffOn_flrwStressMatrix hU ha hT0 hT1 hT2) x k
  dsimp only at hdiv
  let divAt (m : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U)) :
      ℝ := m.divBilin m.leviCivitaConnection
        (flrwStressBilinOn U hU a ha T0 T1 T2 hT0 hT1 hT2) x (coordFrameVec U x k)
  change divAt (exoticFLRWMetricOn U hU a ha ha_pos) = _
  rw [(congrArg divAt hg).trans hdiv, coordDivOfJet_apply]
  simp_rw [flrwStressMatJetD1_eq ha hT0 hT1 hT2 hx,
    flrwChristoffelOfJet_eq ha ha_pos (α := 1 / 2) (by norm_num) hx,
    flrwChristoffelVal_half_eq]
  rw [inv_diagonal_flrwDiag ha_pos (α := 1 / 2) (by norm_num) hx, flrwStressMatrix_def]
  have hdiag_inv : (fun i : Fin 4 ↦ (flrwDiag a (1 / 2) x.1 i)⁻¹) =
      ![(-1)⁻¹, ((1 / 2) * (a (x.1 0)) ^ 2)⁻¹, ((a (x.1 0)) ^ 2 * (x.1 1) ^ 2)⁻¹,
        ((a (x.1 0)) ^ 2 * (x.1 1) ^ 2 * (Real.sin (x.1 2)) ^ 2)⁻¹] := by
    ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp
  rw [hdiag_inv]
  exact flrwDivPure_eq (ha_pos (x.1 0) hxm.1).ne' hxm.2.1.ne'
    (Real.sin_pos_of_pos_of_lt_pi hxm.2.2.1 hxm.2.2.2).ne' k

/-- Temporal `dt` coefficient of the stress-energy divergence as displayed in the source paper:
`-(a(t)³ ∂_t T₀ + (5 T₀ a(t)² + 2 T₁ + 4 T₂) ȧ) / (2 a(t))`. -/
def flrwPaperDivT_t (a : ℝ → ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  -((a t) ^ 3 * deriv (fun s ↦ T0 s r) t +
    (5 * T0 t r * (a t) ^ 2 + 2 * T1 t r + 4 * T2 t r) * deriv a t) / (2 * a t)

/-- Radial `dr` coefficient of the stress-energy divergence as displayed in the source paper:
`(r ∂_r T₁ + 2 T₁ - 2 T₂) / r`. -/
def flrwPaperDivT_r (T1 T2 : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  (r * deriv (fun s ↦ T1 t s) r + 2 * T1 t r - 2 * T2 t r) / r

/-- Replacing `T₀(t, r)` by `½ a(t)² T₀(t, r)` in the true `k = 0` Levi-Civita divergence
reproduces `flrwPaperDivT_t` identically (explaining the discrepancy between the true lowered
component `T_{00} = T₀` and a tensor whose `(0, 0)` entry was scaled by `½ a(t)²`). -/
theorem flrw_divBilin_scaled_T0_eq_paperDivT {a : ℝ → ℝ} {T0 T1 T2 : ℝ → ℝ → ℝ} {t r : ℝ}
    (ha_diff : DifferentiableAt ℝ a t) (ha_ne : a t ≠ 0)
    (hT0_diff : DifferentiableAt ℝ (fun s ↦ T0 s r) t) :
    let T0Scaled : ℝ → ℝ → ℝ := fun s q ↦ (1 / 2) * (a s) ^ 2 * T0 s q;
    -(deriv (fun s ↦ T0Scaled s r) t +
        (deriv a t / a t) * (3 * T0Scaled t r + T1 t r + 2 * T2 t r)) =
      flrwPaperDivT_t a T0 T1 T2 t r := by
  have hd : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (a s) ^ 2 * T0 s r)
      ((1 / 2 : ℝ) * (2 * a t * deriv a t) * T0 t r +
        (1 / 2 : ℝ) * (a t) ^ 2 * deriv (fun s ↦ T0 s r) t) t := by
    have ha2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (a s) ^ 2)
        ((1 / 2 : ℝ) * (2 * a t * deriv a t)) t := by
      refine ((ha_diff.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
    exact ha2.mul hT0_diff.hasDerivAt
  dsimp only
  rw [hd.deriv, flrwPaperDivT_t]
  field_simp [ha_ne]
  ring

/-- **Ideal-fluid radial pressure constancy**: when the spatial pressures are isotropic (`T₁ = T₂`),
vanishing of the intrinsic Levi-Civita divergence `g.divBilin g.leviCivitaConnection T` forces
`∂_r T₁(t, r) = 0` at every spacetime point, and on `flrwDomain` makes `T₁(t, ·)` independent of
radius `r > 0`. -/
theorem flrw_idealFluid_divBilin_zero_deriv_rad_eq_zero (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ flrwDomain)
    (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1)) (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t)
    (T0 T1 : ℝ → ℝ → ℝ)
    (hT0 : ContDiffOn ℝ ∞ (Function.uncurry T0) (Ioo 0 1 ×ˢ Ioi 0))
    (hT1 : ContDiffOn ℝ ∞ (Function.uncurry T1) (Ioo 0 1 ×ˢ Ioi 0))
    (hdiv : ∀ x : U, (exoticFLRWMetricOn U hU a ha ha_pos).divBilin
      (exoticFLRWMetricOn U hU a ha ha_pos).leviCivitaConnection
      (flrwStressBilinOn U hU a ha T0 T1 T1 hT0 hT1 hT1) x = 0) :
    (∀ x : U, deriv (fun s ↦ T1 (x.1 0) s) (x.1 1) = 0) ∧
      ((U = flrwDomain) → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ r₁ > 0, ∀ r₂ > 0, T1 t r₁ = T1 t r₂) := by
  have hderiv : ∀ x : U, deriv (fun s ↦ T1 (x.1 0) s) (x.1 1) = 0 := fun x ↦ by
    have hx := DFunLike.congr_fun (hdiv x) (coordFrameVec U x 1)
    rw [LinearMap.zero_apply, flrw_divBilin_eq_true] at hx
    simpa using hx
  refine ⟨hderiv, fun hUeq t ht r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  subst hUeq
  have hdiff_rad : DifferentiableOn ℝ (fun s ↦ T1 t s) (Ioi 0) := fun r hr ↦ by
    have hp : (t, r) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) := ⟨ht, hr⟩
    have hc : ContDiffAt ℝ ∞ (Function.uncurry T1) (t, r) :=
      hT1.contDiffAt ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds hp)
    have hemb : ContDiff ℝ ∞ (fun s : ℝ ↦ (t, s)) := contDiff_const.prodMk contDiff_id
    exact ((hc.comp r hemb.contDiffAt).differentiableAt (by simp)).differentiableWithinAt
  have hd_zero : ∀ r ∈ Ioi (0 : ℝ), deriv (fun s ↦ T1 t s) r = 0 := fun r hr ↦ by
    let x : flrwDomain := ⟨![t, r, Real.pi / 2, 0],
      (mem_flrwDomain _).mpr ⟨ht, hr,
        by simp only [Matrix.cons_val]; linarith [Real.pi_pos],
        by simp only [Matrix.cons_val]; linarith [Real.pi_pos]⟩⟩
    exact hderiv x
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff_rad hd_zero hr₁ hr₂

end CovariantDivergence

/-! ### 3. Intrinsic Einstein Field Equations vs. Displayed `eq:E00`–`eq:E22` -/

section EinsteinFieldEquations

/-- Mixed Einstein operator components of `exoticFLRWMetricOn` on any open `U ⊆ flrwDomain`. -/
theorem exoticFLRWMetricOn_einsteinOp_eq (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ flrwDomain)
    (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1)) (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t)
    (x : U) (i j : Fin 4) :
    (coordBasis U x).repr
        (einsteinOp (exoticFLRWMetricOn U hU a ha ha_pos) x (coordFrameVec U x j)) i =
      let h := deriv a (x.1 0) / a (x.1 0)
      let h2 := deriv (deriv a) (x.1 0) / a (x.1 0)
      let rad := 1 / ((x.1 1) ^ 2 * (a (x.1 0)) ^ 2)
      if i = j then
        match i with
        | 0 => -3 * h ^ 2 + rad
        | 1 => -h ^ 2 - 2 * h2 + rad
        | 2 => -h ^ 2 - 2 * h2
        | 3 => -h ^ 2 - 2 * h2
      else 0 := by
  let x' : flrwDomain := ⟨x.1, hU x.2⟩
  have hgU : exoticFLRWMetricOn U hU a ha ha_pos =
      coordMetric U (fun y ↦ Matrix.diagonal (flrwDiag a (1 / 2) y))
        (contDiffOn_diag_matrix U (flrwDiag a (1 / 2))
          (fun m ↦ (contDiffOn_flrwDiag ha (1 / 2) m).mono hU))
        (fun _ _ ↦ Matrix.isSymm_diagonal _)
        (fun y hy ↦ det_diag_ne_zero _ (flrwDiag_ne_zero ha_pos (by norm_num) y (hU hy))) := by
    rw [exoticFLRWMetricOn_def, coordDiagMetric_def]
  have hgF : exoticFLRWMetric a ha ha_pos =
      coordMetric flrwDomain (fun y ↦ Matrix.diagonal (flrwDiag a (1 / 2) y))
        (contDiffOn_diag_matrix flrwDomain (flrwDiag a (1 / 2)) (contDiffOn_flrwDiag ha (1 / 2)))
        (fun _ _ ↦ Matrix.isSymm_diagonal _)
        (fun y hy ↦ det_diag_ne_zero _ (flrwDiag_ne_zero ha_pos (by norm_num) y hy)) :=
    (exoticFLRWMetric_def a ha ha_pos).trans
      (anisotropicFLRWMetric_eq_coordMetric a ha ha_pos (1 / 2) (by norm_num))
  have h1 := einsteinOp_coordMetric_eq U
    (fun y ↦ Matrix.diagonal (flrwDiag a (1 / 2) y))
    (contDiffOn_diag_matrix U (flrwDiag a (1 / 2))
      (fun m ↦ (contDiffOn_flrwDiag ha (1 / 2) m).mono hU))
    (fun _ _ ↦ Matrix.isSymm_diagonal _)
    (fun y hy ↦ det_diag_ne_zero _ (flrwDiag_ne_zero ha_pos (by norm_num) y (hU hy))) x i j
  have h2 := einsteinOp_coordMetric_eq flrwDomain
    (fun y ↦ Matrix.diagonal (flrwDiag a (1 / 2) y))
    (contDiffOn_diag_matrix flrwDomain (flrwDiag a (1 / 2)) (contDiffOn_flrwDiag ha (1 / 2)))
    (fun _ _ ↦ Matrix.isSymm_diagonal _)
    (fun y hy ↦ det_diag_ne_zero _ (flrwDiag_ne_zero ha_pos (by norm_num) y hy)) x' i j
  dsimp only at h1 h2
  rw [hgU, h1, ← h2, ← hgF]
  exact exoticFLRW_einsteinOp_eq a ha ha_pos x' i j

/-- **True intrinsic Einstein equations equivalence**: on any open `U ⊆ flrwDomain`,
`einsteinOp g x = κ • flrwStressOp U T0 T1 T2 x` holds if and only if the three coupled
field equations hold at `(t, r) = (x.1 0, x.1 1)`. -/
theorem flrw_einstein_eq_kappa_stress_iff (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ flrwDomain)
    (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1)) (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t)
    (T0 T1 T2 : ℝ → ℝ → ℝ) (κ : ℝ) (x : U) :
    einsteinOp (exoticFLRWMetricOn U hU a ha ha_pos) x = κ • flrwStressOp U T0 T1 T2 x ↔
      3 * (deriv a (x.1 0) / a (x.1 0)) ^ 2 - 1 / ((x.1 1) ^ 2 * (a (x.1 0)) ^ 2) -
          κ * T0 (x.1 0) (x.1 1) = 0 ∧
        -κ * T1 (x.1 0) (x.1 1) - (deriv a (x.1 0) / a (x.1 0)) ^ 2 -
            2 * (deriv (deriv a) (x.1 0) / a (x.1 0)) +
            1 / ((x.1 1) ^ 2 * (a (x.1 0)) ^ 2) = 0 ∧
        -κ * T2 (x.1 0) (x.1 1) - (deriv a (x.1 0) / a (x.1 0)) ^ 2 -
            2 * (deriv (deriv a) (x.1 0) / a (x.1 0)) = 0 := by
  let b := coordBasis U x
  have hlin_iff :
      einsteinOp (exoticFLRWMetricOn U hU a ha ha_pos) x = κ • flrwStressOp U T0 T1 T2 x ↔
        ∀ j i : Fin 4,
          b.repr (einsteinOp (exoticFLRWMetricOn U hU a ha ha_pos) x (coordFrameVec U x j)) i =
            b.repr ((κ • flrwStressOp U T0 T1 T2 x) (coordFrameVec U x j)) i := by
    constructor
    · intro h j i; rw [h]
    · intro h
      refine b.ext fun j ↦ b.repr.injective ?_
      ext i
      change b.repr (einsteinOp (exoticFLRWMetricOn U hU a ha ha_pos) x (coordBasis U x j)) i =
        b.repr ((κ • flrwStressOp U T0 T1 T2 x) (coordBasis U x j)) i
      rw [coordBasis_apply]
      exact h j i
  rw [hlin_iff]
  constructor
  · intro h
    have h00 := h 0 0; have h11 := h 1 1; have h22 := h 2 2
    simp only [b, LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      exoticFLRWMetricOn_einsteinOp_eq, coordBasis_repr_flrwStressOp, ↓reduceIte,
      flrwStressMixedDiag_zero, flrwStressMixedDiag_one, flrwStressMixedDiag_two] at h00 h11 h22
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨he0, he1, he2⟩ j i
    simp only [b, LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      exoticFLRWMetricOn_einsteinOp_eq, coordBasis_repr_flrwStressOp]
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero,
        flrwStressMixedDiag_zero, flrwStressMixedDiag_one, flrwStressMixedDiag_two,
        flrwStressMixedDiag_three] <;>
      linarith

/-- Displayed `(0, 0)` Einstein equation from the source paper:
`-½ κ T₀(t, r) a(t)² + 3 (ȧ / a)² - 1 / (r² a(t)²)`. -/
def flrwPaperE00 (a : ℝ → ℝ) (T0 : ℝ → ℝ → ℝ) (κ t r : ℝ) : ℝ :=
  -(1 / 2) * κ * T0 t r * (a t) ^ 2 + 3 * (deriv a t / a t) ^ 2 - 1 / (r ^ 2 * (a t) ^ 2)

/-- Displayed `(1, 1)` Einstein equation from the source paper:
`-κ T₁(t, r) - (ȧ / a)² - 2 (ä / a) + 1 / (r² a(t)²)`. -/
def flrwPaperE11 (a : ℝ → ℝ) (T1 : ℝ → ℝ → ℝ) (κ t r : ℝ) : ℝ :=
  -κ * T1 t r - (deriv a t / a t) ^ 2 - 2 * (deriv (deriv a) t / a t) + 1 / (r ^ 2 * (a t) ^ 2)

/-- Displayed `(2, 2)` Einstein equation from the source paper:
`-κ T₂(t, r) - (ȧ / a)² - 2 (ä / a)`. -/
def flrwPaperE22 (a : ℝ → ℝ) (T2 : ℝ → ℝ → ℝ) (κ t r : ℝ) : ℝ :=
  -κ * T2 t r - (deriv a t / a t) ^ 2 - 2 * (deriv (deriv a) t / a t)

end EinsteinFieldEquations

/-! ### 4. Paper Separable Solution and Weak Energy Condition Violation -/

section PaperSeparableSolution

/-- Scale factor `a(t) = (C₂ k₁ + t) / k₁` of the separable matter model. -/
@[expose] def flrwPaperSolA (k₁ C₂ t : ℝ) : ℝ := (C₂ * k₁ + t) / k₁

/-- Radial factor `R₀(r) = -2 (k₁² - 3 r²) / (k² κ r²)` of the separable density ansatz. -/
@[expose] def flrwPaperSolR0 (k k₁ κ r : ℝ) : ℝ := -2 * (k₁ ^ 2 - 3 * r ^ 2) / (k ^ 2 * κ * r ^ 2)

/-- Radial factor `R₁(r) = (K r² + 2 C₁) / (2 r²)` of the radial pressure ansatz. -/
@[expose] def flrwPaperSolR1 (K C₁ r : ℝ) : ℝ := (K * r ^ 2 + 2 * C₁) / (2 * r ^ 2)

/-- Temporal factor `t₀(t) = k² k₁² / (C₂ k₁ + t)⁴` of the density ansatz `k² (ȧ² / a⁴)`. -/
@[expose] def flrwPaperSolT0Small (k k₁ C₂ t : ℝ) : ℝ := k ^ 2 * k₁ ^ 2 / (C₂ * k₁ + t) ^ 4

/-- Temporal factor `t₁(t) = -2 / (C₂² K k₁² κ + 2 C₂ K k₁ κ t + K κ t²)` of `T₁`. -/
@[expose] def flrwPaperSolT1Small (K k₁ C₂ κ t : ℝ) : ℝ :=
  -2 / (C₂ ^ 2 * K * k₁ ^ 2 * κ + 2 * C₂ * K * k₁ * κ * t + K * κ * t ^ 2)

/-- Temporal angular pressure `t₂(t) = ½ K t₁(t)`. -/
@[expose] def flrwPaperSolT2Small (K k₁ C₂ κ t : ℝ) : ℝ :=
  (1 / 2) * K * flrwPaperSolT1Small K k₁ C₂ κ t

/-- Separable component `T₀(t, r) = R₀(r) t₀(t)` of the displayed solution. -/
@[expose] def flrwPaperSolT0 (k k₁ C₂ κ t r : ℝ) : ℝ :=
  flrwPaperSolR0 k k₁ κ r * flrwPaperSolT0Small k k₁ C₂ t

/-- Separable radial pressure `T₁(t, r) = t₁(t) R₁(r)` at integration constant `C₁ = -½ K k₁²`. -/
@[expose] def flrwPaperSolT1 (K k₁ C₂ κ t r : ℝ) : ℝ :=
  flrwPaperSolT1Small K k₁ C₂ κ t * flrwPaperSolR1 K (-(1 / 2) * K * k₁ ^ 2) r

/-- Angular pressure `T₂(t, r) = t₂(t)` of the displayed solution. -/
@[expose] def flrwPaperSolT2 (K k₁ C₂ κ t _r : ℝ) : ℝ :=
  flrwPaperSolT2Small K k₁ C₂ κ t

/-- Unfolding lemma for `flrwPaperSolA`. -/
theorem flrwPaperSolA_def (k₁ C₂ t : ℝ) : flrwPaperSolA k₁ C₂ t = (C₂ * k₁ + t) / k₁ := rfl

/-- Unfolding lemma for `flrwPaperSolR0`. -/
theorem flrwPaperSolR0_def (k k₁ κ r : ℝ) :
    flrwPaperSolR0 k k₁ κ r = -2 * (k₁ ^ 2 - 3 * r ^ 2) / (k ^ 2 * κ * r ^ 2) := rfl

/-- Unfolding lemma for `flrwPaperSolR1`. -/
theorem flrwPaperSolR1_def (K C₁ r : ℝ) :
    flrwPaperSolR1 K C₁ r = (K * r ^ 2 + 2 * C₁) / (2 * r ^ 2) := rfl

/-- Unfolding lemma for `flrwPaperSolT0Small`. -/
theorem flrwPaperSolT0Small_def (k k₁ C₂ t : ℝ) :
    flrwPaperSolT0Small k k₁ C₂ t = k ^ 2 * k₁ ^ 2 / (C₂ * k₁ + t) ^ 4 := rfl

/-- Unfolding lemma for `flrwPaperSolT1Small`. -/
theorem flrwPaperSolT1Small_def (K k₁ C₂ κ t : ℝ) :
    flrwPaperSolT1Small K k₁ C₂ κ t =
      -2 / (C₂ ^ 2 * K * k₁ ^ 2 * κ + 2 * C₂ * K * k₁ * κ * t + K * κ * t ^ 2) := rfl

/-- Unfolding lemma for `flrwPaperSolT2Small`. -/
theorem flrwPaperSolT2Small_def (K k₁ C₂ κ t : ℝ) :
    flrwPaperSolT2Small K k₁ C₂ κ t = (1 / 2) * K * flrwPaperSolT1Small K k₁ C₂ κ t := rfl

/-- Unfolding lemma for `flrwPaperSolT0`. -/
theorem flrwPaperSolT0_def (k k₁ C₂ κ t r : ℝ) :
    flrwPaperSolT0 k k₁ C₂ κ t r = flrwPaperSolR0 k k₁ κ r * flrwPaperSolT0Small k k₁ C₂ t := rfl

/-- Unfolding lemma for `flrwPaperSolT1`. -/
theorem flrwPaperSolT1_def (K k₁ C₂ κ t r : ℝ) :
    flrwPaperSolT1 K k₁ C₂ κ t r =
      flrwPaperSolT1Small K k₁ C₂ κ t * flrwPaperSolR1 K (-(1 / 2) * K * k₁ ^ 2) r := rfl

/-- Unfolding lemma for `flrwPaperSolT2`. -/
theorem flrwPaperSolT2_def (K k₁ C₂ κ t r : ℝ) :
    flrwPaperSolT2 K k₁ C₂ κ t r = flrwPaperSolT2Small K k₁ C₂ κ t := rfl

lemma deriv_flrwPaperSolA (k₁ C₂ : ℝ) :
    deriv (flrwPaperSolA k₁ C₂) = fun _ ↦ 1 / k₁ := by
  ext t
  have hd : HasDerivAt (fun s : ℝ ↦ (C₂ * k₁ + s) / k₁) (1 / k₁) t := by
    simpa using ((hasDerivAt_id t).const_add (C₂ * k₁)).div_const k₁
  exact hd.deriv

lemma deriv2_flrwPaperSolA (k₁ C₂ : ℝ) :
    deriv (deriv (flrwPaperSolA k₁ C₂)) = fun _ ↦ 0 := by
  rw [deriv_flrwPaperSolA k₁ C₂]; ext t; exact deriv_const t (1 / k₁)

/-- Verification of the ansatz `t₀(t) = k² (ȧ(t)² / a(t)⁴)` for `flrwPaperSolT0Small`. -/
theorem flrwPaperSolT0Small_eq_ansatz {k k₁ C₂ t : ℝ} (hk₁ : k₁ ≠ 0) :
    flrwPaperSolT0Small k k₁ C₂ t =
      k ^ 2 * ((deriv (flrwPaperSolA k₁ C₂) t) ^ 2 / (flrwPaperSolA k₁ C₂ t) ^ 4) := by
  rw [deriv_flrwPaperSolA k₁ C₂, flrwPaperSolT0Small, flrwPaperSolA]
  field_simp [hk₁]

private lemma deriv_flrwPaperSolT0_time {k k₁ C₂ κ t r : ℝ}
    (hk : k ≠ 0) (hκ : κ ≠ 0) (hr : r ≠ 0) (hu : C₂ * k₁ + t ≠ 0) :
    deriv (fun s ↦ flrwPaperSolT0 k k₁ C₂ κ s r) t =
      8 * (k₁ ^ 2 - 3 * r ^ 2) * k₁ ^ 2 / (κ * r ^ 2 * (C₂ * k₁ + t) ^ 5) := by
  have hd_u4 : HasDerivAt (fun s : ℝ ↦ ((C₂ * k₁ + s) ^ 4)⁻¹)
      (-(4 * (C₂ * k₁ + t) ^ 3) / ((C₂ * k₁ + t) ^ 4) ^ 2) t := by
    have hu1 : HasDerivAt (fun s : ℝ ↦ C₂ * k₁ + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (C₂ * k₁)
    have hu4 : HasDerivAt (fun s : ℝ ↦ (C₂ * k₁ + s) ^ 4) (4 * (C₂ * k₁ + t) ^ 3) t := by
      refine (hu1.pow 4).congr_deriv ?_; norm_num
    exact hu4.inv (pow_ne_zero 4 hu)
  have hfun : (fun s : ℝ ↦ flrwPaperSolT0 k k₁ C₂ κ s r) =
      fun s ↦ (flrwPaperSolR0 k k₁ κ r * (k ^ 2 * k₁ ^ 2)) * ((C₂ * k₁ + s) ^ 4)⁻¹ := by
    ext s; simp only [flrwPaperSolT0, flrwPaperSolT0Small, div_eq_mul_inv]; ring
  rw [hfun, (hd_u4.const_mul _).deriv, flrwPaperSolR0]
  field_simp [hk, hκ, hr, hu]
  ring

private lemma deriv_flrwPaperSolT1_rad {K k₁ C₂ κ t r : ℝ}
    (hK : K ≠ 0) (hκ : κ ≠ 0) (hr : r ≠ 0) (hu : C₂ * k₁ + t ≠ 0) :
    deriv (fun q ↦ flrwPaperSolT1 K k₁ C₂ κ t q) r =
      -2 * k₁ ^ 2 / (κ * r ^ 3 * (C₂ * k₁ + t) ^ 2) := by
  have hev : (fun q : ℝ ↦ flrwPaperSolT1 K k₁ C₂ κ t q) =ᶠ[𝓝 r]
      fun q ↦ flrwPaperSolT1Small K k₁ C₂ κ t * (K / 2 - (1 / 2) * K * k₁ ^ 2 * (q ^ 2)⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with q hq
    simp only [flrwPaperSolT1, flrwPaperSolR1]
    field_simp [hq]
    ring
  have hd_inv : HasDerivAt (fun q : ℝ ↦ (q ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
    have hq2 : HasDerivAt (fun q : ℝ ↦ q ^ 2) (2 * r) r := by
      refine ((hasDerivAt_id r).pow 2).congr_deriv ?_; norm_num
    exact hq2.inv (pow_ne_zero 2 hr)
  have hd : HasDerivAt
      (fun q : ℝ ↦ flrwPaperSolT1Small K k₁ C₂ κ t *
        (K / 2 - (1 / 2) * K * k₁ ^ 2 * (q ^ 2)⁻¹))
      (flrwPaperSolT1Small K k₁ C₂ κ t *
        (0 - (1 / 2) * K * k₁ ^ 2 * (-(2 * r) / (r ^ 2) ^ 2))) r :=
    ((hasDerivAt_const r (K / 2)).sub (hd_inv.const_mul ((1 / 2) * K * k₁ ^ 2))).const_mul _
  have hden : C₂ ^ 2 * K * k₁ ^ 2 * κ + 2 * C₂ * K * k₁ * κ * t + K * κ * t ^ 2 =
      K * κ * (C₂ * k₁ + t) ^ 2 := by ring
  rw [hev.deriv_eq, hd.deriv, flrwPaperSolT1Small, hden]
  field_simp [hK, hκ, hr, hu]
  ring

/-- **Displayed solution verification**: at `C₁ = -½ K k₁²`, `(flrwPaperSolA, flrwPaperSolT0,
flrwPaperSolT1, flrwPaperSolT2)` satisfies all three displayed Einstein equations (`flrwPaperE00`,
`flrwPaperE11`, `flrwPaperE22`) and both components of the displayed divergence (`flrwPaperDivT_t`,
`flrwPaperDivT_r`) identically. -/
theorem flrwPaperSol_solves_paper_system {k K k₁ C₂ κ t r : ℝ}
    (hk : k ≠ 0) (hK : K ≠ 0) (hk₁ : k₁ ≠ 0) (hκ : κ ≠ 0) (hr : r ≠ 0)
    (hu : C₂ * k₁ + t ≠ 0) :
    flrwPaperE00 (flrwPaperSolA k₁ C₂) (flrwPaperSolT0 k k₁ C₂ κ) κ t r = 0 ∧
      flrwPaperE11 (flrwPaperSolA k₁ C₂) (flrwPaperSolT1 K k₁ C₂ κ) κ t r = 0 ∧
      flrwPaperE22 (flrwPaperSolA k₁ C₂) (flrwPaperSolT2 K k₁ C₂ κ) κ t r = 0 ∧
      flrwPaperDivT_t (flrwPaperSolA k₁ C₂) (flrwPaperSolT0 k k₁ C₂ κ)
        (flrwPaperSolT1 K k₁ C₂ κ) (flrwPaperSolT2 K k₁ C₂ κ) t r = 0 ∧
      flrwPaperDivT_r (flrwPaperSolT1 K k₁ C₂ κ) (flrwPaperSolT2 K k₁ C₂ κ) t r = 0 := by
  have hden : C₂ ^ 2 * K * k₁ ^ 2 * κ + 2 * C₂ * K * k₁ * κ * t + K * κ * t ^ 2 =
      K * κ * (C₂ * k₁ + t) ^ 2 := by ring
  have hdt := deriv_flrwPaperSolT0_time hk hκ hr hu
  have hdr := deriv_flrwPaperSolT1_rad hK hκ hr hu
  have hda := congrFun (deriv_flrwPaperSolA k₁ C₂) t
  have hda2 := congrFun (deriv2_flrwPaperSolA k₁ C₂) t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [flrwPaperE00, hda, flrwPaperSolA, flrwPaperSolT0, flrwPaperSolR0,
      flrwPaperSolT0Small]
    field_simp [hk, hk₁, hκ, hr, hu]; ring
  · simp only [flrwPaperE11, hda, hda2, flrwPaperSolA, flrwPaperSolT1, flrwPaperSolT1Small,
      flrwPaperSolR1, hden]
    field_simp [hK, hk₁, hκ, hr, hu]; ring
  · simp only [flrwPaperE22, hda, hda2, flrwPaperSolA, flrwPaperSolT2, flrwPaperSolT2Small,
      flrwPaperSolT1Small, hden]
    field_simp [hK, hk₁, hκ, hr, hu]; ring
  · rw [flrwPaperDivT_t, hdt]
    simp only [hda, flrwPaperSolA, flrwPaperSolT0, flrwPaperSolR0,
      flrwPaperSolT0Small, flrwPaperSolT1, flrwPaperSolT1Small, flrwPaperSolR1, flrwPaperSolT2,
      flrwPaperSolT2Small, hden]
    field_simp [hk, hK, hk₁, hκ, hr, hu]; ring
  · rw [flrwPaperDivT_r, hdr]
    simp only [flrwPaperSolT1, flrwPaperSolT1Small, flrwPaperSolR1,
      flrwPaperSolT2, flrwPaperSolT2Small, hden]
    field_simp [hK, hκ, hr, hu]; ring

/-- Expanded rational expression for `T₀ + T₁` of the displayed separable solution. -/
theorem flrwPaperSol_T0_add_T1 {k K k₁ C₂ κ t r : ℝ}
    (hk : k ≠ 0) (hK : K ≠ 0) (hκ : κ ≠ 0) (hr : r ≠ 0) :
    flrwPaperSolT0 k k₁ C₂ κ t r + flrwPaperSolT1 K k₁ C₂ κ t r =
      ((C₂ ^ 2 - 2) * k₁ ^ 4 - (C₂ ^ 2 - 6) * k₁ ^ 2 * r ^ 2 + (k₁ ^ 2 - r ^ 2) * t ^ 2 +
        2 * (C₂ * k₁ ^ 3 - C₂ * k₁ * r ^ 2) * t) /
      (C₂ ^ 4 * k₁ ^ 4 * κ * r ^ 2 + 4 * C₂ ^ 3 * k₁ ^ 3 * κ * r ^ 2 * t +
        6 * C₂ ^ 2 * k₁ ^ 2 * κ * r ^ 2 * t ^ 2 + 4 * C₂ * k₁ * κ * r ^ 2 * t ^ 3 +
        κ * r ^ 2 * t ^ 4) := by
  have hden : C₂ ^ 2 * K * k₁ ^ 2 * κ + 2 * C₂ * K * k₁ * κ * t + K * κ * t ^ 2 =
      K * κ * (C₂ * k₁ + t) ^ 2 := by ring
  have hden4 : C₂ ^ 4 * k₁ ^ 4 * κ * r ^ 2 + 4 * C₂ ^ 3 * k₁ ^ 3 * κ * r ^ 2 * t +
      6 * C₂ ^ 2 * k₁ ^ 2 * κ * r ^ 2 * t ^ 2 + 4 * C₂ * k₁ * κ * r ^ 2 * t ^ 3 +
      κ * r ^ 2 * t ^ 4 = κ * r ^ 2 * (C₂ * k₁ + t) ^ 4 := by ring
  rw [hden4]
  simp only [flrwPaperSolT0, flrwPaperSolR0, flrwPaperSolT0Small, flrwPaperSolT1,
    flrwPaperSolT1Small, flrwPaperSolR1, hden]
  field_simp [hk, hK, hκ, hr]; ring

/-- **Density positivity threshold** (`3 r² > k₁²`): for `κ > 0`, `k ≠ 0`, `k₁ ≠ 0`, `r ≠ 0`, and
`C₂ k₁ + t ≠ 0`, the displayed energy-density component `flrwPaperSolT0 k k₁ C₂ κ t r` is strictly
positive if and only if `k₁ ^ 2 < 3 * r ^ 2`. -/
theorem flrwPaperSolT0_pos_iff {k k₁ C₂ κ t r : ℝ}
    (hk : k ≠ 0) (hk₁ : k₁ ≠ 0) (hκ : 0 < κ) (hr : r ≠ 0) (hu : C₂ * k₁ + t ≠ 0) :
    0 < flrwPaperSolT0 k k₁ C₂ κ t r ↔ k₁ ^ 2 < 3 * r ^ 2 := by
  have heq : flrwPaperSolT0 k k₁ C₂ κ t r =
      2 * k₁ ^ 2 * (3 * r ^ 2 - k₁ ^ 2) / (κ * r ^ 2 * (C₂ * k₁ + t) ^ 4) := by
    simp only [flrwPaperSolT0, flrwPaperSolR0, flrwPaperSolT0Small]
    field_simp [hk, hκ.ne', hr, hu]; ring
  have hk2 : 0 < 2 * k₁ ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hk₁)
  have hu4 : 0 < (C₂ * k₁ + t) ^ 4 := by
    have : 0 < ((C₂ * k₁ + t) ^ 2) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero 2 hu)
    linarith [show ((C₂ * k₁ + t) ^ 2) ^ 2 = (C₂ * k₁ + t) ^ 4 by ring]
  have hden : 0 < κ * r ^ 2 * (C₂ * k₁ + t) ^ 4 :=
    mul_pos (mul_pos hκ (sq_pos_of_ne_zero hr)) hu4
  rw [heq, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hk2, sub_pos]

/-- **Positivity of `T₀ + T₁` for `t ≥ 0`**: when `√2 < C₂ < √6`, `0 < r < k₁`, `κ > 0`, and
`0 ≤ t` (`k ≠ 0, K ≠ 0`), the sum `flrwPaperSolT0 + flrwPaperSolT1` is strictly positive
(note that for `t < 0` near `-C₂ k₁` with `3 r² < k₁²` it turns negative, and that `r < k₁`
overlaps `k₁² < 3 r²` on the nonempty shell `k₁ / √3 < r < k₁`; see `Errata.lean`). -/
theorem flrwPaperSol_T0_add_T1_pos_of_nonneg_time {k K k₁ C₂ κ t r : ℝ}
    (hk : k ≠ 0) (hK : K ≠ 0) (hk₁ : 0 < k₁) (hκ : 0 < κ) (hr : 0 < r) (hrk : r < k₁)
    (hC₂_lo : Real.sqrt 2 < C₂) (hC₂_hi : C₂ < Real.sqrt 6) (ht : 0 ≤ t) :
    0 < flrwPaperSolT0 k k₁ C₂ κ t r + flrwPaperSolT1 K k₁ C₂ κ t r := by
  have hC₂_pos : 0 < C₂ := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hC₂_lo
  have hC₂_sq_gt : 2 < C₂ ^ 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hC₂_sq_lt : C₂ ^ 2 < 6 := by
    have h6 : (Real.sqrt 6) ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 6]
  have hr2_lt : r ^ 2 < k₁ ^ 2 := by nlinarith
  have hk₁4_pos : 0 < k₁ ^ 4 := by positivity
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hk₁2_pos : 0 < k₁ ^ 2 := sq_pos_of_pos hk₁
  have hu_pos : 0 < C₂ * k₁ + t := by nlinarith
  rw [flrwPaperSol_T0_add_T1 hk hK hκ.ne' hr.ne']
  have hnum : 0 < (C₂ ^ 2 - 2) * k₁ ^ 4 - (C₂ ^ 2 - 6) * k₁ ^ 2 * r ^ 2 +
      (k₁ ^ 2 - r ^ 2) * t ^ 2 + 2 * (C₂ * k₁ ^ 3 - C₂ * k₁ * r ^ 2) * t := by
    have ht1 : 0 < (C₂ ^ 2 - 2) * k₁ ^ 4 := mul_pos (by linarith) hk₁4_pos
    have ht2 : 0 ≤ (6 - C₂ ^ 2) * (k₁ ^ 2 * r ^ 2) := mul_nonneg (by linarith) (by positivity)
    have ht3 : 0 ≤ (k₁ ^ 2 - r ^ 2) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
    have ht4 : 0 ≤ 2 * C₂ * k₁ * (k₁ ^ 2 - r ^ 2) * t :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) ht
    linarith
  have hden : 0 < C₂ ^ 4 * k₁ ^ 4 * κ * r ^ 2 + 4 * C₂ ^ 3 * k₁ ^ 3 * κ * r ^ 2 * t +
      6 * C₂ ^ 2 * k₁ ^ 2 * κ * r ^ 2 * t ^ 2 + 4 * C₂ * k₁ * κ * r ^ 2 * t ^ 3 +
      κ * r ^ 2 * t ^ 4 := by
    have hid : C₂ ^ 4 * k₁ ^ 4 * κ * r ^ 2 + 4 * C₂ ^ 3 * k₁ ^ 3 * κ * r ^ 2 * t +
        6 * C₂ ^ 2 * k₁ ^ 2 * κ * r ^ 2 * t ^ 2 + 4 * C₂ * k₁ * κ * r ^ 2 * t ^ 3 +
        κ * r ^ 2 * t ^ 4 = κ * r ^ 2 * (C₂ * k₁ + t) ^ 4 := by ring
    rw [hid]; positivity
  exact div_pos hnum hden

/-- Expanded rational expression for `T₀ + T₂` of the displayed separable solution. -/
theorem flrwPaperSol_T0_add_T2 {k K k₁ C₂ κ t r : ℝ}
    (hk : k ≠ 0) (hK : K ≠ 0) (hκ : κ ≠ 0) (hr : r ≠ 0) :
    flrwPaperSolT0 k k₁ C₂ κ t r + flrwPaperSolT2 K k₁ C₂ κ t r =
      -((C₂ ^ 2 - 6) * k₁ ^ 2 * r ^ 2 + 2 * C₂ * k₁ * r ^ 2 * t + 2 * k₁ ^ 4 + r ^ 2 * t ^ 2) /
      (C₂ ^ 4 * k₁ ^ 4 * κ * r ^ 2 + 4 * C₂ ^ 3 * k₁ ^ 3 * κ * r ^ 2 * t +
        6 * C₂ ^ 2 * k₁ ^ 2 * κ * r ^ 2 * t ^ 2 + 4 * C₂ * k₁ * κ * r ^ 2 * t ^ 3 +
        κ * r ^ 2 * t ^ 4) := by
  have hden : C₂ ^ 2 * K * k₁ ^ 2 * κ + 2 * C₂ * K * k₁ * κ * t + K * κ * t ^ 2 =
      K * κ * (C₂ * k₁ + t) ^ 2 := by ring
  have hden4 : C₂ ^ 4 * k₁ ^ 4 * κ * r ^ 2 + 4 * C₂ ^ 3 * k₁ ^ 3 * κ * r ^ 2 * t +
      6 * C₂ ^ 2 * k₁ ^ 2 * κ * r ^ 2 * t ^ 2 + 4 * C₂ * k₁ * κ * r ^ 2 * t ^ 3 +
      κ * r ^ 2 * t ^ 4 = κ * r ^ 2 * (C₂ * k₁ + t) ^ 4 := by ring
  rw [hden4]
  simp only [flrwPaperSolT0, flrwPaperSolR0, flrwPaperSolT0Small, flrwPaperSolT2,
    flrwPaperSolT2Small, flrwPaperSolT1Small, hden]
  field_simp [hk, hK, hκ, hr]; ring

/-- In the large-time regime `(C₂ k₁ + t)² ≥ 6 k₁²` (`κ > 0`), `T₀ + T₂ < 0` holds at every
radius `r ≠ 0`, violating both the weak and null energy conditions. -/
theorem flrwPaperSol_T0_add_T2_neg_large_time {k K k₁ C₂ κ t r : ℝ}
    (hk : k ≠ 0) (hK : K ≠ 0) (hk₁ : k₁ ≠ 0) (hκ : 0 < κ) (hr : r ≠ 0)
    (hlarge : 6 * k₁ ^ 2 ≤ (C₂ * k₁ + t) ^ 2) :
    flrwPaperSolT0 k k₁ C₂ κ t r + flrwPaperSolT2 K k₁ C₂ κ t r < 0 := by
  have hk₁_pos : 0 < k₁ ^ 2 := sq_pos_of_ne_zero hk₁
  have hu2_pos : 0 < (C₂ * k₁ + t) ^ 2 := by linarith
  rw [flrwPaperSol_T0_add_T2 hk hK hκ.ne' hr]
  have hnum : 0 < (C₂ ^ 2 - 6) * k₁ ^ 2 * r ^ 2 + 2 * C₂ * k₁ * r ^ 2 * t +
      2 * k₁ ^ 4 + r ^ 2 * t ^ 2 := by
    have hid : (C₂ ^ 2 - 6) * k₁ ^ 2 * r ^ 2 + 2 * C₂ * k₁ * r ^ 2 * t +
        2 * k₁ ^ 4 + r ^ 2 * t ^ 2 =
        r ^ 2 * ((C₂ * k₁ + t) ^ 2 - 6 * k₁ ^ 2) + 2 * k₁ ^ 4 := by ring
    rw [hid]
    have hr2 : 0 ≤ r ^ 2 * ((C₂ * k₁ + t) ^ 2 - 6 * k₁ ^ 2) :=
      mul_nonneg (sq_nonneg r) (by linarith)
    have hk4 : 0 < 2 * k₁ ^ 4 := by positivity
    linarith
  have hden : 0 < C₂ ^ 4 * k₁ ^ 4 * κ * r ^ 2 + 4 * C₂ ^ 3 * k₁ ^ 3 * κ * r ^ 2 * t +
      6 * C₂ ^ 2 * k₁ ^ 2 * κ * r ^ 2 * t ^ 2 + 4 * C₂ * k₁ * κ * r ^ 2 * t ^ 3 +
      κ * r ^ 2 * t ^ 4 := by
    have hid : C₂ ^ 4 * k₁ ^ 4 * κ * r ^ 2 + 4 * C₂ ^ 3 * k₁ ^ 3 * κ * r ^ 2 * t +
        6 * C₂ ^ 2 * k₁ ^ 2 * κ * r ^ 2 * t ^ 2 + 4 * C₂ * k₁ * κ * r ^ 2 * t ^ 3 +
        κ * r ^ 2 * t ^ 4 = κ * r ^ 2 * ((C₂ * k₁ + t) ^ 2) ^ 2 := by ring
    rw [hid]
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    positivity
  rw [neg_div]
  exact neg_lt_zero.mpr (div_pos hnum hden)

/-- Smoothness of `flrwPaperSolA k₁ C₂` on `Ioo 0 1`. -/
theorem contDiffOn_flrwPaperSolA (k₁ C₂ : ℝ) :
    ContDiffOn ℝ ∞ (flrwPaperSolA k₁ C₂) (Ioo 0 1) :=
  (contDiffOn_const.add contDiffOn_id).div_const k₁

/-- Smoothness of `Function.uncurry (flrwPaperSolT0 k k₁ C₂ κ)` on `Ioo 0 1 ×ˢ Ioi 0`. -/
theorem contDiffOn_uncurry_flrwPaperSolT0 {k k₁ C₂ κ : ℝ} (hk : k ≠ 0) (hκ : κ ≠ 0)
    (hu : ∀ t ∈ Ioo 0 1, C₂ * k₁ + t ≠ 0) :
    ContDiffOn ℝ ∞ (Function.uncurry (flrwPaperSolT0 k k₁ C₂ κ)) (Ioo 0 1 ×ˢ Ioi 0) := by
  have hR0 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ flrwPaperSolR0 k k₁ κ p.2) (Ioo 0 1 ×ˢ Ioi 0) :=
    (contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_snd.pow 2)))).div
      (contDiffOn_const.mul (contDiffOn_snd.pow 2))
      fun p hp ↦ mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hk) hκ) (pow_ne_zero 2 hp.2.ne')
  have ht0 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ flrwPaperSolT0Small k k₁ C₂ p.1)
      (Ioo 0 1 ×ˢ Ioi 0) :=
    contDiffOn_const.div ((contDiffOn_const.add contDiffOn_fst).pow 4)
      fun p hp ↦ pow_ne_zero 4 (hu p.1 hp.1)
  exact hR0.mul ht0

/-- Smoothness of `Function.uncurry (flrwPaperSolT1 K k₁ C₂ κ)` on `Ioo 0 1 ×ˢ Ioi 0`. -/
theorem contDiffOn_uncurry_flrwPaperSolT1 {K k₁ C₂ κ : ℝ} (hK : K ≠ 0) (hκ : κ ≠ 0)
    (hu : ∀ t ∈ Ioo 0 1, C₂ * k₁ + t ≠ 0) :
    ContDiffOn ℝ ∞ (Function.uncurry (flrwPaperSolT1 K k₁ C₂ κ)) (Ioo 0 1 ×ˢ Ioi 0) := by
  have ht1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ flrwPaperSolT1Small K k₁ C₂ κ p.1)
      (Ioo 0 1 ×ˢ Ioi 0) :=
    contDiffOn_const.div
      ((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_fst)).add
        (contDiffOn_const.mul (contDiffOn_fst.pow 2)))
      fun p hp ↦ by
        have hid : C₂ ^ 2 * K * k₁ ^ 2 * κ + 2 * C₂ * K * k₁ * κ * p.1 + K * κ * p.1 ^ 2 =
            K * κ * (C₂ * k₁ + p.1) ^ 2 := by ring
        rw [hid]
        exact mul_ne_zero (mul_ne_zero hK hκ) (pow_ne_zero 2 (hu p.1 hp.1))
  have hR1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ flrwPaperSolR1 K (-(1 / 2) * K * k₁ ^ 2) p.2)
      (Ioo 0 1 ×ˢ Ioi 0) :=
    ((contDiffOn_const.mul (contDiffOn_snd.pow 2)).add contDiffOn_const).div
      (contDiffOn_const.mul (contDiffOn_snd.pow 2))
      fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hp.2.ne')
  exact ht1.mul hR1

/-- Smoothness of `Function.uncurry (flrwPaperSolT2 K k₁ C₂ κ)` on `Ioo 0 1 ×ˢ Ioi 0`. -/
theorem contDiffOn_uncurry_flrwPaperSolT2 {K k₁ C₂ κ : ℝ} (hK : K ≠ 0) (hκ : κ ≠ 0)
    (hu : ∀ t ∈ Ioo 0 1, C₂ * k₁ + t ≠ 0) :
    ContDiffOn ℝ ∞ (Function.uncurry (flrwPaperSolT2 K k₁ C₂ κ)) (Ioo 0 1 ×ˢ Ioi 0) := by
  have ht1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ flrwPaperSolT1Small K k₁ C₂ κ p.1)
      (Ioo 0 1 ×ˢ Ioi 0) :=
    contDiffOn_const.div
      ((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_fst)).add
        (contDiffOn_const.mul (contDiffOn_fst.pow 2)))
      fun p hp ↦ by
        have hid : C₂ ^ 2 * K * k₁ ^ 2 * κ + 2 * C₂ * K * k₁ * κ * p.1 + K * κ * p.1 ^ 2 =
            K * κ * (C₂ * k₁ + p.1) ^ 2 := by ring
        rw [hid]
        exact mul_ne_zero (mul_ne_zero hK hκ) (pow_ne_zero 2 (hu p.1 hp.1))
  exact contDiffOn_const.mul ht1

/-- **Global WEC violation of the displayed solution**: on `flrwDomain`, for every choice of
nonzero constants `k, K, k₁, κ` and `C₂` with `flrwPaperSolA k₁ C₂ > 0` on `(0, 1)`, the
displayed stress-energy tensor violates `WeakEnergyCondition`. -/
theorem flrwPaperSol_violates_wec {k K k₁ C₂ κ : ℝ}
    (hk : k ≠ 0) (hK : K ≠ 0) (hk₁ : k₁ ≠ 0) (hκ : κ ≠ 0)
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < flrwPaperSolA k₁ C₂ t) :
    let hu : ∀ t ∈ Ioo 0 1, C₂ * k₁ + t ≠ 0 := fun t ht h ↦ by
      have hpos := ha_pos t ht
      simp [flrwPaperSolA, h] at hpos
    ¬ WeakEnergyCondition
      (exoticFLRWMetric (flrwPaperSolA k₁ C₂) (contDiffOn_flrwPaperSolA k₁ C₂) ha_pos)
      (flrwStressBilin (flrwPaperSolA k₁ C₂) (contDiffOn_flrwPaperSolA k₁ C₂)
        (flrwPaperSolT0 k k₁ C₂ κ) (flrwPaperSolT1 K k₁ C₂ κ) (flrwPaperSolT2 K k₁ C₂ κ)
        (contDiffOn_uncurry_flrwPaperSolT0 hk hκ hu)
        (contDiffOn_uncurry_flrwPaperSolT1 hK hκ hu)
        (contDiffOn_uncurry_flrwPaperSolT2 hK hκ hu)) := by
  intro hu hwec
  have hg_eq : exoticFLRWMetric (flrwPaperSolA k₁ C₂) (contDiffOn_flrwPaperSolA k₁ C₂) ha_pos =
      exoticFLRWMetricOn flrwDomain Subset.rfl (flrwPaperSolA k₁ C₂)
        (contDiffOn_flrwPaperSolA k₁ C₂) ha_pos := by
    rw [exoticFLRWMetric_def, anisotropicFLRWMetric_def, exoticFLRWMetricOn_def]
  rw [hg_eq, flrwStressBilin_def, flrw_weakEnergyCondition_iff] at hwec
  have habs_pos : 0 < |k₁| := abs_pos.mpr hk₁
  let x₁ : flrwDomain := ⟨![1 / 2, |k₁| / 2, Real.pi / 2, 0],
    (mem_flrwDomain _).mpr ⟨⟨by norm_num, by norm_num⟩,
      by simp only [Matrix.cons_val]; positivity,
      by simp only [Matrix.cons_val]; linarith [Real.pi_pos],
      by simp only [Matrix.cons_val]; linarith [Real.pi_pos]⟩⟩
  let x₂ : flrwDomain := ⟨![1 / 2, |k₁|, Real.pi / 2, 0],
    (mem_flrwDomain _).mpr ⟨⟨by norm_num, by norm_num⟩,
      by simp only [Matrix.cons_val]; exact habs_pos,
      by simp only [Matrix.cons_val]; linarith [Real.pi_pos],
      by simp only [Matrix.cons_val]; linarith [Real.pi_pos]⟩⟩
  have h1 := (hwec x₁).1
  have h2 := (hwec x₂).1
  have hu_half : C₂ * k₁ + (1 / 2 : ℝ) ≠ 0 := hu (1 / 2) ⟨by norm_num, by norm_num⟩
  have hu4_pos : 0 < (C₂ * k₁ + (1 / 2 : ℝ)) ^ 4 := by
    have : 0 < ((C₂ * k₁ + (1 / 2 : ℝ)) ^ 2) ^ 2 :=
      sq_pos_of_ne_zero (pow_ne_zero 2 hu_half)
    linarith [show ((C₂ * k₁ + (1 / 2 : ℝ)) ^ 2) ^ 2 = (C₂ * k₁ + (1 / 2 : ℝ)) ^ 4 by ring]
  have hk₁_sq : |k₁| ^ 2 = k₁ ^ 2 := sq_abs k₁
  have hval1 : flrwPaperSolT0 k k₁ C₂ κ (x₁.1 0) (x₁.1 1) =
      -2 * k₁ ^ 2 / (κ * (C₂ * k₁ + 1 / 2) ^ 4) := by
    simp only [x₁, Matrix.cons_val, flrwPaperSolT0, flrwPaperSolR0, flrwPaperSolT0Small]
    field_simp [hk, hκ, habs_pos.ne', hu_half]
    rw [hk₁_sq]; ring
  have hval2 : flrwPaperSolT0 k k₁ C₂ κ (x₂.1 0) (x₂.1 1) =
      4 * k₁ ^ 2 / (κ * (C₂ * k₁ + 1 / 2) ^ 4) := by
    simp only [x₂, Matrix.cons_val, flrwPaperSolT0, flrwPaperSolR0, flrwPaperSolT0Small]
    field_simp [hk, hκ, habs_pos.ne', hu_half]
    rw [hk₁_sq]; ring
  rw [hval1] at h1
  rw [hval2] at h2
  have hk1_pos : 0 < k₁ ^ 2 := sq_pos_of_ne_zero hk₁
  rcases lt_trichotomy κ 0 with hκ_neg | rfl | hκ_pos
  · have hden_neg : κ * (C₂ * k₁ + 1 / 2) ^ 4 < 0 := mul_neg_of_neg_of_pos hκ_neg hu4_pos
    have hlt : 4 * k₁ ^ 2 / (κ * (C₂ * k₁ + 1 / 2) ^ 4) < 0 :=
      div_neg_of_pos_of_neg (by positivity) hden_neg
    linarith
  · exact hκ rfl
  · have hden_pos : 0 < κ * (C₂ * k₁ + 1 / 2) ^ 4 := mul_pos hκ_pos hu4_pos
    have hlt : -2 * k₁ ^ 2 / (κ * (C₂ * k₁ + 1 / 2) ^ 4) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hden_pos
    linarith

end PaperSeparableSolution

/-! ### 5. True Repaired Physical Solution and Global WEC Satisfaction -/

section TrueRepairedSolution

/-- Repaired energy-density component `T₀(t, r) = (-k₁² + 3 r²) / (κ r² (C₂ k₁ + t)²)` solving
the true intrinsic Einstein and Levi-Civita conservation equations of `exoticFLRWMetric`. -/
@[expose] def flrwTrueSolT0 (k₁ C₂ κ t r : ℝ) : ℝ :=
  (-k₁ ^ 2 + 3 * r ^ 2) / (κ * r ^ 2 * (C₂ * k₁ + t) ^ 2)

/-- Unfolding lemma for `flrwTrueSolT0`. -/
theorem flrwTrueSolT0_def (k₁ C₂ κ t r : ℝ) :
    flrwTrueSolT0 k₁ C₂ κ t r = (-k₁ ^ 2 + 3 * r ^ 2) / (κ * r ^ 2 * (C₂ * k₁ + t) ^ 2) := rfl

/-- Exact scaling relation `flrwTrueSolT0 = ½ a(t)² flrwPaperSolT0`. -/
theorem flrwTrueSolT0_eq_scaled_paperSolT0 {k k₁ C₂ κ t r : ℝ}
    (hk : k ≠ 0) (hk₁ : k₁ ≠ 0) (hκ : κ ≠ 0) (hr : r ≠ 0) (hu : C₂ * k₁ + t ≠ 0) :
    (1 / 2) * (flrwPaperSolA k₁ C₂ t) ^ 2 * flrwPaperSolT0 k k₁ C₂ κ t r =
      flrwTrueSolT0 k₁ C₂ κ t r := by
  simp only [flrwPaperSolA, flrwPaperSolT0, flrwPaperSolR0, flrwPaperSolT0Small, flrwTrueSolT0]
  field_simp [hk, hk₁, hκ, hr, hu]; ring

/-- Smoothness of `Function.uncurry (flrwTrueSolT0 k₁ C₂ κ)` on `Ioo 0 1 ×ˢ Ioi 0`. -/
theorem contDiffOn_uncurry_flrwTrueSolT0 {k₁ C₂ κ : ℝ} (hκ : κ ≠ 0)
    (hu : ∀ t ∈ Ioo 0 1, C₂ * k₁ + t ≠ 0) :
    ContDiffOn ℝ ∞ (Function.uncurry (flrwTrueSolT0 k₁ C₂ κ)) (Ioo 0 1 ×ˢ Ioi 0) :=
  (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_snd.pow 2))).div
    ((contDiffOn_const.mul (contDiffOn_snd.pow 2)).mul
      ((contDiffOn_const.add contDiffOn_fst).pow 2))
    fun p hp ↦ mul_ne_zero (mul_ne_zero hκ (pow_ne_zero 2 hp.2.ne'))
      (pow_ne_zero 2 (hu p.1 hp.1))

private lemma deriv_flrwTrueSolT0_time {k₁ C₂ κ t r : ℝ}
    (hκ : κ ≠ 0) (hr : r ≠ 0) (hu : C₂ * k₁ + t ≠ 0) :
    deriv (fun s ↦ flrwTrueSolT0 k₁ C₂ κ s r) t =
      -2 * (-k₁ ^ 2 + 3 * r ^ 2) / (κ * r ^ 2 * (C₂ * k₁ + t) ^ 3) := by
  have hd_u2 : HasDerivAt (fun s : ℝ ↦ ((C₂ * k₁ + s) ^ 2)⁻¹)
      (-(2 * (C₂ * k₁ + t)) / ((C₂ * k₁ + t) ^ 2) ^ 2) t := by
    have hu1 : HasDerivAt (fun s : ℝ ↦ C₂ * k₁ + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (C₂ * k₁)
    have hu2 : HasDerivAt (fun s : ℝ ↦ (C₂ * k₁ + s) ^ 2) (2 * (C₂ * k₁ + t)) t := by
      refine (hu1.pow 2).congr_deriv ?_; norm_num
    exact hu2.inv (pow_ne_zero 2 hu)
  have hfun : (fun s : ℝ ↦ flrwTrueSolT0 k₁ C₂ κ s r) =
      fun s ↦ ((-k₁ ^ 2 + 3 * r ^ 2) / (κ * r ^ 2)) * ((C₂ * k₁ + s) ^ 2)⁻¹ := by
    ext s
    simp only [flrwTrueSolT0, div_eq_mul_inv, mul_inv]
    ring
  rw [hfun, (hd_u2.const_mul _).deriv]
  field_simp [hκ, hr, hu]

/-- **True intrinsic Einstein equations for the repaired matter model**: on any open
`U ⊆ flrwDomain`, `(flrwPaperSolA, flrwTrueSolT0, flrwPaperSolT1, flrwPaperSolT2)` satisfies
`einsteinOp g x = κ • flrwStressOp U ... x` identically. -/
theorem flrwTrueSol_einsteinOp_eq (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ flrwDomain)
    {K k₁ C₂ κ : ℝ} (hK : K ≠ 0) (hk₁ : k₁ ≠ 0) (hκ : κ ≠ 0)
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < flrwPaperSolA k₁ C₂ t) (x : U) :
    einsteinOp
        (exoticFLRWMetricOn U hU (flrwPaperSolA k₁ C₂) (contDiffOn_flrwPaperSolA k₁ C₂) ha_pos)
        x =
      κ • flrwStressOp U (flrwTrueSolT0 k₁ C₂ κ) (flrwPaperSolT1 K k₁ C₂ κ)
        (flrwPaperSolT2 K k₁ C₂ κ) x := by
  rw [flrw_einstein_eq_kappa_stress_iff]
  have hx := flrw_mem (hU x.2)
  have hr : x.1 1 ≠ 0 := hx.2.1.ne'
  have hu : C₂ * k₁ + x.1 0 ≠ 0 := fun h ↦ by
    have hpos := ha_pos (x.1 0) hx.1
    simp [flrwPaperSolA, h] at hpos
  have hden : C₂ ^ 2 * K * k₁ ^ 2 * κ + 2 * C₂ * K * k₁ * κ * (x.1 0) + K * κ * (x.1 0) ^ 2 =
      K * κ * (C₂ * k₁ + x.1 0) ^ 2 := by ring
  have hda := congrFun (deriv_flrwPaperSolA k₁ C₂) (x.1 0)
  have hda2 := congrFun (deriv2_flrwPaperSolA k₁ C₂) (x.1 0)
  refine ⟨?_, ?_, ?_⟩
  · simp only [hda, flrwPaperSolA, flrwTrueSolT0]
    field_simp [hk₁, hκ, hr, hu]; ring
  · simp only [hda, hda2, flrwPaperSolA, flrwPaperSolT1, flrwPaperSolT1Small, flrwPaperSolR1, hden]
    field_simp [hK, hk₁, hκ, hr, hu]; ring
  · simp only [hda, hda2, flrwPaperSolA, flrwPaperSolT2, flrwPaperSolT2Small, flrwPaperSolT1Small,
      hden]
    field_simp [hK, hk₁, hκ, hr, hu]; ring

/-- **True intrinsic covariant conservation for the repaired matter model**: on any open
`U ⊆ flrwDomain`, the Levi-Civita divergence `g.divBilin g.leviCivitaConnection T x` vanishes
identically. -/
theorem flrwTrueSol_divBilin_eq_zero (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ flrwDomain)
    {K k₁ C₂ κ : ℝ} (hK : K ≠ 0) (hk₁ : k₁ ≠ 0) (hκ : κ ≠ 0)
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < flrwPaperSolA k₁ C₂ t) (x : U) :
    let hu : ∀ t ∈ Ioo 0 1, C₂ * k₁ + t ≠ 0 := fun t ht h ↦ by
      have hpos := ha_pos t ht
      simp [flrwPaperSolA, h] at hpos
    let g := exoticFLRWMetricOn U hU (flrwPaperSolA k₁ C₂) (contDiffOn_flrwPaperSolA k₁ C₂) ha_pos
    let T := flrwStressBilinOn U hU (flrwPaperSolA k₁ C₂) (contDiffOn_flrwPaperSolA k₁ C₂)
      (flrwTrueSolT0 k₁ C₂ κ) (flrwPaperSolT1 K k₁ C₂ κ) (flrwPaperSolT2 K k₁ C₂ κ)
      (contDiffOn_uncurry_flrwTrueSolT0 hκ hu)
      (contDiffOn_uncurry_flrwPaperSolT1 hK hκ hu)
      (contDiffOn_uncurry_flrwPaperSolT2 hK hκ hu)
    g.divBilin g.leviCivitaConnection T x = 0 := by
  intro hu g T
  have hx := flrw_mem (hU x.2)
  have hr : x.1 1 ≠ 0 := hx.2.1.ne'
  have hux : C₂ * k₁ + x.1 0 ≠ 0 := hu (x.1 0) hx.1
  have hden : C₂ ^ 2 * K * k₁ ^ 2 * κ + 2 * C₂ * K * k₁ * κ * (x.1 0) + K * κ * (x.1 0) ^ 2 =
      K * κ * (C₂ * k₁ + x.1 0) ^ 2 := by ring
  refine (coordBasis U x).ext fun k ↦ ?_
  change g.divBilin g.leviCivitaConnection T x (coordBasis U x k) = 0
  rw [coordBasis_apply, flrw_divBilin_eq_true]
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · rw [deriv_flrwTrueSolT0_time hκ hr hux, congrFun (deriv_flrwPaperSolA k₁ C₂) (x.1 0)]
    simp only [flrwPaperSolA, flrwTrueSolT0, flrwPaperSolT1, flrwPaperSolT1Small,
      flrwPaperSolR1, flrwPaperSolT2, flrwPaperSolT2Small, hden]
    field_simp [hK, hk₁, hκ, hr, hux]; ring
  · rw [deriv_flrwPaperSolT1_rad hK hκ hr hux]
    simp only [flrwPaperSolT1, flrwPaperSolT1Small, flrwPaperSolR1, flrwPaperSolT2,
      flrwPaperSolT2Small, hden]
    field_simp [hK, hκ, hr, hux]; ring
  · rfl
  · rfl

/-- Clean rational identities for `T₀ + T₁ = 2 / (κ (C₂ k₁ + t)²)` and
`T₀ + T₂ = (2 r² - k₁²) / (κ r² (C₂ k₁ + t)²)` of the repaired physical solution. -/
theorem flrwTrueSol_sum_identities {K k₁ C₂ κ t r : ℝ}
    (hK : K ≠ 0) (hκ : κ ≠ 0) (hr : r ≠ 0) :
    flrwTrueSolT0 k₁ C₂ κ t r + flrwPaperSolT1 K k₁ C₂ κ t r =
        2 / (κ * (C₂ * k₁ + t) ^ 2) ∧
      flrwTrueSolT0 k₁ C₂ κ t r + flrwPaperSolT2 K k₁ C₂ κ t r =
        (2 * r ^ 2 - k₁ ^ 2) / (κ * r ^ 2 * (C₂ * k₁ + t) ^ 2) := by
  have hden : C₂ ^ 2 * K * k₁ ^ 2 * κ + 2 * C₂ * K * k₁ * κ * t + K * κ * t ^ 2 =
      K * κ * (C₂ * k₁ + t) ^ 2 := by ring
  constructor
  · simp only [flrwTrueSolT0, flrwPaperSolT1, flrwPaperSolT1Small, flrwPaperSolR1, hden]
    field_simp [hK, hκ, hr]; ring
  · simp only [flrwTrueSolT0, flrwPaperSolT2, flrwPaperSolT2Small, flrwPaperSolT1Small, hden]
    field_simp [hK, hκ, hr]; ring

/-- Nonempty open outer-radial spacetime region `{x ∈ flrwDomain | k₁² < 2 r²}` on which the
repaired exotic FLRW matter solution satisfies the weak energy condition globally. -/
@[expose] def flrwPhysicalDomain (k₁ : ℝ) : Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | x 0 ∈ Ioo 0 1 ∧ k₁ ^ 2 < 2 * (x 1) ^ 2 ∧
    0 < x 1 ∧ x 2 ∈ Ioo 0 Real.pi}
  is_open' :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (((continuous_apply 1).pow 2).const_mul 2)).inter
        ((isOpen_Ioi.preimage (continuous_apply 1)).inter
          (isOpen_Ioo.preimage (continuous_apply 2))))

/-- Inclusion `flrwPhysicalDomain k₁ ⊆ flrwDomain`. -/
theorem flrwPhysicalDomain_subset (k₁ : ℝ) :
    (flrwPhysicalDomain k₁ : Set (Fin 4 → ℝ)) ⊆ flrwDomain :=
  fun x hx ↦ (mem_flrwDomain x).mpr ⟨hx.1, hx.2.2.1, hx.2.2.2⟩

/-- Explicit basepoint `(1/2, |k₁| + 1, π/2, 0)` witnessing nonemptiness of `flrwPhysicalDomain k₁`.
-/
@[expose] def flrwPhysicalBasePoint (k₁ : ℝ) : flrwPhysicalDomain k₁ :=
  ⟨![1 / 2, |k₁| + 1, Real.pi / 2, 0], ⟨by norm_num, by norm_num⟩,
    by
      simp only [Matrix.cons_val]
      have hk : k₁ ^ 2 = |k₁| ^ 2 := (sq_abs k₁).symm
      have hpos : 0 ≤ |k₁| := abs_nonneg k₁
      nlinarith,
    by simp only [Matrix.cons_val]; positivity,
    by simp only [Matrix.cons_val]; linarith [Real.pi_pos],
    by simp only [Matrix.cons_val]; linarith [Real.pi_pos]⟩

/-- **Self-consistent physically viable exotic FLRW matter theorem**: for any `k₁ > 0`, `C₂ ≥ 0`,
`K ≠ 0`, and gravitational coupling `κ > 0`, on the nonempty open 4D spacetime
`flrwPhysicalDomain k₁`, the repaired matter model `(flrwPaperSolA, flrwTrueSolT0, flrwPaperSolT1,
flrwPaperSolT2)` simultaneously defines a smooth signature-`(3, 1)` Lorentzian metric, solves the
true intrinsic Einstein equations `einsteinOp g x = κ • flrwStressOp ... x`, satisfies true
Levi-Civita conservation `g.divBilin g.leviCivitaConnection T x = 0`, and obeys the global
`WeakEnergyCondition` (`g x v v < 0 → 0 ≤ T x v v`). -/
theorem flrwTrueSol_selfConsistent_wec_model {K k₁ C₂ κ : ℝ}
    (hK : K ≠ 0) (hk₁ : 0 < k₁) (hC₂ : 0 ≤ C₂) (hκ : 0 < κ) :
    let ha_pos : ∀ t ∈ Ioo 0 1, 0 < flrwPaperSolA k₁ C₂ t := fun t ht ↦ by
      have hnum : 0 < C₂ * k₁ + t := by nlinarith [ht.1]
      exact div_pos hnum hk₁
    let hu : ∀ t ∈ Ioo 0 1, C₂ * k₁ + t ≠ 0 := fun t ht ↦ by
      have hnum : 0 < C₂ * k₁ + t := by nlinarith [ht.1]
      exact hnum.ne'
    let U := flrwPhysicalDomain k₁
    let hU := flrwPhysicalDomain_subset k₁
    let g := exoticFLRWMetricOn U hU (flrwPaperSolA k₁ C₂) (contDiffOn_flrwPaperSolA k₁ C₂) ha_pos
    let T := flrwStressBilinOn U hU (flrwPaperSolA k₁ C₂) (contDiffOn_flrwPaperSolA k₁ C₂)
      (flrwTrueSolT0 k₁ C₂ κ) (flrwPaperSolT1 K k₁ C₂ κ) (flrwPaperSolT2 K k₁ C₂ κ)
      (contDiffOn_uncurry_flrwTrueSolT0 hκ.ne' hu)
      (contDiffOn_uncurry_flrwPaperSolT1 hK hκ.ne' hu)
      (contDiffOn_uncurry_flrwPaperSolT2 hK hκ.ne' hu)
    (U : Set (Fin 4 → ℝ)).Nonempty ∧
      TauCeti.Manifold.IsLorentzianMetric 3 g ∧
      (∀ x : U, einsteinOp g x =
        κ • flrwStressOp U (flrwTrueSolT0 k₁ C₂ κ) (flrwPaperSolT1 K k₁ C₂ κ)
          (flrwPaperSolT2 K k₁ C₂ κ) x) ∧
      (∀ x : U, g.divBilin g.leviCivitaConnection T x = 0) ∧
      WeakEnergyCondition g T := by
  intro ha_pos hu U hU g T
  refine ⟨⟨(flrwPhysicalBasePoint k₁).1, (flrwPhysicalBasePoint k₁).2⟩,
    isLorentzianMetric_exoticFLRWMetricOn U hU _ _ ha_pos,
    flrwTrueSol_einsteinOp_eq U hU hK hk₁.ne' hκ.ne' ha_pos,
    flrwTrueSol_divBilin_eq_zero U hU hK hk₁.ne' hκ.ne' ha_pos, ?_⟩
  rw [flrw_weakEnergyCondition_iff]
  intro x
  have hx := x.2
  have ht : x.1 0 ∈ Ioo 0 1 := hx.1
  have hrad : k₁ ^ 2 < 2 * (x.1 1) ^ 2 := hx.2.1
  have hr : 0 < x.1 1 := hx.2.2.1
  have hux : C₂ * k₁ + x.1 0 ≠ 0 := hu (x.1 0) ht
  have hsum := flrwTrueSol_sum_identities (K := K) (k₁ := k₁) (C₂ := C₂) (t := x.1 0)
    hK hκ.ne' hr.ne'
  have hu2_pos : 0 < (C₂ * k₁ + x.1 0) ^ 2 := sq_pos_of_ne_zero hux
  have hr2_pos : 0 < (x.1 1) ^ 2 := sq_pos_of_pos hr
  refine ⟨?_, ?_, ?_⟩
  · rw [flrwTrueSolT0]
    exact div_nonneg (by linarith) (by positivity)
  · rw [hsum.1]
    positivity
  · rw [hsum.2]
    exact div_nonneg (by linarith) (by positivity)

end TrueRepairedSolution

end

end Papers.arxiv_2109_00477
