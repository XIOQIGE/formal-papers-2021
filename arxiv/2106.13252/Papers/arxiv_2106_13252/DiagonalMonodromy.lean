module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert F. Penna, "Einstein–Rosen waves and
   the Geroch group", arXiv:2106.13252 (arXiv:2106.13252v1), https://arxiv.org/abs/2106.13252,
   DOI: https://doi.org/10.1063/5.0061929. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2106_13252.EinsteinRosenMetric
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Complex.RealIdentity

/-!
# Diagonal Weyl Monodromy Matrices, Metric Extraction, and the Geroch Shift

This module formalizes the geometric-analytic diagonal monodromy construction from Section 3
(`\eqref{eq:monodromy}`, lines 132–146 and 240) of Robert F. Penna's *Einstein–Rosen waves and
the Geroch group* (`arXiv:2106.13252v1`), connecting four-dimensional Weyl cylindrical metrics on
`WeylCylindricalSpace = ℝ × WeylPosReal × WeylAngleCircle × ℝ` directly to their holomorphic
scalar monodromy functions `m : ℂ → ℂ` and diagonal `SL(2, ℝ)` / `SL(2, ℂ)` monodromy matrices.
All results hold under standard Lean axioms.

1. **Diagonal `SL(2, ℝ)` / `SL(2, ℂ)` embeddings (`diagSL2R`, `diagSL2C`)**: embeds scalar
   potentials into `SL(2, ℝ)` and `SL(2, ℂ)` via `diag(exp a, exp (-a))`, proves injectivity and
   unique characterization `diagonal_SL2R_pos_eq_diagSL2R` of positive diagonal `SL(2, ℝ)`
   matrices, and links `diagSL2R` to `Matrix.SpecialLinearGroup.dilation`.
2. **Intrinsic Killing `SL(2, ℝ)` matrix and axis potential extraction**: forms the unimodular
   Killing Gram matrix `weylKillingGram` / `weylKillingSL2R` of `(∂_z, ρ⁻¹ ∂_φ)` for a general
   smooth nondegenerate metric `g` on `WeylCylindricalSpace`, defines the intrinsic metric
   potential `weylMetricPsi g t ρ = (1 / 2) log(g (t, ρ, 0, 0) (∂_z, ∂_z))`, and extracts the
   symmetry-axis boundary limit `weylMetricAxisPsi g t` as `ρ → 0⁺`.
3. **Constructive Maclaurin complexification and Identity Theorem uniqueness**: defines
   `diagonalMonodromy g τ` via the Maclaurin Taylor series of `t ↦ weylMetricAxisPsi g (-t)` at
   `t = 0` (reflecting the spectral sign `τ = -t` at `ρ = 0`), proves uniqueness and exact
   round-trip agreement via `IsDiagonalWeylMonodromy`, evaluates `minkowskiMonodromy :=
   diagonalMonodromy minkowskiCylindricalMetric = 0`, `diagonalMonodromy (einsteinRosenMetric k) =
   cos(k τ)`, and `diagonalMonodromy nonVacuumWeylMetric τ = -τ`, and defines `gerochDiagShift`.

## Main declarations

In `namespace Papers.arxiv_2106_13252`:

* `diagSL2R`, `diagSL2R_def`, `diagSL2R_apply`, `diagSL2R_zero`, `diagSL2R_add`,
  `diagSL2R_injective`, `diagSL2R_eq_dilation`, `diagonal_SL2R_pos_eq_diagSL2R`,
  `diagSL2C`, `diagSL2C_def`, `diagSL2C_apply`, `diagSL2C_zero`, `diagSL2C_add`.
* `weylKillingGram`, `weylKillingGram_def`, `weylKillingGram_apply`,
  `weylKillingGram_weylCylindricalMetric`, `weylKillingSL2R`, `weylKillingSL2R_def`,
  `weylKillingSL2R_weylCylindricalMetric`, `weylMetricPsi`, `weylMetricPsi_def`,
  `weylMetricPsi_weylCylindricalMetric`, `weylMetricPsi_minkowski`, `weylMetricPsi_einsteinRosen`,
  `weylMetricAxisPsi`, `weylMetricAxisPsi_def`, `weylMetricAxisPsi_weylCylindricalMetric`,
  `weylMetricAxisPsi_minkowski`, `weylMetricAxisPsi_einsteinRosen`.
* `diagonalMonodromy`, `diagonalMonodromy_def`, `IsDiagonalWeylMonodromy`,
  `isDiagonalWeylMonodromy_iff`, `IsDiagonalWeylMonodromy.unique`,
  `IsDiagonalWeylMonodromy.eq_diagonalMonodromy`, `IsDiagonalWeylMonodromy.im_eq_zero`,
  `diagonalMonodromy_weylCylindricalMetric`, `minkowskiMonodromy`, `minkowskiMonodromy_def`,
  `minkowskiMonodromy_eq_zero`, `diagSL2C_minkowskiMonodromy`, `einsteinRosenMonodromy`,
  `einsteinRosenMonodromy_def`, `einsteinRosenMonodromy_one`, `einsteinRosenMonodromy_neg`,
  `differentiable_einsteinRosenMonodromy`, `einsteinRosenMonodromy_ofReal`,
  `einsteinRosenMonodromy_im_eq_zero`, `isDiagonalWeylMonodromy_einsteinRosen`,
  `diagonalMonodromy_einsteinRosenMetric`, `diagonalMonodromy_nonVacuumWeylMetric`,
  `diagonalMonodromy_nonVacuumWeylMetric_ne_zero`, `weylMonodromyMatrix`,
  `weylMonodromyMatrix_def`, `weylMonodromyMatrix_minkowski`, `weylMonodromyMatrix_einsteinRosen`,
  `gerochDiagShift`, `gerochDiagShift_def`, `gerochDiagShift_one_right`,
  `gerochDiagShift_einsteinRosenMonodromy`, `gerochDiagShift_minkowski_eq_einsteinRosen`,
  `einsteinRosenPsi_zero_right_eq_monodromy`.

## Source correspondence

* `einsteinrosen.tex` (`arXiv:2106.13252v1`):
  - Section 3 (`\eqref{eq:monodromy}`, lines 132–146, 240): characterization of diagonal vacuum
    metrics in Weyl canonical coordinates by `SL(2, ℝ)` Killing matrices and a single holomorphic
    scalar monodromy function `m(τ)` extracted from the symmetry-axis boundary limit of `ψ(t, ρ)`
    as `ρ → 0⁺` under `τ = -t` (`\eqref{eq:tau}`), together with the Minkowski-to-Einstein–Rosen
    diagonal Geroch-group shift.

## Formalization Notes

* See `README.md#formalization-notes` for the symmetry-axis sign subtlety (`τ = -t` at
  `ρ = 0` under `\eqref{eq:tau}`): complexifying `t ↦ weylMetricAxisPsi g (-t)` makes
  `diagonalMonodromy` exact even for non-even entire monodromy functions.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13252

open Bundle Filter Function Lorentzian Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Lorentzian Manifold MatrixGroups Topology

/-! ### 1. Diagonal `SL(2, ℝ)` and `SL(2, ℂ)` Embeddings -/

/-- Diagonal additive character `(ℝ, +) → SL(2, ℝ)` sending `a : ℝ` to
`diag(exp a, exp (-a)) ∈ SL(2, ℝ)`, parameterizing diagonal `SL(2, ℝ)` matrices by one scalar. -/
def diagSL2R : AddChar ℝ (Matrix.SpecialLinearGroup (Fin 2) ℝ) where
  toFun a := ⟨Matrix.diagonal ![Real.exp a, Real.exp (-a)], by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp [← Real.exp_add]⟩
  map_zero_eq_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add_eq_mul' a b := by
    apply Subtype.ext
    change Matrix.diagonal ![Real.exp (a + b), Real.exp (-(a + b))] =
      Matrix.diagonal ![Real.exp a, Real.exp (-a)] * Matrix.diagonal ![Real.exp b, Real.exp (-b)]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Real.exp_add, neg_add_rev, mul_comm]

/-- Underlying `2 × 2` matrix formula for `diagSL2R`. -/
theorem diagSL2R_def (a : ℝ) :
    (diagSL2R a : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![Real.exp a, Real.exp (-a)] := by
  rfl

@[simp, grind =] theorem diagSL2R_apply (a : ℝ) (i j : Fin 2) :
    (diagSL2R a : Matrix (Fin 2) (Fin 2) ℝ) i j =
      Matrix.diagonal ![Real.exp a, Real.exp (-a)] i j := by
  rfl

/-- Zero-evaluation identity `diagSL2R 0 = 1`. -/
theorem diagSL2R_zero : diagSL2R 0 = 1 :=
  diagSL2R.map_zero_eq_one

/-- Additivity-to-multiplication law `diagSL2R (a + b) = diagSL2R a * diagSL2R b`. -/
theorem diagSL2R_add (a b : ℝ) : diagSL2R (a + b) = diagSL2R a * diagSL2R b :=
  diagSL2R.map_add_eq_mul a b

/-- Bridge between `diagSL2R a` and `Matrix.SpecialLinearGroup.dilation (2 * a)`. -/
theorem diagSL2R_eq_dilation (a : ℝ) :
    diagSL2R a = Matrix.SpecialLinearGroup.dilation (2 * a) := by
  apply Subtype.ext
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_dilation,
    show 2 * a / 2 = a by ring]
  fin_cases i <;> fin_cases j <;> simp [diagSL2R_apply]

/-- A diagonal matrix `diag(exp a, exp (-a)) ∈ SL(2, ℝ)` is uniquely determined by `a : ℝ`. -/
theorem diagSL2R_injective : Function.Injective diagSL2R := by
  intro a b hab
  have h00 := congrArg
    (fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hab
  simp only [diagSL2R_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
  exact Real.exp_injective h00

/-- Every diagonal `SL(2, ℝ)` matrix with positive `(0, 0)`-entry lies in the image of `diagSL2R`
for a unique scalar `a : ℝ` (namely `a = Real.log (M 0 0)`). -/
theorem diagonal_SL2R_pos_eq_diagSL2R (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h01 : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0)
    (h10 : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0)
    (h00 : 0 < (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) :
    ∃! a : ℝ, diagSL2R a = M := by
  have hdil := Matrix.SpecialLinearGroup.eq_dilation_two_mul_log h10 h01 h00
  have hM : diagSL2R (Real.log ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0)) = M :=
    (diagSL2R_eq_dilation _).trans hdil.symm
  exact ⟨Real.log ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0), hM,
    fun a ha ↦ diagSL2R_injective (ha.trans hM.symm)⟩

/-- Holomorphic diagonal additive character `(ℂ, +) → SL(2, ℂ)` sending `z : ℂ` to
`diag(exp z, exp (-z)) ∈ SL(2, ℂ)`, extending `diagSL2R` to complex spectral parameters. -/
def diagSL2C : AddChar ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) where
  toFun z := ⟨Matrix.diagonal ![Complex.exp z, Complex.exp (-z)], by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp [← Complex.exp_add]⟩
  map_zero_eq_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add_eq_mul' z w := by
    apply Subtype.ext
    change Matrix.diagonal ![Complex.exp (z + w), Complex.exp (-(z + w))] =
      Matrix.diagonal ![Complex.exp z, Complex.exp (-z)] *
        Matrix.diagonal ![Complex.exp w, Complex.exp (-w)]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.exp_add, neg_add_rev, mul_comm]

/-- Underlying `2 × 2` complex matrix formula for `diagSL2C`. -/
theorem diagSL2C_def (z : ℂ) :
    (diagSL2C z : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp z, Complex.exp (-z)] := by
  rfl

@[simp, grind =] theorem diagSL2C_apply (z : ℂ) (i j : Fin 2) :
    (diagSL2C z : Matrix (Fin 2) (Fin 2) ℂ) i j =
      Matrix.diagonal ![Complex.exp z, Complex.exp (-z)] i j := by
  rfl

/-- Zero-evaluation identity `diagSL2C 0 = 1`. -/
theorem diagSL2C_zero : diagSL2C 0 = 1 :=
  diagSL2C.map_zero_eq_one

/-- Additivity-to-multiplication law `diagSL2C (z + w) = diagSL2C z * diagSL2C w`. -/
theorem diagSL2C_add (z w : ℂ) : diagSL2C (z + w) = diagSL2C z * diagSL2C w :=
  diagSL2C.map_add_eq_mul z w

/-! ### 2. Intrinsic Killing `SL(2, ℝ)` Matrix and Axis Potential Extraction -/

/-- `2 × 2` Killing Gram matrix of a metric `g` on `WeylCylindricalSpace` evaluated on the
normalized Killing frame `(∂_z, ρ⁻¹ ∂_φ)` at `x : WeylCylindricalSpace`. For any Weyl cylindrical
metric, this matrix equals `diag(e^{2ψ}, e^{-2ψ}) ∈ SL(2, ℝ)`. -/
def weylKillingGram
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (x : WeylCylindricalSpace) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    g x (if i = 0 then weylDz x else (x.2.1 : ℝ)⁻¹ • weylDphi x)
      (if j = 0 then weylDz x else (x.2.1 : ℝ)⁻¹ • weylDphi x)

/-- Unfolding formula for `weylKillingGram`. -/
theorem weylKillingGram_def
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (x : WeylCylindricalSpace) :
    weylKillingGram g x = Matrix.of fun i j : Fin 2 ↦
      g x (if i = 0 then weylDz x else (x.2.1 : ℝ)⁻¹ • weylDphi x)
        (if j = 0 then weylDz x else (x.2.1 : ℝ)⁻¹ • weylDphi x) := by
  rfl

@[simp, grind =] theorem weylKillingGram_apply
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (x : WeylCylindricalSpace) (i j : Fin 2) :
    weylKillingGram g x i j =
      g x (if i = 0 then weylDz x else (x.2.1 : ℝ)⁻¹ • weylDphi x)
        (if j = 0 then weylDz x else (x.2.1 : ℝ)⁻¹ • weylDphi x) := by
  rfl

/-- For every diagonal Weyl cylindrical metric `weylCylindricalMetric ψ γ hψ hγ`, the Killing Gram
matrix `weylKillingGram` equals the diagonal `SL(2, ℝ)` matrix `diagSL2R (2 * ψ t ρ)`. -/
theorem weylKillingGram_weylCylindricalMetric (ψ γ : ℝ → ℝ → ℝ)
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioi 0))
    (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.univ ×ˢ Set.Ioi 0))
    (x : WeylCylindricalSpace) :
    weylKillingGram (weylCylindricalMetric ψ γ hψ hγ) x =
      (diagSL2R (2 * ψ x.1 (x.2.1 : ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hr : (x.2.1 : ℝ) ≠ 0 := x.2.1.2.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [weylKillingGram_apply, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      diagSL2R_apply, map_smul, smul_apply, smul_eq_mul];
      rw [weylCylindricalMetric_apply];
      simp [weylDz_apply, weylDphi_apply, weylCoordBasis_three, weylCoordBasis_two])
  field_simp [hr]

/-- Normalized unimodular Killing matrix `(det G)^{-1/2} G ∈ SL(2, ℝ)` associated to any
metric `g` on `WeylCylindricalSpace` whose Killing Gram matrix has positive determinant. -/
def weylKillingSL2R
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (x : WeylCylindricalSpace) (hdet : 0 < (weylKillingGram g x).det) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨(Real.sqrt (weylKillingGram g x).det)⁻¹ • weylKillingGram g x, by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hdet.le,
      inv_mul_cancel₀ hdet.ne']⟩

/-- Unfolding formula for `weylKillingSL2R`. -/
theorem weylKillingSL2R_def
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (x : WeylCylindricalSpace) (hdet : 0 < (weylKillingGram g x).det) :
    (weylKillingSL2R g x hdet : Matrix (Fin 2) (Fin 2) ℝ) =
      (Real.sqrt (weylKillingGram g x).det)⁻¹ • weylKillingGram g x := by
  rfl

/-- For every `weylCylindricalMetric ψ γ hψ hγ`, `weylKillingGram` already has determinant `1`, so
`weylKillingSL2R` equals `diagSL2R (2 * ψ t ρ)`. -/
theorem weylKillingSL2R_weylCylindricalMetric (ψ γ : ℝ → ℝ → ℝ)
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioi 0))
    (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.univ ×ˢ Set.Ioi 0))
    (x : WeylCylindricalSpace)
    (hdet : 0 < (weylKillingGram (weylCylindricalMetric ψ γ hψ hγ) x).det) :
    weylKillingSL2R (weylCylindricalMetric ψ γ hψ hγ) x hdet =
      diagSL2R (2 * ψ x.1 (x.2.1 : ℝ)) := by
  apply Subtype.ext
  have hgram := weylKillingGram_weylCylindricalMetric ψ γ hψ hγ x
  have hd1 : (weylKillingGram (weylCylindricalMetric ψ γ hψ hγ) x).det = 1 := by
    rw [hgram]
    exact (diagSL2R (2 * ψ x.1 (x.2.1 : ℝ))).prop
  rw [weylKillingSL2R_def, hd1, Real.sqrt_one, inv_one, one_smul, hgram]

/-- Intrinsic scalar Weyl potential `ψ_g(t, ρ) = (1 / 2) log(g (t, ρ, 0, 0) (∂_z, ∂_z))` extracted
from any metric tensor `g` on `WeylCylindricalSpace`. -/
def weylMetricPsi
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (t : ℝ) (ρ : WeylPosReal) : ℝ :=
  (1 / 2 : ℝ) * Real.log (g (t, ρ, 0, 0) (weylDz (t, ρ, 0, 0)) (weylDz (t, ρ, 0, 0)))

/-- Unfolding formula for `weylMetricPsi`. -/
theorem weylMetricPsi_def
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (t : ℝ) (ρ : WeylPosReal) :
    weylMetricPsi g t ρ =
      (1 / 2 : ℝ) * Real.log (g (t, ρ, 0, 0) (weylDz (t, ρ, 0, 0)) (weylDz (t, ρ, 0, 0))) := by
  rfl

/-- Exact potential extraction: on `weylCylindricalMetric ψ γ hψ hγ`, `weylMetricPsi` recovers
`ψ t (ρ : ℝ)` identically. -/
@[simp, grind =] theorem weylMetricPsi_weylCylindricalMetric (ψ γ : ℝ → ℝ → ℝ)
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioi 0))
    (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.univ ×ˢ Set.Ioi 0))
    (t : ℝ) (ρ : WeylPosReal) :
    weylMetricPsi (weylCylindricalMetric ψ γ hψ hγ) t ρ = ψ t (ρ : ℝ) := by
  rw [weylMetricPsi_def, weylCylindricalMetric_apply, weylDz_apply, weylCoordBasis_three]
  simp [Real.log_exp]

/-- For flat Minkowski spacetime `minkowskiCylindricalMetric`, `weylMetricPsi` vanishes identically.
-/
@[simp] theorem weylMetricPsi_minkowski (t : ℝ) (ρ : WeylPosReal) :
    weylMetricPsi minkowskiCylindricalMetric t ρ = 0 := by
  rw [minkowskiCylindricalMetric_def]
  exact weylMetricPsi_weylCylindricalMetric (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    contDiffOn_const contDiffOn_const t ρ

/-- For `einsteinRosenMetric k`, `weylMetricPsi` recovers `einsteinRosenPsi k t (ρ : ℝ)`. -/
@[simp] theorem weylMetricPsi_einsteinRosen (k t : ℝ) (ρ : WeylPosReal) :
    weylMetricPsi (einsteinRosenMetric k) t ρ = einsteinRosenPsi k t (ρ : ℝ) := by
  rw [einsteinRosenMetric_def, weylMetricPsi_weylCylindricalMetric]

private lemma weylAxisFilter_neBot :
    (Filter.comap (Subtype.val : WeylPosReal → ℝ) (𝓝[>] 0)).NeBot := by
  refine Filter.comap_neBot fun s hs ↦ ?_
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨r, hrs, hr0⟩ := hne.nonempty_of_mem (Filter.inter_mem hs self_mem_nhdsWithin)
  exact ⟨⟨r, hr0⟩, hrs⟩

/-- Symmetry-axis boundary value `ψ_g(t, 0) = lim_{ρ → 0⁺} weylMetricPsi g t ρ` of a metric `g`
on `WeylCylindricalSpace`. -/
def weylMetricAxisPsi
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (t : ℝ) : ℝ :=
  Filter.limUnder (Filter.comap (Subtype.val : WeylPosReal → ℝ) (𝓝[>] 0)) (weylMetricPsi g t)

/-- Unfolding formula for `weylMetricAxisPsi`. -/
theorem weylMetricAxisPsi_def
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (t : ℝ) :
    weylMetricAxisPsi g t =
      Filter.limUnder (Filter.comap (Subtype.val : WeylPosReal → ℝ) (𝓝[>] 0))
        (weylMetricPsi g t) := by
  rfl

/-- Symmetry-axis limit extraction for `weylCylindricalMetric ψ γ hψ hγ`: whenever `ρ ↦ ψ t ρ` is
right-continuous at `0`, `weylMetricAxisPsi (weylCylindricalMetric ψ γ hψ hγ) t = ψ t 0`. -/
theorem weylMetricAxisPsi_weylCylindricalMetric (ψ γ : ℝ → ℝ → ℝ)
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioi 0))
    (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.univ ×ˢ Set.Ioi 0))
    {t : ℝ} (hcont : ContinuousWithinAt (ψ t) (Set.Ioi 0) 0) :
    weylMetricAxisPsi (weylCylindricalMetric ψ γ hψ hγ) t = ψ t 0 := by
  have hne : (Filter.comap (Subtype.val : WeylPosReal → ℝ) (𝓝[>] 0)).NeBot :=
    weylAxisFilter_neBot
  have htend :
      Filter.Tendsto (weylMetricPsi (weylCylindricalMetric ψ γ hψ hγ) t)
        (Filter.comap (Subtype.val : WeylPosReal → ℝ) (𝓝[>] 0)) (𝓝 (ψ t 0)) := by
    have hcomp : Filter.Tendsto (fun ρ : WeylPosReal ↦ ψ t (ρ : ℝ))
        (Filter.comap (Subtype.val : WeylPosReal → ℝ) (𝓝[>] 0)) (𝓝 (ψ t 0)) :=
      hcont.tendsto.comp Filter.tendsto_comap
    exact hcomp.congr fun ρ ↦ (weylMetricPsi_weylCylindricalMetric ψ γ hψ hγ t ρ).symm
  exact htend.limUnder_eq

/-- Axis value `weylMetricAxisPsi minkowskiCylindricalMetric t = 0` for Minkowski spacetime. -/
@[simp] theorem weylMetricAxisPsi_minkowski (t : ℝ) :
    weylMetricAxisPsi minkowskiCylindricalMetric t = 0 := by
  rw [minkowskiCylindricalMetric_def]
  exact weylMetricAxisPsi_weylCylindricalMetric _ _ contDiffOn_const contDiffOn_const
    continuousWithinAt_const

/-- Axis value `weylMetricAxisPsi (einsteinRosenMetric k) t = cos(k t)` for the Einstein–Rosen
metric. -/
@[simp] theorem weylMetricAxisPsi_einsteinRosen (k t : ℝ) :
    weylMetricAxisPsi (einsteinRosenMetric k) t = Real.cos (k * t) := by
  rw [einsteinRosenMetric_def,
    weylMetricAxisPsi_weylCylindricalMetric _ _ (contDiffOn_einsteinRosenPsi k)
      (contDiffOn_einsteinRosenGamma k)
      (((contDiff_einsteinRosenPsi k).continuous.comp
        (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt),
    einsteinRosenPsi_zero_right]

/-! ### 3. Analytic Complexification, Diagonal Monodromy, and the Geroch Shift -/

/-- Constructive diagonal scalar monodromy `diagonalMonodromy g : ℂ → ℂ` extracted from a metric
`g` on `WeylCylindricalSpace` as the Maclaurin Taylor series of `t ↦ weylMetricAxisPsi g (-t)`
around `t = 0`. When `t ↦ weylMetricAxisPsi g (-t)` extends to an entire function `m : ℂ → ℂ`,
`diagonalMonodromy g = m` globally on `ℂ`. -/
def diagonalMonodromy
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (τ : ℂ) : ℂ :=
  ∑' n : ℕ, (n.factorial : ℂ)⁻¹ *
    ((iteratedDeriv n (fun t : ℝ ↦ weylMetricAxisPsi g (-t)) 0 : ℝ) : ℂ) * τ ^ n

/-- Unfolding formula for `diagonalMonodromy`. -/
theorem diagonalMonodromy_def
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (τ : ℂ) :
    diagonalMonodromy g τ = ∑' n : ℕ, (n.factorial : ℂ)⁻¹ *
      ((iteratedDeriv n (fun t : ℝ ↦ weylMetricAxisPsi g (-t)) 0 : ℝ) : ℂ) * τ ^ n := by
  rfl

/-- Characterization of an entire function `m : ℂ → ℂ` being the diagonal scalar monodromy of a
metric `g` on `WeylCylindricalSpace`: `m` is entire and agrees on `ℝ` with the reflected
symmetry-axis potential `t ↦ weylMetricAxisPsi g (-t)` dictated by `τ = -t` at `ρ = 0`. -/
def IsDiagonalWeylMonodromy
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (m : ℂ → ℂ) : Prop :=
  Differentiable ℂ m ∧ ∀ t : ℝ, m t = (weylMetricAxisPsi g (-t) : ℂ)

/-- Equivalence characterization of `IsDiagonalWeylMonodromy`. -/
theorem isDiagonalWeylMonodromy_iff
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (m : ℂ → ℂ) :
    IsDiagonalWeylMonodromy g m ↔
      Differentiable ℂ m ∧ ∀ t : ℝ, m t = (weylMetricAxisPsi g (-t) : ℂ) :=
  Iff.rfl

/-- Uniqueness of diagonal monodromy by the complex Identity Theorem: any two entire monodromy
functions for the same metric `g` are identically equal on `ℂ`. -/
theorem IsDiagonalWeylMonodromy.unique
    {g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace)}
    {m₁ m₂ : ℂ → ℂ} (h₁ : IsDiagonalWeylMonodromy g m₁) (h₂ : IsDiagonalWeylMonodromy g m₂) :
    m₁ = m₂ :=
  h₁.1.eq_of_ofReal_eq h₂.1 fun t ↦ (h₁.2 t).trans (h₂.2 t).symm

private lemma iteratedDeriv_comp_ofReal_eq {m : ℂ → ℂ} {f : ℝ → ℝ}
    (hm : Differentiable ℂ m) (hreal : ∀ t : ℝ, m t = (f t : ℂ)) :
    ∀ (n : ℕ) (t : ℝ), iteratedDeriv n m (t : ℂ) = ((iteratedDeriv n f t : ℝ) : ℂ) := by
  intro n
  induction n with
  | zero =>
    intro t
    simpa using hreal t
  | succ n ih =>
    intro t
    have hmn : Differentiable ℂ (iteratedDeriv n m) := hm.iteratedDeriv n
    have hcomp : HasDerivAt (fun s : ℝ ↦ iteratedDeriv n m (s : ℂ))
        (deriv (iteratedDeriv n m) (t : ℂ)) t :=
      (hmn (t : ℂ)).hasDerivAt.comp_ofReal
    have hre : HasDerivAt (iteratedDeriv n f) (deriv (iteratedDeriv n m) (t : ℂ)).re t := by
      have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
      refine hr.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
      simp [ih s]
    have him : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (deriv (iteratedDeriv n m) (t : ℂ)).im t := by
      have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp
      refine hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
      simp [ih s]
    have him0 : (deriv (iteratedDeriv n m) (t : ℂ)).im = 0 :=
      him.unique (hasDerivAt_const t (0 : ℝ))
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact Complex.ext hre.deriv.symm him0

/-- Whenever `g` admits an entire diagonal monodromy `m`, the constructive Maclaurin extractor
`diagonalMonodromy g` equals `m` identically on `ℂ`. -/
theorem IsDiagonalWeylMonodromy.eq_diagonalMonodromy
    {g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace)}
    {m : ℂ → ℂ} (hm : IsDiagonalWeylMonodromy g m) :
    m = diagonalMonodromy g := by
  funext τ
  have hcoef : ∀ n : ℕ,
      ((iteratedDeriv n (fun t : ℝ ↦ weylMetricAxisPsi g (-t)) 0 : ℝ) : ℂ) =
        iteratedDeriv n m 0 := fun n ↦ by
    simpa using (iteratedDeriv_comp_ofReal_eq hm.1 hm.2 n 0).symm
  rw [diagonalMonodromy_def]
  simp_rw [hcoef]
  simpa using (Complex.taylorSeries_eq_of_entire' 0 τ hm.1).symm

/-- Reality on `ℝ` of any diagonal monodromy `m` satisfying `IsDiagonalWeylMonodromy g m`. -/
theorem IsDiagonalWeylMonodromy.im_eq_zero
    {g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace)}
    {m : ℂ → ℂ} (hm : IsDiagonalWeylMonodromy g m) (x : ℝ) : (m x).im = 0 := by
  rw [hm.2 x, Complex.ofReal_im]

/-- For a diagonal Weyl cylindrical metric `weylCylindricalMetric ψ γ hψ hγ` whose boundary data
`t ↦ ψ (-t) 0` matches an entire function `m` on `ℝ`, `diagonalMonodromy` recovers `m`. -/
theorem diagonalMonodromy_weylCylindricalMetric (ψ γ : ℝ → ℝ → ℝ)
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioi 0))
    (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.univ ×ˢ Set.Ioi 0))
    {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (hcont : ∀ t : ℝ, ContinuousWithinAt (ψ (-t)) (Set.Ioi 0) 0)
    (haxis : ∀ t : ℝ, m t = (ψ (-t) 0 : ℂ)) (τ : ℂ) :
    diagonalMonodromy (weylCylindricalMetric ψ γ hψ hγ) τ = m τ := by
  have his : IsDiagonalWeylMonodromy (weylCylindricalMetric ψ γ hψ hγ) m := by
    refine ⟨hm, fun t ↦ ?_⟩
    rw [weylMetricAxisPsi_weylCylindricalMetric ψ γ hψ hγ (hcont t), haxis t]
  exact congrFun his.eq_diagonalMonodromy.symm τ

/-- Scalar monodromy function `m_Mink(τ) := diagonalMonodromy minkowskiCylindricalMetric τ`
extracted directly from flat Minkowski spacetime `minkowskiCylindricalMetric` in Weyl cylindrical
coordinates. -/
def minkowskiMonodromy (τ : ℂ) : ℂ :=
  diagonalMonodromy minkowskiCylindricalMetric τ

/-- Unfolding formula for `minkowskiMonodromy`. -/
theorem minkowskiMonodromy_def (τ : ℂ) :
    minkowskiMonodromy τ = diagonalMonodromy minkowskiCylindricalMetric τ := by
  rfl

/-- Proof that the Minkowski scalar monodromy vanishes identically (`m_Mink(τ) = 0`), derived
from `minkowskiCylindricalMetric` via `IsDiagonalWeylMonodromy` and `taylorSeries_eq_of_entire'`. -/
@[simp, grind =] theorem minkowskiMonodromy_eq_zero (τ : ℂ) :
    minkowskiMonodromy τ = 0 := by
  have his : IsDiagonalWeylMonodromy minkowskiCylindricalMetric (fun _ ↦ 0) :=
    ⟨differentiable_const 0, fun t ↦ by simp⟩
  exact congrFun his.eq_diagonalMonodromy.symm τ

/-- The Minkowski scalar monodromy embeds as the identity matrix `1 ∈ SL(2, ℂ)`. -/
theorem diagSL2C_minkowskiMonodromy (τ : ℂ) :
    diagSL2C (minkowskiMonodromy τ) = 1 := by
  simp

/-- Holomorphic scalar monodromy function `m_k(τ) = cos(k τ)` (`τ ∈ ℂ`) of the Einstein–Rosen
cylindrical gravitational wave with constant wave number `k : ℝ`. -/
def einsteinRosenMonodromy (k : ℝ) (τ : ℂ) : ℂ :=
  Complex.cos (k * τ)

/-- Unfolding equation for `einsteinRosenMonodromy`. -/
theorem einsteinRosenMonodromy_def (k : ℝ) (τ : ℂ) :
    einsteinRosenMonodromy k τ = Complex.cos (k * τ) := by
  rfl

/-- At unit wave number `k = 1`, `einsteinRosenMonodromy 1 τ = cos τ`. -/
@[simp, grind =] theorem einsteinRosenMonodromy_one (τ : ℂ) :
    einsteinRosenMonodromy 1 τ = Complex.cos τ := by
  simp [einsteinRosenMonodromy_def]

@[simp] theorem einsteinRosenMonodromy_neg (k : ℝ) (τ : ℂ) :
    einsteinRosenMonodromy k (-τ) = einsteinRosenMonodromy k τ := by
  rw [einsteinRosenMonodromy_def, einsteinRosenMonodromy_def, mul_neg, Complex.cos_neg]

/-- `einsteinRosenMonodromy k` is an entire holomorphic function on `ℂ`. -/
theorem differentiable_einsteinRosenMonodromy (k : ℝ) :
    Differentiable ℂ (einsteinRosenMonodromy k) :=
  Complex.differentiable_cos.comp (differentiable_id.const_mul (k : ℂ))

/-- On the real spectral line `τ = t ∈ ℝ`, `einsteinRosenMonodromy k t = cos(k t)`. -/
theorem einsteinRosenMonodromy_ofReal (k t : ℝ) :
    einsteinRosenMonodromy k t = (Real.cos (k * t) : ℂ) := by
  rw [einsteinRosenMonodromy_def, ← Complex.ofReal_mul, Complex.ofReal_cos]

/-- `einsteinRosenMonodromy k` is purely real along `ℝ ⊂ ℂ`. -/
@[simp] theorem einsteinRosenMonodromy_im_eq_zero (k t : ℝ) :
    (einsteinRosenMonodromy k t).im = 0 := by
  rw [einsteinRosenMonodromy_ofReal, Complex.ofReal_im]

/-- `einsteinRosenMonodromy k` satisfies `IsDiagonalWeylMonodromy (einsteinRosenMetric k)`. -/
theorem isDiagonalWeylMonodromy_einsteinRosen (k : ℝ) :
    IsDiagonalWeylMonodromy (einsteinRosenMetric k) (einsteinRosenMonodromy k) := by
  refine ⟨differentiable_einsteinRosenMonodromy k, fun t ↦ ?_⟩
  rw [weylMetricAxisPsi_einsteinRosen, mul_neg, Real.cos_neg, einsteinRosenMonodromy_ofReal]

/-- **Einstein–Rosen monodromy extraction theorem**: applying `diagonalMonodromy` directly to the
four-dimensional Einstein–Rosen metric `einsteinRosenMetric k` returns `cos(k τ)`. -/
@[simp] theorem diagonalMonodromy_einsteinRosenMetric (k : ℝ) (τ : ℂ) :
    diagonalMonodromy (einsteinRosenMetric k) τ = einsteinRosenMonodromy k τ :=
  congrFun (isDiagonalWeylMonodromy_einsteinRosen k).eq_diagonalMonodromy.symm τ

/-- Separation witness on `nonVacuumWeylMetric` (`ψ(t, ρ) = t`): `diagonalMonodromy` extracts
`-τ` (reflecting `τ = -t` at `ρ = 0`) rather than collapsing to `0`. -/
theorem diagonalMonodromy_nonVacuumWeylMetric (τ : ℂ) :
    diagonalMonodromy nonVacuumWeylMetric τ = -τ := by
  rw [nonVacuumWeylMetric_def]
  exact diagonalMonodromy_weylCylindricalMetric (fun t _ ↦ t) (fun _ _ ↦ 0)
    contDiffOn_fst contDiffOn_const (m := fun w : ℂ ↦ -w) differentiable_id.neg
    (fun _ ↦ continuousWithinAt_const) (fun t ↦ by simp) τ

/-- Non-collapse witness: `diagonalMonodromy nonVacuumWeylMetric 1 ≠ minkowskiMonodromy 1`. -/
theorem diagonalMonodromy_nonVacuumWeylMetric_ne_zero :
    diagonalMonodromy nonVacuumWeylMetric 1 ≠ minkowskiMonodromy 1 := by
  rw [diagonalMonodromy_nonVacuumWeylMetric, minkowskiMonodromy_eq_zero]
  norm_num

/-- `SL(2, ℂ)`-valued diagonal monodromy matrix `M_g(τ) = diagSL2C (diagonalMonodromy g τ)`
attached intrinsically to a metric `g` on `WeylCylindricalSpace`. -/
def weylMonodromyMatrix
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (τ : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  diagSL2C (diagonalMonodromy g τ)

/-- Unfolding formula for `weylMonodromyMatrix`. -/
theorem weylMonodromyMatrix_def
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace))
    (τ : ℂ) :
    weylMonodromyMatrix g τ = diagSL2C (diagonalMonodromy g τ) := by
  rfl

/-- The Minkowski monodromy matrix is the identity matrix `1 ∈ SL(2, ℂ)`. -/
theorem weylMonodromyMatrix_minkowski (τ : ℂ) :
    weylMonodromyMatrix minkowskiCylindricalMetric τ = 1 := by
  rw [weylMonodromyMatrix_def, ← minkowskiMonodromy_def, diagSL2C_minkowskiMonodromy]

/-- The Einstein–Rosen monodromy matrix equals `diagSL2C (einsteinRosenMonodromy k τ)`. -/
theorem weylMonodromyMatrix_einsteinRosen (k : ℝ) (τ : ℂ) :
    weylMonodromyMatrix (einsteinRosenMetric k) τ = diagSL2C (einsteinRosenMonodromy k τ) := by
  rw [weylMonodromyMatrix_def, diagonalMonodromy_einsteinRosenMetric]

/-- Diagonal Geroch-group shift action on an `SL(2, ℂ)`-valued monodromy matrix `M(τ)` by a scalar
potential `δ(τ)`, multiplying `M(τ)` on the left by `diagSL2C (δ τ)`. -/
def gerochDiagShift (δ : ℂ → ℂ) (M : ℂ → Matrix.SpecialLinearGroup (Fin 2) ℂ) (τ : ℂ) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  diagSL2C (δ τ) * M τ

/-- Unfolding equation for `gerochDiagShift`. -/
theorem gerochDiagShift_def (δ : ℂ → ℂ) (M : ℂ → Matrix.SpecialLinearGroup (Fin 2) ℂ) (τ : ℂ) :
    gerochDiagShift δ M τ = diagSL2C (δ τ) * M τ := by
  rfl

@[simp] theorem gerochDiagShift_one_right (δ : ℂ → ℂ) (τ : ℂ) :
    gerochDiagShift δ (fun _ ↦ 1) τ = diagSL2C (δ τ) := by
  rw [gerochDiagShift_def, mul_one]

/-- Shifting the identity monodromy matrix `fun _ ↦ 1` by `einsteinRosenMonodromy k` produces
`diagSL2C (einsteinRosenMonodromy k τ)`. -/
theorem gerochDiagShift_einsteinRosenMonodromy (k : ℝ) (τ : ℂ) :
    gerochDiagShift (einsteinRosenMonodromy k) (fun _ ↦ 1) τ =
      diagSL2C (einsteinRosenMonodromy k τ) :=
  gerochDiagShift_one_right (einsteinRosenMonodromy k) τ

/-- Shifting the Minkowski monodromy matrix `w ↦ diagSL2C (minkowskiMonodromy w)` by
`einsteinRosenMonodromy k` produces `diagSL2C (einsteinRosenMonodromy k τ)` (equivalently
`weylMonodromyMatrix (einsteinRosenMetric k) τ`). -/
theorem gerochDiagShift_minkowski_eq_einsteinRosen (k : ℝ) (τ : ℂ) :
    gerochDiagShift (einsteinRosenMonodromy k) (fun w ↦ diagSL2C (minkowskiMonodromy w)) τ =
      diagSL2C (einsteinRosenMonodromy k τ) := by
  simp [gerochDiagShift_def]

/-- Boundary extraction rule at `ρ = 0`: `einsteinRosenPsi k t 0` equals both
`weylMetricAxisPsi (einsteinRosenMetric k) t` and `(einsteinRosenMonodromy k t).re`, and at
`k = 1`, `einsteinRosenMonodromy 1 t = cos t`. -/
theorem einsteinRosenPsi_zero_right_eq_monodromy (k t : ℝ) :
    einsteinRosenPsi k t 0 = (einsteinRosenMonodromy k t).re ∧
      einsteinRosenMonodromy 1 t = (Real.cos t : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [einsteinRosenPsi_zero_right, einsteinRosenMonodromy_ofReal, Complex.ofReal_re]
  · simp [einsteinRosenMonodromy_ofReal]

end Papers.arxiv_2106_13252

end
