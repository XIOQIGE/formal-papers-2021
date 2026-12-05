module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kudryavtsev, "On the nonlocal
   Darboux transformation for the stationary axially symmetric Schr\"odinger and Helmholtz
   equations", arXiv:2101.10654 (arXiv:2101.10654v1), https://arxiv.org/abs/2101.10654, DOI:
   https://doi.org/10.1134/S0021364021060084. Original paper copyright (c) 2021 Andrey
   Kudryavtsev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import PaperLib.Analysis.PDE.AxisymmetricHarmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Foundations for the Nonlocal Darboux Transformation (`arXiv:2101.10654v1`)

Analytical and operator foundations for A. G. Kudryavtsev, *On the nonlocal Darboux transformation
for the stationary axially symmetric Schrödinger and Helmholtz equations* (`arXiv:2101.10654v1`):
meridional partial-derivative calculus rules, Eq. (1) and its 3D Euclidean Laplacian bridge,
Fokker–Planck reduction Eqs. (2)–(4), seed solution Eq. (11) and Section 3 logarithmic converse,
nonlocal conservation-law system Eqs. (5)–(6) with local rectangular existence, general
first-order Darboux operator and intertwining relation Eqs. (7)–(8), and a half-plane witness.

## Main declarations

* `Papers.arxiv_2101_10654.schrodingerOp`, `Papers.arxiv_2101_10654.IsSchrodingerSolOn`,
  `Papers.arxiv_2101_10654.schrodingerOp_axisymmetricScalarField`.
* `Papers.arxiv_2101_10654.fokkerPlanckPotential`,
  `Papers.arxiv_2101_10654.fokkerPlanckOp`, `Papers.arxiv_2101_10654.IsFokkerPlanckSolOn`,
  `Papers.arxiv_2101_10654.schrodingerOp_mul_exp`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_mul_exp_iff`,
  `Papers.arxiv_2101_10654.seedWave`, `Papers.arxiv_2101_10654.schrodingerOp_seedWave`,
  `Papers.arxiv_2101_10654.fokkerPlanckPotential_neg_log_mul`.
* `Papers.arxiv_2101_10654.nonlocalOp`, `Papers.arxiv_2101_10654.IsNonlocalSolOn`,
  `Papers.arxiv_2101_10654.fokkerPlanckOp_eq_of_nonlocalOp`,
  `Papers.arxiv_2101_10654.isFokkerPlanckSolOn_of_isNonlocalSolOn`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_of_isNonlocalSolOn`,
  `Papers.arxiv_2101_10654.exists_nonlocal_of_isFokkerPlanckSolOn`.
* `Papers.arxiv_2101_10654.firstOrderDarbouxOp`,
  `Papers.arxiv_2101_10654.firstOrderDarbouxOp_eq_zero_of_eqOn_zero`,
  `Papers.arxiv_2101_10654.isNonlocalSolOn_firstOrderDarbouxOp_of_intertwining`,
  `Papers.arxiv_2101_10654.darbouxAuxV`.
* `Papers.arxiv_2101_10654.zeroPotentialLogWeight`,
  `Papers.arxiv_2101_10654.fokkerPlanckPotential_zeroPotentialLogWeight`,
  `Papers.arxiv_2101_10654.isNonlocalSolOn_meridional_witness`.

## Source correspondence

* `main.tex` (`arXiv:2101.10654v1`):
  `` (`schrodingerOp`), ``–`` (`fokkerPlanckOp`,
  `fokkerPlanckPotential`, `schrodingerOp_mul_exp`), ``–`` (`nonlocalOp`,
  `fokkerPlanckOp_eq_of_nonlocalOp`, `exists_nonlocal_of_isFokkerPlanckSolOn`), Section 2
  `\hat{L}_D` and ``–`` (`firstOrderDarbouxOp`,
  `isNonlocalSolOn_firstOrderDarbouxOp_of_intertwining`, `darbouxAuxV`), `` and
  Section 3 (`seedWave`, `schrodingerOp_seedWave`, `fokkerPlanckPotential_neg_log_mul`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_10654

open Filter IncompressibleNavierStokes Set TauCeti.PDE Topology
open scoped ContDiff Laplacian

private lemma diff_div {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (h0 : g p ≠ 0) :
    DifferentiableAt ℝ (fun q ↦ f q / g q) p := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv h0)

/-! ### 1. Meridional partial-derivative calculus helpers -/

/-- Meridional radial partial derivative `partialRho` agrees definitionally with `partialFst`. -/
theorem partialRho_eq_partialFst (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialRho f p = partialFst f p := rfl
/-- Meridional axial partial derivative `partialZ` agrees definitionally with `partialSnd`. -/
theorem partialZ_eq_partialSnd (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialZ f p = partialSnd f p := rfl

/-- Constant rule for `partialRho`. -/
theorem partialRho_const (c : ℝ) (p : ℝ × ℝ) :
    partialRho (fun _ ↦ c) p = 0 := partialFst_const c p
/-- Constant rule for `partialZ`. -/
theorem partialZ_const (c : ℝ) (p : ℝ × ℝ) :
    partialZ (fun _ ↦ c) p = 0 := partialSnd_const c p
/-- Radial partial derivative of the first coordinate. -/
theorem partialRho_fst (p : ℝ × ℝ) : partialRho Prod.fst p = 1 := partialFst_fst p
/-- Radial partial derivative of the second coordinate. -/
theorem partialRho_snd (p : ℝ × ℝ) : partialRho Prod.snd p = 0 := partialFst_snd p
/-- Axial partial derivative of the first coordinate. -/
theorem partialZ_fst (p : ℝ × ℝ) : partialZ Prod.fst p = 0 := partialSnd_fst p
/-- Axial partial derivative of the second coordinate. -/
theorem partialZ_snd (p : ℝ × ℝ) : partialZ Prod.snd p = 1 := partialSnd_snd p
/-- Axial partial derivative of a function of `r` alone. -/
theorem partialZ_comp_fst (f : ℝ → ℝ) (p : ℝ × ℝ) :
    partialZ (fun q ↦ f q.1) p = 0 := partialSnd_comp_fst f p
/-- Radial partial derivative of a function of `z` alone. -/
theorem partialRho_comp_snd (f : ℝ → ℝ) (p : ℝ × ℝ) :
    partialRho (fun q ↦ f q.2) p = 0 := partialFst_comp_snd f p
/-- Negation rule for `partialRho`. -/
theorem partialRho_neg (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialRho (fun q ↦ -f q) p = -partialRho f p := partialFst_neg f p
/-- Negation rule for `partialZ`. -/
theorem partialZ_neg (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialZ (fun q ↦ -f q) p = -partialZ f p := partialSnd_neg f p
/-- Constant-multiple rule for `partialRho`. -/
theorem partialRho_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialRho (fun q ↦ c * f q) p = c * partialRho f p := by
  rw [partialRho_def, deriv_const_mul_field, ← partialRho_def]
/-- Constant-multiple rule for `partialZ`. -/
theorem partialZ_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialZ (fun q ↦ c * f q) p = c * partialZ f p := by
  rw [partialZ_def, deriv_const_mul_field, ← partialZ_def]

attribute [scoped simp high] partialRho_const partialZ_const partialRho_fst partialRho_snd
  partialZ_fst partialZ_snd
attribute [scoped simp] partialZ_comp_fst partialRho_comp_snd partialRho_neg partialZ_neg
  partialRho_const_mul partialZ_const_mul

/-- Sum rule for `partialRho` using pointwise lambdas. -/
theorem partialRho_fun_add {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialRho (fun q ↦ f q + g q) p = partialRho f p + partialRho g p := partialRho_add hf hg
/-- Sum rule for `partialZ` using pointwise lambdas. -/
theorem partialZ_fun_add {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialZ (fun q ↦ f q + g q) p = partialZ f p + partialZ g p := partialZ_add hf hg

/-- Difference rule for `partialRho`. -/
theorem partialRho_sub {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialRho (fun q ↦ f q - g q) p = partialRho f p - partialRho g p :=
  partialFst_sub (hasDerivAt_partialRho_slice hf).differentiableAt
    (hasDerivAt_partialRho_slice hg).differentiableAt
/-- Difference rule for `partialZ`. -/
theorem partialZ_sub {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialZ (fun q ↦ f q - g q) p = partialZ f p - partialZ g p :=
  partialSnd_sub (hasDerivAt_partialZ_slice hf).differentiableAt
    (hasDerivAt_partialZ_slice hg).differentiableAt

/-- Product rule for `partialRho`. -/
theorem partialRho_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialRho (fun q ↦ f q * g q) p = partialRho f p * g p + f p * partialRho g p :=
  partialFst_mul (hasDerivAt_partialRho_slice hf).differentiableAt
    (hasDerivAt_partialRho_slice hg).differentiableAt
/-- Product rule for `partialZ`. -/
theorem partialZ_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialZ (fun q ↦ f q * g q) p = partialZ f p * g p + f p * partialZ g p :=
  partialSnd_mul (hasDerivAt_partialZ_slice hf).differentiableAt
    (hasDerivAt_partialZ_slice hg).differentiableAt

/-- Reciprocal rule for `partialRho` at a nonvanishing point. -/
theorem partialRho_inv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (h0 : f p ≠ 0) :
    partialRho (fun q ↦ (f q)⁻¹) p = -partialRho f p / f p ^ 2 :=
  partialFst_inv (hasDerivAt_partialRho_slice hf).differentiableAt h0
/-- Reciprocal rule for `partialZ` at a nonvanishing point. -/
theorem partialZ_inv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (h0 : f p ≠ 0) :
    partialZ (fun q ↦ (f q)⁻¹) p = -partialZ f p / f p ^ 2 :=
  partialSnd_inv (hasDerivAt_partialZ_slice hf).differentiableAt h0

/-- Quotient rule for `partialRho` at a nonvanishing denominator. -/
theorem partialRho_div {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (h0 : g p ≠ 0) :
    partialRho (fun q ↦ f q / g q) p =
      (partialRho f p * g p - f p * partialRho g p) / g p ^ 2 :=
  partialFst_div (hasDerivAt_partialRho_slice hf).differentiableAt
    (hasDerivAt_partialRho_slice hg).differentiableAt h0
/-- Quotient rule for `partialZ` at a nonvanishing denominator. -/
theorem partialZ_div {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (h0 : g p ≠ 0) :
    partialZ (fun q ↦ f q / g q) p =
      (partialZ f p * g p - f p * partialZ g p) / g p ^ 2 :=
  partialSnd_div (hasDerivAt_partialZ_slice hf).differentiableAt
    (hasDerivAt_partialZ_slice hg).differentiableAt h0

/-- Scalar chain rule for `partialRho`. -/
theorem partialRho_comp_scalar {g : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (f p)) (hf : DifferentiableAt ℝ f p) :
    partialRho (fun q ↦ g (f q)) p = deriv g (f p) * partialRho f p :=
  partialFst_comp_scalar hg (hasDerivAt_partialRho_slice hf).differentiableAt
/-- Scalar chain rule for `partialZ`. -/
theorem partialZ_comp_scalar {g : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (f p)) (hf : DifferentiableAt ℝ f p) :
    partialZ (fun q ↦ g (f q)) p = deriv g (f p) * partialZ f p :=
  partialSnd_comp_scalar hg (hasDerivAt_partialZ_slice hf).differentiableAt

/-- Exponential chain rule for `partialRho`. -/
theorem partialRho_exp {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialRho (fun q ↦ Real.exp (f q)) p = Real.exp (f p) * partialRho f p := by
  rw [partialRho_def]; exact (hasDerivAt_partialRho_slice hf).exp.deriv
/-- Exponential chain rule for `partialZ`. -/
theorem partialZ_exp {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialZ (fun q ↦ Real.exp (f q)) p = Real.exp (f p) * partialZ f p := by
  rw [partialZ_def]; exact (hasDerivAt_partialZ_slice hf).exp.deriv

/-- Logarithmic chain rule for `partialRho` at a nonvanishing value. -/
theorem partialRho_log {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (h0 : f p ≠ 0) :
    partialRho (fun q ↦ Real.log (f q)) p = partialRho f p / f p := by
  rw [partialRho_def]; exact ((hasDerivAt_partialRho_slice hf).log h0).deriv
/-- Logarithmic chain rule for `partialZ` at a nonvanishing value. -/
theorem partialZ_log {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (h0 : f p ≠ 0) :
    partialZ (fun q ↦ Real.log (f q)) p = partialZ f p / f p := by
  rw [partialZ_def]; exact ((hasDerivAt_partialZ_slice hf).log h0).deriv

/-- Natural-power rule for `partialRho`. -/
theorem partialRho_pow {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (m : ℕ) (hf : DifferentiableAt ℝ f p) :
    partialRho (fun q ↦ f q ^ m) p = (m : ℝ) * f p ^ (m - 1) * partialRho f p :=
  partialFst_pow m (hasDerivAt_partialRho_slice hf).differentiableAt
/-- Natural-power rule for `partialZ`. -/
theorem partialZ_pow {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (m : ℕ) (hf : DifferentiableAt ℝ f p) :
    partialZ (fun q ↦ f q ^ m) p = (m : ℝ) * f p ^ (m - 1) * partialZ f p :=
  partialSnd_pow m (hasDerivAt_partialZ_slice hf).differentiableAt

/-- Real-power rule for `partialRho` at a nonvanishing base. -/
theorem partialRho_rpow {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ f p) (h0 : f p ≠ 0) :
    partialRho (fun q ↦ f q ^ c) p = c * f p ^ (c - 1) * partialRho f p := by
  rw [partialRho_def]
  exact ((Real.hasDerivAt_rpow_const (Or.inl h0)).comp p.1 (hasDerivAt_partialRho_slice hf)).deriv
/-- Real-power rule for `partialZ` at a nonvanishing base. -/
theorem partialZ_rpow {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ f p) (h0 : f p ≠ 0) :
    partialZ (fun q ↦ f q ^ c) p = c * f p ^ (c - 1) * partialZ f p := by
  rw [partialZ_def]
  exact ((Real.hasDerivAt_rpow_const (Or.inl h0)).comp p.2 (hasDerivAt_partialZ_slice hf)).deriv

/-- Square-root chain rule for `partialRho` at a nonvanishing value. -/
theorem partialRho_sqrt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (h0 : f p ≠ 0) :
    partialRho (fun q ↦ Real.sqrt (f q)) p = partialRho f p / (2 * Real.sqrt (f p)) := by
  rw [partialRho_def]; exact ((hasDerivAt_partialRho_slice hf).sqrt h0).deriv
/-- Square-root chain rule for `partialZ` at a nonvanishing value. -/
theorem partialZ_sqrt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (h0 : f p ≠ 0) :
    partialZ (fun q ↦ Real.sqrt (f q)) p = partialZ f p / (2 * Real.sqrt (f p)) := by
  rw [partialZ_def]; exact ((hasDerivAt_partialZ_slice hf).sqrt h0).deriv

/-- Neighborhood congruence for `partialRho`. -/
theorem partialRho_congr_nhds {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (heq : f =ᶠ[𝓝 p] g) :
    partialRho f p = partialRho g p :=
  partialFst_congr_of_eventuallyEq
    (heq.comp_tendsto (continuousAt_id.prodMk continuousAt_const).tendsto)
/-- Neighborhood congruence for `partialZ`. -/
theorem partialZ_congr_nhds {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (heq : f =ᶠ[𝓝 p] g) :
    partialZ f p = partialZ g p :=
  partialSnd_congr_of_eventuallyEq
    (heq.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto)

/-- Regularity preservation for `partialRho` on an open set. -/
theorem partialRho_contDiffOn {m n : ℕ∞ω} {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ n f Ω) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (partialRho f) Ω := fun _ hp ↦
  (contDiffAt_partialRho (hf.contDiffAt (hΩ.mem_nhds hp)) hmn).contDiffWithinAt
/-- Regularity preservation for `partialZ` on an open set. -/
theorem partialZ_contDiffOn {m n : ℕ∞ω} {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ n f Ω) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (partialZ f) Ω := fun _ hp ↦
  (contDiffAt_partialZ (hf.contDiffAt (hΩ.mem_nhds hp)) hmn).contDiffWithinAt

/-- A $C^2$ function at `p` has differentiable `partialRho` at `p`. -/
theorem differentiableAt_partialRho {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (partialRho f) p :=
  (contDiffAt_partialRho hf (by norm_num)).differentiableAt one_ne_zero
/-- A $C^2$ function at `p` has differentiable `partialZ` at `p`. -/
theorem differentiableAt_partialZ {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (partialZ f) p :=
  (contDiffAt_partialZ hf (by norm_num)).differentiableAt one_ne_zero

/-! ### 2. Stationary axially symmetric Schrödinger / Helmholtz operator (Eq. (1)) -/

/-- Stationary axially symmetric Schrödinger/Helmholtz operator in cylindrical coordinates:
`schrodingerOp u Y (r, z) = (∂_{rr} + r⁻¹ ∂_r + ∂_{zz} - u(r, z)) Y(r, z)`. -/
def schrodingerOp (u Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  axisymmetricLaplacian Y p - u p * Y p
theorem schrodingerOp_def (u Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    schrodingerOp u Y p = axisymmetricLaplacian Y p - u p * Y p := rfl

/-- Solution predicate for Eq. (1): `Y` solves `(Δ_ax - u) Y = 0` everywhere on `Ω`. -/
def IsSchrodingerSolOn (u Y : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, schrodingerOp u Y p = 0
theorem isSchrodingerSolOn_def (u Y : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsSchrodingerSolOn u Y Ω ↔ ∀ p ∈ Ω, schrodingerOp u Y p = 0 := Iff.rfl
@[simp, grind =] theorem isSchrodingerSolOn_iff (u Y : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsSchrodingerSolOn u Y Ω ↔ ∀ p ∈ Ω, schrodingerOp u Y p = 0 := Iff.rfl

@[simp, grind =] theorem schrodingerOp_zero (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    schrodingerOp u (fun _ ↦ 0) p = 0 := by
  rw [schrodingerOp_def, axisymmetricLaplacian_const]; ring
@[simp] theorem schrodingerOp_neg (u Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    schrodingerOp u (fun q ↦ -Y q) p = -schrodingerOp u Y p := by
  rw [schrodingerOp_def, show (fun q ↦ -Y q) = -Y from rfl, axisymmetricLaplacian_neg,
    schrodingerOp_def]; ring
@[simp] theorem schrodingerOp_const_mul (c : ℝ) (u Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    schrodingerOp u (fun q ↦ c * Y q) p = c * schrodingerOp u Y p := by
  rw [schrodingerOp_def, show (fun q ↦ c * Y q) = c • Y from rfl, axisymmetricLaplacian_smul,
    schrodingerOp_def]; ring

/-- Additivity of `schrodingerOp` for $C^2$ wave functions. -/
theorem schrodingerOp_add {u Y₁ Y₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hY₁ : ContDiffAt ℝ 2 Y₁ p) (hY₂ : ContDiffAt ℝ 2 Y₂ p) :
    schrodingerOp u (fun q ↦ Y₁ q + Y₂ q) p = schrodingerOp u Y₁ p + schrodingerOp u Y₂ p := by
  rw [schrodingerOp_def, show (fun q ↦ Y₁ q + Y₂ q) = Y₁ + Y₂ from rfl,
    axisymmetricLaplacian_add hY₁ hY₂, schrodingerOp_def, schrodingerOp_def]; ring

/-- Subtractivity of `schrodingerOp` for $C^2$ wave functions. -/
theorem schrodingerOp_sub {u Y₁ Y₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hY₁ : ContDiffAt ℝ 2 Y₁ p) (hY₂ : ContDiffAt ℝ 2 Y₂ p) :
    schrodingerOp u (fun q ↦ Y₁ q - Y₂ q) p = schrodingerOp u Y₁ p - schrodingerOp u Y₂ p := by
  rw [schrodingerOp_def, show (fun q ↦ Y₁ q - Y₂ q) = Y₁ - Y₂ from rfl,
    axisymmetricLaplacian_sub hY₁ hY₂, schrodingerOp_def, schrodingerOp_def]; ring

/-- Congruence of `schrodingerOp` on an open set. -/
theorem schrodingerOp_congr_open {u₁ u₂ Y₁ Y₂ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hu : EqOn u₁ u₂ Ω) (hY : EqOn Y₁ Y₂ Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    schrodingerOp u₁ Y₁ p = schrodingerOp u₂ Y₂ p := by
  have hr : EqOn (partialRho Y₁) (partialRho Y₂) Ω := fun _ hq ↦
    partialRho_congr_open hΩ hY hq
  have hz : EqOn (partialZ Y₁) (partialZ Y₂) Ω := fun _ hq ↦
    partialZ_congr_open hΩ hY hq
  rw [schrodingerOp_def, schrodingerOp_def, axisymmetricLaplacian_def, axisymmetricLaplacian_def,
    partialRho_congr_open hΩ hr hp, hr hp, partialZ_congr_open hΩ hz hp, hu hp, hY hp]

namespace IsSchrodingerSolOn

/-- Monotonicity of `IsSchrodingerSolOn` under subset inclusion. -/
theorem mono {u Y : ℝ × ℝ → ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    (hsol : IsSchrodingerSolOn u Y Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsSchrodingerSolOn u Y Ω₁ :=
  fun p hp ↦ hsol p (hsub hp)

/-- Negation invariance of `IsSchrodingerSolOn`. -/
theorem neg {u Y : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hsol : IsSchrodingerSolOn u Y Ω) :
    IsSchrodingerSolOn u (fun q ↦ -Y q) Ω := fun p hp ↦ by
  rw [schrodingerOp_neg, hsol p hp, neg_zero]

/-- Constant-multiple invariance of `IsSchrodingerSolOn`. -/
theorem const_mul {u Y : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (c : ℝ)
    (hsol : IsSchrodingerSolOn u Y Ω) :
    IsSchrodingerSolOn u (fun q ↦ c * Y q) Ω := fun p hp ↦ by
  rw [schrodingerOp_const_mul, hsol p hp, mul_zero]

/-- Superposition of $C^2$ solutions to Eq. (1). -/
theorem add {u Y₁ Y₂ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hY₁_cd : ∀ p ∈ Ω, ContDiffAt ℝ 2 Y₁ p) (hY₂_cd : ∀ p ∈ Ω, ContDiffAt ℝ 2 Y₂ p)
    (hY₁ : IsSchrodingerSolOn u Y₁ Ω) (hY₂ : IsSchrodingerSolOn u Y₂ Ω) :
    IsSchrodingerSolOn u (fun q ↦ Y₁ q + Y₂ q) Ω := fun p hp ↦ by
  rw [schrodingerOp_add (hY₁_cd p hp) (hY₂_cd p hp), hY₁ p hp, hY₂ p hp, add_zero]

/-- Difference of $C^2$ solutions to Eq. (1). -/
theorem sub {u Y₁ Y₂ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hY₁_cd : ∀ p ∈ Ω, ContDiffAt ℝ 2 Y₁ p) (hY₂_cd : ∀ p ∈ Ω, ContDiffAt ℝ 2 Y₂ p)
    (hY₁ : IsSchrodingerSolOn u Y₁ Ω) (hY₂ : IsSchrodingerSolOn u Y₂ Ω) :
    IsSchrodingerSolOn u (fun q ↦ Y₁ q - Y₂ q) Ω := fun p hp ↦ by
  rw [schrodingerOp_sub (hY₁_cd p hp) (hY₂_cd p hp), hY₁ p hp, hY₂ p hp, sub_zero]

end IsSchrodingerSolOn

/-- **3D bridge**: off the symmetry axis (`cylRadius x ≠ 0`), if `Y` is $C^2$ at `cylCoords x`,
then `(Δ - u) Y` on `Vec3` equals `schrodingerOp u Y (cylCoords x)`. -/
theorem schrodingerOp_axisymmetricScalarField {u Y : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0) (hY : ContDiffAt ℝ 2 Y (cylCoords x)) :
    Δ (axisymmetricScalarField Y) x -
        axisymmetricScalarField u x * axisymmetricScalarField Y x =
      schrodingerOp u Y (cylCoords x) := by
  rw [schrodingerOp_def, laplacian_axisymmetricScalarField hρ hY,
    axisymmetricScalarField_apply, axisymmetricScalarField_apply, cylCoords_apply]

/-! ### 3. Fokker–Planck substitution, operator, potential relation, and seed wave -/

/-- Fokker–Planck potential formula (Eq. (4)):
`fokkerPlanckPotential h (r, z) = -h_{rr} + h_r^2 + h_r / r + 1 / r^2 - h_{zz} + h_z^2`. -/
def fokkerPlanckPotential (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -partialRho (partialRho h) p + partialRho h p ^ 2 + partialRho h p / p.1 + 1 / p.1 ^ 2 -
    partialZ (partialZ h) p + partialZ h p ^ 2
theorem fokkerPlanckPotential_def (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fokkerPlanckPotential h p =
      -partialRho (partialRho h) p + partialRho h p ^ 2 + partialRho h p / p.1 + 1 / p.1 ^ 2 -
        partialZ (partialZ h) p + partialZ h p ^ 2 := rfl

/-- Fokker–Planck differential operator (Eq. (3)):
`fokkerPlanckOp h P = ∂_r(P_r + 2 h_r P + P / r) + ∂_z(P_z + 2 h_z P)`. -/
def fokkerPlanckOp (h P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialRho (fun q ↦ partialRho P q + 2 * partialRho h q * P q + P q / q.1) p +
    partialZ (fun q ↦ partialZ P q + 2 * partialZ h q * P q) p
theorem fokkerPlanckOp_def (h P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fokkerPlanckOp h P p =
      partialRho (fun q ↦ partialRho P q + 2 * partialRho h q * P q + P q / q.1) p +
        partialZ (fun q ↦ partialZ P q + 2 * partialZ h q * P q) p := rfl

/-- Solution predicate for the Fokker–Planck equation (Eq. (3)) on `Ω`. -/
def IsFokkerPlanckSolOn (h P : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, fokkerPlanckOp h P p = 0
theorem isFokkerPlanckSolOn_def (h P : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsFokkerPlanckSolOn h P Ω ↔ ∀ p ∈ Ω, fokkerPlanckOp h P p = 0 := Iff.rfl
@[simp, grind =] theorem isFokkerPlanckSolOn_iff (h P : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsFokkerPlanckSolOn h P Ω ↔ ∀ p ∈ Ω, fokkerPlanckOp h P p = 0 := Iff.rfl

/-- Monotonicity of `IsFokkerPlanckSolOn` under subset inclusion. -/
theorem IsFokkerPlanckSolOn.mono {h P : ℝ × ℝ → ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    (hsol : IsFokkerPlanckSolOn h P Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsFokkerPlanckSolOn h P Ω₁ :=
  fun p hp ↦ hsol p (hsub hp)

/-- **Fokker–Planck reduction (Eqs. (1)–(4))**: under the substitution $Y = P e^h$ and the
potential relation Eq. (4), `schrodingerOp u (P e^h) = e^h * fokkerPlanckOp h P`. -/
theorem schrodingerOp_mul_exp {u h P : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hP : ContDiffAt ℝ 2 P p) (hh : ContDiffAt ℝ 2 h p)
    (hu : u p = fokkerPlanckPotential h p) :
    schrodingerOp u (fun q ↦ P q * Real.exp (h q)) p = Real.exp (h p) * fokkerPlanckOp h P p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hP_diff := hP.differentiableAt (by norm_num)
  have hh_diff := hh.differentiableAt (by norm_num)
  have hPr_diff := differentiableAt_partialRho hP
  have hPz_diff := differentiableAt_partialZ hP
  have hhr_diff := differentiableAt_partialRho hh
  have hhz_diff := differentiableAt_partialZ hh
  have hP_ev := hP.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)
  have hh_ev := hh.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)
  have hYr_ev : partialRho (fun q ↦ P q * Real.exp (h q)) =ᶠ[𝓝 p]
      fun q ↦ (partialRho P q + P q * partialRho h q) * Real.exp (h q) := by
    filter_upwards [hP_ev, hh_ev] with q hPq hhq
    have hPd := hPq.differentiableAt (by norm_num)
    have hhd := hhq.differentiableAt (by norm_num)
    rw [partialRho_mul hPd hhd.exp, partialRho_exp hhd]; ring
  have hYz_ev : partialZ (fun q ↦ P q * Real.exp (h q)) =ᶠ[𝓝 p]
      fun q ↦ (partialZ P q + P q * partialZ h q) * Real.exp (h q) := by
    filter_upwards [hP_ev, hh_ev] with q hPq hhq
    have hPd := hPq.differentiableAt (by norm_num)
    have hhd := hhq.differentiableAt (by norm_num)
    rw [partialZ_mul hPd hhd.exp, partialZ_exp hhd]; ring
  have hYrr_p : partialRho (partialRho (fun q ↦ P q * Real.exp (h q))) p =
      (partialRho (partialRho P) p + partialRho P p * partialRho h p +
        P p * partialRho (partialRho h) p) * Real.exp (h p) +
        (partialRho P p + P p * partialRho h p) * (Real.exp (h p) * partialRho h p) := by
    rw [partialRho_congr_nhds hYr_ev,
      partialRho_mul (hPr_diff.fun_add (hP_diff.fun_mul hhr_diff)) hh_diff.exp,
      partialRho_fun_add hPr_diff (hP_diff.fun_mul hhr_diff),
      partialRho_mul hP_diff hhr_diff, partialRho_exp hh_diff]; ring
  have hYzz_p : partialZ (partialZ (fun q ↦ P q * Real.exp (h q))) p =
      (partialZ (partialZ P) p + partialZ P p * partialZ h p +
        P p * partialZ (partialZ h) p) * Real.exp (h p) +
        (partialZ P p + P p * partialZ h p) * (Real.exp (h p) * partialZ h p) := by
    rw [partialZ_congr_nhds hYz_ev,
      partialZ_mul (hPz_diff.fun_add (hP_diff.fun_mul hhz_diff)) hh_diff.exp,
      partialZ_fun_add hPz_diff (hP_diff.fun_mul hhz_diff),
      partialZ_mul hP_diff hhz_diff, partialZ_exp hh_diff]; ring
  have hFP_r : partialRho (fun q ↦ partialRho P q + 2 * partialRho h q * P q + P q / q.1) p =
      partialRho (partialRho P) p + 2 * (partialRho (partialRho h) p * P p +
        partialRho h p * partialRho P p) + (partialRho P p * p.1 - P p * 1) / p.1 ^ 2 := by
    have h2r : DifferentiableAt ℝ (fun q ↦ 2 * partialRho h q * P q) p :=
      ((differentiableAt_const 2).fun_mul hhr_diff).fun_mul hP_diff
    have h2r_d : partialRho (fun q ↦ 2 * partialRho h q * P q) p =
        2 * (partialRho (partialRho h) p * P p + partialRho h p * partialRho P p) := by
      rw [partialRho_mul ((differentiableAt_const 2).fun_mul hhr_diff) hP_diff,
        partialRho_const_mul]; ring
    rw [partialRho_fun_add (hPr_diff.fun_add h2r)
        (diff_div hP_diff (differentiableAt_fst (𝕜 := ℝ)) hp1.ne'),
      partialRho_fun_add hPr_diff h2r, h2r_d,
      partialRho_div hP_diff (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialRho_fst]
  have hFP_z : partialZ (fun q ↦ partialZ P q + 2 * partialZ h q * P q) p =
      partialZ (partialZ P) p +
        2 * (partialZ (partialZ h) p * P p + partialZ h p * partialZ P p) := by
    have h2z : DifferentiableAt ℝ (fun q ↦ 2 * partialZ h q * P q) p :=
      ((differentiableAt_const 2).fun_mul hhz_diff).fun_mul hP_diff
    have h2z_d : partialZ (fun q ↦ 2 * partialZ h q * P q) p =
        2 * (partialZ (partialZ h) p * P p + partialZ h p * partialZ P p) := by
      rw [partialZ_mul ((differentiableAt_const 2).fun_mul hhz_diff) hP_diff,
        partialZ_const_mul]; ring
    rw [partialZ_fun_add hPz_diff h2z, h2z_d]
  rw [schrodingerOp_def, hu, fokkerPlanckPotential_def, axisymmetricLaplacian_def,
    hYrr_p, hYr_ev.eq_of_nhds, hYzz_p, fokkerPlanckOp_def, hFP_r, hFP_z]
  field_simp [hp1.ne']; ring

/-- Equivalence on an open subdomain `Ω ⊆ meridionalHalfPlane` between solving Eq. (1) for
$Y = P e^h$ and solving the Fokker–Planck equation Eq. (3) for $P$. -/
theorem isSchrodingerSolOn_mul_exp_iff {u h P : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hP : ContDiffOn ℝ 2 P Ω) (hh : ContDiffOn ℝ 2 h Ω)
    (hu : ∀ p ∈ Ω, u p = fokkerPlanckPotential h p) :
    IsSchrodingerSolOn u (fun q ↦ P q * Real.exp (h q)) Ω ↔ IsFokkerPlanckSolOn h P Ω := by
  simp only [isSchrodingerSolOn_iff, isFokkerPlanckSolOn_iff]
  refine forall₂_congr fun p hp ↦ ?_
  rw [schrodingerOp_mul_exp (hΩsub hp) (hP.contDiffAt (hΩ.mem_nhds hp))
    (hh.contDiffAt (hΩ.mem_nhds hp)) (hu p hp), mul_eq_zero,
    or_iff_right (Real.exp_pos _).ne']

/-- Fundamental seed wave function (Eq. (11)): `seedWave h (r, z) = r⁻¹ * exp (-h(r, z))`. -/
def seedWave (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / p.1) * Real.exp (-h p)

theorem seedWave_def (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    seedWave h p = (1 / p.1) * Real.exp (-h p) := rfl

/-- Positivity of `seedWave h` on the meridional half-plane. -/
theorem seedWave_pos {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    0 < seedWave h p :=
  mul_pos (one_div_pos.mpr ((mem_meridionalHalfPlane_iff p).mp hp)) (Real.exp_pos _)

/-- **Seed solution theorem (Eq. (11))**: for any $C^2$ weight `h`, `seedWave h` solves Eq. (1)
with potential `fokkerPlanckPotential h` on `meridionalHalfPlane`. -/
theorem schrodingerOp_seedWave {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hh : ContDiffAt ℝ 2 h p) :
    schrodingerOp (fokkerPlanckPotential h) (seedWave h) p = 0 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hh_diff := hh.differentiableAt (by norm_num)
  have hhr_diff := differentiableAt_partialRho hh
  have hhz_diff := differentiableAt_partialZ hh
  have hinv_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1⁻¹) p :=
    (differentiableAt_fst (𝕜 := ℝ)).fun_inv hp1.ne'
  have hexp_diff : DifferentiableAt ℝ (fun q ↦ Real.exp (-h q)) p := hh_diff.fun_neg.exp
  have hYr_ev : partialRho (seedWave h) =ᶠ[𝓝 p]
      fun q ↦ (-q.1⁻¹ ^ 2 - q.1⁻¹ * partialRho h q) * Real.exp (-h q) := by
    filter_upwards [hh.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      isOpen_meridionalHalfPlane.mem_nhds hp] with q hhq hqM
    have hq1 : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hqM
    have hhd := hhq.differentiableAt (by norm_num)
    have h1 : partialRho (fun w : ℝ × ℝ ↦ 1 / w.1) q = -1 / q.1 ^ 2 := by
      rw [partialRho_div (differentiableAt_const 1) (differentiableAt_fst (𝕜 := ℝ)) hq1.ne',
        partialRho_const, partialRho_fst]; ring
    rw [show seedWave h = fun w ↦ (1 / w.1) * Real.exp (-h w) from rfl,
      partialRho_mul (diff_div (differentiableAt_const 1) (differentiableAt_fst (𝕜 := ℝ)) hq1.ne')
        hhd.fun_neg.exp, h1, partialRho_exp hhd.fun_neg, partialRho_neg]; ring
  have hYz_ev : partialZ (seedWave h) =ᶠ[𝓝 p]
      fun q ↦ -(q.1⁻¹ * partialZ h q * Real.exp (-h q)) := by
    filter_upwards [hh.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      isOpen_meridionalHalfPlane.mem_nhds hp] with q hhq hqM
    have hq1 : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hqM
    have hhd := hhq.differentiableAt (by norm_num)
    rw [show seedWave h = fun w ↦ (1 / w.1) * Real.exp (-h w) from rfl,
      partialZ_mul (diff_div (differentiableAt_const 1) (differentiableAt_fst (𝕜 := ℝ)) hq1.ne')
        hhd.fun_neg.exp, partialZ_comp_fst, partialZ_exp hhd.fun_neg, partialZ_neg]; ring
  have hYrr_p : partialRho (partialRho (seedWave h)) p =
      (2 * p.1 / (p.1 ^ 2) ^ 2 - (-p.1⁻¹ ^ 2 * partialRho h p +
        p.1⁻¹ * partialRho (partialRho h) p)) * Real.exp (-h p) +
        (-p.1⁻¹ ^ 2 - p.1⁻¹ * partialRho h p) * (Real.exp (-h p) * -partialRho h p) := by
    have hinv_r : partialRho (fun q : ℝ × ℝ ↦ -q.1⁻¹ ^ 2) p = 2 * p.1 / (p.1 ^ 2) ^ 2 := by
      rw [show (fun q : ℝ × ℝ ↦ -q.1⁻¹ ^ 2) = fun q ↦ -(q.1 ^ 2)⁻¹ by ext q; simp [inv_pow],
        partialRho_neg, partialRho_inv ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2)
        (pow_ne_zero 2 hp1.ne'), partialRho_pow 2 (differentiableAt_fst (𝕜 := ℝ)), partialRho_fst]
      ring
    have hr_inv : partialRho (fun q : ℝ × ℝ ↦ q.1⁻¹) p = -p.1⁻¹ ^ 2 := by
      rw [partialRho_inv (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialRho_fst]; ring
    rw [partialRho_congr_nhds hYr_ev,
      partialRho_mul ((hinv_diff.fun_pow 2).fun_neg.fun_sub (hinv_diff.fun_mul hhr_diff)) hexp_diff,
      partialRho_sub (hinv_diff.fun_pow 2).fun_neg (hinv_diff.fun_mul hhr_diff),
      hinv_r, partialRho_mul hinv_diff hhr_diff, hr_inv, partialRho_exp hh_diff.fun_neg,
      partialRho_neg]
  have hYzz_p : partialZ (partialZ (seedWave h)) p =
      -((p.1⁻¹ * partialZ (partialZ h) p) * Real.exp (-h p) +
        (p.1⁻¹ * partialZ h p) * (Real.exp (-h p) * -partialZ h p)) := by
    rw [partialZ_congr_nhds hYz_ev, partialZ_neg,
      partialZ_mul (hinv_diff.fun_mul hhz_diff) hexp_diff,
      partialZ_mul hinv_diff hhz_diff, partialZ_comp_fst,
      partialZ_exp hh_diff.fun_neg, partialZ_neg]; ring
  rw [schrodingerOp_def, fokkerPlanckPotential_def, axisymmetricLaplacian_def,
    seedWave_def, hYrr_p, hYr_ev.eq_of_nhds, hYzz_p]
  field_simp [hp1.ne']; ring

/-- **Logarithmic converse (Section 3)**: if `f` is positive and $C^2$ at `p ∈ meridionalHalfPlane`
and solves Eq. (1) with potential `u`, then `h(q) = -Real.log (q.1 * f q)` realizes `u` at `p` via
Eq. (4): `fokkerPlanckPotential (fun q ↦ -Real.log (q.1 * f q)) p = u p`. -/
theorem fokkerPlanckPotential_neg_log_mul {u f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hf : ContDiffAt ℝ 2 f p)
    (hf_pos : 0 < f p) (hsol : schrodingerOp u f p = 0) :
    fokkerPlanckPotential (fun q ↦ -Real.log (q.1 * f q)) p = u p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  let h : ℝ × ℝ → ℝ := fun q ↦ -Real.log (q.1 * f q)
  have hh_cd : ContDiffAt ℝ 2 h p :=
    ((Real.contDiffAt_log.mpr (mul_pos hp1 hf_pos).ne').comp p (contDiffAt_fst.mul hf)).neg
  have hseed : schrodingerOp (fokkerPlanckPotential h) (seedWave h) p = 0 :=
    schrodingerOp_seedWave hp hh_cd
  have h_ev : seedWave h =ᶠ[𝓝 p] f := by
    filter_upwards [(continuousAt_fst.prodMk hf.continuousAt).eventually
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hp1, hf_pos⟩)] with q ⟨hq1, hqf⟩
    rw [seedWave_def]; simp only [h, neg_neg, Real.exp_log (mul_pos hq1 hqf)]; field_simp [hq1.ne']
  have h_lap : axisymmetricLaplacian (seedWave h) p = axisymmetricLaplacian f p := by
    have hr_ev : partialRho (seedWave h) =ᶠ[𝓝 p] partialRho f :=
      h_ev.eventually_nhds.mono fun _ hq ↦ partialRho_congr_nhds hq
    have hz_ev : partialZ (seedWave h) =ᶠ[𝓝 p] partialZ f :=
      h_ev.eventually_nhds.mono fun _ hq ↦ partialZ_congr_nhds hq
    rw [axisymmetricLaplacian_def, axisymmetricLaplacian_def,
      partialRho_congr_nhds hr_ev, hr_ev.eq_of_nhds, partialZ_congr_nhds hz_ev]
  rw [schrodingerOp_def, h_lap, h_ev.eq_of_nhds] at hseed
  rw [schrodingerOp_def] at hsol
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp (by linarith : (fokkerPlanckPotential h p - u p) * f p = 0)).resolve_right
      hf_pos.ne')

/-! ### 4. Nonlocal conservation-law system `\hat{L}(h)` (Eqs. (5)–(6)) -/

/-- Linear nonlocal conservation-law operator $\hat{L}(h)$ acting on a pair `(P, Q)` (Eqs. (5)–(6)):
component 1 is `2 h_r P + P / r + P_r - Q_z`, and component 2 is `2 h_z P + P_z + Q_r`. -/
def nonlocalOp (h : ℝ × ℝ → ℝ) (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) :
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  (fun p ↦ 2 * partialRho h p * f.1 p + f.1 p / p.1 + partialRho f.1 p - partialZ f.2 p,
   fun p ↦ 2 * partialZ h p * f.1 p + partialZ f.1 p + partialRho f.2 p)

theorem nonlocalOp_def (h : ℝ × ℝ → ℝ) (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) :
    nonlocalOp h f =
      (fun p ↦ 2 * partialRho h p * f.1 p + f.1 p / p.1 + partialRho f.1 p - partialZ f.2 p,
       fun p ↦ 2 * partialZ h p * f.1 p + partialZ f.1 p + partialRho f.2 p) := rfl

@[simp, grind =] theorem nonlocalOp_fst (h : ℝ × ℝ → ℝ) (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ))
    (p : ℝ × ℝ) :
    (nonlocalOp h f).1 p =
      2 * partialRho h p * f.1 p + f.1 p / p.1 + partialRho f.1 p - partialZ f.2 p := rfl
@[simp, grind =] theorem nonlocalOp_snd (h : ℝ × ℝ → ℝ) (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ))
    (p : ℝ × ℝ) :
    (nonlocalOp h f).2 p =
      2 * partialZ h p * f.1 p + partialZ f.1 p + partialRho f.2 p := rfl

/-- Solution predicate for the nonlocal conservation-law system (Eqs. (5)–(6)) on `Ω`. -/
def IsNonlocalSolOn (h : ℝ × ℝ → ℝ) (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ))
    (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, (nonlocalOp h f).1 p = 0 ∧ (nonlocalOp h f).2 p = 0

theorem isNonlocalSolOn_def (h : ℝ × ℝ → ℝ) (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ))
    (Ω : Set (ℝ × ℝ)) :
    IsNonlocalSolOn h f Ω ↔
      ∀ p ∈ Ω, (nonlocalOp h f).1 p = 0 ∧ (nonlocalOp h f).2 p = 0 := Iff.rfl
@[simp, grind =] theorem isNonlocalSolOn_iff (h : ℝ × ℝ → ℝ) (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ))
    (Ω : Set (ℝ × ℝ)) :
    IsNonlocalSolOn h f Ω ↔
      ∀ p ∈ Ω, (nonlocalOp h f).1 p = 0 ∧ (nonlocalOp h f).2 p = 0 := Iff.rfl

/-- Monotonicity of `IsNonlocalSolOn` under subset inclusion. -/
theorem IsNonlocalSolOn.mono {h : ℝ × ℝ → ℝ} {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    {Ω₁ Ω₂ : Set (ℝ × ℝ)} (hsol : IsNonlocalSolOn h f Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsNonlocalSolOn h f Ω₁ :=
  fun p hp ↦ hsol p (hsub hp)

/-- **Divergence-cancellation identity (Eqs. (5)–(6) ⇒ Eq. (3))**: for $C^2$ fields `h`, `f.1`,
`f.2` at `p ∈ meridionalHalfPlane`, the cross-derivative `∂_r(L(h) f)_1 + ∂_z(L(h) f)_2` equals
`fokkerPlanckOp h f.1 p`. -/
theorem fokkerPlanckOp_eq_of_nonlocalOp {h : ℝ × ℝ → ℝ} {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) (hh : ContDiffAt ℝ 2 h p)
    (hf1 : ContDiffAt ℝ 2 f.1 p) (hf2 : ContDiffAt ℝ 2 f.2 p) :
    fokkerPlanckOp h f.1 p = partialRho (nonlocalOp h f).1 p + partialZ (nonlocalOp h f).2 p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hf1_diff := hf1.differentiableAt (by norm_num)
  have h1_diff : DifferentiableAt ℝ
      (fun q ↦ 2 * partialRho h q * f.1 q + f.1 q / q.1 + partialRho f.1 q) p :=
    ((((differentiableAt_const 2).fun_mul (differentiableAt_partialRho hh)).fun_mul
      hf1_diff).fun_add (diff_div hf1_diff (differentiableAt_fst (𝕜 := ℝ)) hp1.ne')).fun_add
      (differentiableAt_partialRho hf1)
  have h2_diff : DifferentiableAt ℝ (fun q ↦ 2 * partialZ h q * f.1 q + partialZ f.1 q) p :=
    (((differentiableAt_const 2).fun_mul (differentiableAt_partialZ hh)).fun_mul hf1_diff).fun_add
      (differentiableAt_partialZ hf1)
  have hL1 : partialRho (nonlocalOp h f).1 p =
      partialRho (fun q ↦ partialRho f.1 q + 2 * partialRho h q * f.1 q + f.1 q / q.1) p -
        partialRho (partialZ f.2) p := by
    rw [show (nonlocalOp h f).1 = fun q ↦
        (2 * partialRho h q * f.1 q + f.1 q / q.1 + partialRho f.1 q) - partialZ f.2 q from rfl,
      partialRho_sub h1_diff (differentiableAt_partialZ hf2),
      show (fun q ↦ 2 * partialRho h q * f.1 q + f.1 q / q.1 + partialRho f.1 q) =
        fun q ↦ partialRho f.1 q + 2 * partialRho h q * f.1 q + f.1 q / q.1 by ext q; ring]
  have hL2 : partialZ (nonlocalOp h f).2 p =
      partialZ (fun q ↦ partialZ f.1 q + 2 * partialZ h q * f.1 q) p +
        partialZ (partialRho f.2) p := by
    rw [show (nonlocalOp h f).2 = fun q ↦
        (2 * partialZ h q * f.1 q + partialZ f.1 q) + partialRho f.2 q from rfl,
      partialZ_fun_add h2_diff (differentiableAt_partialRho hf2),
      show (fun q ↦ 2 * partialZ h q * f.1 q + partialZ f.1 q) =
        fun q ↦ partialZ f.1 q + 2 * partialZ h q * f.1 q by ext q; ring]
  rw [fokkerPlanckOp_def, hL1, hL2, partialRho_partialZ_comm hf2]; ring

/-- Any $C^2$ solution `(P, Q)` to the nonlocal system (Eqs. (5)–(6)) on an open subdomain
`Ω ⊆ meridionalHalfPlane` yields a Fokker–Planck solution `P` (Eq. (3)). -/
theorem isFokkerPlanckSolOn_of_isNonlocalSolOn {h : ℝ × ℝ → ℝ}
    {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane) (hh : ContDiffOn ℝ 2 h Ω)
    (hf1 : ContDiffOn ℝ 2 f.1 Ω) (hf2 : ContDiffOn ℝ 2 f.2 Ω)
    (hsol : IsNonlocalSolOn h f Ω) :
    IsFokkerPlanckSolOn h f.1 Ω := fun p hp ↦ by
  rw [fokkerPlanckOp_eq_of_nonlocalOp (hΩsub hp) (hh.contDiffAt (hΩ.mem_nhds hp))
    (hf1.contDiffAt (hΩ.mem_nhds hp)) (hf2.contDiffAt (hΩ.mem_nhds hp)),
    partialRho_congr_open hΩ (fun q hq ↦ (hsol q hq).1) hp,
    partialZ_congr_open hΩ (fun q hq ↦ (hsol q hq).2) hp]
  simp

/-- Any $C^2$ solution `(P, Q)` to the nonlocal system (Eqs. (5)–(6)) on an open subdomain
`Ω ⊆ meridionalHalfPlane` produces a Schrödinger solution `Y = P e^h` (Eq. (1)) with potential
`u = fokkerPlanckPotential h`. -/
theorem isSchrodingerSolOn_of_isNonlocalSolOn {u h : ℝ × ℝ → ℝ}
    {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane) (hh : ContDiffOn ℝ 2 h Ω)
    (hf1 : ContDiffOn ℝ 2 f.1 Ω) (hf2 : ContDiffOn ℝ 2 f.2 Ω)
    (hu : ∀ p ∈ Ω, u p = fokkerPlanckPotential h p)
    (hsol : IsNonlocalSolOn h f Ω) :
    IsSchrodingerSolOn u (fun q ↦ f.1 q * Real.exp (h q)) Ω :=
  (isSchrodingerSolOn_mul_exp_iff hΩ hΩsub hf1 hh hu).mpr
    (isFokkerPlanckSolOn_of_isNonlocalSolOn hΩ hΩsub hh hf1 hf2 hsol)

/-- **Local existence of the nonlocal variable `Q` on open rectangles**: if `I, J ⊆ ℝ` are open
and convex with `I ×ˢ J ⊆ meridionalHalfPlane` and `P` is a $C^2$ Fokker–Planck solution on
`I ×ˢ J` for $C^2$ weight `h`, then there exists a $C^2$ nonlocal conjugate `Q` such that `(P, Q)`
solves Eqs. (5)–(6) on `I ×ˢ J`. -/
theorem exists_nonlocal_of_isFokkerPlanckSolOn {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hsub : I ×ˢ J ⊆ meridionalHalfPlane) {h P : ℝ × ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (I ×ˢ J)) (hP : ContDiffOn ℝ 2 P (I ×ˢ J))
    (hsol : IsFokkerPlanckSolOn h P (I ×ˢ J)) :
    ∃ Q : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Q (I ×ˢ J) ∧ IsNonlocalSolOn h (P, Q) (I ×ˢ J) := by
  by_cases hne : (I ×ˢ J).Nonempty
  · obtain ⟨⟨r₀, z₀⟩, hr₀, hz₀⟩ := hne
    have hIJ : IsOpen (I ×ˢ J) := hI.prod hJ
    let A : ℝ × ℝ → ℝ := fun q ↦ -(partialZ P q + 2 * partialZ h q * P q)
    let B : ℝ × ℝ → ℝ := fun q ↦ partialRho P q + 2 * partialRho h q * P q + P q / q.1
    have hP1 : ContDiffOn ℝ (1 : ℕ∞) P (I ×ˢ J) := hP.of_le (by norm_num)
    have hA : ContDiffOn ℝ (1 : ℕ∞) A (I ×ˢ J) :=
      ((partialZ_contDiffOn hIJ hP (by norm_num)).add
        ((contDiffOn_const.mul (partialZ_contDiffOn hIJ hh (by norm_num))).mul hP1)).neg
    have hB : ContDiffOn ℝ (1 : ℕ∞) B (I ×ˢ J) :=
      ((partialRho_contDiffOn hIJ hP (by norm_num)).add
        ((contDiffOn_const.mul (partialRho_contDiffOn hIJ hh (by norm_num))).mul hP1)).add
        (hP1.div contDiffOn_fst fun q hq ↦ ((mem_meridionalHalfPlane_iff q).mp (hsub hq)).ne')
    have hclosed : ∀ p ∈ I ×ˢ J, partialSnd A p = partialFst B p := fun p hp ↦ by
      rw [← partialZ_eq_partialSnd, ← partialRho_eq_partialFst]
      have hfp := hsol p hp
      rw [fokkerPlanckOp_def] at hfp
      dsimp only [A, B]; rw [partialZ_neg]; linarith
    obtain ⟨Q, hQ_cd, _, hQ_fst, hQ_snd⟩ :=
      exists_potential_of_closed_rect (n := 1) le_rfl hI hIc hJ hJc hr₀ hz₀ (c₀ := 0)
        hA hB hclosed
    refine ⟨Q, hQ_cd.of_le (by norm_num), fun p hp ↦ ?_⟩
    have hQr : partialRho Q p = A p := by rw [partialRho_eq_partialFst]; exact hQ_fst p hp
    have hQz : partialZ Q p = B p := by rw [partialZ_eq_partialSnd]; exact hQ_snd p hp
    rw [nonlocalOp_fst, nonlocalOp_snd, hQr, hQz]
    dsimp only [A, B]; exact ⟨by ring, by ring⟩
  · refine ⟨fun _ ↦ 0, contDiffOn_const, fun p hp ↦ absurd ⟨p, hp⟩ hne⟩

/-! ### 5. First-order Darboux operator, intertwining relation, and auxiliary `V` -/

/-- General first-order matrix Darboux operator $\hat{L}_D$ acting on `(f₁, f₂)` (Section 2):
entry `(i, j)` acts by $g_{ij} - a_{ij}\partial_r - b_{ij}\partial_z$. -/
def firstOrderDarbouxOp
    (g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 : ℝ × ℝ → ℝ)
    (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  (fun p ↦ (g11 p * f.1 p - a11 p * partialRho f.1 p - b11 p * partialZ f.1 p) +
      (g12 p * f.2 p - a12 p * partialRho f.2 p - b12 p * partialZ f.2 p),
   fun p ↦ (g21 p * f.1 p - a21 p * partialRho f.1 p - b21 p * partialZ f.1 p) +
      (g22 p * f.2 p - a22 p * partialRho f.2 p - b22 p * partialZ f.2 p))

theorem firstOrderDarbouxOp_def
    (g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 : ℝ × ℝ → ℝ)
    (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) :
    firstOrderDarbouxOp g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 f =
      (fun p ↦ (g11 p * f.1 p - a11 p * partialRho f.1 p - b11 p * partialZ f.1 p) +
          (g12 p * f.2 p - a12 p * partialRho f.2 p - b12 p * partialZ f.2 p),
       fun p ↦ (g21 p * f.1 p - a21 p * partialRho f.1 p - b21 p * partialZ f.1 p) +
          (g22 p * f.2 p - a22 p * partialRho f.2 p - b22 p * partialZ f.2 p)) := rfl

@[simp, grind =] theorem firstOrderDarbouxOp_fst
    (g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 : ℝ × ℝ → ℝ)
    (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) :
    (firstOrderDarbouxOp g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 f).1 p =
      (g11 p * f.1 p - a11 p * partialRho f.1 p - b11 p * partialZ f.1 p) +
        (g12 p * f.2 p - a12 p * partialRho f.2 p - b12 p * partialZ f.2 p) := rfl
@[simp, grind =] theorem firstOrderDarbouxOp_snd
    (g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 : ℝ × ℝ → ℝ)
    (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) :
    (firstOrderDarbouxOp g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 f).2 p =
      (g21 p * f.1 p - a21 p * partialRho f.1 p - b21 p * partialZ f.1 p) +
        (g22 p * f.2 p - a22 p * partialRho f.2 p - b22 p * partialZ f.2 p) := rfl

/-- Any `firstOrderDarbouxOp` maps pairs vanishing on an open set `Ω` to zero on `Ω`. -/
theorem firstOrderDarbouxOp_eq_zero_of_eqOn_zero
    (g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 : ℝ × ℝ → ℝ)
    {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hf1 : ∀ p ∈ Ω, f.1 p = 0) (hf2 : ∀ p ∈ Ω, f.2 p = 0) :
    ∀ p ∈ Ω,
      (firstOrderDarbouxOp g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 f).1 p = 0 ∧
      (firstOrderDarbouxOp g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 f).2 p = 0 := by
  intro p hp
  have hr1 : partialRho f.1 p = 0 := by rw [partialRho_congr_open hΩ hf1 hp, partialRho_const]
  have hz1 : partialZ f.1 p = 0 := by rw [partialZ_congr_open hΩ hf1 hp, partialZ_const]
  have hr2 : partialRho f.2 p = 0 := by rw [partialRho_congr_open hΩ hf2 hp, partialRho_const]
  have hz2 : partialZ f.2 p = 0 := by rw [partialZ_congr_open hΩ hf2 hp, partialZ_const]
  rw [firstOrderDarbouxOp_fst, firstOrderDarbouxOp_snd, hf1 p hp, hf2 p hp, hr1, hz1, hr2, hz2]
  exact ⟨by ring, by ring⟩

private theorem isNonlocalSolOn_of_intertwining {h s : ℝ × ℝ → ℝ}
    {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {Ω : Set (ℝ × ℝ)}
    {LD : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hf : IsNonlocalSolOn h f Ω)
    (hLD_zero : ∀ g : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ),
      (∀ p ∈ Ω, g.1 p = 0 ∧ g.2 p = 0) → ∀ p ∈ Ω, (LD g).1 p = 0 ∧ (LD g).2 p = 0)
    (hinter : ∀ p ∈ Ω,
      (nonlocalOp (fun q ↦ h q + s q) (LD f)).1 p = (LD (nonlocalOp h f)).1 p ∧
      (nonlocalOp (fun q ↦ h q + s q) (LD f)).2 p = (LD (nonlocalOp h f)).2 p) :
    IsNonlocalSolOn (fun q ↦ h q + s q) (LD f) Ω := fun p hp ↦ by
  have hzero := hLD_zero (nonlocalOp h f) hf p hp
  exact ⟨(hinter p hp).1.trans hzero.1, (hinter p hp).2.trans hzero.2⟩

/-- **Intertwining invariance (Eq. (7))**: on an open domain `Ω`, if `f` solves
`IsNonlocalSolOn h f Ω` and the first-order matrix Darboux operator `LD = firstOrderDarbouxOp ...`
satisfies the intertwining relation `L(h + s)(LD f) = LD(L(h) f)` on `Ω`, then `LD f` solves
`IsNonlocalSolOn (fun q ↦ h q + s q) (LD f) Ω`. -/
theorem isNonlocalSolOn_firstOrderDarbouxOp_of_intertwining
    (g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 : ℝ × ℝ → ℝ)
    {h s : ℝ × ℝ → ℝ} {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : IsNonlocalSolOn h f Ω)
    (hinter : ∀ p ∈ Ω,
      (nonlocalOp (fun q ↦ h q + s q)
        (firstOrderDarbouxOp g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 f)).1 p =
        (firstOrderDarbouxOp g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22
          (nonlocalOp h f)).1 p ∧
      (nonlocalOp (fun q ↦ h q + s q)
        (firstOrderDarbouxOp g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 f)).2 p =
        (firstOrderDarbouxOp g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22
          (nonlocalOp h f)).2 p) :
    IsNonlocalSolOn (fun q ↦ h q + s q)
      (firstOrderDarbouxOp g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 f) Ω :=
  isNonlocalSolOn_of_intertwining hf
    (fun _ hg ↦ firstOrderDarbouxOp_eq_zero_of_eqOn_zero
      g11 g12 g21 g22 a11 a12 a21 a22 b11 b12 b21 b22 hΩ
      (fun q hq ↦ (hg q hq).1) (fun q hq ↦ (hg q hq).2))
    hinter

/-- Auxiliary function `V(r, z) = s(r, z) + 2 h(r, z) + ln r` from Eq. (8). -/
def darbouxAuxV (h s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := s p + 2 * h p + Real.log p.1

theorem darbouxAuxV_def (h s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    darbouxAuxV h s p = s p + 2 * h p + Real.log p.1 := rfl

/-! ### 6. Non-vacuity sanity check -/

/-- Seed log-weight $h_0(r, z) = -\ln r + \frac{1}{2} \ln(r^2 + z^2)$ corresponding to the
trivial potential $u = 0$. -/
def zeroPotentialLogWeight (p : ℝ × ℝ) : ℝ :=
  -Real.log p.1 + (1 / 2 : ℝ) * Real.log (p.1 ^ 2 + p.2 ^ 2)

theorem zeroPotentialLogWeight_def (p : ℝ × ℝ) :
    zeroPotentialLogWeight p =
      -Real.log p.1 + (1 / 2 : ℝ) * Real.log (p.1 ^ 2 + p.2 ^ 2) := rfl

private lemma partialRho_sum_sq (p : ℝ × ℝ) :
    partialRho (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p = 2 * p.1 := by
  rw [partialRho_fun_add ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2)
      ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2),
    partialRho_pow 2 (differentiableAt_fst (𝕜 := ℝ)), partialRho_fst,
    partialRho_pow 2 (differentiableAt_snd (𝕜 := ℝ)), partialRho_snd]; ring

private lemma partialZ_sum_sq (p : ℝ × ℝ) :
    partialZ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p = 2 * p.2 := by
  rw [partialZ_fun_add ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2)
      ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2),
    partialZ_pow 2 (differentiableAt_fst (𝕜 := ℝ)), partialZ_fst,
    partialZ_pow 2 (differentiableAt_snd (𝕜 := ℝ)), partialZ_snd]; ring

private lemma diff_zeroPotentialLogWeight_terms {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ -Real.log q.1) p ∧
    DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * Real.log (q.1 ^ 2 + q.2 ^ 2)) p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr2 : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have hsum_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  exact ⟨((differentiableAt_fst (𝕜 := ℝ)).log hp1.ne').fun_neg,
    (differentiableAt_const _).fun_mul (hsum_diff.log hr2)⟩

private lemma partialRho_zeroPotentialLogWeight {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho zeroPotentialLogWeight p = -1 / p.1 + p.1 / (p.1 ^ 2 + p.2 ^ 2) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr2 : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have hsum_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  obtain ⟨hlog1, hlog2⟩ := diff_zeroPotentialLogWeight_terms hp
  rw [show zeroPotentialLogWeight = fun q ↦
      -Real.log q.1 + (1 / 2 : ℝ) * Real.log (q.1 ^ 2 + q.2 ^ 2) from rfl,
    partialRho_fun_add hlog1 hlog2, partialRho_neg,
    partialRho_log (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialRho_fst,
    partialRho_const_mul, partialRho_log hsum_diff hr2, partialRho_sum_sq]
  field_simp [hp1.ne', hr2]

private lemma partialZ_zeroPotentialLogWeight {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ zeroPotentialLogWeight p = p.2 / (p.1 ^ 2 + p.2 ^ 2) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr2 : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have hsum_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  obtain ⟨hlog1, hlog2⟩ := diff_zeroPotentialLogWeight_terms hp
  rw [show zeroPotentialLogWeight = fun q ↦
      -Real.log q.1 + (1 / 2 : ℝ) * Real.log (q.1 ^ 2 + q.2 ^ 2) from rfl,
    partialZ_fun_add hlog1 hlog2, partialZ_neg,
    partialZ_log (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialZ_fst,
    partialZ_const_mul, partialZ_log hsum_diff hr2, partialZ_sum_sq]
  field_simp [hr2]; ring

/-- Non-vacuity witness for Eq. (4): `fokkerPlanckPotential zeroPotentialLogWeight p = 0` on
`meridionalHalfPlane`. -/
theorem fokkerPlanckPotential_zeroPotentialLogWeight {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    fokkerPlanckPotential zeroPotentialLogWeight p = 0 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr2 : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have hr_ev : partialRho zeroPotentialLogWeight =ᶠ[𝓝 p]
      fun q ↦ -1 / q.1 + q.1 / (q.1 ^ 2 + q.2 ^ 2) :=
    Filter.eventually_of_mem (isOpen_meridionalHalfPlane.mem_nhds hp)
      fun _ hq ↦ partialRho_zeroPotentialLogWeight hq
  have hz_ev : partialZ zeroPotentialLogWeight =ᶠ[𝓝 p]
      fun q ↦ q.2 / (q.1 ^ 2 + q.2 ^ 2) :=
    Filter.eventually_of_mem (isOpen_meridionalHalfPlane.mem_nhds hp)
      fun _ hq ↦ partialZ_zeroPotentialLogWeight hq
  have hsum_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  have hrr_p : partialRho (partialRho zeroPotentialLogWeight) p =
      1 / p.1 ^ 2 + (p.2 ^ 2 - p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
    rw [partialRho_congr_nhds hr_ev,
      partialRho_fun_add
        (diff_div (differentiableAt_const (-1 : ℝ)) (differentiableAt_fst (𝕜 := ℝ)) hp1.ne')
        (diff_div (differentiableAt_fst (𝕜 := ℝ)) hsum_diff hr2),
      partialRho_div (differentiableAt_const (-1 : ℝ)) (differentiableAt_fst (𝕜 := ℝ)) hp1.ne',
      partialRho_const, partialRho_fst,
      partialRho_div (differentiableAt_fst (𝕜 := ℝ)) hsum_diff hr2, partialRho_fst,
      partialRho_sum_sq]
    field_simp [hp1.ne', hr2]; ring
  have hzz_p : partialZ (partialZ zeroPotentialLogWeight) p =
      (p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
    rw [partialZ_congr_nhds hz_ev,
      partialZ_div (differentiableAt_snd (𝕜 := ℝ)) hsum_diff hr2, partialZ_snd, partialZ_sum_sq]
    field_simp [hr2]; ring
  rw [fokkerPlanckPotential_def, hrr_p, hzz_p,
    partialRho_zeroPotentialLogWeight hp, partialZ_zeroPotentialLogWeight hp]
  field_simp [hp1.ne', hr2]; ring

/-- Non-vacuity witness for Eq. (2) at $u = 0$: multiplying `P(r, z) = z r / √(r² + z²)` by
`exp (zeroPotentialLogWeight (r, z))` recovers $Y(r, z) = z$ on `meridionalHalfPlane`. -/
theorem mul_exp_zeroPotentialLogWeight_eq {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    (p.2 * p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * Real.exp (zeroPotentialLogWeight p) = p.2 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : Real.exp ((1 / 2 : ℝ) * Real.log (p.1 ^ 2 + p.2 ^ 2)) =
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have hmul : (2 : ℕ) * ((1 / 2 : ℝ) * Real.log (p.1 ^ 2 + p.2 ^ 2)) =
        Real.log (p.1 ^ 2 + p.2 ^ 2) := by ring
    rw [hmul, Real.exp_log (by positivity)]
  rw [zeroPotentialLogWeight_def, Real.exp_add, Real.exp_neg, Real.exp_log hp1, hsqrt]
  field_simp [hp1.ne', hR.ne']

/-- Non-vacuity witness for Eqs. (5)–(6): `P(r, z) = z r / √(r² + z²)`,
`Q(r, z) = -r² / √(r² + z²)` satisfies
`IsNonlocalSolOn zeroPotentialLogWeight (P, Q) meridionalHalfPlane`. -/
theorem isNonlocalSolOn_meridional_witness :
    IsNonlocalSolOn zeroPotentialLogWeight
      (fun q ↦ q.2 * q.1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2),
       fun q ↦ -q.1 ^ 2 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2))
      meridionalHalfPlane := by
  intro p hp
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr2 : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  set R : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hsum_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  have hR_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) p :=
    (Real.contDiffAt_sqrt hr2).differentiableAt one_ne_zero |>.comp p hsum_diff
  have hRr : partialRho (fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) p = p.1 / R := by
    rw [partialRho_sqrt hsum_diff hr2, partialRho_sum_sq]; dsimp only [R]; field_simp [hR.ne']
  have hRz : partialZ (fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) p = p.2 / R := by
    rw [partialZ_sqrt hsum_diff hr2, partialZ_sum_sq]; dsimp only [R]; field_simp [hR.ne']
  have hPr : partialRho (fun q : ℝ × ℝ ↦ q.2 * q.1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) p =
      p.2 ^ 3 / (R * (p.1 ^ 2 + p.2 ^ 2)) := by
    rw [partialRho_div ((differentiableAt_snd (𝕜 := ℝ)).fun_mul (differentiableAt_fst (𝕜 := ℝ)))
        hR_diff hR.ne',
      partialRho_mul (differentiableAt_snd (𝕜 := ℝ)) (differentiableAt_fst (𝕜 := ℝ)),
      partialRho_snd, partialRho_fst, hRr]
    dsimp only [R]; field_simp [hR.ne', hr2]; rw [Real.sq_sqrt (by positivity)]; ring
  have hPz : partialZ (fun q : ℝ × ℝ ↦ q.2 * q.1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) p =
      p.1 ^ 3 / (R * (p.1 ^ 2 + p.2 ^ 2)) := by
    rw [partialZ_div ((differentiableAt_snd (𝕜 := ℝ)).fun_mul (differentiableAt_fst (𝕜 := ℝ)))
        hR_diff hR.ne',
      partialZ_mul (differentiableAt_snd (𝕜 := ℝ)) (differentiableAt_fst (𝕜 := ℝ)),
      partialZ_snd, partialZ_fst, hRz]
    dsimp only [R]; field_simp [hR.ne', hr2]; rw [Real.sq_sqrt (by positivity)]; ring
  have hQr : partialRho (fun q : ℝ × ℝ ↦ -q.1 ^ 2 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) p =
      -(p.1 ^ 3 + 2 * p.1 * p.2 ^ 2) / (R * (p.1 ^ 2 + p.2 ^ 2)) := by
    rw [partialRho_div ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2).fun_neg hR_diff hR.ne',
      partialRho_neg, partialRho_pow 2 (differentiableAt_fst (𝕜 := ℝ)), partialRho_fst, hRr]
    dsimp only [R]; field_simp [hR.ne', hr2]; rw [Real.sq_sqrt (by positivity)]; ring
  have hQz : partialZ (fun q : ℝ × ℝ ↦ -q.1 ^ 2 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) p =
      p.2 * p.1 ^ 2 / (R * (p.1 ^ 2 + p.2 ^ 2)) := by
    rw [partialZ_div ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2).fun_neg hR_diff hR.ne',
      partialZ_neg, partialZ_pow 2 (differentiableAt_fst (𝕜 := ℝ)), partialZ_fst, hRz]
    dsimp only [R]; field_simp [hR.ne', hr2]; rw [Real.sq_sqrt (by positivity)]; ring
  rw [nonlocalOp_fst, nonlocalOp_snd, partialRho_zeroPotentialLogWeight hp,
    partialZ_zeroPotentialLogWeight hp, hPr, hPz, hQr, hQz]
  dsimp only [R]
  constructor <;> · field_simp [hp1.ne', hR.ne', hr2]; ring

/-- End-to-end consistency check: `(r, z) ↦ z` solves Eq. (1) with potential `u = 0` on
`meridionalHalfPlane`. -/
theorem isSchrodingerSolOn_snd_zero :
    IsSchrodingerSolOn (fun _ ↦ 0) (fun q ↦ q.2) meridionalHalfPlane := fun p hp ↦ by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  rw [schrodingerOp_def, axisymmetricLaplacian_def,
    show (fun q : ℝ × ℝ ↦ q.2) = Prod.snd from rfl,
    show partialRho Prod.snd = fun _ ↦ 0 from funext partialRho_snd,
    show partialZ Prod.snd = fun _ ↦ 1 from funext partialZ_snd,
    partialRho_const, partialZ_const]
  field_simp [hp1.ne']; ring

end Papers.arxiv_2101_10654
