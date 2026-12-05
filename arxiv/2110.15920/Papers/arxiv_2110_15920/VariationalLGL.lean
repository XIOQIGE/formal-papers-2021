module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Waruszewski, Jeremy E. Kozdon, Lucas
   C. Wilcox, Thomas H. Gibson, Francis X. Giraldo, "Entropy Stable Discontinuous Galerkin
   Methods for Balance Laws in Non-Conservative Form: Applications to the Euler Equations with
   Gravity", arXiv:2110.15920, https://arxiv.org/abs/2110.15920, DOI:
   https://doi.org/10.1016/j.jcp.2022.111507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.FluctuationDG
public import Papers.arxiv_2110_15920.CurvilinearMetrics

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Fluctuation DG Variational Pullback and Collocated LGL Reduction (`arXiv:2110.15920v2`)

Strong-to-fluctuation DG variational equivalence on general physical elements, nonlinear
curvilinear reference-element pullback, Nanson surface flux contraction, and collocated
Legendre–Gauss–Lobatto spectral-element operator reduction from Sections 4.1 and 4.4 of
Waruszewski et al. (`arXiv:2110.15920v2`, `blesdg.tex`, ll. 628–661, 1108–1372).

## Main declarations

- `Papers.arxiv_2110_15920`: `elemBoundaryFluctFlux`, `elemStrongDGVarLHS`, `elemFluctDGVarLHS`,
  `elemDGVarRHS`, `elemStrongDGVarLHS_eq_elemFluctDGVarLHS_of_ae`,
  `elemStrongDGVarLHS_eq_elemFluctDGVarLHS`, `elemStrongDGVar_iff_elemFluctDGVar`,
  `boxBoundaryFluctFlux`, `boxStrongDGVarLHS`, `boxFluctDGVarLHS`, `boxDGVarRHS`,
  `boxStrongDGVarLHS_eq_boxFluctDGVarLHS`, `boxStrongDGVar_iff_boxFluctDGVar`,
  `integral_curvilinear_pullback`, `coordJacobian_det_mul_fderiv_coord_eq_sum_geomMetric`,
  `ref_var_form_volume_eq`, `integral_affine_pullback`, `det_mul_fderiv_coord_eq_sum_geomMetric`,
  `nanson_surface_flux_contraction`, `witness_curvilinear_ref_var_form_shearTwist`,
  `volumeMassMatrix_one`, `quadProj_one`, `volumeIntDiff_one`, `faceExtrapolate_one`,
  `combinedVandermonde_transpose_mul_skewHybridSBP_one`,
  `combinedVandermonde_transpose_mulVec_fluctHadamardDirTerm_lgl`,
  `combinedVandermonde_transpose_mulVec_fluctVolumeTerm_lgl`,
  `combinedVandermonde_transpose_mulVec_fluctVolumeTerm_lgl_op`, `fluctDGRHS_lgl_eq`,
  `witness_quadLGL1_nonInjective_reduction`.

## Source correspondence (`blesdg.tex`, ll. 628–661, 1108–1372)

- Eq. (20) (Sec. 4.1, l. 638) and Eqs. (51)–(53) (Sec. 4.4, ll. 1112–1246): `elemStrongDGVarLHS`,
  `elemFluctDGVarLHS`, `elemStrongDGVar_iff_elemFluctDGVar`, `integral_curvilinear_pullback`,
  `ref_var_form_volume_eq`, `nanson_surface_flux_contraction`,
  `witness_curvilinear_ref_var_form_shearTwist`.
- Remark 1 and Eq. (54) (Sec. 4.4, ll. 1248–1372): `volumeMassMatrix_one`,
  `quadProj_one`, `volumeIntDiff_one`, `faceExtrapolate_one`,
  `combinedVandermonde_transpose_mulVec_fluctVolumeTerm_lgl_op`, `fluctDGRHS_lgl_eq`,
  `witness_quadLGL1_nonInjective_reduction`.

## Formalization notes

Uses the cofactor metric tensor `geomMetric` from `CurvilinearMetrics`.
-/

@[expose] public section

namespace Papers.arxiv_2110_15920

open MeasureTheory Set Filter Topology NumericalAnalysis.SummationByParts
open scoped Matrix

noncomputable section

/-! ### 1. Variational Forms and Nonlinear Curvilinear Reference-Element Pullback -/

section VariationalForms

section ElemDefs

variable {d nc nd : ℕ}
  (A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ)
  (h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ)
  (𝒟 : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
  (g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ) (p : (Fin d → ℝ) → Fin nc → ℝ)
  (𝒟star : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
  (q qMinus qPlus : (Fin d → ℝ) → ℝ → Fin nc → ℝ)
  (xMinus xPlus nOut : (Fin d → ℝ) → Fin d → ℝ)
  (K : Set (Fin d → ℝ)) (μSurf : Measure (Fin d → ℝ)) (t : ℝ)

/-- Outward boundary flux pairing integral over `frontier K` (`∂K`) with surface measure `μSurf`
and outward unit normal field `nOut`. -/
def elemBoundaryFluctFlux : ℝ :=
  ∑ j : Fin d, ∫ x in frontier K,
    (p x ⬝ᵥ 𝒟star j (qMinus x t) (xMinus x) (qPlus x t) (xPlus x)) * nOut x j ∂μSurf

theorem elemBoundaryFluctFlux_def : elemBoundaryFluctFlux p 𝒟star qMinus qPlus xMinus xPlus nOut K
    μSurf t = ∑ j : Fin d, ∫ x in frontier K,
      (p x ⬝ᵥ 𝒟star j (qMinus x t) (xMinus x) (qPlus x t) (xPlus x)) * nOut x j ∂μSurf := rfl

/-- Strong-derivative DG variational LHS on an arbitrary physical element `K ⊆ ℝ^d`
(`\label{eq:init_var_form}`, Eq. 35). -/
def elemStrongDGVarLHS : ℝ := (∫ x in K, p x ⬝ᵥ deriv (fun τ ↦ q x τ) t) +
  ∑ j : Fin d, ∫ x in K, p x ⬝ᵥ (A j (q x t) x *ᵥ fderiv ℝ (fun y ↦ h j (q y t) y) x
    (Pi.single j 1))

theorem elemStrongDGVarLHS_def : elemStrongDGVarLHS A h p q K t =
    (∫ x in K, p x ⬝ᵥ deriv (fun τ ↦ q x τ) t) + ∑ j : Fin d, ∫ x in K,
      p x ⬝ᵥ (A j (q x t) x *ᵥ fderiv ℝ (fun y ↦ h j (q y t) y) x (Pi.single j 1)) := rfl

/-- Fluctuation flux-differencing DG variational LHS on an arbitrary physical element `K ⊆ ℝ^d`
(`\label{eq:var_form}`, Eq. 36). -/
def elemFluctDGVarLHS : ℝ := (∫ x in K, p x ⬝ᵥ deriv (fun τ ↦ q x τ) t) +
  ∑ j : Fin d, ∫ x in K, fderiv ℝ (fun y ↦ p x ⬝ᵥ 𝒟 j (q x t) x (q y t) y -
    p y ⬝ᵥ 𝒟 j (q y t) y (q x t) x) x (Pi.single j 1)

theorem elemFluctDGVarLHS_def : elemFluctDGVarLHS 𝒟 p q K t =
    (∫ x in K, p x ⬝ᵥ deriv (fun τ ↦ q x τ) t) + ∑ j : Fin d, ∫ x in K, fderiv ℝ (fun y ↦
      p x ⬝ᵥ 𝒟 j (q x t) x (q y t) y - p y ⬝ᵥ 𝒟 j (q y t) y (q x t) x) x (Pi.single j 1) := rfl

/-- Shared DG variational RHS on `K ⊆ ℝ^d`: volume source pairing minus boundary flux. -/
def elemDGVarRHS : ℝ := (∫ x in K, p x ⬝ᵥ g (q x t) x) -
  elemBoundaryFluctFlux p 𝒟star qMinus qPlus xMinus xPlus nOut K μSurf t

theorem elemDGVarRHS_def : elemDGVarRHS g p 𝒟star q qMinus qPlus xMinus xPlus nOut K μSurf t =
    (∫ x in K, p x ⬝ᵥ g (q x t) x) -
      elemBoundaryFluctFlux p 𝒟star qMinus qPlus xMinus xPlus nOut K μSurf t := rfl

end ElemDefs

section ElemVarEquiv

variable {d nc nd : ℕ} {Ω : Set ((Fin nc → ℝ) × (Fin d → ℝ))}
  {A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
  {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ}
  {𝒜 : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
  {ℋ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ}
  {p : (Fin d → ℝ) → Fin nc → ℝ} {q : (Fin d → ℝ) → ℝ → Fin nc → ℝ}
  {K : Set (Fin d → ℝ)} {t : ℝ}

/-- Equivalence of strong-derivative and fluctuation DG variational left-hand sides on an arbitrary
element `K ⊆ ℝ^d` under a.e. local regularity on `K`. -/
theorem elemStrongDGVarLHS_eq_elemFluctDGVarLHS_of_ae
    (hA : ∀ j : Fin d, IsConsistentFluctMatrix Ω (A j) (𝒜 j))
    (hH : ∀ j : Fin d, IsConsistentFluctFlux Ω (h j) (ℋ j))
    (h_ae : ∀ᵐ x ∂(volume.restrict K), (∀ᶠ y in 𝓝 x, (q y t, y) ∈ Ω) ∧
      (∀ j r s, ContinuousAt (fun y ↦ 𝒜 j (q x t) x (q y t) y r s) x) ∧
      (∀ j r s, ContinuousAt (fun y ↦ 𝒜 j (q y t) y (q x t) x r s) x) ∧
      (∀ j : Fin d, DifferentiableAt ℝ (fun r : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ℋ j (q r.1 t) r.1 (q r.2 t) r.2) (x, x)) ∧ ContinuousAt p x) :
    elemStrongDGVarLHS A h p q K t =
      elemFluctDGVarLHS (fun j ↦ fluctuationFlux (h j) (𝒜 j) (ℋ j)) p q K t := by
  rw [elemStrongDGVarLHS_def, elemFluctDGVarLHS_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
  filter_upwards [h_ae] with x ⟨hxΩ, hc1, hc2, hLH, hp⟩
  exact (fderiv_fluctuationFlux_pairing_coord (q := fun y ↦ q y t) hxΩ (hA j) (hH j) (hc1 j)
    (hc2 j) (hLH j).hasFDerivAt hp).symm

/-- Equivalence of strong-derivative and fluctuation DG variational left-hand sides (Eqs. 35–36)
on any measurable element `K ⊆ ℝ^d`. -/
theorem elemStrongDGVarLHS_eq_elemFluctDGVarLHS (hK : MeasurableSet K)
    (hΩ : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (q y t, y) ∈ Ω)
    (hA : ∀ j : Fin d, IsConsistentFluctMatrix Ω (A j) (𝒜 j))
    (hH : ∀ j : Fin d, IsConsistentFluctFlux Ω (h j) (ℋ j))
    (hc1 : ∀ x ∈ K, ∀ j r s, ContinuousAt (fun y ↦ 𝒜 j (q x t) x (q y t) y r s) x)
    (hc2 : ∀ x ∈ K, ∀ j r s, ContinuousAt (fun y ↦ 𝒜 j (q y t) y (q x t) x r s) x)
    (hLH : ∀ x ∈ K, ∀ j : Fin d, DifferentiableAt ℝ (fun r : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ℋ j (q r.1 t) r.1 (q r.2 t) r.2) (x, x))
    (hp : ∀ x ∈ K, ContinuousAt p x) :
    elemStrongDGVarLHS A h p q K t =
      elemFluctDGVarLHS (fun j ↦ fluctuationFlux (h j) (𝒜 j) (ℋ j)) p q K t :=
  elemStrongDGVarLHS_eq_elemFluctDGVarLHS_of_ae hA hH ((ae_restrict_mem hK).mono fun x hx ↦
    ⟨hΩ x hx, hc1 x hx, hc2 x hx, hLH x hx, hp x hx⟩)

/-- Full equivalence of the strong-derivative (Eq. 35) and fluctuation (Eq. 36) DG variational
equations on any measurable physical element `K ⊆ ℝ^d`. -/
theorem elemStrongDGVar_iff_elemFluctDGVar (hK : MeasurableSet K)
    (hΩ : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (q y t, y) ∈ Ω)
    (hA : ∀ j : Fin d, IsConsistentFluctMatrix Ω (A j) (𝒜 j))
    (hH : ∀ j : Fin d, IsConsistentFluctFlux Ω (h j) (ℋ j))
    (hc1 : ∀ x ∈ K, ∀ j r s, ContinuousAt (fun y ↦ 𝒜 j (q x t) x (q y t) y r s) x)
    (hc2 : ∀ x ∈ K, ∀ j r s, ContinuousAt (fun y ↦ 𝒜 j (q y t) y (q x t) x r s) x)
    (hLH : ∀ x ∈ K, ∀ j : Fin d, DifferentiableAt ℝ (fun r : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ℋ j (q r.1 t) r.1 (q r.2 t) r.2) (x, x))
    (hp : ∀ x ∈ K, ContinuousAt p x)
    {g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {𝒟star : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {qMinus qPlus : (Fin d → ℝ) → ℝ → Fin nc → ℝ}
    {xMinus xPlus nOut : (Fin d → ℝ) → Fin d → ℝ} {μSurf : Measure (Fin d → ℝ)} :
    elemStrongDGVarLHS A h p q K t =
        elemDGVarRHS g p 𝒟star q qMinus qPlus xMinus xPlus nOut K μSurf t ↔
      elemFluctDGVarLHS (fun j ↦ fluctuationFlux (h j) (𝒜 j) (ℋ j)) p q K t =
        elemDGVarRHS g p 𝒟star q qMinus qPlus xMinus xPlus nOut K μSurf t := by
  rw [elemStrongDGVarLHS_eq_elemFluctDGVarLHS hK hΩ hA hH hc1 hc2 hLH hp]

end ElemVarEquiv

section BoxDefs

variable {n nc nd : ℕ}
  (A : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → Matrix (Fin nc) (Fin nd) ℝ)
  (h : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → Fin nd → ℝ)
  (𝒟 : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → (Fin nc → ℝ) →
    (Fin (n + 1) → ℝ) → Fin nc → ℝ)
  (g : (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → Fin nc → ℝ) (p : (Fin (n + 1) → ℝ) → Fin nc → ℝ)
  (𝒟star : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → (Fin nc → ℝ) →
    (Fin (n + 1) → ℝ) → Fin nc → ℝ) (q qMinus qPlus : (Fin (n + 1) → ℝ) → ℝ → Fin nc → ℝ)
  (xMinus xPlus : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (a b : Fin (n + 1) → ℝ) (t : ℝ)

/-- Outward boundary flux pairing integral over the faces of the box `Set.Icc a b`. -/
def boxBoundaryFluctFlux : ℝ := ∑ j : Fin (n + 1),
  ((∫ y in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j), let x := Fin.insertNth j (b j) y
      p x ⬝ᵥ 𝒟star j (qMinus x t) (xMinus x) (qPlus x t) (xPlus x)) -
    ∫ y in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j), let x := Fin.insertNth j (a j) y
      p x ⬝ᵥ 𝒟star j (qMinus x t) (xMinus x) (qPlus x t) (xPlus x))

theorem boxBoundaryFluctFlux_def : boxBoundaryFluctFlux p 𝒟star qMinus qPlus xMinus xPlus a b t =
    ∑ j : Fin (n + 1), ((∫ y in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j),
        let x := Fin.insertNth j (b j) y; p x ⬝ᵥ 𝒟star j (qMinus x t) (xMinus x) (qPlus x t)
          (xPlus x)) -
      ∫ y in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j),
        let x := Fin.insertNth j (a j) y; p x ⬝ᵥ 𝒟star j (qMinus x t) (xMinus x) (qPlus x t)
          (xPlus x)) := rfl

/-- Strong-derivative DG variational LHS specialized to `Set.Icc a b`. -/
def boxStrongDGVarLHS : ℝ := elemStrongDGVarLHS A h p q (Set.Icc a b) t

theorem boxStrongDGVarLHS_def : boxStrongDGVarLHS A h p q a b t = (∫ x in Set.Icc a b,
    p x ⬝ᵥ deriv (fun τ ↦ q x τ) t) + ∑ j : Fin (n + 1), ∫ x in Set.Icc a b,
    p x ⬝ᵥ (A j (q x t) x *ᵥ fderiv ℝ (fun y ↦ h j (q y t) y) x (Pi.single j 1)) := rfl

/-- Fluctuation flux-differencing DG variational LHS specialized to `Set.Icc a b`. -/
def boxFluctDGVarLHS : ℝ := elemFluctDGVarLHS 𝒟 p q (Set.Icc a b) t

theorem boxFluctDGVarLHS_def : boxFluctDGVarLHS 𝒟 p q a b t = (∫ x in Set.Icc a b,
    p x ⬝ᵥ deriv (fun τ ↦ q x τ) t) + ∑ j : Fin (n + 1), ∫ x in Set.Icc a b, fderiv ℝ (fun y ↦
    p x ⬝ᵥ 𝒟 j (q x t) x (q y t) y - p y ⬝ᵥ 𝒟 j (q y t) y (q x t) x) x (Pi.single j 1) := rfl

/-- Shared DG variational RHS specialized to `Set.Icc a b`. -/
def boxDGVarRHS : ℝ := (∫ x in Set.Icc a b, p x ⬝ᵥ g (q x t) x) -
  boxBoundaryFluctFlux p 𝒟star qMinus qPlus xMinus xPlus a b t

theorem boxDGVarRHS_def : boxDGVarRHS g p 𝒟star q qMinus qPlus xMinus xPlus a b t =
    (∫ x in Set.Icc a b, p x ⬝ᵥ g (q x t) x) -
      boxBoundaryFluctFlux p 𝒟star qMinus qPlus xMinus xPlus a b t := rfl

end BoxDefs

section BoxVarEquiv

variable {n nc nd : ℕ} {Ω : Set ((Fin nc → ℝ) × (Fin (n + 1) → ℝ))}
  {A : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
  {h : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → Fin nd → ℝ}
  {𝒜 : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) →
    Matrix (Fin nc) (Fin nd) ℝ}
  {ℋ : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) →
    Fin nd → ℝ}
  {p : (Fin (n + 1) → ℝ) → Fin nc → ℝ} {q : (Fin (n + 1) → ℝ) → ℝ → Fin nc → ℝ}
  {a b : Fin (n + 1) → ℝ} {t : ℝ}
  (hΩ : ∀ x ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i), (q x t, x) ∈ Ω)
  (hA : ∀ j : Fin (n + 1), IsConsistentFluctMatrix Ω (A j) (𝒜 j))
  (hH : ∀ j : Fin (n + 1), IsConsistentFluctFlux Ω (h j) (ℋ j))
  (hc1 : ∀ x ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i), ∀ j r s,
    ContinuousAt (fun y ↦ 𝒜 j (q x t) x (q y t) y r s) x)
  (hc2 : ∀ x ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i), ∀ j r s,
    ContinuousAt (fun y ↦ 𝒜 j (q y t) y (q x t) x r s) x)
  (hLH : ∀ x ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i), ∀ j : Fin (n + 1),
    DifferentiableAt ℝ (fun r : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
      ℋ j (q r.1 t) r.1 (q r.2 t) r.2) (x, x))
  (hp : ∀ x ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i), ContinuousAt p x)

include hΩ hA hH hc1 hc2 hLH hp

/-- Box specialization of `elemStrongDGVarLHS_eq_elemFluctDGVarLHS_of_ae`. -/
theorem boxStrongDGVarLHS_eq_boxFluctDGVarLHS :
    boxStrongDGVarLHS A h p q a b t =
      boxFluctDGVarLHS (fun j ↦ fluctuationFlux (h j) (𝒜 j) (ℋ j)) p q a b t := by
  have hopen : IsOpen (Set.pi Set.univ fun i : Fin (n + 1) ↦ Set.Ioo (a i) (b i)) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have h_ae : (Set.pi Set.univ fun i : Fin (n + 1) ↦ Set.Ioo (a i) (b i)) =ᵐ[volume]
      Set.Icc a b :=
    Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin (n + 1) ↦ (volume : Measure ℝ))
  have hmem : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      x ∈ Set.pi Set.univ fun i : Fin (n + 1) ↦ Set.Ioo (a i) (b i) := by
    rw [Measure.restrict_congr_set h_ae.symm]; exact ae_restrict_mem hopen.measurableSet
  exact elemStrongDGVarLHS_eq_elemFluctDGVarLHS_of_ae hA hH (hmem.mono fun x hx ↦
    ⟨Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ hΩ y hy, hc1 x hx, hc2 x hx,
      hLH x hx, hp x hx⟩)

/-- Box specialization of strong-vs-fluctuation DG variational equivalence. -/
theorem boxStrongDGVar_iff_boxFluctDGVar {g : (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → Fin nc → ℝ}
    {𝒟star : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → (Fin nc → ℝ) →
      (Fin (n + 1) → ℝ) → Fin nc → ℝ} {qMinus qPlus : (Fin (n + 1) → ℝ) → ℝ → Fin nc → ℝ}
    {xMinus xPlus : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} :
    boxStrongDGVarLHS A h p q a b t = boxDGVarRHS g p 𝒟star q qMinus qPlus xMinus xPlus a b t ↔
      boxFluctDGVarLHS (fun j ↦ fluctuationFlux (h j) (𝒜 j) (ℋ j)) p q a b t =
        boxDGVarRHS g p 𝒟star q qMinus qPlus xMinus xPlus a b t := by
  rw [boxStrongDGVarLHS_eq_boxFluctDGVarLHS hΩ hA hH hc1 hc2 hLH hp]

end BoxVarEquiv

private lemma det_mulVecCLM_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (mulVecCLM M).det = M.det := by
  have heq : ((mulVecCLM M : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      Matrix.toLin' M := by ext v i; simp [mulVecCLM_apply]
  rw [ContinuousLinearMap.det, heq, LinearMap.det_toLin']

private lemma fderiv_eq_mulVecCLM_coordJacobian {d : ℕ} {xMap : (Fin d → ℝ) → Fin d → ℝ}
    {ξ : Fin d → ℝ} (hx : DifferentiableAt ℝ xMap ξ) :
    fderiv ℝ xMap ξ = mulVecCLM (coordJacobian xMap ξ) := by
  ext v i; exact (congr_fun (coordJacobian_mulVec_eq_fderiv hx v) i).symm

private lemma coordJacobian_affine {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x₀ ξ : Fin d → ℝ) :
    coordJacobian (fun η ↦ M *ᵥ η + x₀) ξ = M := by
  have hf : fderiv ℝ (fun η ↦ M *ᵥ η + x₀) ξ = mulVecCLM M :=
    ((mulVecCLM M).hasFDerivAt.add_const x₀).fderiv
  have hdiff : DifferentiableAt ℝ (fun η ↦ M *ᵥ η + x₀) ξ :=
    ((mulVecCLM M).hasFDerivAt.add_const x₀).differentiableAt
  ext i k
  have hcol := congr_fun (coordJacobian_mulVec_eq_fderiv hdiff (Pi.single k 1)) i
  rw [hf] at hcol; simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mulVecCLM_apply] using hcol

/-- Curvilinear volume change of variables (Eq. 19a, `blesdg.tex` l. 638): for an injective,
differentiable element transformation `xMap` on `Khat` with positive volume Jacobian
`J^v(ξ) = (coordJacobian xMap ξ).det > 0`, physical integrals pull back with weight `J^v(ξ)`. -/
theorem integral_curvilinear_pullback {d : ℕ} {xMap : (Fin d → ℝ) → Fin d → ℝ}
    {Khat : Set (Fin d → ℝ)} (hK : MeasurableSet Khat)
    (hxDiff : ∀ ξ ∈ Khat, DifferentiableAt ℝ xMap ξ) (hxInj : Set.InjOn xMap Khat)
    (hxPos : ∀ ξ ∈ Khat, 0 < (coordJacobian xMap ξ).det) (u : (Fin d → ℝ) → ℝ) :
    ∫ x in xMap '' Khat, u x = ∫ ξ in Khat, (coordJacobian xMap ξ).det * u (xMap ξ) := by
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hK
    (fun ξ hξ ↦ (hxDiff ξ hξ).hasFDerivAt.hasFDerivWithinAt) hxInj u
  rw [hcov]; refine setIntegral_congr_fun hK fun ξ hξ ↦ ?_
  rw [fderiv_eq_mulVecCLM_coordJacobian (hxDiff ξ hξ), det_mulVecCLM_eq, abs_of_pos (hxPos ξ hξ),
    smul_eq_mul]

/-- Nonlinear curvilinear metric chain rule: for spatially varying `J^v(ξ) = det(∇_ξ xMap(ξ))` and
`G(ξ) = geomMetric (J^v(ξ)) (coordJacobian xMap ξ)⁻¹`,
`J^v(ξ) ∂_{x_j} u(xMap(ξ)) = ∑ k, G_{jk}(ξ) ∂_{ξ_k}(u(xMap(ξ)))`. -/
theorem coordJacobian_det_mul_fderiv_coord_eq_sum_geomMetric {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {xMap : (Fin d → ℝ) → Fin d → ℝ} {ξ : Fin d → ℝ}
    (hx : DifferentiableAt ℝ xMap ξ) (hF : IsUnit (coordJacobian xMap ξ).det)
    {u : (Fin d → ℝ) → E} (hu : DifferentiableAt ℝ u (xMap ξ)) (j : Fin d) :
    (coordJacobian xMap ξ).det • fderiv ℝ u (xMap ξ) (Pi.single j 1) =
      ∑ k : Fin d, geomMetric (coordJacobian xMap ξ).det (coordJacobian xMap ξ)⁻¹ j k •
        fderiv ℝ (fun η ↦ u (xMap η)) ξ (Pi.single k 1) := by
  classical
  set F := coordJacobian xMap ξ
  have hf_comp : fderiv ℝ (fun η ↦ u (xMap η)) ξ = (fderiv ℝ u (xMap ξ)).comp (mulVecCLM F) := by
    rw [← fderiv_eq_mulVecCLM_coordJacobian hx]
    exact (hu.hasFDerivAt.comp ξ hx.hasFDerivAt).fderiv
  have hvec : F *ᵥ (F⁻¹ *ᵥ Pi.single j (1 : ℝ)) = Pi.single j (1 : ℝ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv F hF, Matrix.one_mulVec]
  have hexp : F⁻¹ *ᵥ Pi.single j (1 : ℝ) = ∑ k : Fin d, F⁻¹ k j • Pi.single k (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  calc F.det • fderiv ℝ u (xMap ξ) (Pi.single j 1)
      = F.det • fderiv ℝ u (xMap ξ) (F *ᵥ (F⁻¹ *ᵥ Pi.single j 1)) := by rw [hvec]
    _ = F.det • ∑ k : Fin d, F⁻¹ k j • fderiv ℝ u (xMap ξ) (F *ᵥ Pi.single k 1) := by
          rw [hexp, Matrix.mulVec_sum, map_sum]; simp only [Matrix.mulVec_smul, map_smul]
    _ = ∑ k : Fin d, geomMetric F.det F⁻¹ j k • fderiv ℝ (fun η ↦ u (xMap η)) ξ
          (Pi.single k 1) := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [smul_smul, hf_comp]
          rfl

/-- Curvilinear reference-element variational pullback (`\label{eq:ref_var_form}`, Eq. 37) for any
injective, differentiable coordinate transformation `xMap` on `Khat` with spatially varying
Jacobian `J^v(ξ) = (coordJacobian xMap ξ).det > 0` and metric tensor
`G(ξ) = geomMetric (J^v(ξ)) (coordJacobian xMap ξ)⁻¹`. -/
theorem ref_var_form_volume_eq {d nc : ℕ} {xMap : (Fin d → ℝ) → Fin d → ℝ}
    {Khat : Set (Fin d → ℝ)} (hK : MeasurableSet Khat)
    (hxDiff : ∀ ξ ∈ Khat, DifferentiableAt ℝ xMap ξ) (hxInj : Set.InjOn xMap Khat)
    (hxPos : ∀ ξ ∈ Khat, 0 < (coordJacobian xMap ξ).det)
    (𝒟 : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
    (p : (Fin d → ℝ) → Fin nc → ℝ) (q : (Fin d → ℝ) → ℝ → Fin nc → ℝ)
    (qt : (Fin d → ℝ) → Fin nc → ℝ) (g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ) (t : ℝ)
    (hdL : ∀ j : Fin d, ∀ ξ ∈ Khat, DifferentiableAt ℝ (fun y ↦
      p (xMap ξ) ⬝ᵥ 𝒟 j (q (xMap ξ) t) (xMap ξ) (q y t) y) (xMap ξ))
    (hdR : ∀ j : Fin d, ∀ ξ ∈ Khat, DifferentiableAt ℝ (fun y ↦
      p y ⬝ᵥ 𝒟 j (q y t) y (q (xMap ξ) t) (xMap ξ)) (xMap ξ))
    (hiL : ∀ j k : Fin d, IntegrableOn (fun ξ ↦
      geomMetric (coordJacobian xMap ξ).det (coordJacobian xMap ξ)⁻¹ j k * fderiv ℝ (fun η ↦
        p (xMap ξ) ⬝ᵥ 𝒟 j (q (xMap ξ) t) (xMap ξ) (q (xMap η) t) (xMap η)) ξ (Pi.single k 1))
      Khat)
    (hiR : ∀ j k : Fin d, IntegrableOn (fun ξ ↦
      geomMetric (coordJacobian xMap ξ).det (coordJacobian xMap ξ)⁻¹ j k * fderiv ℝ (fun η ↦
        p (xMap η) ⬝ᵥ 𝒟 j (q (xMap η) t) (xMap η) (q (xMap ξ) t) (xMap ξ)) ξ (Pi.single k 1))
      Khat) :
    let Jv : (Fin d → ℝ) → ℝ := fun ξ ↦ (coordJacobian xMap ξ).det
    let G : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
      fun ξ ↦ geomMetric (Jv ξ) (coordJacobian xMap ξ)⁻¹
    ((∫ x in xMap '' Khat, p x ⬝ᵥ qt x) + ∑ j : Fin d, ∫ x in xMap '' Khat,
        fderiv ℝ (fun y ↦ p x ⬝ᵥ 𝒟 j (q x t) x (q y t) y -
          p y ⬝ᵥ 𝒟 j (q y t) y (q x t) x) x (Pi.single j 1) =
      (∫ ξ in Khat, Jv ξ * (p (xMap ξ) ⬝ᵥ qt (xMap ξ))) + ∑ j : Fin d, ∑ k : Fin d,
        ((∫ ξ in Khat, G ξ j k * fderiv ℝ (fun η ↦ p (xMap ξ) ⬝ᵥ
            𝒟 j (q (xMap ξ) t) (xMap ξ) (q (xMap η) t) (xMap η)) ξ (Pi.single k 1)) -
          (∫ ξ in Khat, G ξ j k * fderiv ℝ (fun η ↦ p (xMap η) ⬝ᵥ
            𝒟 j (q (xMap η) t) (xMap η) (q (xMap ξ) t) (xMap ξ)) ξ (Pi.single k 1)))) ∧
      (∫ x in xMap '' Khat, p x ⬝ᵥ g (q x t) x) =
        ∫ ξ in Khat, Jv ξ * (p (xMap ξ) ⬝ᵥ g (q (xMap ξ) t) (xMap ξ)) := by
  intro Jv G
  refine ⟨?_, integral_curvilinear_pullback hK hxDiff hxInj hxPos fun x ↦ p x ⬝ᵥ g (q x t) x⟩
  rw [integral_curvilinear_pullback hK hxDiff hxInj hxPos fun x ↦ p x ⬝ᵥ qt x]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_curvilinear_pullback hK hxDiff hxInj hxPos]
  have h_eq : Set.EqOn
      (fun ξ ↦ Jv ξ * fderiv ℝ (fun y ↦ p (xMap ξ) ⬝ᵥ 𝒟 j (q (xMap ξ) t) (xMap ξ) (q y t) y -
        p y ⬝ᵥ 𝒟 j (q y t) y (q (xMap ξ) t) (xMap ξ)) (xMap ξ) (Pi.single j 1))
      (fun ξ ↦ ∑ k : Fin d, (G ξ j k * fderiv ℝ (fun η ↦ p (xMap ξ) ⬝ᵥ
          𝒟 j (q (xMap ξ) t) (xMap ξ) (q (xMap η) t) (xMap η)) ξ (Pi.single k 1) -
        G ξ j k * fderiv ℝ (fun η ↦ p (xMap η) ⬝ᵥ
          𝒟 j (q (xMap η) t) (xMap η) (q (xMap ξ) t) (xMap ξ)) ξ (Pi.single k 1))) Khat := by
    intro ξ hξ; dsimp only [Jv, G]
    have hunit : IsUnit (coordJacobian xMap ξ).det := isUnit_iff_ne_zero.mpr (hxPos ξ hξ).ne'
    have hL := coordJacobian_det_mul_fderiv_coord_eq_sum_geomMetric (hxDiff ξ hξ) hunit
      (hdL j ξ hξ) j
    have hR := coordJacobian_det_mul_fderiv_coord_eq_sum_geomMetric (hxDiff ξ hξ) hunit
      (hdR j ξ hξ) j
    have hsub := ((hdL j ξ hξ).hasFDerivAt.sub (hdR j ξ hξ).hasFDerivAt).fderiv
    have hsub_pt : fderiv ℝ (fun y ↦ p (xMap ξ) ⬝ᵥ 𝒟 j (q (xMap ξ) t) (xMap ξ) (q y t) y -
        p y ⬝ᵥ 𝒟 j (q y t) y (q (xMap ξ) t) (xMap ξ)) (xMap ξ) (Pi.single j 1) =
        fderiv ℝ (fun y ↦ p (xMap ξ) ⬝ᵥ 𝒟 j (q (xMap ξ) t) (xMap ξ) (q y t) y) (xMap ξ)
          (Pi.single j 1) - fderiv ℝ (fun y ↦ p y ⬝ᵥ 𝒟 j (q y t) y (q (xMap ξ) t) (xMap ξ))
          (xMap ξ) (Pi.single j 1) := by
      change fderiv ℝ ((fun y ↦ p (xMap ξ) ⬝ᵥ 𝒟 j (q (xMap ξ) t) (xMap ξ) (q y t) y) -
        (fun y ↦ p y ⬝ᵥ 𝒟 j (q y t) y (q (xMap ξ) t) (xMap ξ))) (xMap ξ) (Pi.single j 1) = _
      rw [hsub]; rfl
    simp only [smul_eq_mul] at hL hR
    rw [hsub_pt, mul_sub, hL, hR, ← Finset.sum_sub_distrib]
  rw [setIntegral_congr_fun hK h_eq]
  have hint_sub (k : Fin d) : IntegrableOn (fun ξ ↦ G ξ j k * fderiv ℝ (fun η ↦
      p (xMap ξ) ⬝ᵥ 𝒟 j (q (xMap ξ) t) (xMap ξ) (q (xMap η) t) (xMap η)) ξ (Pi.single k 1) -
      G ξ j k * fderiv ℝ (fun η ↦ p (xMap η) ⬝ᵥ 𝒟 j (q (xMap η) t) (xMap η)
        (q (xMap ξ) t) (xMap ξ)) ξ (Pi.single k 1)) Khat := (hiL j k).sub (hiR j k)
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_sub k]
  exact Finset.sum_congr rfl fun k _ ↦ integral_sub (hiL j k) (hiR j k)

/-- Affine specialization of `integral_curvilinear_pullback` for `x(ξ) = M *ᵥ ξ + x₀`. -/
theorem integral_affine_pullback {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : 0 < M.det)
    (x₀ : Fin d → ℝ) {Khat : Set (Fin d → ℝ)} (hK : MeasurableSet Khat) (u : (Fin d → ℝ) → ℝ) :
    ∫ x in (fun ξ ↦ M *ᵥ ξ + x₀) '' Khat, u x = ∫ ξ in Khat, M.det * u (M *ᵥ ξ + x₀) := by
  have hcurv := integral_curvilinear_pullback (xMap := fun ξ ↦ M *ᵥ ξ + x₀) hK
    (fun ξ _ ↦ ((mulVecCLM M).hasFDerivAt.add_const x₀).differentiableAt)
    (fun ξ₁ _ ξ₂ _ h ↦ Matrix.mulVec_injective_of_det_ne_zero hM.ne' (add_right_cancel h))
    (fun ξ _ ↦ by rwa [coordJacobian_affine]) u
  simpa [coordJacobian_affine] using hcurv

/-- Affine specialization of `coordJacobian_det_mul_fderiv_coord_eq_sum_geomMetric`. -/
theorem det_mul_fderiv_coord_eq_sum_geomMetric {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M.det) (x₀ : Fin d → ℝ) {u : (Fin d → ℝ) → E} {ξ : Fin d → ℝ}
    (hu : DifferentiableAt ℝ u (M *ᵥ ξ + x₀)) (j : Fin d) :
    M.det • fderiv ℝ u (M *ᵥ ξ + x₀) (Pi.single j 1) =
      ∑ k : Fin d, geomMetric M.det M⁻¹ j k •
        fderiv ℝ (fun η ↦ u (M *ᵥ η + x₀)) ξ (Pi.single k 1) := by
  simpa [coordJacobian_affine] using coordJacobian_det_mul_fderiv_coord_eq_sum_geomMetric
    (xMap := fun η ↦ M *ᵥ η + x₀) (ξ := ξ)
    (((mulVecCLM M).hasFDerivAt.add_const x₀).differentiableAt)
    (by rwa [coordJacobian_affine]) hu j

/-- Surface Nanson contraction identity rewriting physical normal flux pairing via `geomMetric`. -/
theorem nanson_surface_flux_contraction {d nc : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (hF : IsUnit F.det) (nRef : Fin d → ℝ) (jfRef : ℝ) (p : Fin nc → ℝ)
    (𝒟star : Fin d → Fin nc → ℝ) :
    (∑ j : Fin d, ((F.det • ((F⁻¹)ᵀ *ᵥ nRef)) j * jfRef) * (p ⬝ᵥ 𝒟star j)) =
      ∑ j : Fin d, ∑ k : Fin d, geomMetric F.det F⁻¹ j k * (nRef k * jfRef) * (p ⬝ᵥ 𝒟star j) := by
  have hn := (nanson_normal_eq F hF nRef 0).2.1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hn j, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [geomMetric_apply]; ring

/-- Non-vacuity witness for `ref_var_form_volume_eq` on the genuinely non-affine 3D curvilinear
diffeomorphism `shearTwistMap` (`ξ ↦ (ξ₀(1 + ξ₁), ξ₁, ξ₂)`, spatially varying Jacobian
`J^v(ξ) = 1 + ξ₁`) over the reference cube `[0, 1]^3`. -/
theorem witness_curvilinear_ref_var_form_shearTwist (t : ℝ) :
    let Khat : Set (Fin 3 → ℝ) := Set.Icc ![0, 0, 0] ![1, 1, 1]
    let 𝒟 : Fin 3 → (Fin 1 → ℝ) → (Fin 3 → ℝ) → (Fin 1 → ℝ) → (Fin 3 → ℝ) → Fin 1 → ℝ :=
      fun j _ x _ y ↦ ![y j - x j]
    let p : (Fin 3 → ℝ) → Fin 1 → ℝ := fun x ↦ ![x 0 + 1]
    let q : (Fin 3 → ℝ) → ℝ → Fin 1 → ℝ := fun x τ ↦ ![x 0 + τ]
    let qt : (Fin 3 → ℝ) → Fin 1 → ℝ := fun _ ↦ ![1]
    let g : (Fin 1 → ℝ) → (Fin 3 → ℝ) → Fin 1 → ℝ := fun u x ↦ ![u 0 + x 1]
    let Jv : (Fin 3 → ℝ) → ℝ := fun ξ ↦ (coordJacobian shearTwistMap ξ).det
    let G : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun ξ ↦ geomMetric (Jv ξ) (coordJacobian shearTwistMap ξ)⁻¹
    Jv ![0, 0, 0] ≠ Jv ![0, 1, 0] ∧ Set.InjOn shearTwistMap Khat ∧
      ((∫ x in shearTwistMap '' Khat, p x ⬝ᵥ qt x) + ∑ j : Fin 3, ∫ x in shearTwistMap '' Khat,
          fderiv ℝ (fun y ↦ p x ⬝ᵥ 𝒟 j (q x t) x (q y t) y -
            p y ⬝ᵥ 𝒟 j (q y t) y (q x t) x) x (Pi.single j 1) =
        (∫ ξ in Khat, Jv ξ * (p (shearTwistMap ξ) ⬝ᵥ qt (shearTwistMap ξ))) +
          ∑ j : Fin 3, ∑ k : Fin 3,
            ((∫ ξ in Khat, G ξ j k * fderiv ℝ (fun η ↦ p (shearTwistMap ξ) ⬝ᵥ
                𝒟 j (q (shearTwistMap ξ) t) (shearTwistMap ξ) (q (shearTwistMap η) t)
                  (shearTwistMap η)) ξ (Pi.single k 1)) -
              (∫ ξ in Khat, G ξ j k * fderiv ℝ (fun η ↦ p (shearTwistMap η) ⬝ᵥ
                𝒟 j (q (shearTwistMap η) t) (shearTwistMap η) (q (shearTwistMap ξ) t)
                  (shearTwistMap ξ)) ξ (Pi.single k 1)))) ∧
      (∫ x in shearTwistMap '' Khat, p x ⬝ᵥ g (q x t) x) =
        ∫ ξ in Khat, Jv ξ * (p (shearTwistMap ξ) ⬝ᵥ g (q (shearTwistMap ξ) t)
          (shearTwistMap ξ)) := by
  intro Khat 𝒟 p q qt g Jv G
  let pr (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hst_diff (ξ : Fin 3 → ℝ) : HasFDerivAt (fun η ↦ shearTwistMap η 0)
      (pr 0 + (pr 0 ξ • pr 1 + pr 1 ξ • pr 0)) ξ :=
    (pr 0).hasFDerivAt.add ((pr 0).hasFDerivAt.mul (pr 1).hasFDerivAt)
  have hJ_eq (ξ : Fin 3 → ℝ) : coordJacobian shearTwistMap ξ = Matrix.of fun i k ↦
      match i, k with | 0, 0 => 1 + ξ 1 | 0, 1 => ξ 0 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0 := by
    ext i k; rw [coordJacobian_apply]; fin_cases i
    · change fderiv ℝ (fun z ↦ shearTwistMap z 0) ξ (Pi.single k 1) = _
      rw [(hst_diff ξ).fderiv]; fin_cases k <;> simp [pr]
    · change fderiv ℝ (fun z ↦ pr 1 z) ξ (Pi.single k 1) = _
      rw [(pr 1).hasFDerivAt.fderiv]; fin_cases k <;> simp [pr]
    · change fderiv ℝ (fun z ↦ pr 2 z) ξ (Pi.single k 1) = _
      rw [(pr 2).hasFDerivAt.fderiv]; fin_cases k <;> simp [pr]
  have hJ0 : Jv ![0, 0, 0] ≠ Jv ![0, 1, 0] := by
    dsimp only [Jv]; rw [hJ_eq, hJ_eq, Matrix.det_fin_three, Matrix.det_fin_three]; norm_num
  have hpos_one {ξ : Fin 3 → ℝ} (hξ : ξ ∈ Khat) : 0 < 1 + ξ 1 := by
    have h0 : (0 : ℝ) ≤ ξ 1 := by simpa using hξ.1 1
    linarith
  have hcurv {ξ : Fin 3 → ℝ} (hξ : ξ ∈ Khat) := erratum_transposed_metric_gcl ξ (hpos_one hξ)
  have hInj : Set.InjOn shearTwistMap Khat := fun ξ₁ h₁ ξ₂ h₂ heq ↦ by
    rw [← (hcurv h₁).2.2.1 ξ₁ (hpos_one h₁), ← (hcurv h₁).2.2.1 ξ₂ (hpos_one h₂), heq]
  have hxDiff : ∀ ξ ∈ Khat, DifferentiableAt ℝ shearTwistMap ξ := fun ξ hξ ↦
    (hcurv hξ).1.contDiffAt.differentiableAt (by simp)
  have hxPos : ∀ ξ ∈ Khat, 0 < (coordJacobian shearTwistMap ξ).det := fun ξ hξ ↦ (hcurv hξ).2.1
  have hdL : ∀ j : Fin 3, ∀ ξ ∈ Khat, DifferentiableAt ℝ (fun y ↦ p (shearTwistMap ξ) ⬝ᵥ
      𝒟 j (q (shearTwistMap ξ) t) (shearTwistMap ξ) (q y t) y) (shearTwistMap ξ) := by
    intro j ξ _
    rw [show (fun y ↦ p (shearTwistMap ξ) ⬝ᵥ 𝒟 j (q (shearTwistMap ξ) t) (shearTwistMap ξ)
        (q y t) y) = fun y ↦ (shearTwistMap ξ 0 + 1) * (pr j y - shearTwistMap ξ j) from by
      ext y; simp [p, 𝒟, pr, dotProduct]]
    exact (differentiableAt_const _).mul ((pr j).differentiableAt.sub (differentiableAt_const _))
  have hdR : ∀ j : Fin 3, ∀ ξ ∈ Khat, DifferentiableAt ℝ (fun y ↦ p y ⬝ᵥ
      𝒟 j (q y t) y (q (shearTwistMap ξ) t) (shearTwistMap ξ)) (shearTwistMap ξ) := by
    intro j ξ _
    rw [show (fun y ↦ p y ⬝ᵥ 𝒟 j (q y t) y (q (shearTwistMap ξ) t) (shearTwistMap ξ)) =
        fun y ↦ (pr 0 y + 1) * (shearTwistMap ξ j - pr j y) from by
      ext y; simp [p, 𝒟, pr, dotProduct]]
    exact ((pr 0).differentiableAt.add (differentiableAt_const _)).mul
      ((differentiableAt_const _).sub (pr j).differentiableAt)
  have hJ_entry_cont (i k : Fin 3) : Continuous fun ξ ↦ coordJacobian shearTwistMap ξ i k := by
    let ek : Fin 3 → ℝ := Pi.single k 1
    fin_cases i
    · change Continuous fun ξ ↦ coordJacobian shearTwistMap ξ 0 k
      have h0 : (fun ξ ↦ coordJacobian shearTwistMap ξ 0 k) =
          fun ξ ↦ ek 0 + (ξ 0 * ek 1 + ξ 1 * ek 0) := by
        ext ξ; rw [coordJacobian_apply]
        change fderiv ℝ (fun z ↦ shearTwistMap z 0) ξ ek = _
        rw [(hst_diff ξ).fderiv]; simp [pr, ek]
      rw [h0]; fun_prop
    · change Continuous fun ξ ↦ coordJacobian shearTwistMap ξ 1 k
      have h1 : (fun ξ ↦ coordJacobian shearTwistMap ξ 1 k) = fun _ ↦ ek 1 := by
        ext ξ; rw [coordJacobian_apply]
        change fderiv ℝ (fun z ↦ pr 1 z) ξ ek = _
        rw [(pr 1).hasFDerivAt.fderiv]; simp [pr, ek]
      rw [h1]; exact continuous_const
    · change Continuous fun ξ ↦ coordJacobian shearTwistMap ξ 2 k
      have h2 : (fun ξ ↦ coordJacobian shearTwistMap ξ 2 k) = fun _ ↦ ek 2 := by
        ext ξ; rw [coordJacobian_apply]
        change fderiv ℝ (fun z ↦ pr 2 z) ξ ek = _
        rw [(pr 2).hasFDerivAt.fderiv]; simp [pr, ek]
      rw [h2]; exact continuous_const
  have hG_cont (j k : Fin 3) : ContinuousOn (fun ξ ↦ G ξ j k) Khat := by
    have hc : Continuous fun ξ ↦ Matrix.cofactor3 (coordJacobian shearTwistMap ξ) j k := by
      simp_rw [Matrix.cofactor3_apply]; fun_prop
    refine hc.continuousOn.congr fun ξ hξ ↦ ?_
    dsimp only [G, Jv]
    rw [geomMetric_eq_cofactor3 _ (isUnit_iff_ne_zero.mpr (hxPos ξ hξ).ne')]
  have hd_coord (j : Fin 3) (ξ : Fin 3 → ℝ) : DifferentiableAt ℝ (fun η ↦ shearTwistMap η j) ξ := by
    fin_cases j
    · exact (hst_diff ξ).differentiableAt
    · exact (pr 1).differentiableAt
    · exact (pr 2).differentiableAt
  have hiL (j k : Fin 3) : IntegrableOn (fun ξ ↦ G ξ j k * fderiv ℝ (fun η ↦
      p (shearTwistMap ξ) ⬝ᵥ 𝒟 j (q (shearTwistMap ξ) t) (shearTwistMap ξ) (q (shearTwistMap η) t)
        (shearTwistMap η)) ξ (Pi.single k 1)) Khat := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ((hG_cont j k).mul ?_)
    have hfd (ξ : Fin 3 → ℝ) : fderiv ℝ (fun η ↦ p (shearTwistMap ξ) ⬝ᵥ
        𝒟 j (q (shearTwistMap ξ) t) (shearTwistMap ξ) (q (shearTwistMap η) t) (shearTwistMap η)) ξ
        (Pi.single k 1) = (shearTwistMap ξ 0 + 1) * coordJacobian shearTwistMap ξ j k := by
      have hh : HasFDerivAt (fun η ↦ (shearTwistMap ξ 0 + 1) *
          (shearTwistMap η j - shearTwistMap ξ j))
          ((shearTwistMap ξ 0 + 1) • fderiv ℝ (fun η ↦ shearTwistMap η j) ξ) ξ :=
        ((hd_coord j ξ).hasFDerivAt.sub_const (shearTwistMap ξ j)).const_mul
          (shearTwistMap ξ 0 + 1)
      rw [show (fun η ↦ p (shearTwistMap ξ) ⬝ᵥ 𝒟 j (q (shearTwistMap ξ) t) (shearTwistMap ξ)
          (q (shearTwistMap η) t) (shearTwistMap η)) = fun η ↦ (shearTwistMap ξ 0 + 1) *
          (shearTwistMap η j - shearTwistMap ξ j) from by ext η; simp [p, 𝒟, dotProduct], hh.fderiv]
      rfl
    simp_rw [hfd]
    have hc1 : Continuous fun ξ : Fin 3 → ℝ ↦ shearTwistMap ξ 0 + 1 := by
      simp_rw [shearTwistMap_apply]; fun_prop
    exact (hc1.mul (hJ_entry_cont j k)).continuousOn
  have hiR (j k : Fin 3) : IntegrableOn (fun ξ ↦ G ξ j k * fderiv ℝ (fun η ↦
      p (shearTwistMap η) ⬝ᵥ 𝒟 j (q (shearTwistMap η) t) (shearTwistMap η) (q (shearTwistMap ξ) t)
        (shearTwistMap ξ)) ξ (Pi.single k 1)) Khat := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ((hG_cont j k).mul ?_)
    have hfd (ξ : Fin 3 → ℝ) : fderiv ℝ (fun η ↦ p (shearTwistMap η) ⬝ᵥ
        𝒟 j (q (shearTwistMap η) t) (shearTwistMap η) (q (shearTwistMap ξ) t) (shearTwistMap ξ)) ξ
        (Pi.single k 1) = -(shearTwistMap ξ 0 + 1) * coordJacobian shearTwistMap ξ j k := by
      have hh := ((hst_diff ξ).add_const 1).fun_mul
        ((hd_coord j ξ).hasFDerivAt.const_sub (shearTwistMap ξ j))
      rw [show (fun η ↦ p (shearTwistMap η) ⬝ᵥ 𝒟 j (q (shearTwistMap η) t) (shearTwistMap η)
          (q (shearTwistMap ξ) t) (shearTwistMap ξ)) = fun η ↦ (shearTwistMap η 0 + 1) *
          (shearTwistMap ξ j - shearTwistMap η j) from by ext η; simp [p, 𝒟, dotProduct], hh.fderiv]
      simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, sub_self, zero_mul, add_zero]
      rw [← coordJacobian_apply]; ring
    simp_rw [hfd]
    have hc1 : Continuous fun ξ : Fin 3 → ℝ ↦ -(shearTwistMap ξ 0 + 1) := by
      simp_rw [shearTwistMap_apply]; fun_prop
    exact (hc1.mul (hJ_entry_cont j k)).continuousOn
  have hmain := ref_var_form_volume_eq (xMap := shearTwistMap) measurableSet_Icc hxDiff hInj hxPos
    𝒟 p q qt g t hdL hdR hiL hiR
  exact ⟨hJ0, hInj, hmain.1, hmain.2⟩

end VariationalForms

/-! ### 2. Collocated Legendre–Gauss–Lobatto Reduction -/

section LGLRemark

/-- In the collocated LGL case (`np = nv` and `Vv = 1`), `volumeMassMatrix 1 wv jv` is diagonal. -/
theorem volumeMassMatrix_one {nv : ℕ} (wv jv : Fin nv → ℝ) : volumeMassMatrix
    (1 : Matrix (Fin nv) (Fin nv) ℝ) wv jv = Matrix.diagonal (fun r ↦ wv r * jv r) := by
  rw [volumeMassMatrix_eq_transpose_mul_diagonal_mul, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one]

/-- In the collocated LGL case (`Vv = 1`), if `∀ r, wv r * jv r ≠ 0`, `quadProj 1 wv jv = 1`. -/
theorem quadProj_one {nv : ℕ} {wv jv : Fin nv → ℝ} (hwj : ∀ r : Fin nv, wv r * jv r ≠ 0) :
    quadProj (1 : Matrix (Fin nv) (Fin nv) ℝ) wv jv = 1 := by
  have hunit : IsUnit (volumeMassMatrix (1 : Matrix (Fin nv) (Fin nv) ℝ) wv jv) := by
    rw [volumeMassMatrix_one, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hwj r)
  simpa only [Matrix.mul_one] using quadProj_mul_vandermonde hunit

/-- In the collocated LGL case (`Vv = Pv = 1`), `volumeIntDiff wv 1 Dn 1 = Matrix.diagonal wv * Dn`.
-/
theorem volumeIntDiff_one {nv : ℕ} (wv : Fin nv → ℝ) (Dn : Matrix (Fin nv) (Fin nv) ℝ) :
    volumeIntDiff wv (1 : Matrix (Fin nv) (Fin nv) ℝ) Dn 1 = Matrix.diagonal wv * Dn := by
  rw [volumeIntDiff_def, Matrix.mul_one, Matrix.mul_one]

/-- In the collocated LGL case (`Pv = 1`), face extrapolation reduces to `Vf`. -/
theorem faceExtrapolate_one {nf nv : ℕ} (Vf : Matrix (Fin nf) (Fin nv) ℝ) :
    faceExtrapolate Vf (1 : Matrix (Fin nv) (Fin nv) ℝ) = Vf := by
  rw [faceExtrapolate_def, Matrix.mul_one]

/-- In the collocated LGL case (`Vv = 1` and `Qv + Qvᵀ = Vfᵀ * Bf * Vf`), projecting
`skewHybridSBP Qv Vf Bf` via `combinedVandermonde 1 Vf` recovers `Qv`. -/
theorem combinedVandermonde_transpose_mul_skewHybridSBP_one {nv nf : ℕ}
    {Qv : Matrix (Fin nv) (Fin nv) ℝ} {Vf : Matrix (Fin nf) (Fin nv) ℝ}
    {Bf : Matrix (Fin nf) (Fin nf) ℝ} (hSBP : Qv + Qvᵀ = Vfᵀ * Bf * Vf) :
    (combinedVandermonde (1 : Matrix (Fin nv) (Fin nv) ℝ) Vf)ᵀ * skewHybridSBP Qv Vf Bf *
      combinedVandermonde 1 Vf = Qv := by
  rw [skewHybridSBP_def, combinedVandermonde_def, Matrix.transpose_fromRows, Matrix.transpose_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.fromCols_mul_fromBlocks, Matrix.one_mul,
    Matrix.one_mul, Matrix.fromCols_mul_fromRows]
  have hmat : (Qv - Qvᵀ + Vfᵀ * -(Bf * Vf)) * 1 + (Vfᵀ * Bf + Vfᵀ * Bf) * Vf = (2 : ℝ) • Qv := by
    simp only [Matrix.mul_one, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_assoc]
    ext i j; have hij := congr_fun (congr_fun hSBP i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc] at hij ⊢; linarith
  rw [hmat, smul_smul]; norm_num

private lemma combinedVandermonde_one_mul_fn {nv nf : ℕ} {Vf : Matrix (Fin nf) (Fin nv) ℝ}
    {rMap : Fin nf → Fin nv} (hVf : ∀ m : Fin nf, Vf m = Pi.single (rMap m) 1)
    (a : Fin nv ⊕ Fin nf) (r : Fin nv) (f : Fin nv → ℝ) :
    combinedVandermonde (1 : Matrix (Fin nv) (Fin nv) ℝ) Vf a r * f (Sum.elim id rMap a) =
      combinedVandermonde (1 : Matrix (Fin nv) (Fin nv) ℝ) Vf a r * f r := by
  classical
  cases a with
  | inl s => by_cases h : s = r <;> simp [h]
  | inr m => by_cases h : r = rMap m <;> simp [hVf m, h]

private lemma sum_combinedVandermonde_one_mul {nv nf : ℕ} {Vf : Matrix (Fin nf) (Fin nv) ℝ}
    {rMap : Fin nf → Fin nv} (hVf : ∀ m : Fin nf, Vf m = Pi.single (rMap m) 1)
    (b : Fin nv ⊕ Fin nf) (f : Fin nv → ℝ) :
    ∑ s : Fin nv, combinedVandermonde (1 : Matrix (Fin nv) (Fin nv) ℝ) Vf b s * f s =
      f (Sum.elim id rMap b) := by
  classical
  cases b with
  | inl s => simp [Matrix.one_apply]
  | inr m => simp [hVf m, Pi.single_apply]

section LGLVolume

variable {nv nf d nc : ℕ} {X : Type*} {Vf : Matrix (Fin nf) (Fin nv) ℝ}
  {Gv : Fin d → Fin d → Fin nv → ℝ} {Gf : Fin d → Fin d → Fin nf → ℝ}
  {qTilde : Fin nv ⊕ Fin nf → Fin nc → ℝ} {xv : Fin nv → X} {xf : Fin nf → X}
  {rMap : Fin nf → Fin nv}
  (hVf : ∀ m : Fin nf, Vf m = Pi.single (rMap m) 1)
  (hqMatch : ∀ m : Fin nf, qTilde (Sum.inr m) = qTilde (Sum.inl (rMap m)))
  (hxMatch : ∀ m : Fin nf, xf m = xv (rMap m))
  (hGMatch : ∀ j k : Fin d, ∀ m : Fin nf, Gf j k m = Gv j k (rMap m))

include hVf hqMatch hxMatch hGMatch

/-- Directional Hadamard volume flux-differencing equivalence for collocated LGL nodes (Remark 1,
`blesdg.tex` ll. 1366–1372), requiring no injectivity on `rMap` so shared corner/edge LGL nodes on
2D quadrilateral and 3D hexahedral elements are covered directly. -/
theorem combinedVandermonde_transpose_mulVec_fluctHadamardDirTerm_lgl
    {Qv : Fin d → Matrix (Fin nv) (Fin nv) ℝ} {Bf : Fin d → Matrix (Fin nf) (Fin nf) ℝ}
    {𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Fin nc → ℝ}
    (hSBP : ∀ k : Fin d, Qv k + (Qv k)ᵀ = Vfᵀ * Bf k * Vf) (j : Fin d) (α : Fin nc) :
    (combinedVandermonde (1 : Matrix (Fin nv) (Fin nv) ℝ) Vf)ᵀ *ᵥ
        fluctHadamardDirTerm (fun k ↦ skewHybridSBP (Qv k) Vf (Bf k))
          (fun j k ↦ Sum.elim (Gv j k) (Gf j k)) 𝒟 qTilde (Sum.elim xv xf) j α =
      fluctHadamardDirTerm Qv Gv 𝒟 (fun r ↦ qTilde (Sum.inl r)) xv j α := by
  let V := combinedVandermonde (1 : Matrix (Fin nv) (Fin nv) ℝ) Vf
  let π : Fin nv ⊕ Fin nf → Fin nv := Sum.elim id rMap
  let D : Fin nv → Fin nv → ℝ := fun r s ↦
    𝒟 (qTilde (Sum.inl r)) (xv r) (qTilde (Sum.inl s)) (xv s) α
  have hG_π (k : Fin d) (a : Fin nv ⊕ Fin nf) : Sum.elim (Gv j k) (Gf j k) a = Gv j k (π a) := by
    cases a with | inl r => rfl | inr m => exact hGMatch j k m
  have hD_π (a b : Fin nv ⊕ Fin nf) :
      𝒟 (qTilde a) (Sum.elim xv xf a) (qTilde b) (Sum.elim xv xf b) α = D (π a) (π b) := by
    cases a <;> cases b <;> simp [D, π, hqMatch, hxMatch]
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, fluctHadamardDirTerm_apply]
  change (∑ a : Fin nv ⊕ Fin nf, V a r * ∑ k : Fin d, ∑ b : Fin nv ⊕ Fin nf,
      (Sum.elim (Gv j k) (Gf j k) a * skewHybridSBP (Qv k) Vf (Bf k) a b -
        skewHybridSBP (Qv k) Vf (Bf k) b a * Sum.elim (Gv j k) (Gf j k) b) *
        𝒟 (qTilde a) (Sum.elim xv xf a) (qTilde b) (Sum.elim xv xf b) α) =
    ∑ k : Fin d, ∑ s : Fin nv, (Gv j k r * Qv k r s - Qv k s r * Gv j k s) * D r s
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set Q := skewHybridSBP (Qv k) Vf (Bf k)
  have hVQ : Vᵀ * Q * V = Qv k := combinedVandermonde_transpose_mul_skewHybridSBP_one (hSBP k)
  have hQ_rs (u v : Fin nv) : ∑ a : Fin nv ⊕ Fin nf, ∑ b : Fin nv ⊕ Fin nf,
      V a u * Q a b * V b v = Qv k u v := by
    have huv := congr_fun (congr_fun hVQ u) v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at huv
    rw [← huv, Finset.sum_comm]
  have hstep (a b : Fin nv ⊕ Fin nf) :
      V a r * ((Sum.elim (Gv j k) (Gf j k) a * Q a b - Q b a * Sum.elim (Gv j k) (Gf j k) b) *
        𝒟 (qTilde a) (Sum.elim xv xf a) (qTilde b) (Sum.elim xv xf b) α) =
      ∑ s : Fin nv, (Gv j k r * (V a r * Q a b * V b s) -
        (V b s * Q b a * V a r) * Gv j k s) * D r s := by
    rw [hG_π k a, hG_π k b, hD_π a b,
      ← sum_combinedVandermonde_one_mul hVf b (fun s ↦ (Gv j k (π a) * Q a b - Q b a * Gv j k s) *
        D (π a) s), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmul := combinedVandermonde_one_mul_fn hVf a r
      (fun t ↦ V b s * ((Gv j k t * Q a b - Q b a * Gv j k s) * D t s))
    dsimp only [V, π] at hmul ⊢
    rw [hmul]; ring
  simp_rw [hstep]
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hQ_sr : Qv k s r = ∑ a : Fin nv ⊕ Fin nf, ∑ b : Fin nv ⊕ Fin nf, V b s * Q b a * V a r := by
    rw [← hQ_rs s r, Finset.sum_comm]
  rw [← hQ_rs r s, hQ_sr]
  simp only [Finset.mul_sum, Finset.sum_mul, sub_mul, ← Finset.sum_sub_distrib]

/-- Full Hadamard volume flux-differencing equivalence for collocated LGL nodes. -/
theorem combinedVandermonde_transpose_mulVec_fluctVolumeTerm_lgl
    {Qv : Fin d → Matrix (Fin nv) (Fin nv) ℝ} {Bf : Fin d → Matrix (Fin nf) (Fin nf) ℝ}
    {𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Fin nc → ℝ}
    (hSBP : ∀ k : Fin d, Qv k + (Qv k)ᵀ = Vfᵀ * Bf k * Vf) (α : Fin nc) :
    (combinedVandermonde (1 : Matrix (Fin nv) (Fin nv) ℝ) Vf)ᵀ *ᵥ
        fluctVolumeTerm (fun k ↦ skewHybridSBP (Qv k) Vf (Bf k))
          (fun j k ↦ Sum.elim (Gv j k) (Gf j k)) 𝒟s qTilde (Sum.elim xv xf) α =
      fluctVolumeTerm Qv Gv 𝒟s (fun r ↦ qTilde (Sum.inl r)) xv α := by
  simp_rw [fluctVolumeTerm_def, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    combinedVandermonde_transpose_mulVec_fluctHadamardDirTerm_lgl hVf hqMatch hxMatch hGMatch
      hSBP j α

/-- Collocated LGL specialization of `skewHybridSBPOp` (`Vv = 1`, `∀ r, wv r * jv r ≠ 0`). -/
theorem combinedVandermonde_transpose_mulVec_fluctVolumeTerm_lgl_op
    {wv jv : Fin nv → ℝ} {wf jfRef : Fin nf → ℝ} {Dn : Fin d → Matrix (Fin nv) (Fin nv) ℝ}
    {nRef : Fin d → Fin nf → ℝ} {𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Fin nc → ℝ}
    (hwj : ∀ r : Fin nv, wv r * jv r ≠ 0)
    (hSBP : ∀ k : Fin d, Matrix.diagonal wv * Dn k + (Matrix.diagonal wv * Dn k)ᵀ =
        Vfᵀ * surfaceNormalQuad wf (nRef k) jfRef * Vf) (α : Fin nc) :
    (combinedVandermonde (1 : Matrix (Fin nv) (Fin nv) ℝ) Vf)ᵀ *ᵥ
        fluctVolumeTerm (fun k ↦ skewHybridSBPOp 1 Vf wv wf jv (Dn k) (nRef k) jfRef)
          (fun j k ↦ Sum.elim (Gv j k) (Gf j k)) 𝒟s qTilde (Sum.elim xv xf) α =
      fluctVolumeTerm (fun k ↦ Matrix.diagonal wv * Dn k) Gv 𝒟s
        (fun r ↦ qTilde (Sum.inl r)) xv α := by
  have hop (k : Fin d) :
      skewHybridSBPOp (1 : Matrix (Fin nv) (Fin nv) ℝ) Vf wv wf jv (Dn k) (nRef k) jfRef =
        skewHybridSBP (Matrix.diagonal wv * Dn k) Vf (surfaceNormalQuad wf (nRef k) jfRef) := by
    rw [skewHybridSBPOp_def, quadProj_one hwj, volumeIntDiff_one, faceExtrapolate_one]
  simp_rw [hop]; exact combinedVandermonde_transpose_mulVec_fluctVolumeTerm_lgl hVf hqMatch hxMatch
    hGMatch hSBP α

/-- Full LGL semi-discrete DG RHS reduction (Remark 1, `blesdg.tex` ll. 1366–1372). -/
theorem fluctDGRHS_lgl_eq {wv jv : Fin nv → ℝ} {wf jfRef : Fin nf → ℝ}
    {Dn : Fin d → Matrix (Fin nv) (Fin nv) ℝ} {nRef : Fin d → Fin nf → ℝ}
    {𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Fin nc → ℝ}
    {g : (Fin nc → ℝ) → X → Fin nc → ℝ} {𝒟surf : Fin d → Fin nf → Fin nc → ℝ}
    (hwj : ∀ r : Fin nv, wv r * jv r ≠ 0)
    (hSBP : ∀ k : Fin d, Matrix.diagonal wv * Dn k + (Matrix.diagonal wv * Dn k)ᵀ =
        Vfᵀ * surfaceNormalQuad wf (nRef k) jfRef * Vf) (α : Fin nc) :
    fluctDGRHS (1 : Matrix (Fin nv) (Fin nv) ℝ) Vf wv jv
        (fun k ↦ skewHybridSBPOp 1 Vf wv wf jv (Dn k) (nRef k) jfRef) Gv Gf
        (fun k ↦ surfaceNormalQuad wf (nRef k) jfRef) 𝒟s g 𝒟surf qTilde xv xf α =
      Matrix.diagonal (fun r ↦ (wv r * jv r)⁻¹) *ᵥ
        ((fun r ↦ jv r * wv r * g (qTilde (Sum.inl r)) (xv r) α) -
          fluctVolumeTerm (fun k ↦ Matrix.diagonal wv * Dn k) Gv 𝒟s
            (fun r ↦ qTilde (Sum.inl r)) xv α -
          ∑ j : Fin d, ∑ k : Fin d, Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ
            (surfaceNormalQuad wf (nRef k) jfRef *ᵥ fun m ↦ 𝒟surf j m α))) := by
  have hM_inv : (volumeMassMatrix (1 : Matrix (Fin nv) (Fin nv) ℝ) wv jv)⁻¹ =
      Matrix.diagonal (fun r ↦ (wv r * jv r)⁻¹) := by
    rw [volumeMassMatrix_one]; refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]; ext r s; by_cases hrs : r = s
    · subst hrs; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, inv_mul_cancel₀ (hwj r)]
    · rw [Matrix.diagonal_apply_ne _ hrs, Matrix.one_apply_ne hrs]
  rw [fluctDGRHS_def, hM_inv, Matrix.transpose_one, Matrix.one_mulVec,
    combinedVandermonde_transpose_mulVec_fluctVolumeTerm_lgl_op hVf hqMatch hxMatch hGMatch hwj
      hSBP α]

end LGLVolume

/-- Non-vacuity witness on the 2D `N = 1` quadrilateral collocated LGL element (`[-1, 1]^2` with
`nv = 4` corner volume nodes and `nf = 8` face nodes across 4 edges): `rMap : Fin 8 → Fin 4` is
non-injective (`nf = 8 > 4 = nv`, each corner belongs to 2 perpendicular faces), yet the tensor-
product LGL operators satisfy `Qv k + (Qv k)ᵀ = Vfᵀ * Bf k * Vf` and `fluctDGRHS_lgl_eq` holds. -/
theorem witness_quadLGL1_nonInjective_reduction {nc : ℕ}
    (Gv : Fin 2 → Fin 2 → Fin 4 → ℝ)
    (𝒟s : Fin 2 → (Fin nc → ℝ) → (Fin 2 → ℝ) → (Fin nc → ℝ) → (Fin 2 → ℝ) → Fin nc → ℝ)
    (g : (Fin nc → ℝ) → (Fin 2 → ℝ) → Fin nc → ℝ) (𝒟surf : Fin 2 → Fin 8 → Fin nc → ℝ)
    (qv : Fin 4 → Fin nc → ℝ) (xv : Fin 4 → Fin 2 → ℝ) (α : Fin nc) :
    let rMap : Fin 8 → Fin 4 := ![0, 2, 1, 3, 0, 1, 2, 3]
    let Vf : Matrix (Fin 8) (Fin 4) ℝ := Matrix.of fun m ↦ Pi.single (rMap m) 1
    let wv : Fin 4 → ℝ := fun _ ↦ 1
    let jv : Fin 4 → ℝ := fun _ ↦ 1
    let wf : Fin 8 → ℝ := fun _ ↦ 1
    let jfRef : Fin 8 → ℝ := fun _ ↦ 1
    let nRef : Fin 2 → Fin 8 → ℝ :=
      fun k ↦ match k with | 0 => ![-1, -1, 1, 1, 0, 0, 0, 0] | 1 => ![0, 0, 0, 0, -1, -1, 1, 1]
    let Dn : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := fun k ↦ match k with
      | 0 => !![-2⁻¹, 2⁻¹, 0, 0; -2⁻¹, 2⁻¹, 0, 0; 0, 0, -2⁻¹, 2⁻¹; 0, 0, -2⁻¹, 2⁻¹]
      | 1 => !![-2⁻¹, 0, 2⁻¹, 0; 0, -2⁻¹, 0, 2⁻¹; -2⁻¹, 0, 2⁻¹, 0; 0, -2⁻¹, 0, 2⁻¹]
    let Gf : Fin 2 → Fin 2 → Fin 8 → ℝ := fun j k m ↦ Gv j k (rMap m)
    let qTilde : Fin 4 ⊕ Fin 8 → Fin nc → ℝ := Sum.elim qv (fun m ↦ qv (rMap m))
    let xf : Fin 8 → Fin 2 → ℝ := fun m ↦ xv (rMap m)
    ¬ Function.Injective rMap ∧
      (∀ k : Fin 2, Matrix.diagonal wv * Dn k + (Matrix.diagonal wv * Dn k)ᵀ =
        Vfᵀ * surfaceNormalQuad wf (nRef k) jfRef * Vf) ∧
      fluctDGRHS (1 : Matrix (Fin 4) (Fin 4) ℝ) Vf wv jv
          (fun k ↦ skewHybridSBPOp 1 Vf wv wf jv (Dn k) (nRef k) jfRef) Gv Gf
          (fun k ↦ surfaceNormalQuad wf (nRef k) jfRef) 𝒟s g 𝒟surf qTilde xv xf α =
        Matrix.diagonal (fun r ↦ (wv r * jv r)⁻¹) *ᵥ
          ((fun r ↦ jv r * wv r * g (qv r) (xv r) α) -
            fluctVolumeTerm (fun k ↦ Matrix.diagonal wv * Dn k) Gv 𝒟s qv xv α -
            ∑ j : Fin 2, ∑ k : Fin 2, Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ
              (surfaceNormalQuad wf (nRef k) jfRef *ᵥ fun m ↦ 𝒟surf j m α))) := by
  intro rMap Vf wv jv wf jfRef nRef Dn Gf qTilde xf
  have hnotInj : ¬ Function.Injective rMap := fun hinj ↦ by
    have h04 : (0 : Fin 8) = 4 := hinj (by simp [rMap])
    exact absurd h04 (by decide)
  have hSBP : ∀ k : Fin 2, Matrix.diagonal wv * Dn k + (Matrix.diagonal wv * Dn k)ᵀ =
      Vfᵀ * surfaceNormalQuad wf (nRef k) jfRef * Vf := by
    intro k; ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [wv, wf, jfRef, nRef, Dn, Vf, rMap, surfaceNormalQuad_def, Matrix.mul_apply,
        Fin.sum_univ_eight, Pi.single_apply, Function.swap] <;> norm_num
  have hVf : ∀ m : Fin 8, Vf m = Pi.single (rMap m) 1 := fun m ↦ by ext r; rfl
  have hrhs := fluctDGRHS_lgl_eq (Gv := Gv) (Gf := Gf) (qTilde := qTilde) (xv := xv) (xf := xf)
    (wv := wv) (jv := jv) hVf (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ ↦ by simp [wv, jv]) hSBP (𝒟s := 𝒟s) (g := g) (𝒟surf := 𝒟surf) α
  exact ⟨hnotInj, hSBP, hrhs⟩

end LGLRemark

end

end Papers.arxiv_2110_15920
