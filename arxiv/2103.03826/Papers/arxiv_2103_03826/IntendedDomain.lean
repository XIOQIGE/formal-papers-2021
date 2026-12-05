module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Yan, Sharanjeet Kaur, Jeffery W. Banks,
   Jason E. Hicken, "Entropy-stable discontinuous Galerkin difference methods for hyperbolic
   conservation laws", arXiv:2103.03826 (v1), https://arxiv.org/abs/2103.03826. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03826.EntropyStable
public import Papers.arxiv_2103_03826.IsmailRoeFlux
public import Papers.arxiv_2103_03826.SquareSBP7

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Joint 2D Compressible Euler and 4-Triangle DGD Non-Vacuity Instantiation

Ties the paper's entropy-stable DGD theory, relaxation Runge–Kutta (RRK) midpoint update,
linearized mass Jacobian, and 2D compressible Euler Ismail–Roe flux discretization together on a
non-degenerate 4-triangle mesh (`squareTriElem`) with the 7-node SBP-$\Gamma$ operator
(`squareTri7Nodes`, `squareTri7Weights`) and $\gamma = 7 / 5$:

1. **Concrete 2D Euler + Ismail–Roe SBP Spatial Operator (`euler2DSBPResidual`)**: proves the exact
   quadratic interface-jump entropy dissipation identity `euler2DSBPResidual_entropyRate_eq`,
   entropy conservation (`τ = 0`), entropy stability (`0 ≤ τ`), and the geometric ball-stencil
   equivalence (`ballStencil_squareTri_eq_squareStencil`, Remark at `template.tex:714-716`).
2. **Entropy-Variable Inverse Jacobian Positivity**: computes the exact Fréchet derivative and
   rank-1 congruence expansion of `vecJacobian (euler2DConsOfEntropyVar γ) w`, proving
   `(vecJacobian (euler2DConsOfEntropyVar γ) w).PosDef` on `euler2DEntropyVarDom` for $\gamma > 1$.
3. **Joint Non-Constant, Non-Static Instantiation**: on `squareTri7Prolong` and non-constant
   `squareTri7EulerW0` (with a nonzero interface jump across `(0, 1) ↔ (2, 2)`), unconditionally
   instantiates **Theorem 3** (both conservative `τ = 0` and strictly dissipative `τ = 1` with
   `wdot₀ ≠ 0` and `deriv S < 0`), **Remark 6** (conservative-variable formulation), **Remark 7**
   (nonconstant forward-Euler Jacobian on 2D Euler), **§5.5** (`PosDef` and `IsUnit` of
   `dgdMassJacobian`), and **§4.4** (`rrkResidual = 0` with `β = 1 > 0`, `dt > 0`, and strict
   entropy decrease `S(w₁) < S(w₀)`).

## Main declarations

- `Papers.«arxiv-2103.03826».ballStencil_squareTri_eq_squareStencil`,
  `euler2DSBPResidual`, `euler2DSBPResidual_entropyRate_eq`,
  `isEntropyConservativeSBP_euler2DSBPResidual`, `isEntropyStableSBP_euler2DSBPResidual`.
- `Papers.«arxiv-2103.03826».euler2DConsJacMatrix`, `hasFDerivAt_euler2DConsOfEntropyVar`,
  `vecJacobian_euler2DConsOfEntropyVar_eq`, `posDef_vecJacobian_euler2DConsOfEntropyVar`.
- `Papers.«arxiv-2103.03826».squareTri7Prolong`, `squareTri7EulerW0`, `euler2DLineSol`,
  `euler2DLineSol_isDGDSemidiscreteSol`, `squareTri7_euler2D_posDef_massJacobian`,
  `squareTri7_euler2D_isUnit_massJacobian`, `squareTri7_euler2D_forwardEuler_nonconstant_jacobian`,
  `squareTri7_euler2D_thm3_conservative`, `squareTri7_euler2D_thm3_stable_strict`,
  `squareTri7_euler2D_rmk5_stable`, `squareTri7_euler2D_rrk_step_strict`,
  `isDGDSemidiscreteSol_const`, `periodic2Elem_isDGDSemidiscreteSol`.

## Source correspondence

- `template.tex` (`arXiv:2103.03826v1`):
  `\label{thm:DGD_entstable}`, `\label{implicit_rrk}`, `\label{remark:explicit}`,
  `\label{sec:results}` (`template.tex:606-688, 714-716, 730-760, 825-906`).

## Formalization notes

None (uses the canonical `euler2DFluxY` and `ismailRoe2DFluxY` from `EulerModels.lean` and
`IsmailRoeFlux.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2103_03826

open CompressibleEuler MeasureTheory NumericalAnalysis.SummationByParts
open scoped Matrix Topology

private lemma vec4_zero {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_one {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_two {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_three {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private lemma fin4_ext_iff {u v : Fin 4 → ℝ} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3⟩; ext i; fin_cases i <;> assumption

private abbrev coord4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

/-! ### 1. Ball Stencil Remark and Concrete 2D Euler Ismail–Roe SBP Residual (§5.1–5.2) -/

/-- Radius-ball stencil equivalence on `squareTriElem` (`template.tex:714-716`): filtering all
elements whose centroids lie within distance $1 / 2$ of $\tilde{\bm{x}}_k$ recovers the
graph stencil `squareStencil k`. -/
theorem ballStencil_squareTri_eq_squareStencil (k : Fin 4) :
    Finset.univ.filter (fun ν ↦ dist (squareTriCentroids ν) (squareTriCentroids k) ≤ 1 / 2) =
      Finset.image (squareStencil k) Finset.univ := by
  have hdist : ∀ ν : Fin 4,
      dist (squareTriCentroids ν) (squareTriCentroids k) ≤ 1 / 2 ↔
        ((squareTriCentroids ν 0 - squareTriCentroids k 0) ^ 2 +
          (squareTriCentroids ν 1 - squareTriCentroids k 1) ^ 2 ≤ 1 / 4) := fun ν ↦ by
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  ext ν
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdist, Finset.mem_image]
  fin_cases k <;> fin_cases ν <;>
    simp [squareTriCentroids_eq, squareStencil_eq, Fin.exists_fin_succ] <;>
    norm_num

/-- Concrete 2D compressible Euler spatial SBP residual $\bm{r}_k(\bm{u})$ on the 4-triangle
7-node SBP-$\Gamma$ mesh using the two-point Ismail–Roe entropy-conservative fluxes
`ismailRoe2DFluxX`, `ismailRoe2DFluxY` and scalar interface dissipation `τ ≥ 0`
(`template.tex:527-552, 700, 756-760`). -/
def euler2DSBPResidual (γ τ : ℝ) (u : Fin 4 → Fin 7 × Fin 4 → ℝ) (k : Fin 4)
    (qc : Fin 7 × Fin 4) : ℝ :=
  let q := qc.1
  let c := qc.2
  let ukq := nodalSlice (u k) q
  let opp := squareTri7Opp (k, q)
  let uopp := nodalSlice (u opp.1) opp.2
  let volX := ∑ r : Fin 7,
    2 * squareTri7SkewMatrix k 0 q r * ismailRoe2DFluxX γ ukq (nodalSlice (u k) r) c
  let volY := ∑ r : Fin 7,
    2 * squareTri7SkewMatrix k 1 q r * ismailRoe2DFluxY γ ukq (nodalSlice (u k) r) c
  let surfEC := squareTri7BdyDiag k 0 q * ismailRoe2DFluxX γ ukq uopp c +
    squareTri7BdyDiag k 1 q * ismailRoe2DFluxY γ ukq uopp c
  let surfDiss := -(2⁻¹ : ℝ) * squareTri7BdyWeight q * τ *
    (euler2DEntropyVar γ uopp c - euler2DEntropyVar γ ukq c)
  (squareTri7Weights k q)⁻¹ * (volX + volY + surfEC + surfDiss)

theorem euler2DSBPResidual_def (γ τ : ℝ) (u : Fin 4 → Fin 7 × Fin 4 → ℝ) (k : Fin 4)
    (qc : Fin 7 × Fin 4) :
    euler2DSBPResidual γ τ u k qc =
      let q := qc.1
      let c := qc.2
      let ukq := nodalSlice (u k) q
      let opp := squareTri7Opp (k, q)
      let uopp := nodalSlice (u opp.1) opp.2
      let volX := ∑ r : Fin 7,
        2 * squareTri7SkewMatrix k 0 q r * ismailRoe2DFluxX γ ukq (nodalSlice (u k) r) c
      let volY := ∑ r : Fin 7,
        2 * squareTri7SkewMatrix k 1 q r * ismailRoe2DFluxY γ ukq (nodalSlice (u k) r) c
      let surfEC := squareTri7BdyDiag k 0 q * ismailRoe2DFluxX γ ukq uopp c +
        squareTri7BdyDiag k 1 q * ismailRoe2DFluxY γ ukq uopp c
      let surfDiss := -(2⁻¹ : ℝ) * squareTri7BdyWeight q * τ *
        (euler2DEntropyVar γ uopp c - euler2DEntropyVar γ ukq c)
      (squareTri7Weights k q)⁻¹ * (volX + volY + surfEC + surfDiss) := by rfl

private lemma squareTri7Skew_symm_neg (k : Fin 4) (μ : Fin 2) (q r : Fin 7) :
    squareTri7SkewMatrix k μ r q = -squareTri7SkewMatrix k μ q r := by
  have h := congr_fun (congr_fun (isMultidimSBPOperator_squareTri7 k μ).skew_transpose q) r
  simpa [Matrix.transpose_apply] using h

private lemma two_mul_squareTri7Skew_rowSum (k : Fin 4) (μ : Fin 2) (q : Fin 7) :
    (∑ r : Fin 7, 2 * squareTri7SkewMatrix k μ q r) = -squareTri7BdyDiag k μ q := by
  have hsbp := isMultidimSBPOperator_squareTri7 k μ
  have h1 : (1 : MvPolynomial (Fin 2) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
    rw [MvPolynomial.mem_restrictTotalDegree]; simp
  have hQ1 := hsbp.stiffness_mvNodalEval (P := 1) h1
  rw [hsbp.stiffness_decomp, mvNodalEval_one, Derivation.map_one_eq_zero, mvNodalEval_zero,
    Matrix.mulVec_zero, Matrix.add_mulVec, Matrix.smul_mulVec] at hQ1
  have hq := congr_fun hQ1 q
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec, dotProduct,
    Pi.one_apply, mul_one, squareTri7BdyMatrix_apply, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at hq
  rw [← Finset.mul_sum]
  linarith

private lemma vol_entropy_sum_eq {γ : ℝ} (k : Fin 4) (μ : Fin 2)
    {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {G : (Fin 4 → ℝ) → ℝ}
    {F : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hEC : IsEntropyConservativeFlux euler2DAdmissibleSet f G (euler2DEntropyVar γ) F)
    {uk : Fin 7 → Fin 4 → ℝ} (huk : ∀ q, uk q ∈ euler2DAdmissibleSet) :
    (∑ q : Fin 7, ∑ r : Fin 7, 2 * squareTri7SkewMatrix k μ q r *
        (euler2DEntropyVar γ (uk q) ⬝ᵥ F (uk q) (uk r))) =
      -∑ q : Fin 7, squareTri7BdyDiag k μ q *
        fluxPotential f G (euler2DEntropyVar γ) (uk q) := by
  let S := squareTri7SkewMatrix k μ
  let w := euler2DEntropyVar γ
  let ψ := fluxPotential f G w
  have hskew : ∀ a b : Fin 7, S a b = -S b a := fun a b ↦ squareTri7Skew_symm_neg k μ b a
  have hrowSum : ∀ q : Fin 7, (∑ r : Fin 7, 2 * S q r) = -squareTri7BdyDiag k μ q :=
    two_mul_squareTri7Skew_rowSum k μ
  have hswap : (∑ q : Fin 7, ∑ r : Fin 7, S q r * (w (uk q) ⬝ᵥ F (uk q) (uk r))) =
      -∑ q : Fin 7, ∑ r : Fin 7, S q r * (w (uk r) ⬝ᵥ F (uk q) (uk r)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hskew q r, hEC.isSymmetric (uk r) (huk r) (uk q) (huk q)]
      ring
  have h2 : (∑ q : Fin 7, ∑ r : Fin 7, 2 * S q r * (w (uk q) ⬝ᵥ F (uk q) (uk r))) =
      (∑ q : Fin 7, ∑ r : Fin 7, S q r * (w (uk q) ⬝ᵥ F (uk q) (uk r))) +
      (∑ q : Fin 7, ∑ r : Fin 7, S q r * (w (uk q) ⬝ᵥ F (uk q) (uk r))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [h2]; conv_lhs => rhs; rw [hswap]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  have hcomb : (∑ q : Fin 7, (∑ r : Fin 7, S q r * (w (uk q) ⬝ᵥ F (uk q) (uk r)) -
        ∑ r : Fin 7, S q r * (w (uk r) ⬝ᵥ F (uk q) (uk r)))) =
      ∑ q : Fin 7, ∑ r : Fin 7, S q r * (ψ (uk q) - ψ (uk r)) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← mul_sub, ← sub_dotProduct, hEC.tadmor_eq (huk q) (huk r)]
  rw [hcomb]
  have hsplit : (∑ q : Fin 7, ∑ r : Fin 7, S q r * (ψ (uk q) - ψ (uk r))) =
      (∑ q : Fin 7, ∑ r : Fin 7, S q r * ψ (uk q)) -
      (∑ q : Fin 7, ∑ r : Fin 7, S q r * ψ (uk r)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit]
  have hswap2 : (∑ q : Fin 7, ∑ r : Fin 7, S q r * ψ (uk r)) =
      -∑ r : Fin 7, ∑ q : Fin 7, S r q * ψ (uk r) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [hskew q r]; ring
  rw [hswap2, sub_neg_eq_add, ← Finset.sum_add_distrib]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only [S, ψ]
  rw [← Finset.sum_add_distrib, ← neg_mul, ← hrowSum q, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private def oppEquiv : Fin 4 × Fin 7 ≃ Fin 4 × Fin 7 where
  toFun := squareTri7Opp
  invFun := squareTri7Opp
  left_inv := squareTri7Opp_involutive
  right_inv := squareTri7Opp_involutive

private lemma surfEC_entropy_sum_eq {γ : ℝ} (μ : Fin 2)
    {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {G : (Fin 4 → ℝ) → ℝ}
    {F : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hEC : IsEntropyConservativeFlux euler2DAdmissibleSet f G (euler2DEntropyVar γ) F)
    {u : Fin 4 × Fin 7 → Fin 4 → ℝ} (hu : ∀ p, u p ∈ euler2DAdmissibleSet) :
    (∑ p : Fin 4 × Fin 7, squareTri7BdyDiag p.1 μ p.2 *
        (euler2DEntropyVar γ (u p) ⬝ᵥ F (u p) (u (squareTri7Opp p)))) =
      ∑ p : Fin 4 × Fin 7, squareTri7BdyDiag p.1 μ p.2 *
        fluxPotential f G (euler2DEntropyVar γ) (u p) := by
  let w := euler2DEntropyVar γ
  let ψ := fluxPotential f G w
  have h1 : (∑ p : Fin 4 × Fin 7, squareTri7BdyDiag p.1 μ p.2 *
        (w (u p) ⬝ᵥ F (u p) (u (squareTri7Opp p)))) =
      ∑ p : Fin 4 × Fin 7, -squareTri7BdyDiag p.1 μ p.2 *
        (w (u (squareTri7Opp p)) ⬝ᵥ F (u p) (u (squareTri7Opp p))) := by
    refine (oppEquiv.sum_comp (fun p ↦ squareTri7BdyDiag p.1 μ p.2 *
      (w (u p) ⬝ᵥ F (u p) (u (squareTri7Opp p))))).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change squareTri7BdyDiag (squareTri7Opp p).1 μ (squareTri7Opp p).2 *
        (w (u (squareTri7Opp p)) ⬝ᵥ
          F (u (squareTri7Opp p)) (u (squareTri7Opp (squareTri7Opp p)))) = _
    rw [squareTri7Opp_involutive p, squareTri7BdyDiag_opp,
      hEC.isSymmetric (u (squareTri7Opp p)) (hu _) (u p) (hu _)]
  have h2 : (2 : ℝ) * ∑ p : Fin 4 × Fin 7, squareTri7BdyDiag p.1 μ p.2 *
        (w (u p) ⬝ᵥ F (u p) (u (squareTri7Opp p))) =
      ∑ p : Fin 4 × Fin 7, squareTri7BdyDiag p.1 μ p.2 * (ψ (u p) - ψ (u (squareTri7Opp p))) := by
    calc (2 : ℝ) * ∑ p, squareTri7BdyDiag p.1 μ p.2 * (w (u p) ⬝ᵥ F (u p) (u (squareTri7Opp p)))
        = (∑ p, squareTri7BdyDiag p.1 μ p.2 * (w (u p) ⬝ᵥ F (u p) (u (squareTri7Opp p)))) +
          (∑ p, squareTri7BdyDiag p.1 μ p.2 * (w (u p) ⬝ᵥ F (u p) (u (squareTri7Opp p)))) := by ring
      _ = (∑ p, squareTri7BdyDiag p.1 μ p.2 * (w (u p) ⬝ᵥ F (u p) (u (squareTri7Opp p)))) +
          (∑ p, -squareTri7BdyDiag p.1 μ p.2 *
            (w (u (squareTri7Opp p)) ⬝ᵥ F (u p) (u (squareTri7Opp p)))) := by
            congr 1
      _ = ∑ p, squareTri7BdyDiag p.1 μ p.2 * (ψ (u p) - ψ (u (squareTri7Opp p))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← hEC.tadmor_eq (hu p) (hu (squareTri7Opp p)), sub_dotProduct]; ring
  have h3 : (∑ p : Fin 4 × Fin 7, squareTri7BdyDiag p.1 μ p.2 *
        ψ (u (squareTri7Opp p))) =
      -∑ p : Fin 4 × Fin 7, squareTri7BdyDiag p.1 μ p.2 * ψ (u p) := by
    refine (oppEquiv.sum_comp (fun p ↦ squareTri7BdyDiag p.1 μ p.2 *
      ψ (u (squareTri7Opp p)))).symm.trans ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change squareTri7BdyDiag (squareTri7Opp p).1 μ (squareTri7Opp p).2 *
      ψ (u (squareTri7Opp (squareTri7Opp p))) = _
    rw [squareTri7Opp_involutive p, squareTri7BdyDiag_opp]; ring
  have hsplit : (∑ p : Fin 4 × Fin 7, squareTri7BdyDiag p.1 μ p.2 *
        (ψ (u p) - ψ (u (squareTri7Opp p)))) =
      (2 : ℝ) * ∑ p : Fin 4 × Fin 7, squareTri7BdyDiag p.1 μ p.2 * ψ (u p) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, h3]; ring
  linarith

private lemma surfDiss_entropy_sum_eq {γ : ℝ} (u : Fin 4 × Fin 7 → Fin 4 → ℝ) :
    (∑ p : Fin 4 × Fin 7, squareTri7BdyWeight p.2 *
        (euler2DEntropyVar γ (u p) ⬝ᵥ
          (euler2DEntropyVar γ (u p) - euler2DEntropyVar γ (u (squareTri7Opp p))))) =
      (2⁻¹ : ℝ) * ∑ p : Fin 4 × Fin 7, squareTri7BdyWeight p.2 * ∑ c : Fin 4,
        (euler2DEntropyVar γ (u p) c - euler2DEntropyVar γ (u (squareTri7Opp p)) c) ^ 2 := by
  let w := euler2DEntropyVar γ
  have hsym : (∑ p : Fin 4 × Fin 7, squareTri7BdyWeight p.2 *
        (w (u p) ⬝ᵥ (w (u p) - w (u (squareTri7Opp p))))) =
      ∑ p : Fin 4 × Fin 7, squareTri7BdyWeight p.2 *
        (w (u (squareTri7Opp p)) ⬝ᵥ (w (u (squareTri7Opp p)) - w (u p))) := by
    refine (oppEquiv.sum_comp (fun p ↦ squareTri7BdyWeight p.2 *
      (w (u p) ⬝ᵥ (w (u p) - w (u (squareTri7Opp p)))))).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change squareTri7BdyWeight (squareTri7Opp p).2 * (w (u (squareTri7Opp p)) ⬝ᵥ
      (w (u (squareTri7Opp p)) - w (u (squareTri7Opp (squareTri7Opp p))))) = _
    rw [squareTri7Opp_involutive p, squareTri7BdyWeight_opp p.1 p.2]
  have h2 : (2 : ℝ) * ∑ p : Fin 4 × Fin 7, squareTri7BdyWeight p.2 *
        (w (u p) ⬝ᵥ (w (u p) - w (u (squareTri7Opp p)))) =
      ∑ p : Fin 4 × Fin 7, squareTri7BdyWeight p.2 * ∑ c : Fin 4,
        (w (u p) c - w (u (squareTri7Opp p)) c) ^ 2 := by
    calc (2 : ℝ) * ∑ p, squareTri7BdyWeight p.2 * (w (u p) ⬝ᵥ (w (u p) - w (u (squareTri7Opp p))))
        = (∑ p, squareTri7BdyWeight p.2 * (w (u p) ⬝ᵥ (w (u p) - w (u (squareTri7Opp p))))) +
          (∑ p, squareTri7BdyWeight p.2 * (w (u (squareTri7Opp p)) ⬝ᵥ
            (w (u (squareTri7Opp p)) - w (u p)))) := by
            rw [← hsym]; ring
      _ = ∑ p, squareTri7BdyWeight p.2 *
            ∑ c : Fin 4, (w (u p) c - w (u (squareTri7Opp p)) c) ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [dotProduct, Pi.sub_apply]
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_; ring
  linarith

/-- Exact global entropy dissipation rate of `euler2DSBPResidual γ τ` on the 4-triangle mesh
for any $\gamma > 1$ and admissible nodal states (`template.tex:543-552, 756-760`). -/
theorem euler2DSBPResidual_entropyRate_eq {γ : ℝ} (hγ : 1 < γ) (τ : ℝ)
    {u : Fin 4 → Fin 7 × Fin 4 → ℝ} (hadm : ∀ k q, nodalSlice (u k) q ∈ euler2DAdmissibleSet) :
    (∑ k : Fin 4, liftNodeMap (euler2DEntropyVar γ) (u k) ⬝ᵥ
        (sysNormMatrix 4 (Matrix.diagonal (squareTri7Weights k)) *ᵥ euler2DSBPResidual γ τ u k)) =
      (4⁻¹ : ℝ) * τ * ∑ p : Fin 4 × Fin 7, squareTri7BdyWeight p.2 * ∑ c : Fin 4,
        (euler2DEntropyVar γ (nodalSlice (u p.1) p.2) c -
          euler2DEntropyVar γ (nodalSlice (u (squareTri7Opp p).1) (squareTri7Opp p).2) c) ^ 2 := by
  let uPair : Fin 4 × Fin 7 → Fin 4 → ℝ := fun p ↦ nodalSlice (u p.1) p.2
  have hadmPair : ∀ p, uPair p ∈ euler2DAdmissibleSet := fun p ↦ hadm p.1 p.2
  have hECX := isEntropyConservativeFlux_ismailRoe2DFluxX hγ
  have hECY := isEntropyConservativeFlux_ismailRoe2DFluxY hγ
  have hnode : ∀ k q, squareTri7Weights k q *
      (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ nodalSlice (euler2DSBPResidual γ τ u k) q) =
      (∑ r : Fin 7, 2 * squareTri7SkewMatrix k 0 q r *
        (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ
          ismailRoe2DFluxX γ (uPair (k, q)) (uPair (k, r)))) +
      (∑ r : Fin 7, 2 * squareTri7SkewMatrix k 1 q r *
        (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ
          ismailRoe2DFluxY γ (uPair (k, q)) (uPair (k, r)))) +
      squareTri7BdyDiag k 0 q *
        (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ
          ismailRoe2DFluxX γ (uPair (k, q)) (uPair (squareTri7Opp (k, q)))) +
      squareTri7BdyDiag k 1 q *
        (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ
          ismailRoe2DFluxY γ (uPair (k, q)) (uPair (squareTri7Opp (k, q)))) +
      (2⁻¹ : ℝ) * τ * (squareTri7BdyWeight q * (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ
        (euler2DEntropyVar γ (uPair (k, q)) -
          euler2DEntropyVar γ (uPair (squareTri7Opp (k, q)))))) := by
    intro k q
    have hw_ne : squareTri7Weights k q ≠ 0 := (squareTri7Weights_pos k q).ne'
    rw [dotProduct, Finset.mul_sum]
    have hmul : ∀ i : Fin 4, squareTri7Weights k q *
        (euler2DEntropyVar γ (uPair (k, q)) i *
          nodalSlice (euler2DSBPResidual γ τ u k) q i) =
        euler2DEntropyVar γ (uPair (k, q)) i *
          ((∑ r : Fin 7, 2 * squareTri7SkewMatrix k 0 q r *
            ismailRoe2DFluxX γ (uPair (k, q)) (uPair (k, r)) i) +
          (∑ r : Fin 7, 2 * squareTri7SkewMatrix k 1 q r *
            ismailRoe2DFluxY γ (uPair (k, q)) (uPair (k, r)) i) +
          (squareTri7BdyDiag k 0 q *
            ismailRoe2DFluxX γ (uPair (k, q)) (uPair (squareTri7Opp (k, q))) i +
          squareTri7BdyDiag k 1 q *
            ismailRoe2DFluxY γ (uPair (k, q)) (uPair (squareTri7Opp (k, q))) i) +
          -(2⁻¹ : ℝ) * squareTri7BdyWeight q * τ *
            (euler2DEntropyVar γ (uPair (squareTri7Opp (k, q))) i -
              euler2DEntropyVar γ (uPair (k, q)) i)) := fun i ↦ by
      rw [nodalSlice_apply, euler2DSBPResidual_def]
      dsimp only
      rw [mul_left_comm, mul_inv_cancel_left₀ hw_ne]
    simp_rw [hmul, mul_add, Finset.sum_add_distrib]
    have hvx : (∑ i : Fin 4, euler2DEntropyVar γ (uPair (k, q)) i * ∑ r : Fin 7,
        2 * squareTri7SkewMatrix k 0 q r *
          ismailRoe2DFluxX γ (uPair (k, q)) (uPair (k, r)) i) =
        ∑ r : Fin 7, 2 * squareTri7SkewMatrix k 0 q r * (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ
          ismailRoe2DFluxX γ (uPair (k, q)) (uPair (k, r))) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hvy : (∑ i : Fin 4, euler2DEntropyVar γ (uPair (k, q)) i * ∑ r : Fin 7,
        2 * squareTri7SkewMatrix k 1 q r *
          ismailRoe2DFluxY γ (uPair (k, q)) (uPair (k, r)) i) =
        ∑ r : Fin 7, 2 * squareTri7SkewMatrix k 1 q r * (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ
          ismailRoe2DFluxY γ (uPair (k, q)) (uPair (k, r))) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsurfX : (∑ i : Fin 4, euler2DEntropyVar γ (uPair (k, q)) i * (squareTri7BdyDiag k 0 q *
        ismailRoe2DFluxX γ (uPair (k, q)) (uPair (squareTri7Opp (k, q))) i)) =
        squareTri7BdyDiag k 0 q * (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ
          ismailRoe2DFluxX γ (uPair (k, q)) (uPair (squareTri7Opp (k, q)))) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsurfY : (∑ i : Fin 4, euler2DEntropyVar γ (uPair (k, q)) i * (squareTri7BdyDiag k 1 q *
        ismailRoe2DFluxY γ (uPair (k, q)) (uPair (squareTri7Opp (k, q))) i)) =
        squareTri7BdyDiag k 1 q * (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ
          ismailRoe2DFluxY γ (uPair (k, q)) (uPair (squareTri7Opp (k, q)))) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiss : (∑ i : Fin 4, euler2DEntropyVar γ (uPair (k, q)) i *
        (-(2⁻¹ : ℝ) * squareTri7BdyWeight q * τ *
          (euler2DEntropyVar γ (uPair (squareTri7Opp (k, q))) i -
            euler2DEntropyVar γ (uPair (k, q)) i))) =
        (2⁻¹ : ℝ) * τ * (squareTri7BdyWeight q * (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ
          (euler2DEntropyVar γ (uPair (k, q)) -
            euler2DEntropyVar γ (uPair (squareTri7Opp (k, q)))))) := by
      simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hvx, hvy, hsurfX, hsurfY, hdiss]; ring
  simp_rw [sysNormMatrix_diagonal_dotProduct, nodalSlice_liftNodeMap]
  change (∑ k : Fin 4, ∑ q : Fin 7, squareTri7Weights k q *
    (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ nodalSlice (euler2DSBPResidual γ τ u k) q)) = _
  simp_rw [hnode, Finset.sum_add_distrib]
  have hVX : (∑ k : Fin 4, ∑ q : Fin 7, ∑ r : Fin 7, 2 * squareTri7SkewMatrix k 0 q r *
      (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ ismailRoe2DFluxX γ (uPair (k, q)) (uPair (k, r)))) =
      -∑ p : Fin 4 × Fin 7, squareTri7BdyDiag p.1 0 p.2 *
        fluxPotential (euler2DFluxX γ) (euler2DEntropyFluxX γ) (euler2DEntropyVar γ) (uPair p) := by
    calc (∑ k : Fin 4, ∑ q : Fin 7, ∑ r : Fin 7, 2 * squareTri7SkewMatrix k 0 q r *
          (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ ismailRoe2DFluxX γ (uPair (k, q)) (uPair (k, r))))
        = ∑ k : Fin 4, -∑ q : Fin 7, squareTri7BdyDiag k 0 q *
            fluxPotential (euler2DFluxX γ) (euler2DEntropyFluxX γ) (euler2DEntropyVar γ)
              (uPair (k, q)) :=
          Finset.sum_congr rfl fun k _ ↦ vol_entropy_sum_eq k 0 hECX (fun q ↦ hadm k q)
      _ = -∑ p : Fin 4 × Fin 7, squareTri7BdyDiag p.1 0 p.2 *
            fluxPotential (euler2DFluxX γ) (euler2DEntropyFluxX γ) (euler2DEntropyVar γ)
              (uPair p) := by
          rw [Finset.sum_neg_distrib, ← Fintype.sum_prod_type']
  have hVY : (∑ k : Fin 4, ∑ q : Fin 7, ∑ r : Fin 7, 2 * squareTri7SkewMatrix k 1 q r *
      (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ ismailRoe2DFluxY γ (uPair (k, q)) (uPair (k, r)))) =
      -∑ p : Fin 4 × Fin 7, squareTri7BdyDiag p.1 1 p.2 *
        fluxPotential (euler2DFluxY γ) (euler2DEntropyFluxY γ) (euler2DEntropyVar γ) (uPair p) := by
    calc (∑ k : Fin 4, ∑ q : Fin 7, ∑ r : Fin 7, 2 * squareTri7SkewMatrix k 1 q r *
          (euler2DEntropyVar γ (uPair (k, q)) ⬝ᵥ ismailRoe2DFluxY γ (uPair (k, q)) (uPair (k, r))))
        = ∑ k : Fin 4, -∑ q : Fin 7, squareTri7BdyDiag k 1 q *
            fluxPotential (euler2DFluxY γ) (euler2DEntropyFluxY γ) (euler2DEntropyVar γ)
              (uPair (k, q)) :=
          Finset.sum_congr rfl fun k _ ↦ vol_entropy_sum_eq k 1 hECY (fun q ↦ hadm k q)
      _ = -∑ p : Fin 4 × Fin 7, squareTri7BdyDiag p.1 1 p.2 *
            fluxPotential (euler2DFluxY γ) (euler2DEntropyFluxY γ) (euler2DEntropyVar γ)
              (uPair p) := by
          rw [Finset.sum_neg_distrib, ← Fintype.sum_prod_type']
  have hSX := surfEC_entropy_sum_eq 0 hECX hadmPair
  have hSY := surfEC_entropy_sum_eq 1 hECY hadmPair
  have hDiss := surfDiss_entropy_sum_eq (γ := γ) uPair
  rw [hVX, hVY]
  simp_rw [← Fintype.sum_prod_type']
  rw [hSX, hSY, ← Finset.mul_sum, hDiss]
  ring

/-- Entropy conservation of `euler2DSBPResidual γ 0` on the 4-triangle mesh for $\gamma > 1$. -/
theorem isEntropyConservativeSBP_euler2DSBPResidual {γ : ℝ} (hγ : 1 < γ) :
    IsEntropyConservativeSBP squareTri7Weights euler2DAdmissibleSet (euler2DEntropyVar γ)
      (euler2DSBPResidual γ 0) := by
  rw [isEntropyConservativeSBP_iff]
  refine ⟨squareTri7Weights_pos, fun u hadm ↦ ?_⟩
  rw [euler2DSBPResidual_entropyRate_eq hγ 0 hadm]; ring

/-- Entropy stability of `euler2DSBPResidual γ τ` on the 4-triangle mesh for $\gamma > 1$ and
`0 ≤ τ`. -/
theorem isEntropyStableSBP_euler2DSBPResidual {γ τ : ℝ} (hγ : 1 < γ) (hτ : 0 ≤ τ) :
    IsEntropyStableSBP squareTri7Weights euler2DAdmissibleSet (euler2DEntropyVar γ)
      (euler2DSBPResidual γ τ) := by
  rw [isEntropyStableSBP_iff]
  refine ⟨squareTri7Weights_pos, fun u hadm ↦ ?_⟩
  rw [euler2DSBPResidual_entropyRate_eq hγ τ hadm]
  refine mul_nonneg (mul_nonneg (by norm_num) hτ) (Finset.sum_nonneg fun p _ ↦ ?_)
  exact mul_nonneg (squareTri7BdyWeight_nonneg p.2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! ### 2. Exact Jacobian and Positive-Definiteness of `euler2DConsOfEntropyVar` (§4.3, §5.5) -/

private def rhoOfW (γ : ℝ) (w : Fin 4 → ℝ) : ℝ :=
  Real.exp (-((γ - (γ - 1) * (w 0 - ((w 1) ^ 2 + (w 2) ^ 2) / (2 * w 3))) +
    Real.log (-w 3)) / (γ - 1))

private def pOfW (γ : ℝ) (w : Fin 4 → ℝ) : ℝ := rhoOfW γ w / (-w 3)

private def euler2DJacVec₀ (γ : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let z := -w 3; let u := w 1 / z; let v := w 2 / z
  ![1, u, v, 1 / ((γ - 1) * z) + (u ^ 2 + v ^ 2) / 2]

private def euler2DJacVec₁ (w : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 1, 0, w 1 / (-w 3)]
private def euler2DJacVec₂ (w : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 0, 1, w 2 / (-w 3)]
private def euler2DJacVec₃ : Fin 4 → ℝ := ![0, 0, 0, 1]

private def outer4 (a : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ a i * a j

/-- Exact symmetric rank-1 congruence form of the Jacobian $\partial \bm{\mathcal{U}} /
\partial \bm{\mathcal{W}}$ for the 2D compressible Euler equations (`template.tex:880-885`). -/
def euler2DConsJacMatrix (γ : ℝ) (w : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ρ := rhoOfW γ w; let p := pOfW γ w
  let a₀ := euler2DJacVec₀ γ w; let a₁ := euler2DJacVec₁ w; let a₂ := euler2DJacVec₂ w
  ρ • outer4 a₀ + p • outer4 a₁ + p • outer4 a₂ + (p / ((γ - 1) * (-w 3))) • outer4 euler2DJacVec₃

private lemma rhoOfW_pos (γ : ℝ) (w : Fin 4 → ℝ) : 0 < rhoOfW γ w := Real.exp_pos _

private lemma pOfW_pos {γ : ℝ} {w : Fin 4 → ℝ} (hw : w ∈ euler2DEntropyVarDom) : 0 < pOfW γ w :=
  div_pos (rhoOfW_pos γ w) (neg_pos.mpr ((mem_euler2DEntropyVarDom_iff w).mp hw))

private lemma hasFDerivAt_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / (g x) ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x :=
    ((hasFDerivAt_inv hg0).comp x hg).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp [ContinuousLinearMap.toSpanSingleton_apply]; ring)
  refine ((hf.mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    (div_eq_mul_inv (f y) (g y)).symm)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  field_simp [hg0]; ring

private lemma hasFDerivAt_div_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (c : ℝ) :
    HasFDerivAt (fun y ↦ f y / c) (c⁻¹ • f') x := by
  simpa only [div_eq_inv_mul] using hf.const_mul c⁻¹

private lemma hasFDerivAt_rhoOfW {γ : ℝ} (hγ : 1 < γ) {w : Fin 4 → ℝ}
    (hw : w ∈ euler2DEntropyVarDom) :
    HasFDerivAt (rhoOfW γ)
      (rhoOfW γ w • ∑ j : Fin 4, euler2DJacVec₀ γ w j • coord4 j) w := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hw3_neg : w 3 < 0 := (mem_euler2DEntropyVarDom_iff w).mp hw
  have hw3_ne : w 3 ≠ 0 := hw3_neg.ne
  have hneg3_pos : 0 < -w 3 := neg_pos.mpr hw3_neg
  have hkin : HasFDerivAt (fun y : Fin 4 → ℝ ↦ ((y 1) ^ 2 + (y 2) ^ 2) / (2 * y 3)) _ w :=
    hasFDerivAt_div
      ((((coord4 1).hasFDerivAt (x := w)).pow 2).add (((coord4 2).hasFDerivAt (x := w)).pow 2))
      ((coord4 3).hasFDerivAt (x := w) |>.const_mul 2) (by linarith)
  have hs_fd : HasFDerivAt
      (fun y : Fin 4 → ℝ ↦ γ - (γ - 1) * (y 0 - ((y 1) ^ 2 + (y 2) ^ 2) / (2 * y 3))) _ w :=
    (hasFDerivAt_const γ w).sub
      ((((coord4 0).hasFDerivAt (x := w)).sub hkin).const_mul (γ - 1))
  have hlog_fd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.log (-y 3)) _ w :=
    ((-coord4 3).hasFDerivAt (x := w)).log hneg3_pos.ne'
  have hexp_fd : HasFDerivAt (rhoOfW γ) _ w :=
    ((hasFDerivAt_div_const (hs_fd.add hlog_fd).neg (γ - 1)).exp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hexp_fd.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  simp only [smul_apply, neg_apply, sub_apply, add_apply, zero_apply, sum_apply,
    ContinuousLinearMap.proj_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul, coord4,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [Fin.sum_univ_four, ← show rhoOfW γ w = Real.exp (-((γ - (γ - 1) * (w 0 -
    ((w 1) ^ 2 + (w 2) ^ 2) / (2 * w 3))) + Real.log (-w 3)) / (γ - 1)) from rfl]
  simp only [euler2DJacVec₀, vec4_zero, vec4_one, vec4_two, vec4_three]
  field_simp [hγ1, hw3_ne]; ring

private lemma hasFDerivAt_fin4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ f₃ : E → ℝ} {d₀ d₁ d₂ d₃ : E →L[ℝ] ℝ} {x : E}
    (h0 : HasFDerivAt f₀ d₀ x) (h1 : HasFDerivAt f₁ d₁ x)
    (h2 : HasFDerivAt f₂ d₂ x) (h3 : HasFDerivAt f₃ d₃ x) :
    HasFDerivAt (fun y ↦ ![f₀ y, f₁ y, f₂ y, f₃ y])
      (ContinuousLinearMap.pi ![d₀, d₁, d₂, d₃]) x := by
  rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption

/-- Exact Fréchet derivative of `euler2DConsOfEntropyVar γ` on `euler2DEntropyVarDom` for
$\gamma > 1$, given by `euler2DConsJacMatrix γ w`. -/
theorem hasFDerivAt_euler2DConsOfEntropyVar {γ : ℝ} (hγ : 1 < γ) {w : Fin 4 → ℝ}
    (hw : w ∈ euler2DEntropyVarDom) :
    HasFDerivAt (euler2DConsOfEntropyVar γ)
      ((euler2DConsJacMatrix γ w).mulVecLin.toContinuousLinearMap) w := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hw3_neg : w 3 < 0 := (mem_euler2DEntropyVarDom_iff w).mp hw
  have hw3_ne : w 3 ≠ 0 := hw3_neg.ne
  have hz_ne : -w 3 ≠ 0 := (neg_pos.mpr hw3_neg).ne'
  have hρ_ne : rhoOfW γ w ≠ 0 := (rhoOfW_pos γ w).ne'
  have hρ := hasFDerivAt_rhoOfW hγ hw
  have hp := hasFDerivAt_div hρ ((-coord4 3).hasFDerivAt (x := w)) hz_ne
  have hm1 := hp.mul ((coord4 1).hasFDerivAt (x := w))
  have hm2 := hp.mul ((coord4 2).hasFDerivAt (x := w))
  have he := (hasFDerivAt_div_const hp (γ - 1)).add
    (hasFDerivAt_div ((hm1.pow 2).add (hm2.pow 2)) (hρ.const_mul 2) (by positivity))
  have hcomp : HasFDerivAt (euler2DConsOfEntropyVar γ) _ w :=
    (hasFDerivAt_fin4 hρ hm1 hm2 he).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by rw [euler2DConsOfEntropyVar_def]; rfl)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  ext i
  simp only [ContinuousLinearMap.pi_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    euler2DConsJacMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outer4,
    Matrix.of_apply, euler2DJacVec₀, euler2DJacVec₁, euler2DJacVec₂, euler2DJacVec₃]
  match i with
  | 0 =>
    simp only [vec4_zero, add_apply, smul_apply, ContinuousLinearMap.proj_apply, coord4,
      vec4_one, vec4_two, vec4_three, smul_eq_mul]
    ring
  | 1 =>
    simp only [vec4_one, add_apply, smul_apply, sub_apply, neg_apply,
      ContinuousLinearMap.proj_apply, coord4,
      vec4_zero, vec4_two, vec4_three, smul_eq_mul, pOfW]
    field_simp [hγ1, hw3_ne]; ring
  | 2 =>
    simp only [vec4_two, add_apply, smul_apply, sub_apply, neg_apply,
      ContinuousLinearMap.proj_apply, coord4,
      vec4_zero, vec4_one, vec4_three, smul_eq_mul, pOfW]
    field_simp [hγ1, hw3_ne]; ring
  | 3 =>
    simp only [vec4_three, add_apply, smul_apply, sub_apply, neg_apply,
      ContinuousLinearMap.proj_apply, coord4, Pi.add_apply, Pi.mul_apply,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      vec4_zero, vec4_one, vec4_two, smul_eq_mul, pOfW]
    field_simp [hγ1, hw3_ne, hρ_ne]; ring

/-- Entrywise equality `vecJacobian (euler2DConsOfEntropyVar γ) w = euler2DConsJacMatrix γ w`. -/
theorem vecJacobian_euler2DConsOfEntropyVar_eq {γ : ℝ} (hγ : 1 < γ) {w : Fin 4 → ℝ}
    (hw : w ∈ euler2DEntropyVarDom) :
    vecJacobian (euler2DConsOfEntropyVar γ) w = euler2DConsJacMatrix γ w := by
  have hfd := hasFDerivAt_euler2DConsOfEntropyVar hγ hw
  ext i j
  have hcomp := (coord4 i).hasFDerivAt.comp w hfd
  rw [vecJacobian_apply, show (fun v ↦ euler2DConsOfEntropyVar γ v i) = coord4 i ∘
    euler2DConsOfEntropyVar γ from rfl, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec_single,
    op_smul_eq_smul, one_smul, Matrix.col_apply]

/-- Positive definiteness of $\partial \bm{\mathcal{U}} / \partial \bm{\mathcal{W}}$ on
`euler2DEntropyVarDom` for all $\gamma > 1$ (`template.tex:880-885`). -/
theorem posDef_vecJacobian_euler2DConsOfEntropyVar {γ : ℝ} (hγ : 1 < γ) {w : Fin 4 → ℝ}
    (hw : w ∈ euler2DEntropyVarDom) :
    (vecJacobian (euler2DConsOfEntropyVar γ) w).PosDef := by
  rw [vecJacobian_euler2DConsOfEntropyVar_eq hγ hw, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, euler2DConsJacMatrix, Matrix.add_apply,
      Matrix.smul_apply, outer4, Matrix.of_apply, smul_eq_mul]
    ring
  · have hquad : ∀ a : Fin 4 → ℝ, x ⬝ᵥ (outer4 a *ᵥ x) = (a ⬝ᵥ x) ^ 2 := fun a ↦ by
      simp only [dotProduct, Matrix.mulVec, outer4, Matrix.of_apply, Fin.sum_univ_four]; ring
    have hsum : star x ⬝ᵥ (euler2DConsJacMatrix γ w *ᵥ x) =
        rhoOfW γ w * (euler2DJacVec₀ γ w ⬝ᵥ x) ^ 2 + pOfW γ w * (euler2DJacVec₁ w ⬝ᵥ x) ^ 2 +
        pOfW γ w * (euler2DJacVec₂ w ⬝ᵥ x) ^ 2 +
        (pOfW γ w / ((γ - 1) * (-w 3))) * (euler2DJacVec₃ ⬝ᵥ x) ^ 2 := by
      simp only [star_trivial, euler2DConsJacMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, hquad]
    have hρ : 0 < rhoOfW γ w := rhoOfW_pos γ w
    have hp : 0 < pOfW γ w := pOfW_pos hw
    have hc3 : 0 < pOfW γ w / ((γ - 1) * (-w 3)) :=
      div_pos hp (mul_pos (sub_pos.mpr hγ) (neg_pos.mpr ((mem_euler2DEntropyVarDom_iff w).mp hw)))
    have hnonzero : euler2DJacVec₀ γ w ⬝ᵥ x ≠ 0 ∨ euler2DJacVec₁ w ⬝ᵥ x ≠ 0 ∨
        euler2DJacVec₂ w ⬝ᵥ x ≠ 0 ∨ euler2DJacVec₃ ⬝ᵥ x ≠ 0 := by
      by_contra h0; push Not at h0; rcases h0 with ⟨h0, h1, h2, h3⟩
      simp only [dotProduct, Fin.sum_univ_four, euler2DJacVec₀, euler2DJacVec₁, euler2DJacVec₂,
        euler2DJacVec₃, vec4_zero, vec4_one, vec4_two, vec4_three] at h0 h1 h2 h3
      have hx3 : x 3 = 0 := by linarith
      have hx2 : x 2 = 0 := by rw [hx3, mul_zero, add_zero] at h2; linarith
      have hx1 : x 1 = 0 := by rw [hx3, mul_zero, add_zero] at h1; linarith
      have hx0 : x 0 = 0 := by rw [hx1, hx2, hx3, mul_zero, mul_zero, mul_zero] at h0; linarith
      exact hx (fin4_ext_iff.mpr ⟨hx0, hx1, hx2, hx3⟩)
    rw [hsum]
    have ht0 : 0 ≤ rhoOfW γ w * (euler2DJacVec₀ γ w ⬝ᵥ x) ^ 2 :=
      mul_nonneg hρ.le (sq_nonneg _)
    have ht1 : 0 ≤ pOfW γ w * (euler2DJacVec₁ w ⬝ᵥ x) ^ 2 := mul_nonneg hp.le (sq_nonneg _)
    have ht2 : 0 ≤ pOfW γ w * (euler2DJacVec₂ w ⬝ᵥ x) ^ 2 := mul_nonneg hp.le (sq_nonneg _)
    have ht3 : 0 ≤ pOfW γ w / ((γ - 1) * (-w 3)) * (euler2DJacVec₃ ⬝ᵥ x) ^ 2 :=
      mul_nonneg hc3.le (sq_nonneg _)
    rcases hnonzero with h | h | h | h
    · linarith [mul_pos hρ (sq_pos_of_ne_zero h)]
    · linarith [mul_pos hp (sq_pos_of_ne_zero h)]
    · linarith [mul_pos hp (sq_pos_of_ne_zero h)]
    · linarith [mul_pos hc3 (sq_pos_of_ne_zero h)]

/-! ### 3. Joint Non-Constant 2D Euler + 4-Triangle SBP-$\Gamma$ Instantiations -/

/-- 7-node element prolongation matrix $\mathsf{P}_k \in \mathbb{R}^{7 \times 4}$ on triangle
`k : Fin 4` of the unit-square tessellation (`squareTriElem`). -/
def squareTri7Prolong (k : Fin 4) : Matrix (Fin 7) (Fin 4) ℝ :=
  prolongationMatrix monomialBasis2D1 squareTriCentroids (squareStencil k) (squareTri7Nodes k)

theorem squareTri7Prolong_mulVec_one (k : Fin 4) : squareTri7Prolong k *ᵥ 1 = 1 := by
  have h1 : (1 : MvPolynomial (Fin 2) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
    rw [MvPolynomial.mem_restrictTotalDegree]; simp
  simpa [squareTri7Prolong, mvNodalEval_one] using
    prolongationMatrix_mulVec_mvNodalEval (squareTri7Nodes k) (isUnit_gram_squareTri k).2 h1

private def sq7VInv : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => !![3 / 2, -1, 1 / 2; 0, 3 / 2, -3 / 2; -3, 3 / 2, 3 / 2]
  | 1 => !![-3 / 2, 1 / 2, 2; 3, -3 / 2, -3 / 2; 0, 3 / 2, -3 / 2]
  | 2 => !![-3 / 2, 2, 1 / 2; 0, -3 / 2, 3 / 2; 3, -3 / 2, -3 / 2]
  | 3 => !![3 / 2, 1 / 2, -1; -3, 3 / 2, 3 / 2; 0, -3 / 2, 3 / 2]

private lemma dgdCoeffMatrix_squareTri_eq (k : Fin 4) :
    dgdCoeffMatrix monomialBasis2D1 squareTriCentroids (squareStencil k) = sq7VInv k := by
  let V := centroidVandermonde monomialBasis2D1 squareTriCentroids (squareStencil k)
  have hleft : sq7VInv k * V = 1 := by
    ext r s; fin_cases k <;> fin_cases r <;> fin_cases s <;> dsimp <;>
      simp [sq7VInv, V, centroidVandermonde_apply, squareStencil_eq, squareTriCentroids_eq,
        Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_gram_squareTri k).1
  have hVC : V * sq7VInv k = 1 := by
    have hinv : sq7VInv k = V⁻¹ := by
      rw [← Matrix.mul_one (sq7VInv k), ← Matrix.mul_nonsing_inv V hVdet, ← Matrix.mul_assoc,
        hleft, Matrix.one_mul]
    rw [hinv, Matrix.mul_nonsing_inv V hVdet]
  exact ((dgdCoeffMatrix_unique_of_mul_eq_one (Equiv.refl (Fin 3))
    (isUnit_gram_squareTri k).1 (sq7VInv k)).1 hVC).symm

private lemma squareTri7Prolong_col0_formula (k : Fin 4) (q : Fin 7) :
    squareTri7Prolong k q 0 =
      match k with
      | 0 => 3 / 2 - 3 * squareTri7Nodes k q 1
      | 1 => 2 - (3 / 2) * squareTri7Nodes k q 0 - (3 / 2) * squareTri7Nodes k q 1
      | 2 => 0
      | 3 => 1 / 2 + (3 / 2) * squareTri7Nodes k q 0 - (3 / 2) * squareTri7Nodes k q 1 := by
  rw [squareTri7Prolong, prolongationMatrix_def, dgdCoeffMatrix_squareTri_eq]
  have hev0 : evalMvPoly (monomialBasis2D1 0).1 (squareTri7Nodes k q) = 1 := by simp
  have hev1 : evalMvPoly (monomialBasis2D1 1).1 (squareTri7Nodes k q) =
      squareTri7Nodes k q 0 := by simp
  have hev2 : evalMvPoly (monomialBasis2D1 2).1 (squareTri7Nodes k q) =
      squareTri7Nodes k q 1 := by simp
  simp only [Matrix.mul_apply, Fin.sum_univ_three, mvVandermonde_apply, hev0, hev1, hev2]
  fin_cases k <;>
    simp [sq7VInv, stencilExtract_apply, squareStencil_eq] <;> ring

private lemma squareTri7Prolong_zero_one_zero : squareTri7Prolong 0 1 0 = 3 / 2 := by
  rw [squareTri7Prolong_col0_formula]
  simp [squareTri7Nodes_def, squareTri7Nodes₀_eq]

private lemma squareTri7Prolong_two_col_zero (q : Fin 7) : squareTri7Prolong 2 q 0 = 0 :=
  squareTri7Prolong_col0_formula 2 q

private lemma squareTri7Prolong_col0_sq_le (k : Fin 4) (q : Fin 7) :
    (squareTri7Prolong k q 0) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
  have hbounds : -1 ≤ squareTri7Prolong k q 0 ∧ squareTri7Prolong k q 0 ≤ 3 / 2 := by
    have hsqrt1 : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv0 : 0 < (Real.sqrt 3)⁻¹ := by positivity
    have hinv1 : (Real.sqrt 3)⁻¹ < 1 := by
      rw [← one_div]; exact (div_lt_one (by positivity)).2 hsqrt1
    have hq : 0 ≤ squareTri7Nodes₀ q 1 ∧ squareTri7Nodes₀ q 1 ≤ squareTri7Nodes₀ q 0 ∧
        squareTri7Nodes₀ q 0 + squareTri7Nodes₀ q 1 ≤ 1 := by
      rw [squareTri7Nodes₀_eq]
      fin_cases q <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, one_div] <;>
        refine ⟨?_, ?_, ?_⟩ <;> linarith [hinv0, hinv1]
    rw [squareTri7Prolong_col0_formula]
    match k with
    | 0 =>
      rw [squareTri7Nodes_def, rotPow_zero_apply]
      constructor <;> linarith [hq.1, hq.2.1, hq.2.2]
    | 1 =>
      simp only [squareTri7Nodes_def, rotPow_one_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor <;> linarith [hq.1, hq.2.1, hq.2.2]
    | 2 => norm_num
    | 3 =>
      simp only [squareTri7Nodes_def, rotPow_three_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor <;> linarith [hq.1, hq.2.1, hq.2.2]
  nlinarith [hbounds.1, hbounds.2]

/-- Explicit non-constant 2D Euler entropy-variable state on the 4-triangle mesh with an active
jump between element `0` and its periodic/interior neighbors. -/
def squareTri7EulerW0 : Fin 4 × Fin 4 → ℝ :=
  fun kc ↦ if kc.2 = 3 then -1 else if kc.1 = 0 ∧ kc.2 = 1 then 1 else 0

private lemma prolongedEntropyNode_squareTri7EulerW0_eq (k : Fin 4) (q : Fin 7) :
    prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 k q =
      ![0, squareTri7Prolong k q 0, 0, -1] := by
  rw [prolongedEntropyNode_eq_sum]
  have hsum1 : ∑ ν : Fin 4, squareTri7Prolong k q ν = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (squareTri7Prolong_mulVec_one k) q
  ext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nodalSlice_apply, squareTri7EulerW0]
  fin_cases c
  · simp
  · simp
  · simp
  · simp [hsum1]

/-- Admissibility of `squareTri7EulerW0` at every 7-node SBP quadrature point. -/
theorem prolongedEntropyNode_squareTri7EulerW0_mem_dom (k : Fin 4) (q : Fin 7) :
    prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 k q ∈ euler2DEntropyVarDom := by
  rw [prolongedEntropyNode_squareTri7EulerW0_eq, mem_euler2DEntropyVarDom_iff, vec4_three]
  norm_num

/-- Non-vanishing entropy-variable spatial rate at `squareTri7EulerW0` for `0 < τ`. -/
private lemma dgdSpatialEntropyRate_squareTri7EulerW0_pos (τ : ℝ) (hτ : 0 < τ) :
    0 < dgdSpatialEntropyRate squareTri7Prolong squareTri7Weights
      (euler2DConsOfEntropyVar (7 / 5)) (euler2DSBPResidual (7 / 5) τ) squareTri7EulerW0 := by
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hadm : ∀ k q, euler2DConsOfEntropyVar (7 / 5)
      (prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 k q) ∈ euler2DAdmissibleSet :=
    fun k q ↦ euler2DConsOfEntropyVar_mem_admissible hγ
      (prolongedEntropyNode_squareTri7EulerW0_mem_dom k q)
  have hinv : ∀ k q, euler2DEntropyVar (7 / 5) (euler2DConsOfEntropyVar (7 / 5)
      (prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 k q)) =
      prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 k q := fun k q ↦
    euler2DEntropyVar_consOfEntropyVar hγ (prolongedEntropyNode_squareTri7EulerW0_mem_dom k q)
  rw [dgdSpatialEntropyRate_eq_sum]
  simp_rw [← liftNodeMap_prolongedConsVec_eq hinv]
  rw [euler2DSBPResidual_entropyRate_eq hγ τ (fun k q ↦ by
    rw [nodalSlice_prolongedConsVec]; exact hadm k q)]
  simp_rw [nodalSlice_prolongedConsVec, hinv]
  have hnonneg : ∀ p : Fin 4 × Fin 7, 0 ≤ squareTri7BdyWeight p.2 * ∑ c : Fin 4,
      (prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 p.1 p.2 c -
        prolongedEntropyNode squareTri7Prolong squareTri7EulerW0
          (squareTri7Opp p).1 (squareTri7Opp p).2 c) ^ 2 := fun p ↦
    mul_nonneg (squareTri7BdyWeight_nonneg p.2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h01_pos : 0 < squareTri7BdyWeight (1 : Fin 7) * ∑ c : Fin 4,
      (prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 0 1 c -
        prolongedEntropyNode squareTri7Prolong squareTri7EulerW0
          (squareTri7Opp (0, 1)).1 (squareTri7Opp (0, 1)).2 c) ^ 2 := by
    have hopp : squareTri7Opp ((0 : Fin 4), (1 : Fin 7)) = (2, 2) := by
      rw [squareTri7Opp_eq]; simp
    rw [hopp]
    have hc1 : (prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 0 1 1 -
        prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 2 2 1) ^ 2 = (3 / 2) ^ 2 := by
      rw [prolongedEntropyNode_squareTri7EulerW0_eq, prolongedEntropyNode_squareTri7EulerW0_eq,
        vec4_one, vec4_one, squareTri7Prolong_zero_one_zero, squareTri7Prolong_two_col_zero]
      norm_num
    have hle : (prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 0 1 1 -
        prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 2 2 1) ^ 2 ≤
        ∑ c : Fin 4, (prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 0 1 c -
          prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 2 2 c) ^ 2 :=
      Finset.single_le_sum
        (f := fun c : Fin 4 ↦
          (prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 0 1 c -
            prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 2 2 c) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 4))
    have hsum_pos : 0 < ∑ c : Fin 4,
        (prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 0 1 c -
          prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 2 2 c) ^ 2 :=
      lt_of_lt_of_le (by rw [hc1]; positivity) hle
    exact mul_pos (squareTri7BdyWeight_pos_of_ne_zero (by decide)) hsum_pos
  exact mul_pos (mul_pos (by norm_num) hτ) (lt_of_lt_of_le h01_pos
    (Finset.single_le_sum (fun p _ ↦ hnonneg p) (Finset.mem_univ ((0 : Fin 4), (1 : Fin 7)))))

/-- Positive definiteness of the global linearized 2D Euler DGD mass Jacobian $\tilde{\mathsf{M}}$
on `squareTriElem` for any admissible entropy state (`template.tex:880-885`). -/
theorem squareTri7_euler2D_posDef_massJacobian {γ : ℝ} (hγ : 1 < γ)
    {wtilde : Fin 4 × Fin 4 → ℝ}
    (hw : ∀ k q, prolongedEntropyNode squareTri7Prolong wtilde k q ∈ euler2DEntropyVarDom) :
    (dgdMassJacobian squareTri7Prolong squareTri7Weights fun k ↦ nodalBlockDiag fun q ↦
      vecJacobian (euler2DConsOfEntropyVar γ)
        (prolongedEntropyNode squareTri7Prolong wtilde k q)).PosDef :=
  posDef_dgdMassJacobian squareTri7Weights_pos
    (fun k q ↦ posDef_vecJacobian_euler2DConsOfEntropyVar hγ (hw k q))
    rank_stackedProlongationTranspose_squareTri7

/-- Invertibility of the global linearized 2D Euler DGD mass Jacobian $\tilde{\mathsf{M}}$ on
`squareTriElem` for any admissible entropy state (`template.tex:876-885`). -/
theorem squareTri7_euler2D_isUnit_massJacobian {γ : ℝ} (hγ : 1 < γ)
    {wtilde : Fin 4 × Fin 4 → ℝ}
    (hw : ∀ k q, prolongedEntropyNode squareTri7Prolong wtilde k q ∈ euler2DEntropyVarDom) :
    IsUnit (dgdMassJacobian squareTri7Prolong squareTri7Weights fun k ↦ nodalBlockDiag fun q ↦
      vecJacobian (euler2DConsOfEntropyVar γ)
        (prolongedEntropyNode squareTri7Prolong wtilde k q)) :=
  (squareTri7_euler2D_posDef_massJacobian hγ hw).isUnit

/-- **Remark 7** (`\label{remark:explicit}`, `template.tex:682-688`) instantiated directly on the
2D compressible Euler equations and 4-triangle mesh: the Jacobian of `dgdForwardEulerResidual`
varies between distinct admissible states `squareTri7EulerW0` and `w₁`. -/
theorem squareTri7_euler2D_forwardEuler_nonconstant_jacobian :
    let w₀ := squareTri7EulerW0
    let w₁ : Fin 4 × Fin 4 → ℝ := fun kc ↦ squareTri7EulerW0 kc + if kc.2 = 0 then 1 else 0
    let U := euler2DConsOfEntropyVar (7 / 5)
    let r := euler2DSBPResidual (7 / 5) 1
    fderiv ℝ (fun w ↦ dgdForwardEulerResidual squareTri7Prolong squareTri7Weights U r 1 w₀ w)
        w₀ ≠
      fderiv ℝ (fun w ↦ dgdForwardEulerResidual squareTri7Prolong squareTri7Weights U r 1 w₀ w)
        w₁ := by
  intro w₀ w₁ U r
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  let e₀ : Fin 4 × Fin 4 → ℝ := fun kc ↦ if kc.2 = 0 then 1 else 0
  have hw₁_node : ∀ k q, prolongedEntropyNode squareTri7Prolong w₁ k q =
      ![1, squareTri7Prolong k q 0, 0, -1] := fun k q ↦ by
    have hadd : w₁ = w₀ + e₀ := rfl
    rw [hadd, prolongedEntropyNode_eq_sum]
    have hsum1 : ∑ ν : Fin 4, squareTri7Prolong k q ν = 1 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun (squareTri7Prolong_mulVec_one k) q
    ext c; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nodalSlice_apply, Pi.add_apply,
      w₀, squareTri7EulerW0, e₀]
    fin_cases c
    · simp [hsum1]
    · simp
    · simp
    · simp [hsum1]
  have hw₁_mem : ∀ k q, prolongedEntropyNode squareTri7Prolong w₁ k q ∈ euler2DEntropyVarDom :=
    fun k q ↦ by rw [hw₁_node, mem_euler2DEntropyVarDom_iff, vec4_three]; norm_num
  have hfd₀ := hasFDerivAt_dgdForwardEulerResidual squareTri7Prolong squareTri7Weights r 1 w₀ w₀
    fun k q ↦ (hasFDerivAt_euler2DConsOfEntropyVar hγ
      (prolongedEntropyNode_squareTri7EulerW0_mem_dom k q)).differentiableAt
  have hfd₁ := hasFDerivAt_dgdForwardEulerResidual squareTri7Prolong squareTri7Weights r 1 w₀ w₁
    fun k q ↦ (hasFDerivAt_euler2DConsOfEntropyVar hγ (hw₁_mem k q)).differentiableAt
  have he₀_node : ∀ k q, prolongedEntropyNode squareTri7Prolong e₀ k q = ![1, 0, 0, 0] := by
    intro k q; rw [prolongedEntropyNode_eq_sum]
    have hsum1 : ∑ ν : Fin 4, squareTri7Prolong k q ν = 1 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun (squareTri7Prolong_mulVec_one k) q
    ext c; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nodalSlice_apply, e₀]
    fin_cases c
    · simp [hsum1]
    · simp
    · simp
    · simp
  have hrho_scale : ∀ k q, rhoOfW (7 / 5) (prolongedEntropyNode squareTri7Prolong w₁ k q) =
      Real.exp 1 * rhoOfW (7 / 5) (prolongedEntropyNode squareTri7Prolong w₀ k q) := by
    intro k q
    rw [hw₁_node, prolongedEntropyNode_squareTri7EulerW0_eq]
    simp only [rhoOfW, vec4_zero, vec4_one, vec4_two, vec4_three]
    rw [← Real.exp_add]
    congr 1; ring
  have hJ_e₀ : ∀ (w : Fin 4 × Fin 4 → ℝ) (hw : ∀ k q,
      prolongedEntropyNode squareTri7Prolong w k q ∈ euler2DEntropyVarDom),
      e₀ ⬝ᵥ (dgdMassJacobian squareTri7Prolong squareTri7Weights (fun k ↦ nodalBlockDiag fun q ↦
        vecJacobian U (prolongedEntropyNode squareTri7Prolong w k q)) *ᵥ e₀) =
      ∑ k : Fin 4, ∑ q : Fin 7, squareTri7Weights k q *
        rhoOfW (7 / 5) (prolongedEntropyNode squareTri7Prolong w k q) := fun w hw ↦ by
    rw [dgdMassJacobian_dotProduct_mulVec]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    rw [vecJacobian_euler2DConsOfEntropyVar_eq hγ (hw k q), he₀_node k q]
    simp [dotProduct, Matrix.mulVec, euler2DConsJacMatrix, outer4, euler2DJacVec₀, euler2DJacVec₁,
      euler2DJacVec₂, euler2DJacVec₃, Fin.sum_univ_four]
  have hM₀_pos := squareTri7_euler2D_posDef_massJacobian hγ
    prolongedEntropyNode_squareTri7EulerW0_mem_dom
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by have h0 := congr_fun h (0, 0); simp [e₀] at h0
  have hquad₀_pos : 0 < ∑ k : Fin 4, ∑ q : Fin 7, squareTri7Weights k q *
      rhoOfW (7 / 5) (prolongedEntropyNode squareTri7Prolong w₀ k q) := by
    rw [← hJ_e₀ w₀ prolongedEntropyNode_squareTri7EulerW0_mem_dom]
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM₀_pos).2 he₀_ne
  have hquad₁_eq : (∑ k : Fin 4, ∑ q : Fin 7, squareTri7Weights k q *
      rhoOfW (7 / 5) (prolongedEntropyNode squareTri7Prolong w₁ k q)) =
      Real.exp 1 * ∑ k : Fin 4, ∑ q : Fin 7, squareTri7Weights k q *
        rhoOfW (7 / 5) (prolongedEntropyNode squareTri7Prolong w₀ k q) := by
    simp_rw [hrho_scale, ← mul_assoc, mul_comm (squareTri7Weights _ _) (Real.exp 1), mul_assoc,
      ← Finset.mul_sum]
  have hexp1 : 1 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  intro hEq
  have hdot : e₀ ⬝ᵥ fderiv ℝ (fun w ↦
      dgdForwardEulerResidual squareTri7Prolong squareTri7Weights U r 1 w₀ w) w₀ e₀ =
      e₀ ⬝ᵥ fderiv ℝ (fun w ↦
        dgdForwardEulerResidual squareTri7Prolong squareTri7Weights U r 1 w₀ w) w₁ e₀ := by
    rw [hEq]
  rw [hfd₀.fderiv, hfd₁.fderiv] at hdot
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at hdot
  rw [hJ_e₀ w₀ prolongedEntropyNode_squareTri7EulerW0_mem_dom, hJ_e₀ w₁ hw₁_mem, hquad₁_eq] at hdot
  nlinarith

/-- Linear-in-time trajectory `(wdot₀, fun t ↦ w₀ + t • wdot₀, du_dt)` matching the initial
semi-discrete DGD residual at `t = 0` for the 4-triangle 2D Euler system (`γ = 7 / 5`). -/
def euler2DLineSol (τ : ℝ) :
    (Fin 4 × Fin 4 → ℝ) × (ℝ → Fin 4 × Fin 4 → ℝ) × (Fin 4 → Fin 7 × Fin 4 → ℝ) :=
  let U_of_W := euler2DConsOfEntropyVar (7 / 5)
  let r := euler2DSBPResidual (7 / 5) τ
  let w₀ := squareTri7EulerW0
  let Mtilde := dgdMassJacobian squareTri7Prolong squareTri7Weights fun k ↦ nodalBlockDiag fun q ↦
    vecJacobian U_of_W (prolongedEntropyNode squareTri7Prolong w₀ k q)
  let b := ∑ k : Fin 4, (sysProlongation 4 (squareTri7Prolong k))ᵀ *ᵥ
    (sysNormMatrix 4 (Matrix.diagonal (squareTri7Weights k)) *ᵥ
      r (prolongedConsVec squareTri7Prolong U_of_W w₀) k)
  let wdot₀ := -(Mtilde⁻¹ *ᵥ b)
  let du_dt : Fin 4 → Fin 7 × Fin 4 → ℝ := fun k ↦
    (nodalBlockDiag fun q ↦ vecJacobian U_of_W
      (prolongedEntropyNode squareTri7Prolong w₀ k q)) *ᵥ
      (sysProlongation 4 (squareTri7Prolong k) *ᵥ wdot₀)
  (wdot₀, fun t ↦ w₀ + t • wdot₀, du_dt)

theorem euler2DLineSol_zero_val (τ : ℝ) :
    (euler2DLineSol τ).2.1 0 = squareTri7EulerW0 := by
  simp [euler2DLineSol]

/-- The trajectory `euler2DLineSol τ` satisfies `IsDGDSemidiscreteSol` at `t = 0` for the
4-triangle 2D Euler Ismail–Roe discretization (`\label{eq:DGD_entstable}`). -/
theorem euler2DLineSol_isDGDSemidiscreteSol (τ : ℝ) :
    IsDGDSemidiscreteSol squareTri7Prolong squareTri7Weights (euler2DConsOfEntropyVar (7 / 5))
      (euler2DSBPResidual (7 / 5) τ) (euler2DLineSol τ).2.1 (euler2DLineSol τ).2.2 0 := by
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hM := squareTri7_euler2D_isUnit_massJacobian hγ
    prolongedEntropyNode_squareTri7EulerW0_mem_dom
  have hdet : IsUnit (dgdMassJacobian squareTri7Prolong squareTri7Weights fun k ↦ nodalBlockDiag
      fun q ↦ vecJacobian (euler2DConsOfEntropyVar (7 / 5))
        (prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 k q)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hM
  let wdot₀ := (euler2DLineSol τ).1
  have hfn : (euler2DLineSol τ).2.1 = fun t ↦ squareTri7EulerW0 + t • wdot₀ := rfl
  have hline : HasDerivAt (euler2DLineSol τ).2.1 wdot₀ 0 := by
    rw [hfn]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const wdot₀).const_add squareTri7EulerW0
  have h0 : (euler2DLineSol τ).2.1 0 = squareTri7EulerW0 := euler2DLineSol_zero_val τ
  rw [isDGDSemidiscreteSol_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hfd := hasFDerivAt_prolongedConsVec squareTri7Prolong
      (U_of_W := euler2DConsOfEntropyVar (7 / 5)) k fun q ↦
        (hasFDerivAt_euler2DConsOfEntropyVar hγ
          (prolongedEntropyNode_squareTri7EulerW0_mem_dom k q)).differentiableAt
    rw [← h0] at hfd
    refine (hfd.comp_hasDerivAt 0 hline).congr_deriv ?_
    simp only [h0, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      ← Matrix.mulVec_mulVec]
    rfl
  · rw [dgdSemidiscreteResidual_def, h0]
    simp only [Matrix.mulVec_add, Finset.sum_add_distrib]
    have hMsum : (∑ k : Fin 4, (sysProlongation 4 (squareTri7Prolong k))ᵀ *ᵥ
        (sysNormMatrix 4 (Matrix.diagonal (squareTri7Weights k)) *ᵥ
          (euler2DLineSol τ).2.2 k)) =
        (dgdMassJacobian squareTri7Prolong squareTri7Weights fun k ↦ nodalBlockDiag fun q ↦
          vecJacobian (euler2DConsOfEntropyVar (7 / 5))
            (prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 k q)) *ᵥ
          (euler2DLineSol τ).1 := by
      rw [dgdMassJacobian_def, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (sysProlongation 4 (squareTri7Prolong k))ᵀ *ᵥ
        (sysNormMatrix 4 (Matrix.diagonal (squareTri7Weights k)) *ᵥ
          ((nodalBlockDiag fun q ↦ vecJacobian (euler2DConsOfEntropyVar (7 / 5))
              (prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 k q)) *ᵥ
            (sysProlongation 4 (squareTri7Prolong k) *ᵥ (euler2DLineSol τ).1))) = _
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hMsum]
    change (dgdMassJacobian _ _ _) *ᵥ (-((dgdMassJacobian _ _ _)⁻¹ *ᵥ _)) + _ = 0
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec, neg_add_cancel]

/-- Concrete joint instantiation of **Theorem 3 (Conservative)** (`\label{thm:DGD_entstable}`) on
the 4-triangle mesh with 2D Euler equations (`γ = 7 / 5`) and Ismail–Roe flux (`τ = 0`). -/
theorem squareTri7_euler2D_thm3_conservative :
    let sol := euler2DLineSol 0
    sol.2.1 0 = squareTri7EulerW0 ∧
    IsDGDSemidiscreteSol squareTri7Prolong squareTri7Weights (euler2DConsOfEntropyVar (7 / 5))
      (euler2DSBPResidual (7 / 5) 0) sol.2.1 sol.2.2 0 ∧
    deriv (fun t ↦ dgdGlobalEntropy squareTri7Prolong squareTri7Weights (euler2DEntropy (7 / 5))
      (euler2DConsOfEntropyVar (7 / 5)) (sol.2.1 t)) 0 = 0 := by
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have h0 : (euler2DLineSol 0).2.1 0 = squareTri7EulerW0 := euler2DLineSol_zero_val 0
  have hsol := euler2DLineSol_isDGDSemidiscreteSol 0
  have hadm : ∀ k q, euler2DConsOfEntropyVar (7 / 5)
      (prolongedEntropyNode squareTri7Prolong ((euler2DLineSol 0).2.1 0) k q) ∈
      euler2DAdmissibleSet := fun k q ↦ by
    rw [h0]; exact euler2DConsOfEntropyVar_mem_admissible hγ
      (prolongedEntropyNode_squareTri7EulerW0_mem_dom k q)
  have hinv : ∀ k q, euler2DEntropyVar (7 / 5) (euler2DConsOfEntropyVar (7 / 5)
      (prolongedEntropyNode squareTri7Prolong ((euler2DLineSol 0).2.1 0) k q)) =
      prolongedEntropyNode squareTri7Prolong ((euler2DLineSol 0).2.1 0) k q := fun k q ↦ by
    rw [h0]; exact euler2DEntropyVar_consOfEntropyVar hγ
      (prolongedEntropyNode_squareTri7EulerW0_mem_dom k q)
  have hgrad : ∀ k q, DifferentiableAt ℝ (euler2DEntropy (7 / 5))
      (euler2DConsOfEntropyVar (7 / 5)
        (prolongedEntropyNode squareTri7Prolong ((euler2DLineSol 0).2.1 0) k q)) ∧
      scalarGrad (euler2DEntropy (7 / 5)) (euler2DConsOfEntropyVar (7 / 5)
        (prolongedEntropyNode squareTri7Prolong ((euler2DLineSol 0).2.1 0) k q)) =
      euler2DEntropyVar (7 / 5) (euler2DConsOfEntropyVar (7 / 5)
        (prolongedEntropyNode squareTri7Prolong ((euler2DLineSol 0).2.1 0) k q)) := fun k q ↦
    ⟨differentiableAt_euler2DEntropy hγ (hadm k q), scalarGrad_euler2DEntropy hγ (hadm k q)⟩
  exact ⟨h0, hsol, (dgd_semidiscrete_entropy_conservative
    (isEntropyConservativeSBP_euler2DSBPResidual hγ) hsol hadm hinv hgrad).2.2⟩

/-- Concrete joint non-static instantiation of **Theorem 3 (Strictly Dissipative)**
(`\label{thm:DGD_entstable}`) on the 4-triangle mesh with 2D Euler (`γ = 7 / 5`, `τ = 1`):
`wdot₀ ≠ 0` and the global entropy decreases strictly (`deriv S < 0`). -/
theorem squareTri7_euler2D_thm3_stable_strict :
    let sol := euler2DLineSol 1
    sol.1 ≠ 0 ∧ sol.2.1 0 = squareTri7EulerW0 ∧
    IsDGDSemidiscreteSol squareTri7Prolong squareTri7Weights (euler2DConsOfEntropyVar (7 / 5))
      (euler2DSBPResidual (7 / 5) 1) sol.2.1 sol.2.2 0 ∧
    deriv (fun t ↦ dgdGlobalEntropy squareTri7Prolong squareTri7Weights (euler2DEntropy (7 / 5))
      (euler2DConsOfEntropyVar (7 / 5)) (sol.2.1 t)) 0 < 0 := by
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have h0 : (euler2DLineSol 1).2.1 0 = squareTri7EulerW0 := euler2DLineSol_zero_val 1
  have hsol := euler2DLineSol_isDGDSemidiscreteSol 1
  have hinv : ∀ k q, euler2DEntropyVar (7 / 5) (euler2DConsOfEntropyVar (7 / 5)
      (prolongedEntropyNode squareTri7Prolong ((euler2DLineSol 1).2.1 0) k q)) =
      prolongedEntropyNode squareTri7Prolong ((euler2DLineSol 1).2.1 0) k q := fun k q ↦ by
    rw [h0]; exact euler2DEntropyVar_consOfEntropyVar hγ
      (prolongedEntropyNode_squareTri7EulerW0_mem_dom k q)
  have hadm : ∀ k q, euler2DConsOfEntropyVar (7 / 5)
      (prolongedEntropyNode squareTri7Prolong ((euler2DLineSol 1).2.1 0) k q) ∈
      euler2DAdmissibleSet := fun k q ↦ by
    rw [h0]; exact euler2DConsOfEntropyVar_mem_admissible hγ
      (prolongedEntropyNode_squareTri7EulerW0_mem_dom k q)
  have hgrad : ∀ k q, DifferentiableAt ℝ (euler2DEntropy (7 / 5))
      (euler2DConsOfEntropyVar (7 / 5)
        (prolongedEntropyNode squareTri7Prolong ((euler2DLineSol 1).2.1 0) k q)) ∧
      scalarGrad (euler2DEntropy (7 / 5)) (euler2DConsOfEntropyVar (7 / 5)
        (prolongedEntropyNode squareTri7Prolong ((euler2DLineSol 1).2.1 0) k q)) =
      euler2DEntropyVar (7 / 5) (euler2DConsOfEntropyVar (7 / 5)
        (prolongedEntropyNode squareTri7Prolong ((euler2DLineSol 1).2.1 0) k q)) := fun k q ↦
    ⟨differentiableAt_euler2DEntropy hγ (hadm k q), scalarGrad_euler2DEntropy hγ (hadm k q)⟩
  have hrate_pos := dgdSpatialEntropyRate_squareTri7EulerW0_pos 1 zero_lt_one
  have hglob := (hasDerivAt_dgdGlobalEntropy hsol hinv hgrad).2
  have hb_ne : (∑ k : Fin 4, (sysProlongation 4 (squareTri7Prolong k))ᵀ *ᵥ
      (sysNormMatrix 4 (Matrix.diagonal (squareTri7Weights k)) *ᵥ
        euler2DSBPResidual (7 / 5) 1 (prolongedConsVec squareTri7Prolong
          (euler2DConsOfEntropyVar (7 / 5)) squareTri7EulerW0) k)) ≠ 0 := fun hb0 ↦ by
    have hdot := congr_arg (squareTri7EulerW0 ⬝ᵥ ·) hb0
    rw [dotProduct_sum, ← dgdSpatialEntropyRate_def, dotProduct_zero] at hdot
    linarith
  have hwdot_ne : (euler2DLineSol 1).1 ≠ 0 := fun hw0 ↦ by
    have hM := squareTri7_euler2D_isUnit_massJacobian hγ
      prolongedEntropyNode_squareTri7EulerW0_mem_dom
    have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hM
    have hmul := congr_arg (fun v ↦ (dgdMassJacobian squareTri7Prolong squareTri7Weights fun k ↦
      nodalBlockDiag fun q ↦ vecJacobian (euler2DConsOfEntropyVar (7 / 5))
        (prolongedEntropyNode squareTri7Prolong squareTri7EulerW0 k q)) *ᵥ v) hw0
    change (dgdMassJacobian _ _ _) *ᵥ (-((dgdMassJacobian _ _ _)⁻¹ *ᵥ _)) = _ at hmul
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec, Matrix.mulVec_zero, neg_eq_zero] at hmul
    exact hb_ne hmul
  exact ⟨hwdot_ne, h0, hsol, by rw [hglob.deriv, h0]; linarith⟩

/-- Concrete instantiation of **Remark 6** (`template.tex:639-641`) on the 4-triangle mesh with 2D
Euler (`γ = 7 / 5`): adopting conservative variables `utilde` via $\tilde{\bm{w}} =
\bm{\mathcal{W}}(\tilde{\bm{u}})$ preserves Theorem 3 entropy stability. -/
theorem squareTri7_euler2D_rmk5_stable :
    let sol := euler2DLineSol 1
    let utilde : ℝ → Fin 4 × Fin 4 → ℝ :=
      fun t ↦ liftNodeMap (euler2DConsOfEntropyVar (7 / 5)) (sol.2.1 t)
    (∀ k : Fin 4, nodalSlice (utilde 0) k ∈ euler2DAdmissibleSet) ∧
    (∀ k q, prolongedEntropyNode squareTri7Prolong
      (liftNodeMap (euler2DEntropyVar (7 / 5)) (utilde 0)) k q =
      ∑ ν : Fin 4, squareTri7Prolong k q ν •
        euler2DEntropyVar (7 / 5) (nodalSlice (utilde 0) ν)) ∧
    deriv (fun t ↦ dgdGlobalEntropy squareTri7Prolong squareTri7Weights (euler2DEntropy (7 / 5))
      (euler2DConsOfEntropyVar (7 / 5)) (liftNodeMap (euler2DEntropyVar (7 / 5)) (utilde t))) 0 ≤
      0 := by
  intro sol utilde
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hw_dom : ∀ k : Fin 4, ∀ᶠ t in 𝓝 (0 : ℝ),
      nodalSlice (sol.2.1 t) k ∈ euler2DEntropyVarDom := fun k ↦ by
    have hcont : Continuous (fun t : ℝ ↦ sol.2.1 t (k, 3)) := by
      change Continuous (fun t : ℝ ↦ squareTri7EulerW0 (k, 3) + t * sol.1 (k, 3))
      fun_prop
    have hval0 : sol.2.1 0 (k, 3) < 0 := by
      dsimp [sol]; rw [euler2DLineSol_zero_val]; simp [squareTri7EulerW0]
    simpa only [mem_euler2DEntropyVarDom_iff, nodalSlice_apply] using
      hcont.continuousAt.eventually (isOpen_Iio.mem_nhds hval0)
  have hev : (fun t ↦ liftNodeMap (euler2DEntropyVar (7 / 5)) (utilde t)) =ᶠ[𝓝 (0 : ℝ)]
      sol.2.1 := by
    have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k : Fin 4, nodalSlice (sol.2.1 t) k ∈ euler2DEntropyVarDom :=
      Filter.eventually_all.mpr hw_dom
    filter_upwards [hall] with t ht
    ext ⟨k, c⟩
    rw [liftNodeMap_apply, nodalSlice_liftNodeMap (euler2DConsOfEntropyVar (7 / 5)) (sol.2.1 t) k,
      euler2DEntropyVar_consOfEntropyVar hγ (ht k)]
    exact nodalSlice_apply _ _ _
  have hadm0 : ∀ k : Fin 4, nodalSlice (utilde 0) k ∈ euler2DAdmissibleSet := fun k ↦ by
    have hk0 : nodalSlice (sol.2.1 0) k ∈ euler2DEntropyVarDom := by
      rw [mem_euler2DEntropyVarDom_iff, nodalSlice_apply]
      dsimp [sol]; rw [euler2DLineSol_zero_val]; simp [squareTri7EulerW0]
    rw [show nodalSlice (utilde 0) k = euler2DConsOfEntropyVar (7 / 5) (nodalSlice (sol.2.1 0) k)
      from nodalSlice_liftNodeMap _ _ _]
    exact euler2DConsOfEntropyVar_mem_admissible hγ hk0
  have heq0 : liftNodeMap (euler2DEntropyVar (7 / 5)) (utilde 0) = squareTri7EulerW0 := by
    rw [hev.eq_of_nhds]; exact euler2DLineSol_zero_val 1
  have hsol_cons : IsDGDSemidiscreteSol squareTri7Prolong squareTri7Weights
      (euler2DConsOfEntropyVar (7 / 5)) (euler2DSBPResidual (7 / 5) 1)
      (fun t ↦ liftNodeMap (euler2DEntropyVar (7 / 5)) (utilde t)) sol.2.2 0 := by
    have hs := (isDGDSemidiscreteSol_iff _ _ _ _ _ _ _).mp (euler2DLineSol_isDGDSemidiscreteSol 1)
    rw [isDGDSemidiscreteSol_iff]
    refine ⟨fun k ↦ (hs.1 k).congr_of_eventuallyEq (hev.mono fun t ht ↦ ?_), ?_⟩
    · simp only [ht, sol]
    · rw [hev.eq_of_nhds]; exact hs.2
  have hadm : ∀ k q, euler2DConsOfEntropyVar (7 / 5) (prolongedEntropyNode squareTri7Prolong
      (liftNodeMap (euler2DEntropyVar (7 / 5)) (utilde 0)) k q) ∈ euler2DAdmissibleSet :=
    fun k q ↦ by
      rw [heq0]; exact euler2DConsOfEntropyVar_mem_admissible hγ
        (prolongedEntropyNode_squareTri7EulerW0_mem_dom k q)
  have hinv : ∀ k q, euler2DEntropyVar (7 / 5) (euler2DConsOfEntropyVar (7 / 5)
      (prolongedEntropyNode squareTri7Prolong
        (liftNodeMap (euler2DEntropyVar (7 / 5)) (utilde 0)) k q)) =
      prolongedEntropyNode squareTri7Prolong
        (liftNodeMap (euler2DEntropyVar (7 / 5)) (utilde 0)) k q := fun k q ↦ by
    rw [heq0]; exact euler2DEntropyVar_consOfEntropyVar hγ
      (prolongedEntropyNode_squareTri7EulerW0_mem_dom k q)
  have hgrad : ∀ k q, DifferentiableAt ℝ (euler2DEntropy (7 / 5))
      (euler2DConsOfEntropyVar (7 / 5) (prolongedEntropyNode squareTri7Prolong
        (liftNodeMap (euler2DEntropyVar (7 / 5)) (utilde 0)) k q)) ∧
      scalarGrad (euler2DEntropy (7 / 5)) (euler2DConsOfEntropyVar (7 / 5)
        (prolongedEntropyNode squareTri7Prolong
          (liftNodeMap (euler2DEntropyVar (7 / 5)) (utilde 0)) k q)) =
      euler2DEntropyVar (7 / 5) (euler2DConsOfEntropyVar (7 / 5)
        (prolongedEntropyNode squareTri7Prolong
          (liftNodeMap (euler2DEntropyVar (7 / 5)) (utilde 0)) k q)) := fun k q ↦
    ⟨differentiableAt_euler2DEntropy hγ (hadm k q), scalarGrad_euler2DEntropy hγ (hadm k q)⟩
  obtain ⟨h1, h2⟩ := dgd_semidiscrete_entropy_stable_of_consState
    (isEntropyStableSBP_euler2DSBPResidual hγ zero_le_one) hsol_cons hadm hinv hgrad
  exact ⟨hadm0, h1, h2⟩

private lemma euler2DEntropy_cons_w3_neg_one (w₀ x : ℝ) :
    euler2DEntropy (7 / 5) (euler2DConsOfEntropyVar (7 / 5) ![w₀, x, 0, -1]) =
      Real.exp (w₀ + x ^ 2 / 2 - 7 / 2) * (w₀ + x ^ 2 / 2 - 7 / 2) := by
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hw_dom : (![w₀, x, 0, -1] : Fin 4 → ℝ) ∈ euler2DEntropyVarDom := by
    rw [mem_euler2DEntropyVarDom_iff, vec4_three]; norm_num
  have hadm := euler2DConsOfEntropyVar_mem_admissible hγ hw_dom
  have hρ_eq : euler2DConsOfEntropyVar (7 / 5) ![w₀, x, 0, -1] 0 =
      Real.exp (w₀ + x ^ 2 / 2 - 7 / 2) := by
    rw [euler2DConsOfEntropyVar_def]
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, neg_neg, Real.log_one, add_zero]
    congr 1; ring
  have hp_eq : euler2DPressure (7 / 5) (euler2DConsOfEntropyVar (7 / 5) ![w₀, x, 0, -1]) =
      Real.exp (w₀ + x ^ 2 / 2 - 7 / 2) := by
    rw [euler2DPressure_eq, euler2DConsOfEntropyVar_def]
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, neg_neg, div_one, Real.log_one, add_zero]
    have hexp_eq : Real.exp (-(7 / 5 - (7 / 5 - 1) * (w₀ - (x ^ 2 + 0 ^ 2) / (2 * -1))) /
        (7 / 5 - 1)) = Real.exp (w₀ + x ^ 2 / 2 - 7 / 2) := by congr 1; ring
    rw [hexp_eq]
    generalize Real.exp (w₀ + x ^ 2 / 2 - 7 / 2) = ρ
    norm_num; ring
  have hρ_pos : 0 < euler2DConsOfEntropyVar (7 / 5) ![w₀, x, 0, -1] 0 := by
    rw [hρ_eq]; exact Real.exp_pos _
  have hp_pos : 0 < euler2DPressure (7 / 5) (euler2DConsOfEntropyVar (7 / 5) ![w₀, x, 0, -1]) := by
    rw [hp_eq]; exact Real.exp_pos _
  rw [euler2DEntropy_eq, euler2DThermoEntropy_eq_log hρ_pos hp_pos, hρ_eq, hp_eq,
    Real.log_div (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
    Real.log_rpow (Real.exp_pos _), Real.log_exp]
  field_simp; ring

/-- Concrete non-trivial RRK step (`\label{eq:RRK_update}`, `\label{eq:RRK_residual}`,
`template.tex:665-680`) on the 4-triangle mesh with 2D Euler (`γ = 7 / 5`, `τ = 1`):
`β = 1 > 0`, `dt > 0`, `rrkResidual = 0`, `rrkUpdate wn wStar 1 ≠ wn`, and global entropy
strictly decreases `S(w₁) < S(wn)`. -/
theorem squareTri7_euler2D_rrk_step_strict :
    let wn := squareTri7EulerW0
    let wStar : Fin 4 × Fin 4 → ℝ := fun kc ↦ squareTri7EulerW0 kc + if kc.2 = 0 then 1 else 0
    let U := euler2DConsOfEntropyVar (7 / 5)
    let r := euler2DSBPResidual (7 / 5) 1
    let S_glob := dgdGlobalEntropy squareTri7Prolong squareTri7Weights (euler2DEntropy (7 / 5)) U
    let R_spat := dgdSpatialEntropyRate squareTri7Prolong squareTri7Weights U r
    let dt := (S_glob wn - S_glob wStar) / R_spat (midpointState wStar wn)
    wStar ≠ wn ∧ 0 < dt ∧
    rrkResidual squareTri7Prolong squareTri7Weights (euler2DEntropy (7 / 5)) U r dt wn wStar 1 = 0 ∧
    S_glob (rrkUpdate wn wStar 1) ≤ S_glob wn ∧ S_glob wStar < S_glob wn := by
  intro wn wStar U r S_glob R_spat dt
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hwStar_node : ∀ k q, prolongedEntropyNode squareTri7Prolong wStar k q =
      ![1, squareTri7Prolong k q 0, 0, -1] := fun k q ↦ by
    rw [prolongedEntropyNode_eq_sum]
    have hsum1 : ∑ ν : Fin 4, squareTri7Prolong k q ν = 1 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun (squareTri7Prolong_mulVec_one k) q
    ext c; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nodalSlice_apply, wStar,
      squareTri7EulerW0]
    fin_cases c
    · simp [hsum1]
    · simp
    · simp
    · simp [hsum1]
  have hnode_lt : ∀ k q, euler2DEntropy (7 / 5)
      (U (prolongedEntropyNode squareTri7Prolong wStar k q)) <
      euler2DEntropy (7 / 5) (U (prolongedEntropyNode squareTri7Prolong wn k q)) := fun k q ↦ by
    rw [hwStar_node, prolongedEntropyNode_squareTri7EulerW0_eq]
    simp only [U, euler2DEntropy_cons_w3_neg_one]
    set a : ℝ := (squareTri7Prolong k q 0) ^ 2 / 2
    have ha_le : a ≤ 9 / 8 := by
      have hsq := squareTri7Prolong_col0_sq_le k q; dsimp [a]; linarith
    have hexp2 : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hρ0 : 0 < Real.exp (a - 7 / 2) := Real.exp_pos _
    have hexp_eq : Real.exp (1 + a - 7 / 2) = Real.exp 1 * Real.exp (a - 7 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    change Real.exp (1 + a - 7 / 2) * (1 + a - 7 / 2) <
      Real.exp (0 + a - 7 / 2) * (0 + a - 7 / 2)
    rw [zero_add, hexp_eq]
    have hcmp : 7 / 2 - a < Real.exp 1 * (5 / 2 - a) := by nlinarith [ha_le, hexp2]
    nlinarith [hρ0, hcmp]
  have hS_lt : S_glob wStar < S_glob wn := by
    simp only [S_glob, dgdGlobalEntropy_def]
    exact Finset.sum_lt_sum
      (fun k _ ↦ (Finset.sum_lt_sum
        (fun q _ ↦ (mul_lt_mul_of_pos_left (hnode_lt k q) (squareTri7Weights_pos k q)).le)
        ⟨0, Finset.mem_univ 0, mul_lt_mul_of_pos_left (hnode_lt k 0)
          (squareTri7Weights_pos k 0)⟩).le)
      ⟨0, Finset.mem_univ 0, Finset.sum_lt_sum
        (fun q _ ↦ (mul_lt_mul_of_pos_left (hnode_lt 0 q) (squareTri7Weights_pos 0 q)).le)
        ⟨0, Finset.mem_univ 0, mul_lt_mul_of_pos_left (hnode_lt 0 0)
          (squareTri7Weights_pos 0 0)⟩⟩
  have hmid_node : ∀ k q, prolongedEntropyNode squareTri7Prolong (midpointState wStar wn) k q =
      ![1 / 2, squareTri7Prolong k q 0, 0, -1] := fun k q ↦ by
    have hlin : prolongedEntropyNode squareTri7Prolong (midpointState wStar wn) k q =
        (2⁻¹ : ℝ) • (prolongedEntropyNode squareTri7Prolong wStar k q +
          prolongedEntropyNode squareTri7Prolong wn k q) := by
      ext c
      simp only [prolongedEntropyNode_eq_sum, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, nodalSlice_apply, midpointState_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hlin, hwStar_node, prolongedEntropyNode_squareTri7EulerW0_eq]
    ext c; fin_cases c <;> simp <;> ring
  have hmid_mem : ∀ k q,
      prolongedEntropyNode squareTri7Prolong (midpointState wStar wn) k q ∈ euler2DEntropyVarDom :=
    fun k q ↦ by rw [hmid_node, mem_euler2DEntropyVarDom_iff, vec4_three]; norm_num
  have hmid_adm : ∀ k q, U (prolongedEntropyNode squareTri7Prolong (midpointState wStar wn) k q) ∈
      euler2DAdmissibleSet := fun k q ↦ euler2DConsOfEntropyVar_mem_admissible hγ (hmid_mem k q)
  have hmid_inv : ∀ k q, euler2DEntropyVar (7 / 5)
      (U (prolongedEntropyNode squareTri7Prolong (midpointState wStar wn) k q)) =
      prolongedEntropyNode squareTri7Prolong (midpointState wStar wn) k q :=
    fun k q ↦ euler2DEntropyVar_consOfEntropyVar hγ (hmid_mem k q)
  have hR_pos : 0 < R_spat (midpointState wStar wn) := by
    dsimp [R_spat]
    rw [dgdSpatialEntropyRate_eq_sum]
    simp_rw [← liftNodeMap_prolongedConsVec_eq hmid_inv]
    rw [euler2DSBPResidual_entropyRate_eq hγ 1 (fun k q ↦ by
      rw [nodalSlice_prolongedConsVec]; exact hmid_adm k q)]
    simp_rw [nodalSlice_prolongedConsVec, hmid_inv]
    have hnonneg : ∀ p : Fin 4 × Fin 7, 0 ≤ squareTri7BdyWeight p.2 * ∑ c : Fin 4,
        (prolongedEntropyNode squareTri7Prolong (midpointState wStar wn) p.1 p.2 c -
          prolongedEntropyNode squareTri7Prolong (midpointState wStar wn)
            (squareTri7Opp p).1 (squareTri7Opp p).2 c) ^ 2 := fun p ↦
      mul_nonneg (squareTri7BdyWeight_nonneg p.2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h01_pos : 0 < squareTri7BdyWeight (1 : Fin 7) * ∑ c : Fin 4,
        (prolongedEntropyNode squareTri7Prolong (midpointState wStar wn) 0 1 c -
          prolongedEntropyNode squareTri7Prolong (midpointState wStar wn)
            (squareTri7Opp (0, 1)).1 (squareTri7Opp (0, 1)).2 c) ^ 2 := by
      have hopp : squareTri7Opp ((0 : Fin 4), (1 : Fin 7)) = (2, 2) := by
        rw [squareTri7Opp_eq]; simp
      rw [hopp]
      have hc1 : (prolongedEntropyNode squareTri7Prolong (midpointState wStar wn) 0 1 1 -
          prolongedEntropyNode squareTri7Prolong (midpointState wStar wn) 2 2 1) ^ 2 =
          (3 / 2) ^ 2 := by
        rw [hmid_node, hmid_node, vec4_one, vec4_one, squareTri7Prolong_zero_one_zero,
          squareTri7Prolong_two_col_zero]
        norm_num
      have hsum_pos : 0 < ∑ c : Fin 4,
          (prolongedEntropyNode squareTri7Prolong (midpointState wStar wn) 0 1 c -
            prolongedEntropyNode squareTri7Prolong (midpointState wStar wn) 2 2 c) ^ 2 :=
        lt_of_lt_of_le (by rw [hc1]; positivity)
          (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 4)))
      exact mul_pos (squareTri7BdyWeight_pos_of_ne_zero (by decide)) hsum_pos
    exact mul_pos (mul_pos (by norm_num) one_pos)
      (lt_of_lt_of_le h01_pos (Finset.single_le_sum (fun p _ ↦ hnonneg p)
        (Finset.mem_univ ((0 : Fin 4), (1 : Fin 7)))))
  have hdt_pos : 0 < dt := div_pos (sub_pos.mpr hS_lt) hR_pos
  have hrrk : rrkResidual squareTri7Prolong squareTri7Weights (euler2DEntropy (7 / 5)) U r dt
      wn wStar 1 = 0 := by
    rw [rrkResidual_def, rrkUpdate_one, one_mul, show dt = (S_glob wn - S_glob wStar) /
      R_spat (midpointState wStar wn) from rfl, div_mul_cancel₀ _ hR_pos.ne']
    ring
  have hne : wStar ≠ wn := fun h ↦ by
    have h00 := congr_fun h (0, 0); simp [wStar, wn] at h00
  have hle := dgdGlobalEntropy_rrkUpdate_le_of_isEntropyStableSBP
    (isEntropyStableSBP_euler2DSBPResidual hγ zero_le_one) zero_le_one hdt_pos.le
    hmid_adm hmid_inv hrrk
  exact ⟨hne, hdt_pos, hrrk, hle, hS_lt⟩

/-- Any stationary state `w₀` with vanishing spatial residual `r (prolongedConsVec P U_of_W w₀) = 0`
yields a global-in-time (`∀ t : ℝ`) semi-discrete DGD solution (`\label{eq:DGD_entstable}`). -/
theorem isDGDSemidiscreteSol_const {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {w₀ : Fin K × Fin s → ℝ} (hr : r (prolongedConsVec P U_of_W w₀) = 0) (t : ℝ) :
    IsDGDSemidiscreteSol P w_quad U_of_W r (fun _ ↦ w₀) (fun _ ↦ 0) t := by
  rw [isDGDSemidiscreteSol_iff]
  refine ⟨fun k ↦ hasDerivAt_const t _, ?_⟩
  rw [dgdSemidiscreteResidual_def, hr]
  simp

/-- Unconditional global-in-time (`∀ t : ℝ`) `IsDGDSemidiscreteSol` witness on a 2-element
periodic 1D SBP discretization (`\label{eq:DGD_entstable}`). -/
theorem periodic2Elem_isDGDSemidiscreteSol (t : ℝ) :
    let P : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ (2⁻¹ : ℝ)
    let w_quad : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ _ ↦ (2⁻¹ : ℝ)
    let r : (∀ _ : Fin 2, Fin 2 × Fin 1 → ℝ) → (∀ _ : Fin 2, Fin 2 × Fin 1 → ℝ) :=
      fun u k qc ↦ if qc.1 = 0 then u k (1, qc.2) - u (1 - k) (1, qc.2)
        else u (1 - k) (0, qc.2) - u k (0, qc.2)
    IsDGDSemidiscreteSol P w_quad id r (fun _ _ ↦ 1) (fun _ ↦ 0) t := by
  intro P w_quad r
  refine isDGDSemidiscreteSol_const ?_ t
  have hp : ∀ k : Fin 2,
      prolongedConsVec P id (fun _ : Fin 2 × Fin 1 ↦ (1 : ℝ)) k = fun _ ↦ 1 := fun k ↦ by
    ext ⟨q, c⟩
    fin_cases k <;> fin_cases q <;> fin_cases c <;>
      simp [prolongedConsVec_def, liftNodeMap_apply, prolongedEntropyVec_def,
        sysProlongation_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, P]
  ext k ⟨q, c⟩
  fin_cases k <;> fin_cases q <;> fin_cases c <;> simp [r, hp]

end Papers.arxiv_2103_03826
