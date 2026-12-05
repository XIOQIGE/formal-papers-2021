module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   S. K. Shoyimardonov, "A discrete-time epidemic SISI model", arXiv:2111.13430 (v1),
   https://arxiv.org/abs/2111.13430 (DOI: 10.29229/uzmj.2021-2-14). Original paper copyright
   (c) 2021 S. K. Shoyimardonov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/
public import PaperLib.Dynamics.QuadraticStochastic.Hyperbolic
public import Papers.arxiv_2111_13430.Model

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Asymptotic Trajectory Dynamics, Local Attraction of $\lambda_{16}$, and Extinction for $k_2 = 0$

This module formalizes the second half of Section 2 (from Devaney's hyperbolic fixed-point
classification through Conjecture 1, Theorem 2.6, Conjecture 2, Lemma 2.8, and Theorem 2.7) of
S. K. Shoyimardonov, *"A discrete-time epidemic SISI model"* (`arXiv:2111.13430v1`), in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Open Conjectures 1 and 2 of the
source paper are stated faithfully as `Prop` predicates
(`Papers.arxiv_2111_13430.SisiBoundaryConjecture` and
`Papers.arxiv_2111_13430.SisiInteriorConjecture`), while Theorem 2.6, Lemma 2.8, and the `0 <
b`-repaired
Theorem 2.7 (together with a concrete `b = 0` counterexample and joint intended-domain witnesses)
are proved unconditionally under standard Lean axioms:

1. **Conjecture 1 (`Papers.arxiv_2111_13430.SisiBoundaryConjecture`)**: open global convergence
conjecture in the
   boundary regime $\beta_2 = 0$ and $b \alpha > 0$ toward $\lambda_1$ when
   $\beta_1 k_1 \le b + \alpha$ and toward $\lambda_{16}$ when $u^0 + v^0 > 0$ and
   $b + \alpha < \beta_1 k_1$.
2. **Coordinate Jacobian matrix and Theorem 2.6**: explicit $4 \times 4$ Jacobian
   matrix `Papers.arxiv_2111_13430.sisiJacobian`, Fréchet derivative identification
   `Papers.arxiv_2111_13430.hasFDerivAt_sisiMap`
   and `Papers.arxiv_2111_13430.fderivMatrix_sisiMap`, the characteristic determinant
   factorization `(2.5)` at
   $\lambda_{16}$ when $\beta_2 = 0$
   (`Papers.arxiv_2111_13430.det_sisiJacobian_sisiLambda16_sub_smul`), Jury/Schur
   verification that all four eigenvalues of $J(\lambda_{16})$ lie strictly inside the unit disk
   (`Papers.arxiv_2111_13430.isSpectralAttractingFixedPt_sisiLambda16`), and existence of an open
   attracting
   neighborhood of $\lambda_{16}$
   (`Papers.arxiv_2111_13430.exists_open_nhds_tendsto_sisiLambda16`).
3. **Conjecture 2 (`Papers.arxiv_2111_13430.SisiInteriorConjecture`)**: open global convergence
conjecture in the
   interior regime $\alpha b \beta_1 \beta_2 k_1 > 0$ toward $\lambda_1$ or the endemic equilibrium
   $\lambda_{17}(A)$.
4. **Reduced $(u, z)$ operator `(2.7)` and Lemma 2.8**: the planar reduced step
   operator `Papers.arxiv_2111_13430.sisiReducedStep` for $u^{(1)}$ and $z^{(1)} = y^{(1)} +
   v^{(1)}$ when
   $k_2 = 0$, the exact algebraic identity
   `Papers.arxiv_2111_13430.sisiReducedStep_cone_identity`, and forward
   invariance of `Papers.arxiv_2111_13430.sisiInvariantCone`
   (`Papers.arxiv_2111_13430.mapsTo_sisiReducedStep_sisiInvariantCone`,
   `Papers.arxiv_2111_13430.iterate_sisiMap_proj_mem_sisiInvariantCone`).
5. **Theorem 2.7, `b = 0` counterexample, and intended-domain witnesses**: global simplex
   convergence to $\lambda_1$ when $k_2 = 0$, $b > 0$, and either $u^0 = 0$ or
   $\beta_1 k_1 \le b + \alpha$
   (`Papers.arxiv_2111_13430.tendsto_iterate_sisiMap_sisiLambda1_of_k2_eq_zero`),
   disease-free edge convergence on $\Lambda_9$
   (`Papers.arxiv_2111_13430.tendsto_iterate_sisiMap_sisiLambda1_of_mem_sisiFace9`), the non-fixed
   simplex
   counterexample at $b = 0$ (`Papers.arxiv_2111_13430.counterexample_thm27_b_eq_zero`), and joint
   non-vacuity
   witnesses from the paper's parameter regimes
   (`Papers.arxiv_2111_13430.exists_sisi_intended_domain_witnesses`).

## Main declarations

- `Papers.arxiv_2111_13430.SisiBoundaryConjecture`,
  `Papers.arxiv_2111_13430.SisiInteriorConjecture`
- `Papers.arxiv_2111_13430.sisiJacobian`, `Papers.arxiv_2111_13430.hasFDerivAt_sisiMap`,
  `Papers.arxiv_2111_13430.fderivMatrix_sisiMap`,
  `Papers.arxiv_2111_13430.det_sisiJacobian_sisiLambda16_sub_smul`,
  `Papers.arxiv_2111_13430.isSpectralAttractingFixedPt_sisiLambda16`,
  `Papers.arxiv_2111_13430.isDiscreteLocallyAsymptoticallyStable_sisiLambda16`,
  `Papers.arxiv_2111_13430.exists_open_nhds_tendsto_sisiLambda16`
- `Papers.arxiv_2111_13430.sisiReducedStep`, `Papers.arxiv_2111_13430.sisiReducedStep_sisiMap`,
  `Papers.arxiv_2111_13430.sisiReducedStep_cone_identity`,
  `Papers.arxiv_2111_13430.sisiInvariantCone`,
  `Papers.arxiv_2111_13430.mapsTo_sisiReducedStep_sisiInvariantCone`,
  `Papers.arxiv_2111_13430.iterate_sisiMap_proj_mem_sisiInvariantCone`
- `Papers.arxiv_2111_13430.tendsto_iterate_sisiMap_sisiLambda1_of_k2_eq_zero`,
  `Papers.arxiv_2111_13430.tendsto_iterate_sisiMap_sisiLambda1_of_mem_sisiFace9`,
  `Papers.arxiv_2111_13430.counterexample_thm27_b_eq_zero`,
  `Papers.arxiv_2111_13430.exists_sisi_intended_domain_witnesses`

## Source correspondence

Corresponds to `SISI-UzMJ.tex` (`arXiv:2111.13430v1`):
- Section 2, Definition 2.5: `PaperLib.Dynamics.QuadraticStochastic.Hyperbolic`
  (`Dynamics.IsHyperbolicFixedPt`, `Dynamics.IsSpectralAttractingFixedPt`,
  `Dynamics.IsSpectralRepellingFixedPt`, `Dynamics.IsSaddleFixedPt`).
- Section 2, Conjecture 1: `Papers.arxiv_2111_13430.SisiBoundaryConjecture`.
- Section 2, Theorem 2.6 and equation `(2.5)`:
  `Papers.arxiv_2111_13430.sisiJacobian`, `Papers.arxiv_2111_13430.sisiJacobian_beta2_eq_zero`,
  `Papers.arxiv_2111_13430.hasFDerivAt_sisiMap`,
  `Papers.arxiv_2111_13430.fderivMatrix_sisiMap`,
  `Papers.arxiv_2111_13430.det_sisiJacobian_sisiLambda16_sub_smul`,
  `Papers.arxiv_2111_13430.isSpectralAttractingFixedPt_sisiLambda16`,
  `Papers.arxiv_2111_13430.isHyperbolicFixedPt_sisiLambda16`,
  `Papers.arxiv_2111_13430.isDiscreteLocallyAsymptoticallyStable_sisiLambda16`,
  `Papers.arxiv_2111_13430.exists_nhds_tendsto_sisiLambda16`,
  `Papers.arxiv_2111_13430.exists_open_nhds_tendsto_sisiLambda16`.
- Section 2, Conjecture 2: `Papers.arxiv_2111_13430.SisiInteriorConjecture`.
- Section 2, equation `(2.7)` and Lemma 2.8:
  `Papers.arxiv_2111_13430.sisiReducedStep`, `Papers.arxiv_2111_13430.sisiReducedStep_sisiMap`,
  `Papers.arxiv_2111_13430.sisiReducedStep_cone_identity`,
  `Papers.arxiv_2111_13430.sisiInvariantCone`,
  `Papers.arxiv_2111_13430.sisiReducedStep_mem_sisiInvariantCone`,
  `Papers.arxiv_2111_13430.mapsTo_sisiReducedStep_sisiInvariantCone`,
  `Papers.arxiv_2111_13430.iterate_sisiMap_proj_mem_sisiInvariantCone`.
- Section 2, Theorem 2.7 and equation `(2.6)`:
  `Papers.arxiv_2111_13430.tendsto_iterate_sisiMap_sisiLambda1_of_k2_eq_zero`,
  `Papers.arxiv_2111_13430.tendsto_iterate_sisiMap_sisiLambda1_of_mem_sisiFace9`,
  `Papers.arxiv_2111_13430.counterexample_thm27_b_eq_zero`,
  `Papers.arxiv_2111_13430.exists_sisi_intended_domain_witnesses`.

## Formalization Notes

- **Theorem 2.7 (`arXiv:2111.13430v1`, Section 2)**: The theorem statement omits the hypothesis
  $b > 0$, whereas its proof explicitly invokes positivity of $b$ both to evaluate
  $\lim_{n \to \infty} (1 - b)^n = 0$ and $b \sum_{k=0}^\infty (1 - b)^k = 1$ in Case 1) and to
  conclude $\bar{z} = 0$ from $\bar{z} = (1 - b)\bar{z}$ in Case 2). At $b = 0$, the conclusion
  fails even for non-fixed initial points in $S^3$:
  `Papers.arxiv_2111_13430.counterexample_thm27_b_eq_zero` exhibits
  $(b, \alpha, \beta_1, \beta_2, k_1, k_2) = (0, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2},
  \tfrac{1}{2}, 0)$ and $w_0 = (\tfrac{1}{2}, \tfrac{1}{2}, 0, 0) \in S^3 \setminus \mathrm{Fix}(V)$
  satisfying `(2.2)` and $\beta_1 k_1 \le b + \alpha$, for which $V^{(n)}(w_0)_0 \le \tfrac{1}{2}$
  for all $n$ so $V^{(n)}(w_0) \not\to \lambda_1$. Adding $0 < b$ yields the sharp global
  convergence theorem `Papers.arxiv_2111_13430.tendsto_iterate_sisiMap_sisiLambda1_of_k2_eq_zero`.
  (Line 465 also
  contains a minor typographical slip writing $\lim_{n\to\infty} x^{(n)} = 0$ for
  $\lim_{n\to\infty} x^{(n)} = 1$.)
- **Formalization notes on Lemma 2.8 and Conjecture 2 (`arXiv:2111.13430v1`, Section 2)**: In
  Lemma 2.8, $M$ is printed as $\{(u; y) \in S^1 : b z - \alpha u \ge 0\}$ for the
  projected $(u, z)$-pair with $z = y + v$ satisfying $u \ge 0$, $z \ge 0$, and
  $u + z = 1 - x \le 1$ (modelled as `Papers.arxiv_2111_13430.sisiInvariantCone`). Conjecture 2 is
  formalized
  verbatim as the open conjecture `Papers.arxiv_2111_13430.SisiInteriorConjecture`; note that at
  the critical
  threshold $\beta_1 k_1 = b + \alpha$ with $\alpha \beta_2 k_2 > b \beta_1 k_1$, an interior
  endemic fixed point $\lambda_{17}(A)$ already exists in $S^3$.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Papers.arxiv_2111_13430

open Dynamics

/-! ### 1. Conjecture 1: Global Convergence in the Boundary Regime $\beta_2 = 0$ -/

section BoundaryConjecture

/-- Open global convergence statement for the discrete-time SISI operator in the boundary regime
$\beta_2 = 0$ and $b \alpha > 0$: for every parameter tuple satisfying `IsSisiQSOCond` with
$\beta_2 = 0$ and $0 < b \alpha$, and every non-fixed initial state $w \in S^3$, the trajectory
converges to $\lambda_1$ when $\beta_1 k_1 \le b + \alpha$ and to $\lambda_{16}$ when
$0 < w_1 + w_3$ and $b + \alpha < \beta_1 k_1$. -/
def SisiBoundaryConjecture : Prop :=
  ∀ b α β₁ k₁ k₂ : ℝ, IsSisiQSOCond b α β₁ 0 k₁ k₂ → 0 < b * α →
    ∀ w : Fin 4 → ℝ, w ∈ simplex (Fin 4) → w ∉ sisiSimplexFixedPts b α β₁ 0 k₁ k₂ →
      (β₁ * k₁ ≤ b + α →
        Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ 0 k₁ k₂)^[n] w)
          Filter.atTop (𝓝 sisiLambda1)) ∧
      (0 < w 1 + w 3 → b + α < β₁ * k₁ →
        Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ 0 k₁ k₂)^[n] w)
          Filter.atTop (𝓝 (sisiLambda16 b α β₁ k₁)))

/-- Definitional unfolding of `Papers.arxiv_2111_13430.SisiBoundaryConjecture`. -/
theorem sisiBoundaryConjecture_def :
    SisiBoundaryConjecture =
      (∀ b α β₁ k₁ k₂ : ℝ, IsSisiQSOCond b α β₁ 0 k₁ k₂ → 0 < b * α →
        ∀ w : Fin 4 → ℝ, w ∈ simplex (Fin 4) → w ∉ sisiSimplexFixedPts b α β₁ 0 k₁ k₂ →
          (β₁ * k₁ ≤ b + α →
            Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ 0 k₁ k₂)^[n] w)
              Filter.atTop (𝓝 sisiLambda1)) ∧
          (0 < w 1 + w 3 → b + α < β₁ * k₁ →
            Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ 0 k₁ k₂)^[n] w)
              Filter.atTop (𝓝 (sisiLambda16 b α β₁ k₁)))) :=
  rfl

@[simp, grind =]
theorem sisiBoundaryConjecture_iff :
    SisiBoundaryConjecture ↔
      ∀ b α β₁ k₁ k₂ : ℝ, IsSisiQSOCond b α β₁ 0 k₁ k₂ → 0 < b * α →
        ∀ w : Fin 4 → ℝ, w ∈ simplex (Fin 4) → w ∉ sisiSimplexFixedPts b α β₁ 0 k₁ k₂ →
          (β₁ * k₁ ≤ b + α →
            Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ 0 k₁ k₂)^[n] w)
              Filter.atTop (𝓝 sisiLambda1)) ∧
          (0 < w 1 + w 3 → b + α < β₁ * k₁ →
            Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ 0 k₁ k₂)^[n] w)
              Filter.atTop (𝓝 (sisiLambda16 b α β₁ k₁))) :=
  Iff.rfl

end BoundaryConjecture

/-! ### 2. Coordinate Jacobian Matrix and Theorem 2.6: Local Attraction of $\lambda_{16}$ -/

section Theorem26

/-- Explicit $4 \times 4$ coordinate Jacobian matrix of `Papers.arxiv_2111_13430.sisiMap b α β₁ β₂
k₁ k₂` at
`w : Fin 4 → ℝ`, with force of infection $A = k_1 w_1 + k_2 w_3$. -/
noncomputable def sisiJacobian (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let A := sisiForce k₁ k₂ (w 1) (w 3)
  Matrix.of
    ![![1 - b - β₁ * A, -β₁ * k₁ * w 0, 0, -β₁ * k₂ * w 0],
      ![β₁ * A, 1 - b - α + β₁ * k₁ * w 0, 0, β₁ * k₂ * w 0],
      ![0, α - β₂ * k₁ * w 2, 1 - b - β₂ * A, -β₂ * k₂ * w 2],
      ![0, β₂ * k₁ * w 2, β₂ * A, 1 - b + β₂ * k₂ * w 2]]

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiJacobian`. -/
theorem sisiJacobian_def (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiJacobian b α β₁ β₂ k₁ k₂ w =
      let A := sisiForce k₁ k₂ (w 1) (w 3)
      Matrix.of
        ![![1 - b - β₁ * A, -β₁ * k₁ * w 0, 0, -β₁ * k₂ * w 0],
          ![β₁ * A, 1 - b - α + β₁ * k₁ * w 0, 0, β₁ * k₂ * w 0],
          ![0, α - β₂ * k₁ * w 2, 1 - b - β₂ * A, -β₂ * k₂ * w 2],
          ![0, β₂ * k₁ * w 2, β₂ * A, 1 - b + β₂ * k₂ * w 2]] :=
  rfl

/-- Specialization of `Papers.arxiv_2111_13430.sisiJacobian` at $\beta_2 = 0$, matching the upper
block-triangular
Jacobian matrix in the boundary regime. -/
theorem sisiJacobian_beta2_eq_zero (b α β₁ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiJacobian b α β₁ 0 k₁ k₂ w =
      let A := sisiForce k₁ k₂ (w 1) (w 3)
      Matrix.of
        ![![1 - b - β₁ * A, -β₁ * k₁ * w 0, 0, -β₁ * k₂ * w 0],
          ![β₁ * A, 1 - b - α + β₁ * k₁ * w 0, 0, β₁ * k₂ * w 0],
          ![0, α, 1 - b, 0],
          ![0, 0, 0, 1 - b]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sisiJacobian_def]

/-- Explicit Fréchet derivative of `Papers.arxiv_2111_13430.sisiMap`: at every state `w : Fin 4 →
ℝ`,
`sisiMap b α β₁ β₂ k₁ k₂` has Fréchet derivative
`(Matrix.mulVecLin (sisiJacobian b α β₁ β₂ k₁ k₂ w)).toContinuousLinearMap`. -/
theorem hasFDerivAt_sisiMap (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    HasFDerivAt (sisiMap b α β₁ β₂ k₁ k₂)
      (Matrix.mulVecLin (sisiJacobian b α β₁ β₂ k₁ k₂ w)).toContinuousLinearMap w := by
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    (Matrix.mulVecLin (sisiJacobian b α β₁ β₂ k₁ k₂ w)).toContinuousLinearMap
  let p0 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p2 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  let p3 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 3
  have hp0 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 0) p0 w := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 1) p1 w := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 2) p2 w := p2.hasFDerivAt
  have hp3 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 3) p3 w := p3.hasFDerivAt
  have hF : HasFDerivAt (fun z : Fin 4 → ℝ ↦ sisiForce k₁ k₂ (z 1) (z 3))
      (k₁ • p1 + k₂ • p3) w :=
    ((hp1.const_mul k₁).add (hp3.const_mul k₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (sisiForce_def k₁ k₂ (z 1) (z 3)).symm)
  have hL : L = ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj i).comp L := by
    ext v i
    rfl
  change HasFDerivAt (fun z i ↦ sisiMap b α β₁ β₂ k₁ k₂ z i) L w
  rw [hL, hasFDerivAt_pi]
  intro i
  fin_cases i
  · refine ((((hp0.add_const b).sub (hp0.const_mul b)).sub
      ((hF.const_mul β₁).mul hp0)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (sisiMap_zero b α β₁ β₂ k₁ k₂ z).symm)).congr_fderiv ?_
    ext v
    simp only [Fin.zero_eta, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, sisiJacobian_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, L, p0, p1, p3,
      sisiForce_def]
    ring
  · refine ((((hp1.sub (hp1.const_mul b)).sub (hp1.const_mul α)).add
      ((hF.const_mul β₁).mul hp0)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (sisiMap_one b α β₁ β₂ k₁ k₂ z).symm)).congr_fderiv ?_
    ext v
    simp only [Fin.mk_one, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, sisiJacobian_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, L, p0, p1, p3,
      sisiForce_def]
    ring
  · refine ((((hp2.sub (hp2.const_mul b)).add (hp1.const_mul α)).sub
      ((hF.const_mul β₂).mul hp2)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (sisiMap_two b α β₁ β₂ k₁ k₂ z).symm)).congr_fderiv ?_
    ext v
    simp only [Fin.reduceFinMk, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, sisiJacobian_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, L, p1, p2, p3,
      sisiForce_def]
    ring
  · refine (((hp3.sub (hp3.const_mul b)).add
      ((hF.const_mul β₂).mul hp2)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (sisiMap_three b α β₁ β₂ k₁ k₂ z).symm)).congr_fderiv ?_
    ext v
    simp only [Fin.reduceFinMk, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, sisiJacobian_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, L, p1, p2, p3,
      sisiForce_def]
    ring

/-- `Papers.arxiv_2111_13430.sisiMap` is differentiable at every state `w : Fin 4 → ℝ`. -/
theorem differentiableAt_sisiMap (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    DifferentiableAt ℝ (sisiMap b α β₁ β₂ k₁ k₂) w :=
  (hasFDerivAt_sisiMap b α β₁ β₂ k₁ k₂ w).differentiableAt

/-- Coordinate Jacobian identification: `fderivMatrix (sisiMap b α β₁ β₂ k₁ k₂) w` equals
`sisiJacobian b α β₁ β₂ k₁ k₂ w`. -/
@[simp, grind =]
theorem fderivMatrix_sisiMap (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    fderivMatrix (sisiMap b α β₁ β₂ k₁ k₂) w = sisiJacobian b α β₁ β₂ k₁ k₂ w :=
  fderivMatrix_eq_of_hasFDerivAt (hasFDerivAt_sisiMap b α β₁ β₂ k₁ k₂ w)

private lemma det_fin4_of_sparse {R : Type*} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R)
    (h02 : B 0 2 = 0) (h12 : B 1 2 = 0)
    (h30 : B 3 0 = 0) (h31 : B 3 1 = 0) (h32 : B 3 2 = 0) :
    B.det = B 2 2 * B 3 3 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by
  rw [Matrix.det_succ_row B 3, Fin.sum_univ_four, h30, h31, h32]
  have hsub : B.submatrix (Fin.succAbove 3) (Fin.succAbove 3) =
      B.submatrix Fin.castSucc Fin.castSucc := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [mul_zero, zero_mul, zero_add]
  rw [hsub, Matrix.det_fin_three]
  have hs02 : (B.submatrix Fin.castSucc Fin.castSucc) 0 2 = 0 := h02
  have hs12 : (B.submatrix Fin.castSucc Fin.castSucc) 1 2 = 0 := h12
  rw [hs02, hs12]
  dsimp only [Matrix.submatrix_apply]
  change (-1 : R) ^ (3 + 3 : ℕ) * B 3 3 *
    (B 0 0 * B 1 1 * B 2 2 - B 0 0 * 0 * B 2 1 - B 0 1 * B 1 0 * B 2 2 +
      B 0 1 * 0 * B 2 0 + 0 * B 1 0 * B 2 1 - 0 * B 1 1 * B 2 0) = _
  ring

/-- Characteristic determinant identity `(2.5)` of `sisiJacobian` at
`sisiLambda16 b α β₁ k₁` when $\beta_2 = 0$: for $b + \alpha \ne 0$, $\beta_1 \ne 0$, and
$k_1 \ne 0$, the characteristic polynomial factors as
$(1 - b - \mu)^2 \bigl((1 - b - \beta_1 A - \mu)(1 - \mu) + \beta_1 A (b + \alpha)\bigr)$ where
$A = \frac{b(\beta_1 k_1 - b - \alpha)}{\beta_1 (b + \alpha)}$. -/
theorem det_sisiJacobian_sisiLambda16_sub_smul {b α β₁ k₁ k₂ : ℝ}
    (hba : b + α ≠ 0) (hβ₁ : β₁ ≠ 0) (hk₁ : k₁ ≠ 0) (μ : ℂ) :
    let A : ℝ := b * (β₁ * k₁ - b - α) / (β₁ * (b + α))
    ((sisiJacobian b α β₁ 0 k₁ k₂ (sisiLambda16 b α β₁ k₁)).map Complex.ofRealHom - μ • 1).det =
      ((1 : ℂ) - b - μ) ^ 2 *
        (((1 : ℂ) - b - β₁ * A - μ) * (1 - μ) + β₁ * A * (b + α)) := by
  intro A
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    (sisiJacobian b α β₁ 0 k₁ k₂ (sisiLambda16 b α β₁ k₁)).map Complex.ofRealHom - μ • 1
  have hdet := det_fin4_of_sparse M (by simp [M, sisiJacobian_def])
    (by simp [M, sisiJacobian_def]) (by simp [M, sisiJacobian_def])
    (by simp [M, sisiJacobian_def]) (by simp [M, sisiJacobian_def])
  have hF_eq : sisiForce k₁ k₂ (sisiLambda16 b α β₁ k₁ 1) (sisiLambda16 b α β₁ k₁ 3) = A := by
    simp only [sisiForce_def, sisiLambda16_one, sisiLambda16_three, A]; field_simp [hba, hβ₁, hk₁]
    ring
  have hM00 : M 0 0 = (1 : ℂ) - b - β₁ * A - μ := by
    dsimp only [M, Matrix.sub_apply, Matrix.map_apply, sisiJacobian_def, Matrix.of_apply,
      Matrix.cons_val_zero]; rw [hF_eq]
    simp only [map_sub, map_one, map_mul, Complex.ofRealHom_eq_coe, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hM01 : M 0 1 = -((b : ℂ) + α) := by
    have hreal : -β₁ * k₁ * sisiLambda16 b α β₁ k₁ 0 = -(b + α) := by
      rw [sisiLambda16_zero]; field_simp [hβ₁, hk₁]
    dsimp only [M, Matrix.sub_apply, Matrix.map_apply, sisiJacobian_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hreal]
    simp only [map_neg, map_add, Complex.ofRealHom_eq_coe, Matrix.smul_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 1), smul_eq_mul, mul_zero, sub_zero]
  have hM10 : M 1 0 = (β₁ : ℂ) * A := by
    dsimp only [M, Matrix.sub_apply, Matrix.map_apply, sisiJacobian_def, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hF_eq]
    simp only [map_mul, Complex.ofRealHom_eq_coe, Matrix.smul_apply,
      Matrix.one_apply_ne (by decide : (1 : Fin 4) ≠ 0), smul_eq_mul, mul_zero, sub_zero]
  have hM11 : M 1 1 = 1 - μ := by
    have hreal : 1 - b - α + β₁ * k₁ * sisiLambda16 b α β₁ k₁ 0 = 1 := by
      rw [sisiLambda16_zero]; field_simp [hβ₁, hk₁]; ring
    dsimp only [M, Matrix.sub_apply, Matrix.map_apply, sisiJacobian_def, Matrix.of_apply,
      Matrix.cons_val_one]; rw [hreal]; simp
  have hM22 : M 2 2 = (1 : ℂ) - b - μ := by simp [M, sisiJacobian_def]
  have hM33 : M 3 3 = (1 : ℂ) - b - μ := by simp [M, sisiJacobian_def]
  change M.det = _; rw [hdet, hM00, hM01, hM10, hM11, hM22, hM33]; ring

private lemma isFixedPt_sisiMap_sisiLambda16_aux {b α β₁ k₁ k₂ : ℝ}
    (hba : b + α ≠ 0) (hβ₁ : β₁ ≠ 0) (hk₁ : k₁ ≠ 0) :
    Function.IsFixedPt (sisiMap b α β₁ 0 k₁ k₂) (sisiLambda16 b α β₁ k₁) := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sisiMap_zero, sisiMap_one, sisiMap_two,
      sisiMap_three, sisiForce_def, sisiLambda16_zero, sisiLambda16_one, sisiLambda16_two,
      sisiLambda16_three] <;>
    field_simp [hba, hβ₁, hk₁] <;>
    ring

private lemma norm_lt_one_of_quad_eq_zero {s c : ℝ} {μ : ℂ}
    (hc : c < 1) (hs1 : s < 1 + c) (hs2 : -s < 1 + c)
    (hroot : μ ^ 2 - (s : ℂ) * μ + (c : ℂ) = 0) :
    ‖μ‖ < 1 := by
  let x : ℝ := μ.re; let y : ℝ := μ.im
  have hsub := Complex.re_add_im μ ▸ hroot
  have hre : x ^ 2 - y ^ 2 - s * x + c = 0 := by
    have h := congrArg Complex.re hsub
    simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re] at h
    dsimp [x, y]; linarith
  have him : y * (2 * x - s) = 0 := by
    have h := congrArg Complex.im hsub
    simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im] at h
    dsimp [x, y]; linarith
  have hnorm_sq : ‖μ‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [x, y]; ring
  have hsq_lt_one : x ^ 2 + y ^ 2 < 1 := by
    rcases mul_eq_zero.mp him with hy0 | h2x
    · have hx_lt : x < 1 := by
        by_contra hge; have hx1 := not_lt.mp hge
        nlinarith [show 0 ≤ (x - 1) * (x - c) by nlinarith, sq_nonneg y]
      have hx_gt : -1 < x := by
        by_contra hle; have hx1 := not_lt.mp hle
        nlinarith [show 0 ≤ (x + 1) * (x + c) by nlinarith, sq_nonneg y]
      rw [hy0]; nlinarith
    · rw [show s = 2 * x by linarith] at hre; linarith
  nlinarith [norm_nonneg μ]

/-- Spectral attraction of $\lambda_{16}$ in the boundary regime: under parameter condition `(2.2)`
(`IsSisiQSOCond`), $\beta_2 = 0$, $b + \alpha < \beta_1 k_1$, and $0 < b \alpha$, the boundary
equilibrium `sisiLambda16 b α β₁ k₁` is a spectrally attracting fixed point of `sisiMap`. -/
theorem isSpectralAttractingFixedPt_sisiLambda16 {b α β₁ β₂ k₁ k₂ : ℝ}
    (hcond : IsSisiQSOCond b α β₁ β₂ k₁ k₂) (hβ₂ : β₂ = 0)
    (hgt : b + α < β₁ * k₁) (hbα : 0 < b * α) :
    IsSpectralAttractingFixedPt (sisiMap b α β₁ β₂ k₁ k₂) (sisiLambda16 b α β₁ k₁) := by
  subst hβ₂
  have hb_pos : 0 < b := (eq_or_lt_of_le hcond.b_nonneg).resolve_left fun h0 ↦ by simp [← h0] at hbα
  have hα_pos : 0 < α :=
    (eq_or_lt_of_le hcond.alpha_nonneg).resolve_left fun h0 ↦ by simp [← h0] at hbα
  have hba_pos : 0 < b + α := add_pos hb_pos hα_pos
  have hbk_pos : 0 < β₁ * k₁ := hba_pos.trans hgt
  have hβ₁_ne : β₁ ≠ 0 := left_ne_zero_of_mul hbk_pos.ne'
  have hk₁_ne : k₁ ≠ 0 := right_ne_zero_of_mul hbk_pos.ne'
  have hab_le_one : α + b ≤ 1 := hcond.alpha_add_b_le_one
  have hbk_sub_le_one : β₁ * k₁ - b - α ≤ 1 := by
    have habs : |α + b - β₁ * k₁| ≤ 1 := (isSisiQSOCond_iff.mp hcond).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    linarith [(abs_le.mp habs).1]
  refine isSpectralAttractingFixedPt_of_hasFDerivAt
    (isFixedPt_sisiMap_sisiLambda16_aux hba_pos.ne' hβ₁_ne hk₁_ne)
    (hasFDerivAt_sisiMap b α β₁ 0 k₁ k₂ (sisiLambda16 b α β₁ k₁)) fun μ hμ ↦ ?_
  rw [mem_spectrum_map_ofRealHom_iff_det_sub_smul_eq_zero,
    det_sisiJacobian_sisiLambda16_sub_smul hba_pos.ne' hβ₁_ne hk₁_ne μ] at hμ
  let A : ℝ := b * (β₁ * k₁ - b - α) / (β₁ * (b + α))
  let p : ℝ := β₁ * A
  have hp_eq : p = b * (β₁ * k₁ - b - α) / (b + α) := by
    dsimp [p, A]; field_simp [hβ₁_ne, hba_pos.ne']
  have hp_pos : 0 < p := hp_eq ▸ div_pos (mul_pos hb_pos (by linarith)) hba_pos
  have hp_lt_one : p < 1 := by rw [hp_eq, div_lt_one hba_pos]; nlinarith
  rcases mul_eq_zero.mp hμ with hlin | hquad
  · have hμ_eq : μ = ((1 - b : ℝ) : ℂ) := by
      have h0 : (1 : ℂ) - b - μ = 0 := sq_eq_zero_iff.mp hlin
      push_cast; linear_combination -h0
    rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  · let s : ℝ := 2 - b - p
    let c : ℝ := p * α + (1 - b) * (1 - p)
    have hroot : μ ^ 2 - (s : ℂ) * μ + (c : ℂ) = 0 := by
      have hp_cast : (β₁ : ℂ) * (A : ℂ) = (p : ℂ) := by dsimp [p]; push_cast; rfl
      rw [hp_cast] at hquad; push_cast [s, c]; linear_combination hquad
    have hc_lt_one : c < 1 := by
      have h1mc : 1 - c = b * (1 - p) + p * (1 - α) := by dsimp [c]; ring
      linarith [mul_pos hb_pos (by linarith : 0 < 1 - p), mul_pos hp_pos (by linarith : 0 < 1 - α)]
    have hs1 : s < 1 + c := by
      have hdiff : 1 + c - s = p * (b + α) := by dsimp [s, c]; ring
      linarith [mul_pos hp_pos hba_pos]
    have hs2 : -s < 1 + c := by
      have hsum : 1 + c + s = 2 * (1 - b) + 2 * (1 - p) + p * (b + α) := by dsimp [s, c]; ring
      linarith [mul_pos hp_pos hba_pos]
    exact norm_lt_one_of_quad_eq_zero hc_lt_one hs1 hs2 hroot

/-- Under the hypotheses of `isSpectralAttractingFixedPt_sisiLambda16`, `sisiLambda16 b α β₁ k₁` is
a hyperbolic fixed point of `sisiMap`. -/
theorem isHyperbolicFixedPt_sisiLambda16 {b α β₁ β₂ k₁ k₂ : ℝ}
    (hcond : IsSisiQSOCond b α β₁ β₂ k₁ k₂) (hβ₂ : β₂ = 0)
    (hgt : b + α < β₁ * k₁) (hbα : 0 < b * α) :
    IsHyperbolicFixedPt (sisiMap b α β₁ β₂ k₁ k₂) (sisiLambda16 b α β₁ k₁) :=
  (isSpectralAttractingFixedPt_sisiLambda16 hcond hβ₂ hgt hbα).isHyperbolicFixedPt

/-- Discrete-time local asymptotic stability of `sisiLambda16 b α β₁ k₁` when $\beta_2 = 0$,
$b + \alpha < \beta_1 k_1$, and $0 < b \alpha$. -/
theorem isDiscreteLocallyAsymptoticallyStable_sisiLambda16 {b α β₁ β₂ k₁ k₂ : ℝ}
    (hcond : IsSisiQSOCond b α β₁ β₂ k₁ k₂) (hβ₂ : β₂ = 0)
    (hgt : b + α < β₁ * k₁) (hbα : 0 < b * α) :
    IsDiscreteLocallyAsymptoticallyStable (sisiMap b α β₁ β₂ k₁ k₂) (sisiLambda16 b α β₁ k₁) :=
  (isSpectralAttractingFixedPt_sisiLambda16 hcond hβ₂ hgt hbα).isDiscreteLocallyAsymptoticallyStable

/-- Neighborhood filter attraction of `sisiLambda16 b α β₁ k₁` when $\beta_2 = 0$,
$b + \alpha < \beta_1 k_1$, and $0 < b \alpha$. -/
theorem exists_nhds_tendsto_sisiLambda16 {b α β₁ β₂ k₁ k₂ : ℝ}
    (hcond : IsSisiQSOCond b α β₁ β₂ k₁ k₂) (hβ₂ : β₂ = 0)
    (hgt : b + α < β₁ * k₁) (hbα : 0 < b * α) :
    ∃ U ∈ 𝓝 (sisiLambda16 b α β₁ k₁),
      ∀ w ∈ U, Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ β₂ k₁ k₂)^[n] w)
        Filter.atTop (𝓝 (sisiLambda16 b α β₁ k₁)) :=
  (isSpectralAttractingFixedPt_sisiLambda16 hcond hβ₂ hgt hbα).exists_nhds_tendsto_iterate

/-- Local attraction of `sisiLambda16 b α β₁ k₁`: under parameter condition `(2.2)`
(`IsSisiQSOCond`), $\beta_2 = 0$, $b + \alpha < \beta_1 k_1$, and $0 < b \alpha$, there exists an
open neighborhood `U` of `sisiLambda16 b α β₁ k₁` such that every initial state `w ∈ U` has forward
orbit `(sisiMap b α β₁ β₂ k₁ k₂)^[n] w` converging to `sisiLambda16 b α β₁ k₁`. -/
theorem exists_open_nhds_tendsto_sisiLambda16 {b α β₁ β₂ k₁ k₂ : ℝ}
    (hcond : IsSisiQSOCond b α β₁ β₂ k₁ k₂) (hβ₂ : β₂ = 0)
    (hgt : b + α < β₁ * k₁) (hbα : 0 < b * α) :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ sisiLambda16 b α β₁ k₁ ∈ U ∧
      ∀ w ∈ U, Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ β₂ k₁ k₂)^[n] w)
        Filter.atTop (𝓝 (sisiLambda16 b α β₁ k₁)) :=
  (isSpectralAttractingFixedPt_sisiLambda16 hcond hβ₂ hgt hbα).exists_open_nhds_tendsto_iterate

end Theorem26

/-! ### 3. Conjecture 2: Global Convergence When $\alpha b \beta_1 \beta_2 k_1 > 0$ -/

section InteriorConjecture

/-- Open global convergence statement for the discrete-time SISI operator in the interior regime
$\alpha b \beta_1 \beta_2 k_1 > 0$: for every parameter tuple satisfying `IsSisiQSOCond` with
$0 < \alpha b \beta_1 \beta_2 k_1$, and every non-fixed initial state $w \in S^3$, the trajectory
converges to $\lambda_1$ when $(w_1 = 0 \wedge w_3 = 0) \vee \beta_1 k_1 \le b + \alpha$, and
converges to $\lambda_{17}(A)$ (for a positive endemic root $A > 0$ of `IsSisiEndemicRoot`) when
$0 < w_1 + w_3$ and $b + \alpha < \beta_1 k_1$. -/
def SisiInteriorConjecture : Prop :=
  ∀ b α β₁ β₂ k₁ k₂ : ℝ, IsSisiQSOCond b α β₁ β₂ k₁ k₂ →
    0 < α * b * β₁ * β₂ * k₁ →
      ∀ w : Fin 4 → ℝ, w ∈ simplex (Fin 4) → w ∉ sisiSimplexFixedPts b α β₁ β₂ k₁ k₂ →
        (((w 1 = 0 ∧ w 3 = 0) ∨ β₁ * k₁ ≤ b + α) →
          Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ β₂ k₁ k₂)^[n] w)
            Filter.atTop (𝓝 sisiLambda1)) ∧
        (0 < w 1 + w 3 → b + α < β₁ * k₁ →
          ∃ A : ℝ, 0 < A ∧ IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A ∧
            Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ β₂ k₁ k₂)^[n] w)
              Filter.atTop (𝓝 (sisiLambda17 b α β₁ β₂ A)))

/-- Definitional unfolding of `Papers.arxiv_2111_13430.SisiInteriorConjecture`. -/
theorem sisiInteriorConjecture_def :
    SisiInteriorConjecture =
      (∀ b α β₁ β₂ k₁ k₂ : ℝ, IsSisiQSOCond b α β₁ β₂ k₁ k₂ →
        0 < α * b * β₁ * β₂ * k₁ →
          ∀ w : Fin 4 → ℝ, w ∈ simplex (Fin 4) → w ∉ sisiSimplexFixedPts b α β₁ β₂ k₁ k₂ →
            (((w 1 = 0 ∧ w 3 = 0) ∨ β₁ * k₁ ≤ b + α) →
              Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ β₂ k₁ k₂)^[n] w)
                Filter.atTop (𝓝 sisiLambda1)) ∧
            (0 < w 1 + w 3 → b + α < β₁ * k₁ →
              ∃ A : ℝ, 0 < A ∧ IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A ∧
                Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ β₂ k₁ k₂)^[n] w)
                  Filter.atTop (𝓝 (sisiLambda17 b α β₁ β₂ A)))) :=
  rfl

@[simp, grind =]
theorem sisiInteriorConjecture_iff :
    SisiInteriorConjecture ↔
      ∀ b α β₁ β₂ k₁ k₂ : ℝ, IsSisiQSOCond b α β₁ β₂ k₁ k₂ →
        0 < α * b * β₁ * β₂ * k₁ →
          ∀ w : Fin 4 → ℝ, w ∈ simplex (Fin 4) → w ∉ sisiSimplexFixedPts b α β₁ β₂ k₁ k₂ →
            (((w 1 = 0 ∧ w 3 = 0) ∨ β₁ * k₁ ≤ b + α) →
              Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ β₂ k₁ k₂)^[n] w)
                Filter.atTop (𝓝 sisiLambda1)) ∧
            (0 < w 1 + w 3 → b + α < β₁ * k₁ →
              ∃ A : ℝ, 0 < A ∧ IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A ∧
                Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ β₂ k₁ k₂)^[n] w)
                  Filter.atTop (𝓝 (sisiLambda17 b α β₁ β₂ A))) :=
  Iff.rfl

end InteriorConjecture

/-! ### 4. Reduced $(u, z)$ Operator `(2.7)` and Lemma 2.8: Cone Invariance -/

section ReducedConeInvariance

/-- Planar reduced step operator
$W(u, z) = (u - bu - \alpha u + \beta_1 k_1 u x, z - bz + \alpha u)$ governing $(u^{(1)}, z^{(1)})$
with $z = y + v$ when $k_2 = 0$. -/
def sisiReducedStep (b α β₁ k₁ x : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 0 - b * p 0 - α * p 0 + β₁ * k₁ * p 0 * x,
    p 1 - b * p 1 + α * p 0]

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiReducedStep`. -/
theorem sisiReducedStep_def (b α β₁ k₁ x : ℝ) (p : Fin 2 → ℝ) :
    sisiReducedStep b α β₁ k₁ x p =
      ![p 0 - b * p 0 - α * p 0 + β₁ * k₁ * p 0 * x,
        p 1 - b * p 1 + α * p 0] :=
  rfl

@[simp, grind =]
theorem sisiReducedStep_zero (b α β₁ k₁ x : ℝ) (p : Fin 2 → ℝ) :
    sisiReducedStep b α β₁ k₁ x p 0 = p 0 - b * p 0 - α * p 0 + β₁ * k₁ * p 0 * x :=
  rfl

@[simp, grind =]
theorem sisiReducedStep_one (b α β₁ k₁ x : ℝ) (p : Fin 2 → ℝ) :
    sisiReducedStep b α β₁ k₁ x p 1 = p 1 - b * p 1 + α * p 0 :=
  rfl

/-- Exact projection identity linking `sisiMap b α β₁ β₂ k₁ 0` to `sisiReducedStep`: for any state
`w : Fin 4 → ℝ`, the pair `(V(w)_1, V(w)_2 + V(w)_3)` equals
`sisiReducedStep b α β₁ k₁ (w 0) ![w 1, w 2 + w 3]`. -/
theorem sisiReducedStep_sisiMap (b α β₁ β₂ k₁ : ℝ) (w : Fin 4 → ℝ) :
    ![sisiMap b α β₁ β₂ k₁ 0 w 1,
      sisiMap b α β₁ β₂ k₁ 0 w 2 + sisiMap b α β₁ β₂ k₁ 0 w 3] =
      sisiReducedStep b α β₁ k₁ (w 0) ![w 1, w 2 + w 3] := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      sisiMap_one, sisiMap_two, sisiMap_three, sisiReducedStep_zero, sisiReducedStep_one,
      sisiForce_def] <;>
    ring

/-- Exact cone-difference algebraic identity for `Papers.arxiv_2111_13430.sisiReducedStep`:
$b z^{(1)} - \alpha u^{(1)} = (b z - \alpha u)(1 - b) + \alpha u (b + \alpha - \beta_1 k_1 x)$. -/
theorem sisiReducedStep_cone_identity (b α β₁ k₁ x : ℝ) (p : Fin 2 → ℝ) :
    b * sisiReducedStep b α β₁ k₁ x p 1 - α * sisiReducedStep b α β₁ k₁ x p 0 =
      (b * p 1 - α * p 0) * (1 - b) + α * p 0 * (b + α - β₁ * k₁ * x) := by
  rw [sisiReducedStep_zero, sisiReducedStep_one]
  ring

/-- Invariant sub-simplex cone
$M = \{(u, z) \in \mathbb{R}^2 : u \ge 0,\; z \ge 0,\; u + z \le 1,\; b z - \alpha u \ge 0\}$
for the reduced $(u, z)$ dynamics in the subcritical/critical regime $\beta_1 k_1 \le b + \alpha$.
-/
def sisiInvariantCone (b α : ℝ) : Set (Fin 2 → ℝ) :=
  { p : Fin 2 → ℝ | (∀ i, 0 ≤ p i) ∧ p 0 + p 1 ≤ 1 ∧ 0 ≤ b * p 1 - α * p 0 }

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiInvariantCone`. -/
theorem sisiInvariantCone_def (b α : ℝ) :
    sisiInvariantCone b α =
      { p : Fin 2 → ℝ | (∀ i, 0 ≤ p i) ∧ p 0 + p 1 ≤ 1 ∧ 0 ≤ b * p 1 - α * p 0 } :=
  rfl

@[simp, grind =]
theorem mem_sisiInvariantCone_iff {b α : ℝ} {p : Fin 2 → ℝ} :
    p ∈ sisiInvariantCone b α ↔
      (∀ i, 0 ≤ p i) ∧ p 0 + p 1 ≤ 1 ∧ 0 ≤ b * p 1 - α * p 0 :=
  Iff.rfl

/-- Forward invariance of `sisiInvariantCone b α` under `sisiReducedStep b α β₁ k₁ x` whenever
$0 \le \alpha$, $\alpha + b \le 1$, $0 \le \beta_1 k_1 \le b + \alpha$, and $x \in [0, 1]$. -/
theorem sisiReducedStep_mem_sisiInvariantCone {b α β₁ k₁ x : ℝ} {p : Fin 2 → ℝ}
    (hα : 0 ≤ α) (hab : α + b ≤ 1)
    (hbk_nn : 0 ≤ β₁ * k₁) (hbk : β₁ * k₁ ≤ b + α) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ sisiInvariantCone b α) :
    sisiReducedStep b α β₁ k₁ x p ∈ sisiInvariantCone b α := by
  rcases mem_sisiInvariantCone_iff.mp hp with ⟨hp_nn, hp_sum, hp_cone⟩
  have hp0 : 0 ≤ p 0 := hp_nn 0
  have hp1 : 0 ≤ p 1 := hp_nn 1
  have hbkx_nn : 0 ≤ β₁ * k₁ * x := mul_nonneg hbk_nn hx.1
  have hbkx_le : β₁ * k₁ * x ≤ b + α :=
    (mul_le_mul_of_nonneg_left hx.2 hbk_nn).trans ((mul_one _).le.trans hbk)
  rw [mem_sisiInvariantCone_iff]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · rw [Fin.zero_eta, sisiReducedStep_zero]
      linarith [mul_nonneg (by linarith : 0 ≤ 1 - b - α) hp0, mul_nonneg hbkx_nn hp0]
    · rw [Fin.mk_one, sisiReducedStep_one]
      linarith [mul_nonneg (by linarith : 0 ≤ 1 - b) hp1, mul_nonneg hα hp0]
  · rw [sisiReducedStep_zero, sisiReducedStep_one]
    have hprod_le := mul_le_mul_of_nonneg_right hbkx_le hp0
    linarith [show (p 0 - b * p 0 - α * p 0 + (b + α) * p 0) + (p 1 - b * p 1 + α * p 0) =
      (p 0 + p 1) - (b * p 1 - α * p 0) by ring]
  · rw [sisiReducedStep_cone_identity]
    linarith [mul_nonneg hp_cone (by linarith : 0 ≤ 1 - b),
      mul_nonneg (mul_nonneg hα hp0) (by linarith : 0 ≤ b + α - β₁ * k₁ * x)]

/-- `Set.MapsTo` formulation of cone invariance for `Papers.arxiv_2111_13430.sisiReducedStep`. -/
theorem mapsTo_sisiReducedStep_sisiInvariantCone {b α β₁ k₁ x : ℝ}
    (hα : 0 ≤ α) (hab : α + b ≤ 1)
    (hbk_nn : 0 ≤ β₁ * k₁) (hbk : β₁ * k₁ ≤ b + α) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Set.MapsTo (sisiReducedStep b α β₁ k₁ x) (sisiInvariantCone b α) (sisiInvariantCone b α) :=
  fun _ hp ↦ sisiReducedStep_mem_sisiInvariantCone hα hab hbk_nn hbk hx hp

/-- Trajectory-level persistence of `sisiInvariantCone b α` along iterates of `sisiMap` when
$k_2 = 0$ and $\beta_1 k_1 \le b + \alpha$: once the projected state
$(u^{(k)}, y^{(k)} + v^{(k)})$ enters `sisiInvariantCone b α`, it remains in `sisiInvariantCone b α`
for all subsequent steps $k + m$. -/
theorem iterate_sisiMap_proj_mem_sisiInvariantCone {b α β₁ β₂ k₁ : ℝ}
    (hcond : IsSisiQSOCond b α β₁ β₂ k₁ 0) (hbk : β₁ * k₁ ≤ b + α)
    {w : Fin 4 → ℝ} (hw : w ∈ simplex (Fin 4)) {k : ℕ}
    (hk : ![(sisiMap b α β₁ β₂ k₁ 0)^[k] w 1,
            (sisiMap b α β₁ β₂ k₁ 0)^[k] w 2 + (sisiMap b α β₁ β₂ k₁ 0)^[k] w 3] ∈
          sisiInvariantCone b α)
    (m : ℕ) :
    ![(sisiMap b α β₁ β₂ k₁ 0)^[k + m] w 1,
      (sisiMap b α β₁ β₂ k₁ 0)^[k + m] w 2 + (sisiMap b α β₁ β₂ k₁ 0)^[k + m] w 3] ∈
      sisiInvariantCone b α := by
  induction m with
  | zero => simpa using hk
  | succ m ih =>
    have hwm : (sisiMap b α β₁ β₂ k₁ 0)^[k + m] w ∈ simplex (Fin 4) :=
      iterate_sisiMap_mem_simplex hcond (k + m) hw
    have hx_mem : (sisiMap b α β₁ β₂ k₁ 0)^[k + m] w 0 ∈ Set.Icc (0 : ℝ) 1 :=
      mem_Icc_of_mem_simplex hwm 0
    have hstep : k + (m + 1) = (k + m) + 1 := by omega
    rw [hstep, Function.iterate_succ_apply', sisiReducedStep_sisiMap]
    exact sisiReducedStep_mem_sisiInvariantCone hcond.alpha_nonneg
      hcond.alpha_add_b_le_one (mul_nonneg hcond.beta1_nonneg hcond.k1_nonneg) hbk hx_mem ih

end ReducedConeInvariance

/-! ### 5. Theorem 2.7, Disease-Free Edge Convergence, $b = 0$ Counterexample, and Witnesses -/

section ExtinctionAndCounterexample

private lemma tendsto_sisiLambda1_of_u_and_z_tendsto_zero {f : ℕ → Fin 4 → ℝ}
    (hmem : ∀ n, f n ∈ simplex (Fin 4))
    (hu : Tendsto (fun n ↦ f n 1) atTop (𝓝 0))
    (hz : Tendsto (fun n ↦ f n 2 + f n 3) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 sisiLambda1) := by
  have hw2 : Tendsto (fun n ↦ f n 2) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ nonneg_of_mem_simplex (hmem n) 2)
      (fun n ↦ le_add_of_nonneg_right (nonneg_of_mem_simplex (hmem n) 3)) hz
  have hw3 : Tendsto (fun n ↦ f n 3) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ nonneg_of_mem_simplex (hmem n) 3)
      (fun n ↦ le_add_of_nonneg_left (nonneg_of_mem_simplex (hmem n) 2)) hz
  have hw0 : Tendsto (fun n ↦ f n 0) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n ↦ 1 - f n 1 - (f n 2 + f n 3)) atTop (𝓝 (1 - 0 - 0)) :=
      (tendsto_const_nhds.sub hu).sub hz
    rw [sub_zero, sub_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    have hsum : f n 0 + f n 1 + f n 2 + f n 3 = 1 := by
      simpa only [Fin.sum_univ_four] using sum_eq_one_of_mem_simplex (hmem n)
    linarith
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · simpa only [Fin.zero_eta, sisiLambda1_zero] using hw0
  · simpa only [Fin.mk_one, sisiLambda1_one] using hu
  · simpa only [Fin.reduceFinMk, sisiLambda1_two] using hw2
  · simpa only [Fin.reduceFinMk, sisiLambda1_three] using hw3

private lemma tendsto_u_zero_of_beta1_mul_k1_le {b α β₁ β₂ k₁ : ℝ}
    (hcond : IsSisiQSOCond b α β₁ β₂ k₁ 0) (hb : 0 < b) (hbk : β₁ * k₁ ≤ b + α)
    {w : Fin 4 → ℝ} (hw : w ∈ simplex (Fin 4)) :
    Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ β₂ k₁ 0)^[n] w 1) atTop (𝓝 0) := by
  let V : (Fin 4 → ℝ) → (Fin 4 → ℝ) := sisiMap b α β₁ β₂ k₁ 0
  have hmem : ∀ n : ℕ, V^[n] w ∈ simplex (Fin 4) :=
    fun n ↦ iterate_sisiMap_mem_simplex hcond n hw
  have hba_pos : 0 < b + α := add_pos_of_pos_of_nonneg hb hcond.alpha_nonneg
  have hu_quad : ∀ n : ℕ, V^[n + 1] w 1 ≤ V^[n] w 1 - (b + α) * (V^[n] w 1) ^ 2 := fun n ↦ by
    have hsum : V^[n] w 0 + V^[n] w 1 + V^[n] w 2 + V^[n] w 3 = 1 := by
      simpa only [Fin.sum_univ_four] using sum_eq_one_of_mem_simplex (hmem n)
    have hw0_nn := nonneg_of_mem_simplex (hmem n) 0
    have hw1_nn := nonneg_of_mem_simplex (hmem n) 1
    have hw2_nn := nonneg_of_mem_simplex (hmem n) 2
    have hw3_nn := nonneg_of_mem_simplex (hmem n) 3
    have hmul : (β₁ * k₁ * V^[n] w 0) * V^[n] w 1 ≤ ((b + α) * (1 - V^[n] w 1)) * V^[n] w 1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hbk (by linarith) hw0_nn hba_pos.le) hw1_nn
    rw [Function.iterate_succ_apply']
    simp only [V, sisiMap_one, sisiForce_def, zero_mul, add_zero]
    linarith
  have hu_anti : Antitone (fun n : ℕ ↦ V^[n] w 1) :=
    antitone_nat_of_succ_le fun n ↦
      (hu_quad n).trans (sub_le_self _ (mul_nonneg hba_pos.le (sq_nonneg _)))
  have hu_bdd : BddBelow (Set.range fun n : ℕ ↦ V^[n] w 1) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact nonneg_of_mem_simplex (hmem n) 1⟩
  let u_bar : ℝ := ⨅ n : ℕ, V^[n] w 1
  have hu_conv : Tendsto (fun n : ℕ ↦ V^[n] w 1) atTop (𝓝 u_bar) :=
    tendsto_atTop_ciInf hu_anti hu_bdd
  have hle : u_bar ≤ u_bar - (b + α) * u_bar ^ 2 :=
    le_of_tendsto_of_tendsto (hu_conv.comp (tendsto_add_atTop_nat 1))
      (hu_conv.sub ((hu_conv.pow 2).const_mul (b + α))) (Eventually.of_forall hu_quad)
  have hu_bar_zero : u_bar = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg u_bar))
  rwa [hu_bar_zero] at hu_conv

private lemma tendsto_z_zero_of_beta1_mul_k1_le {b α β₁ β₂ k₁ : ℝ}
    (hcond : IsSisiQSOCond b α β₁ β₂ k₁ 0) (hb : 0 < b) (hbk : β₁ * k₁ ≤ b + α)
    {w : Fin 4 → ℝ} (hw : w ∈ simplex (Fin 4))
    (hu_lim : Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ β₂ k₁ 0)^[n] w 1) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ β₂ k₁ 0)^[n] w 2 + (sisiMap b α β₁ β₂ k₁ 0)^[n] w 3)
      atTop (𝓝 0) := by
  let V : (Fin 4 → ℝ) → (Fin 4 → ℝ) := sisiMap b α β₁ β₂ k₁ 0
  have hmem : ∀ n : ℕ, V^[n] w ∈ simplex (Fin 4) :=
    fun n ↦ iterate_sisiMap_mem_simplex hcond n hw
  let z : ℕ → ℝ := fun n ↦ V^[n] w 2 + V^[n] w 3
  have hz_step : ∀ n : ℕ, z (n + 1) = (1 - b) * z n + α * V^[n] w 1 := fun n ↦ by
    dsimp only [z]
    rw [Function.iterate_succ_apply']
    simp only [V, sisiMap_two, sisiMap_three, sisiForce_def]
    ring
  have hz_conv : ∃ z_bar : ℝ, Tendsto z atTop (𝓝 z_bar) := by
    by_cases hex : ∃ k : ℕ, ![V^[k] w 1, z k] ∈ sisiInvariantCone b α
    · obtain ⟨k, hk⟩ := hex
      have htail_anti : Antitone (fun m : ℕ ↦ z (k + m)) := antitone_nat_of_succ_le fun m ↦ by
        have hm := iterate_sisiMap_proj_mem_sisiInvariantCone hcond hbk hw hk m
        have hcone : 0 ≤ b * z (k + m) - α * V^[k + m] w 1 :=
          (mem_sisiInvariantCone_iff.mp hm).2.2
        have hkm : k + (m + 1) = (k + m) + 1 := by omega
        change z (k + (m + 1)) ≤ z (k + m)
        rw [hkm]
        linarith [hz_step (k + m)]
      have htail_bdd : BddBelow (Set.range fun m : ℕ ↦ z (k + m)) := ⟨0, by
        rintro _ ⟨m, rfl⟩
        exact add_nonneg (nonneg_of_mem_simplex (hmem _) 2) (nonneg_of_mem_simplex (hmem _) 3)⟩
      refine ⟨⨅ m : ℕ, z (k + m), ?_⟩
      rw [← tendsto_add_atTop_iff_nat k]
      simpa only [Nat.add_comm k] using tendsto_atTop_ciInf htail_anti htail_bdd
    · push Not at hex
      have hz_mono : Monotone z := monotone_nat_of_le_succ fun n ↦ by
        have hsum_n : V^[n] w 0 + V^[n] w 1 + V^[n] w 2 + V^[n] w 3 = 1 := by
          simpa only [Fin.sum_univ_four] using sum_eq_one_of_mem_simplex (hmem n)
        have hnn0 := nonneg_of_mem_simplex (hmem n) 0
        have hnn1 := nonneg_of_mem_simplex (hmem n) 1
        have hnn2 := nonneg_of_mem_simplex (hmem n) 2
        have hnn3 := nonneg_of_mem_simplex (hmem n) 3
        have hnot_cone : ¬ 0 ≤ b * z n - α * V^[n] w 1 := fun hcone ↦
          hex n (mem_sisiInvariantCone_iff.mpr ⟨fun i ↦ by
            fin_cases i
            · exact hnn1
            · exact add_nonneg hnn2 hnn3,
            by dsimp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith, hcone⟩)
        linarith [hz_step n]
      have hz_bdd : BddAbove (Set.range z) := ⟨1, by
        rintro _ ⟨n, rfl⟩
        have hsum_n : V^[n] w 0 + V^[n] w 1 + V^[n] w 2 + V^[n] w 3 = 1 := by
          simpa only [Fin.sum_univ_four] using sum_eq_one_of_mem_simplex (hmem n)
        linarith [nonneg_of_mem_simplex (hmem n) 0, nonneg_of_mem_simplex (hmem n) 1]⟩
      exact ⟨⨆ n : ℕ, z n, tendsto_atTop_ciSup hz_mono hz_bdd⟩
  obtain ⟨z_bar, hz_lim'⟩ := hz_conv
  have heq : z_bar = (1 - b) * z_bar + α * 0 :=
    tendsto_nhds_unique (hz_lim'.comp (tendsto_add_atTop_nat 1))
      (((hz_lim'.const_mul (1 - b)).add (hu_lim.const_mul α)).congr fun n ↦ (hz_step n).symm)
  have hz_bar_zero : z_bar = 0 := (mul_eq_zero.mp (by linarith : b * z_bar = 0)).resolve_left hb.ne'
  rwa [hz_bar_zero] at hz_lim'

/-- Global disease-free convergence when $k_2 = 0$ and $b > 0$: under parameter condition `(2.2)`
(`IsSisiQSOCond`), $0 < b$, and $k_2 = 0$, every initial state `w ∈ simplex (Fin 4)` satisfying
$w_1 = 0 \vee \beta_1 k_1 \le b + \alpha$ has forward orbit `(sisiMap b α β₁ β₂ k₁ k₂)^[n] w`
converging to `sisiLambda1 = (1, 0, 0, 0)`. -/
theorem tendsto_iterate_sisiMap_sisiLambda1_of_k2_eq_zero {b α β₁ β₂ k₁ k₂ : ℝ}
    (hcond : IsSisiQSOCond b α β₁ β₂ k₁ k₂) (hb : 0 < b) (hk₂ : k₂ = 0)
    {w : Fin 4 → ℝ} (hw : w ∈ simplex (Fin 4)) (hor : w 1 = 0 ∨ β₁ * k₁ ≤ b + α) :
    Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ β₂ k₁ k₂)^[n] w)
      Filter.atTop (𝓝 sisiLambda1) := by
  subst hk₂
  let V : (Fin 4 → ℝ) → (Fin 4 → ℝ) := sisiMap b α β₁ β₂ k₁ 0
  have hmem : ∀ n : ℕ, V^[n] w ∈ simplex (Fin 4) :=
    fun n ↦ iterate_sisiMap_mem_simplex hcond n hw
  rcases hor with hu0 | hbk
  · have hb_le_one : b ≤ 1 := hcond.b_le_one
    have hu_zero : ∀ n : ℕ, V^[n] w 1 = 0 := fun n ↦ by
      induction n with
      | zero => exact hu0
      | succ n ih => rw [Function.iterate_succ_apply']; simp [V, sisiMap_one, sisiForce_def, ih]
    have hz_pow : ∀ n : ℕ, V^[n] w 2 + V^[n] w 3 = (1 - b) ^ n * (w 2 + w 3) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        simp only [V, sisiMap_two, sisiMap_three, sisiForce_def, hu_zero n, mul_zero, add_zero]
        linear_combination (1 - b) * ih + (by ring : (1 - b) * (1 - b) ^ n * (w 2 + w 3) =
          (1 - b) ^ (n + 1) * (w 2 + w 3))
    have hz_lim : Tendsto (fun n : ℕ ↦ V^[n] w 2 + V^[n] w 3) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (1 - b) ^ n * (w 2 + w 3)) atTop (𝓝 0) := by
        simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const (w 2 + w 3)
      exact hpow.congr fun n ↦ (hz_pow n).symm
    exact tendsto_sisiLambda1_of_u_and_z_tendsto_zero hmem
      (tendsto_const_nhds.congr fun n ↦ (hu_zero n).symm) hz_lim
  · have hu_lim := tendsto_u_zero_of_beta1_mul_k1_le hcond hb hbk hw
    exact tendsto_sisiLambda1_of_u_and_z_tendsto_zero hmem hu_lim
      (tendsto_z_zero_of_beta1_mul_k1_le hcond hb hbk hw hu_lim)

/-- Disease-free edge convergence on `sisiFace9` ($\Lambda_9 = \{w \in S^3 : w_1 = w_3 = 0\}$):
whenever $0 < b \le 1$, every initial state `w ∈ sisiFace9` converges under iteration of
`sisiMap b α β₁ β₂ k₁ k₂` to `sisiLambda1` (verifying the $u^0 = v^0 = 0$ case of Conjecture 2 for
all nonnegative parameters with $0 < b \le 1$). -/
theorem tendsto_iterate_sisiMap_sisiLambda1_of_mem_sisiFace9 {b α β₁ β₂ k₁ k₂ : ℝ}
    (hb_pos : 0 < b) (hb_le : b ≤ 1) {w : Fin 4 → ℝ} (hw : w ∈ sisiFace9) :
    Filter.Tendsto (fun n : ℕ ↦ (sisiMap b α β₁ β₂ k₁ k₂)^[n] w)
      Filter.atTop (𝓝 sisiLambda1) := by
  let V : (Fin 4 → ℝ) → (Fin 4 → ℝ) := sisiMap b α β₁ β₂ k₁ k₂
  have hinv : ∀ n : ℕ, V^[n] w ∈ sisiFace9 ∧ V^[n] w 2 = (1 - b) ^ n * w 2 := fun n ↦ by
    induction n with
    | zero => exact ⟨hw, by simp⟩
    | succ n ih =>
      rcases mem_sisiFace9_iff.mp ih.1 with ⟨hmem_n, hu_n, hv_n⟩
      have hsum_n : V^[n] w 0 + V^[n] w 1 + V^[n] w 2 + V^[n] w 3 = 1 := by
        simpa only [Fin.sum_univ_four] using sum_eq_one_of_mem_simplex hmem_n
      have hx_nn := nonneg_of_mem_simplex hmem_n 0
      have hy_nn := nonneg_of_mem_simplex hmem_n 2
      rw [Function.iterate_succ_apply']
      refine ⟨mem_sisiFace9_iff.mpr ⟨mem_simplex_iff.mpr ⟨fun i ↦ ?_,
        sum_sisiMap_of_mem_simplex _ _ _ _ _ _ hmem_n⟩, by simp [V, sisiMap_one, hu_n, hv_n],
        by simp [V, sisiMap_three, hu_n, hv_n]⟩, ?_⟩
      · fin_cases i
        · simp only [Fin.zero_eta, V, sisiMap_zero, hu_n, hv_n, sisiForce_zero_zero, mul_zero,
            zero_mul, sub_zero]; nlinarith
        · simp [V, sisiMap_one, hu_n, hv_n]
        · simp only [Fin.reduceFinMk, V, sisiMap_two, hu_n, hv_n, sisiForce_zero_zero, mul_zero,
            zero_mul, add_zero, sub_zero]; nlinarith
        · simp [V, sisiMap_three, hu_n, hv_n]
      · simp only [V, sisiMap_two, hu_n, hv_n, sisiForce_zero_zero, mul_zero, zero_mul, add_zero,
          sub_zero, ih.2, pow_succ']; ring
  have hmem : ∀ n : ℕ, V^[n] w ∈ simplex (Fin 4) := fun n ↦ (mem_sisiFace9_iff.mp (hinv n).1).1
  have hu : Tendsto (fun n : ℕ ↦ V^[n] w 1) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ ((mem_sisiFace9_iff.mp (hinv n).1).2.1).symm
  have hz : Tendsto (fun n : ℕ ↦ V^[n] w 2 + V^[n] w 3) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 - b) ^ n * w 2) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const (w 2)
    exact hpow.congr fun n ↦ by rw [(mem_sisiFace9_iff.mp (hinv n).1).2.2, add_zero, (hinv n).2]
  exact tendsto_sisiLambda1_of_u_and_z_tendsto_zero hmem hu hz

/-- Counterexample when $b = 0$ is omitted in the $k_2 = 0$ extinction regime: at
$(b, \alpha, \beta_1, \beta_2, k_1, k_2) = (0, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2},
\tfrac{1}{2}, 0)$ and $w_0 = (\tfrac{1}{2}, \tfrac{1}{2}, 0, 0)$, all standing QSO conditions
`(2.2)`, $\beta_1 k_1 \le b + \alpha$, $w_0 \in S^3$, and $w_0 \notin \mathrm{Fix}(V)$ hold, yet
$V^{(n)}(w_0)_0 \le \tfrac{1}{2}$ for all $n$ so $V^{(n)}(w_0)$ does not converge to
$\lambda_1 = (1, 0, 0, 0)$. -/
theorem counterexample_thm27_b_eq_zero :
    let w₀ : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
    IsSisiQSOCond 0 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 0 ∧
      (1 / 2 : ℝ) * (1 / 2) ≤ 0 + 1 / 2 ∧
      w₀ ∈ simplex (Fin 4) ∧
      w₀ ∉ sisiSimplexFixedPts 0 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 0 ∧
      ¬ Filter.Tendsto (fun n : ℕ ↦ (sisiMap 0 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 0)^[n] w₀)
          Filter.atTop (𝓝 sisiLambda1) := by
  intro w₀
  have hcond : IsSisiQSOCond 0 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 0 := by
    rw [isSisiQSOCond_iff]; norm_num
  have hw₀_mem : w₀ ∈ simplex (Fin 4) := by
    rw [mem_simplex_iff, Fin.sum_univ_four]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [w₀], by norm_num [w₀]⟩
  have hw₀_not_fix : w₀ ∉ sisiSimplexFixedPts 0 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 0 := by
    rw [mem_sisiSimplexFixedPts_iff]; rintro ⟨-, hfix⟩
    have h0 := congr_fun hfix 0
    simp only [sisiMap_zero, sisiForce_def, w₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0; norm_num at h0
  refine ⟨hcond, by norm_num, hw₀_mem, hw₀_not_fix, fun htend ↦ ?_⟩
  let V : (Fin 4 → ℝ) → (Fin 4 → ℝ) := sisiMap 0 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 0
  have hx_le : ∀ n : ℕ, V^[n] w₀ 0 ≤ 1 / 2 := fun n ↦ by
    induction n with
    | zero => norm_num [w₀]
    | succ n ih =>
      have hmem_n := iterate_sisiMap_mem_simplex hcond n hw₀_mem
      have hx_nn := nonneg_of_mem_simplex hmem_n 0
      have hu_nn := nonneg_of_mem_simplex hmem_n 1
      rw [Function.iterate_succ_apply']; simp only [V, sisiMap_zero, sisiForce_def]; nlinarith
  have htend0 : Tendsto (fun n : ℕ ↦ V^[n] w₀ 0) atTop (𝓝 (1 : ℝ)) := by
    have h := ((continuous_apply (0 : Fin 4)).tendsto sisiLambda1).comp htend
    rwa [sisiLambda1_zero] at h
  have h1_le : (1 : ℝ) ≤ 1 / 2 := le_of_tendsto htend0 (Eventually.of_forall hx_le)
  norm_num at h1_le

/-- Joint intended-domain non-vacuity witnesses on `simplex (Fin 4)`:
1. At $(b, \alpha, \beta_1, \beta_2, k_1, k_2) = (\tfrac{1}{5}, \tfrac{3}{10}, \tfrac{7}{10}, 0,
   1, \tfrac{3}{10})$, all hypotheses of local attraction at $\lambda_{16}$ hold simultaneously,
   $\lambda_{16} \in S^3$ has strictly positive $(x, u, y)$ coordinates, and an open attracting
   neighborhood of $\lambda_{16}$ exists.
2. At $(b, \alpha, \beta_1, \beta_2, k_1, k_2) = (\tfrac{1}{5}, \tfrac{3}{10}, \tfrac{7}{10},
   \tfrac{3}{5}, \tfrac{1}{2}, 0)$ and the strictly interior non-fixed initial state
   $w_0 = (\tfrac{2}{5}, \tfrac{1}{5}, \tfrac{1}{5}, \tfrac{1}{5}) \in S^3 \setminus
   \mathrm{Fix}(V)$, all hypotheses of global extinction and reduced cone invariance hold
   simultaneously and $V^{(n)}(w_0) \to \lambda_1$. -/
theorem exists_sisi_intended_domain_witnesses :
    (let p1 := sisiLambda16 (1 / 5) (3 / 10) (7 / 10) 1
     IsSisiQSOCond (1 / 5) (3 / 10) (7 / 10) 0 1 (3 / 10) ∧
       p1 ∈ simplex (Fin 4) ∧ 0 < p1 0 ∧ 0 < p1 1 ∧ 0 < p1 2 ∧
       IsSpectralAttractingFixedPt (sisiMap (1 / 5) (3 / 10) (7 / 10) 0 1 (3 / 10)) p1 ∧
       ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ p1 ∈ U ∧
         ∀ w ∈ U, Filter.Tendsto
           (fun n : ℕ ↦ (sisiMap (1 / 5) (3 / 10) (7 / 10) 0 1 (3 / 10))^[n] w)
           Filter.atTop (𝓝 p1)) ∧
    (let w₀ : Fin 4 → ℝ := ![2 / 5, 1 / 5, 1 / 5, 1 / 5]
     IsSisiQSOCond (1 / 5) (3 / 10) (7 / 10) (3 / 5) (1 / 2) 0 ∧
       w₀ ∈ simplex (Fin 4) ∧ (∀ i, 0 < w₀ i) ∧
       w₀ ∉ sisiSimplexFixedPts (1 / 5) (3 / 10) (7 / 10) (3 / 5) (1 / 2) 0 ∧
       ![w₀ 1, w₀ 2 + w₀ 3] ∈ sisiInvariantCone (1 / 5) (3 / 10) ∧
       Filter.Tendsto
         (fun n : ℕ ↦ (sisiMap (1 / 5) (3 / 10) (7 / 10) (3 / 5) (1 / 2) 0)^[n] w₀)
         Filter.atTop (𝓝 sisiLambda1)) := by
  constructor
  · have hcond1 : IsSisiQSOCond (1 / 5) (3 / 10) (7 / 10) 0 1 (3 / 10) := by
      rw [isSisiQSOCond_iff]; norm_num
    have hp1_mem := sisiLambda16_mem_simplex (b := 1 / 5) (α := 3 / 10) (β₁ := 7 / 10) (k₁ := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have hattr := isSpectralAttractingFixedPt_sisiLambda16 hcond1 rfl (by norm_num) (by norm_num)
    refine ⟨hcond1, hp1_mem, ?_, ?_, ?_, hattr, hattr.exists_open_nhds_tendsto_iterate⟩ <;>
      norm_num [sisiLambda16_zero, sisiLambda16_one, sisiLambda16_two]
  · let w₀ : Fin 4 → ℝ := ![2 / 5, 1 / 5, 1 / 5, 1 / 5]
    have hcond2 : IsSisiQSOCond (1 / 5) (3 / 10) (7 / 10) (3 / 5) (1 / 2) 0 := by
      rw [isSisiQSOCond_iff]; norm_num
    have hw₀_mem : w₀ ∈ simplex (Fin 4) := by
      rw [mem_simplex_iff, Fin.sum_univ_four]
      exact ⟨fun i ↦ by fin_cases i <;> norm_num [w₀], by norm_num [w₀]⟩
    have hw₀_not_fix : w₀ ∉ sisiSimplexFixedPts (1 / 5) (3 / 10) (7 / 10) (3 / 5) (1 / 2) 0 := by
      rw [mem_sisiSimplexFixedPts_iff]; rintro ⟨-, hfix⟩
      have h0 := congr_fun hfix 0
      simp only [sisiMap_zero, sisiForce_def, w₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h0; norm_num at h0
    have hw₀_cone : ![w₀ 1, w₀ 2 + w₀ 3] ∈ sisiInvariantCone (1 / 5) (3 / 10) :=
      mem_sisiInvariantCone_iff.mpr
        ⟨fun i ↦ by fin_cases i <;> norm_num [w₀], by norm_num [w₀], by norm_num [w₀]⟩
    exact ⟨hcond2, hw₀_mem, fun i ↦ by fin_cases i <;> norm_num [w₀], hw₀_not_fix, hw₀_cone,
      tendsto_iterate_sisiMap_sisiLambda1_of_k2_eq_zero hcond2 (by norm_num) rfl hw₀_mem
        (Or.inr (by norm_num))⟩

end ExtinctionAndCounterexample

end Papers.arxiv_2111_13430
