module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Francesco Devoti, Vincenzo
   Sciancalepore, Xavier Costa-Pérez, "RISe of Flight: RIS-Empowered UAV Communications for
   Robust and Reliable Air-to-Ground Networks", arXiv:2105.03636 (v1),
   https://arxiv.org/abs/2105.03636. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03636.GaussianPerturbation
public import Papers.arxiv_2105_03636.SystemModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Fair-RiFe Distance Weights and Semidefinite Matrix Construction

This module formalizes under standard Lean axioms the closed-form distance-weighted Fair-RiFe
semidefinite matrix construction and its zero-variance perturbation-agnostic specialization for
UAV-mounted RIS air-to-ground networks.

## Main declarations

- `Papers.arxiv_2105_03636.fairLambdaBar`, `Papers.arxiv_2105_03636.fairWeight`,
  `Papers.arxiv_2105_03636.fairThetaBar`: sum-of-distances normalization factor
  $\overline{\lambda} = \sum_{i=1}^{N_w} \|\boldsymbol{q} - \boldsymbol{w}_i\|$, normalized simplex
  weights $\lambda_i = \|\boldsymbol{q} - \boldsymbol{w}_i\| / \overline{\lambda}$, and closed-form
  distance-weighted conjugate-correlation combination
  $\overline{\boldsymbol{\Theta}} = \sum_{i=1}^{N_w} \lambda_i \widetilde{\boldsymbol{A}}_i^*$.
- `Papers.arxiv_2105_03636.fairThetaBar_eq_inv_smul_sum`,
  `Papers.arxiv_2105_03636.sum_fairWeight_eq_one`,
  `Papers.arxiv_2105_03636.fairWeight_le_fairWeight_iff`,
  `Papers.arxiv_2105_03636.posSemidef_fairThetaBar`,
  `Papers.arxiv_2105_03636.diag_fairThetaBar_eq_one`: unnormalized inverse-sum identity, simplex
  normalization, distance-monotonicity equivalence, positive semidefiniteness, and unit-diagonal
  passive RIS feasibility.
- `Papers.arxiv_2105_03636.fairRiFeMatrix`, `Papers.arxiv_2105_03636.fairAgnosticMatrix`,
  `Papers.arxiv_2105_03636.fairAgnosticMatrix_eq_sum_vecMulVec`,
  `Papers.arxiv_2105_03636.rank_fairRiFeMatrix_single_target_le_one`,
  `Papers.arxiv_2105_03636.rank_fairRiFeMatrix_single_target_eq_one`: Fair-RiFe and
  zero-variance Fair-agnostic specializations, convex outer-product decomposition, and single-target
  rank-one exactness.

## Source correspondence

- Section V (``, `\eqref{eq:Theta_bar_heur}`, `\eqref{eq:lambda_i}`,
  `\eqref{eq:lambda_bar}`, `\eqref{eq:Theta_bar_heur2}`, Algorithm `\ref{alg:FD_Alg_Heur}`):
  closed-form Fair-RiFe weights and matrix construction (`fairLambdaBar`, `fairWeight`,
  `fairThetaBar`, `fairRiFeMatrix`).
- Section VI.C (`Practical evaluation`): perturbation-agnostic Fair-RiFe baseline
  (`fairAgnosticMatrix`, `fairAgnosticMatrix_eq_sum_vecMulVec`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_03636

noncomputable section

open Matrix
open scoped Real NNReal ComplexOrder

/-! ### 1. Closed-form Fair-RiFe distance weights and semidefinite matrix construction -/

section FairRiFeConstruction

/-- Sum of Euclidean distances $\overline{\lambda} = \sum_{i=1}^{N_w} \|\boldsymbol{q} -
\boldsymbol{w}_i\|$ from the UAV-mounted RIS center $\boldsymbol{q}$ to the sampled ground target
points $\{\boldsymbol{w}_i\}_{i=1}^{N_w}$. -/
def fairLambdaBar {Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin Nw, ‖q - wSample i‖

/-- Unfolding identity for `fairLambdaBar`. -/
theorem fairLambdaBar_def {Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) :
    fairLambdaBar q wSample = ∑ i : Fin Nw, ‖q - wSample i‖ := by
  rfl

/-- Reformulation of `fairLambdaBar` in terms of the RIS-to-target link distance `d2`. -/
theorem fairLambdaBar_eq_sum_d2 {Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) :
    fairLambdaBar q wSample = ∑ i : Fin Nw, d2 q (wSample i) := by
  simp_rw [fairLambdaBar_def, d2_def]

/-- Normalized distance weight
$\lambda_i = \|\boldsymbol{q} - \boldsymbol{w}_i\| / \overline{\lambda}$ assigned to the $i$-th
sampled target location. -/
def fairWeight {Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) (i : Fin Nw) : ℝ :=
  ‖q - wSample i‖ / fairLambdaBar q wSample

/-- Unfolding identity for `fairWeight`. -/
theorem fairWeight_def {Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) (i : Fin Nw) :
    fairWeight q wSample i = ‖q - wSample i‖ / fairLambdaBar q wSample := by
  rfl

/-- Reformulation of `fairWeight` in terms of `d2` and `fairLambdaBar`. -/
theorem fairWeight_eq_d2_div {Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) (i : Fin Nw) :
    fairWeight q wSample i = d2 q (wSample i) / fairLambdaBar q wSample := by
  rw [fairWeight_def, d2_def]

/-- Closed-form distance-weighted RIS correlation matrix
$\overline{\boldsymbol{\Theta}} = \sum_{i=1}^{N_w} \lambda_i \widetilde{\boldsymbol{A}}_i^*$
combining the entrywise conjugates of target-indexed spatial correlation matrices. -/
def fairThetaBar {N Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    (A_tilde : Fin Nw → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i : Fin Nw, (fairWeight q wSample i : ℂ) • (A_tilde i).map star

/-- Unfolding identity for `fairThetaBar`. -/
theorem fairThetaBar_def {N Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    (A_tilde : Fin Nw → Matrix (Fin N) (Fin N) ℂ) :
    fairThetaBar q wSample A_tilde =
      ∑ i : Fin Nw, (fairWeight q wSample i : ℂ) • (A_tilde i).map star := by
  rfl

@[simp]
theorem fairThetaBar_apply {N Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    (A_tilde : Fin Nw → Matrix (Fin N) (Fin N) ℂ) (j ℓ : Fin N) :
    fairThetaBar q wSample A_tilde j ℓ =
      ∑ i : Fin Nw, (fairWeight q wSample i : ℂ) * star (A_tilde i j ℓ) := by
  simp [fairThetaBar_def, Matrix.sum_apply]

/-- Unnormalized sum representation
$\overline{\boldsymbol{\Theta}} = \big(\sum_{i=1}^{N_w} \|\boldsymbol{q} -
\boldsymbol{w}_i\|\big)^{-1} \sum_{i=1}^{N_w} \|\boldsymbol{q} - \boldsymbol{w}_i\|
\widetilde{\boldsymbol{A}}_i^*$. -/
theorem fairThetaBar_eq_inv_smul_sum {N Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    (A_tilde : Fin Nw → Matrix (Fin N) (Fin N) ℂ) :
    fairThetaBar q wSample A_tilde =
      ((fairLambdaBar q wSample)⁻¹ : ℂ) •
        ∑ i : Fin Nw, (‖q - wSample i‖ : ℂ) • (A_tilde i).map star := by
  rw [fairThetaBar_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, fairWeight_def, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]

/-- The normalization factor `fairLambdaBar` is nonnegative for all UAV and sample positions. -/
theorem fairLambdaBar_nonneg {Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ fairLambdaBar q wSample :=
  Finset.sum_nonneg fun i _ ↦ norm_nonneg (q - wSample i)

/-- Characterization of vanishing `fairLambdaBar`: the sum of distances vanishes if and only if
every sample point coincides with `q`. -/
theorem fairLambdaBar_eq_zero_iff {Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) :
    fairLambdaBar q wSample = 0 ↔ ∀ i : Fin Nw, q = wSample i := by
  rw [fairLambdaBar_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ norm_nonneg (q - wSample i))]
  simp [sub_eq_zero]

/-- Strict positivity of `fairLambdaBar` whenever at least one sample point is distinct from the
UAV location `q`. -/
theorem fairLambdaBar_pos {Nw : ℕ} {q : EuclideanSpace ℝ (Fin 3)}
    {wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)} (h : ∃ i : Fin Nw, q ≠ wSample i) :
    0 < fairLambdaBar q wSample := by
  rcases h with ⟨i₀, hi₀⟩
  exact Finset.sum_pos' (fun i _ ↦ norm_nonneg (q - wSample i))
    ⟨i₀, Finset.mem_univ i₀, norm_pos_iff.mpr (sub_ne_zero.mpr hi₀)⟩

/-- Every Fair-RiFe weight `fairWeight q wSample i` is nonnegative. -/
theorem fairWeight_nonneg {Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) (i : Fin Nw) :
    0 ≤ fairWeight q wSample i :=
  div_nonneg (norm_nonneg (q - wSample i)) (fairLambdaBar_nonneg q wSample)

/-- Every Fair-RiFe weight is bounded above by $1$. -/
theorem fairWeight_le_one {Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) (i : Fin Nw) :
    fairWeight q wSample i ≤ 1 := by
  rw [fairWeight_def]
  rcases (fairLambdaBar_nonneg q wSample).eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · rw [div_le_one hpos, fairLambdaBar_def]
    exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (q - wSample j)) (Finset.mem_univ i)

/-- Strict positivity $\lambda_i > 0$ of the $i$-th Fair-RiFe weight whenever the UAV position `q`
is distinct from `wSample i`. -/
theorem fairWeight_pos {Nw : ℕ} {q : EuclideanSpace ℝ (Fin 3)}
    {wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)} {i : Fin Nw} (hq : q ≠ wSample i) :
    0 < fairWeight q wSample i :=
  div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq)) (fairLambdaBar_pos ⟨i, hq⟩)

/-- Simplex normalization $\sum_{i=1}^{N_w} \lambda_i = 1$ whenever at least one sample point is
distinct from `q`. -/
theorem sum_fairWeight_eq_one {Nw : ℕ} {q : EuclideanSpace ℝ (Fin 3)}
    {wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)} (h : ∃ i : Fin Nw, q ≠ wSample i) :
    ∑ i : Fin Nw, fairWeight q wSample i = 1 := by
  simp_rw [fairWeight_def]
  rw [← Finset.sum_div, ← fairLambdaBar_def, div_self (fairLambdaBar_pos h).ne']

/-- Exact equivalence between ordering of Fair-RiFe weights and ordering of UAV-to-target
distances: sample points farther from the UAV receive larger weights. -/
theorem fairWeight_le_fairWeight_iff {Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) (i j : Fin Nw) :
    fairWeight q wSample i ≤ fairWeight q wSample j ↔
      ‖q - wSample i‖ ≤ ‖q - wSample j‖ := by
  rcases (fairLambdaBar_nonneg q wSample).eq_or_lt with hzero | hpos
  · have hall : ∀ k : Fin Nw, q = wSample k :=
      (fairLambdaBar_eq_zero_iff q wSample).mp hzero.symm
    have hi : ‖q - wSample i‖ = 0 := by simp [hall i]
    have hj : ‖q - wSample j‖ = 0 := by simp [hall j]
    rw [fairWeight_def, fairWeight_def, hi, hj, zero_div]
  · rw [fairWeight_def, fairWeight_def]
    exact div_le_div_iff_of_pos_right hpos

/-- Strict distance-monotonicity equivalence for Fair-RiFe weights. -/
theorem fairWeight_lt_fairWeight_iff {Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) (i j : Fin Nw) :
    fairWeight q wSample i < fairWeight q wSample j ↔
      ‖q - wSample i‖ < ‖q - wSample j‖ := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, fairWeight_le_fairWeight_iff,
    fairWeight_le_fairWeight_iff]

/-- Hermitian symmetry of `fairThetaBar` whenever each constituent matrix is Hermitian. -/
theorem isHermitian_fairThetaBar {N Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    {A_tilde : Fin Nw → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ i : Fin Nw, ((A_tilde i).map star).IsHermitian) :
    (fairThetaBar q wSample A_tilde).IsHermitian := by
  rw [fairThetaBar_def]
  refine isSelfAdjoint_sum Finset.univ fun i _ ↦ IsSelfAdjoint.smul ?_ (hH i)
  rw [isSelfAdjoint_iff, RCLike.star_def, Complex.conj_ofReal]

/-- Positive semidefiniteness of `fairThetaBar` whenever each conjugate target matrix
`(A_tilde i).map star` is positive semidefinite. -/
theorem posSemidef_fairThetaBar {N Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    {A_tilde : Fin Nw → Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ∀ i : Fin Nw, ((A_tilde i).map star).PosSemidef) :
    (fairThetaBar q wSample A_tilde).PosSemidef := by
  rw [fairThetaBar_def]
  exact Matrix.posSemidef_sum Finset.univ fun i _ ↦
    (hPSD i).smul (Complex.zero_le_real.mpr (fairWeight_nonneg q wSample i))

/-- Positive semidefiniteness of `fairThetaBar` specialized to the Gaussian spatial correlation
matrices `tildeAMatrix`. -/
theorem posSemidef_fairThetaBar_tildeAMatrix {N Nw : ℕ} (lam θR φR : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    (θTSample φTSample : Fin Nw → ℝ) (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) :
    (fairThetaBar q wSample
      (fun i ↦ tildeAMatrix lam θR φR (θTSample i) (φTSample i) σSq cBar)).PosSemidef :=
  posSemidef_fairThetaBar q wSample fun i ↦
    posSemidef_conj_tildeAMatrix lam θR φR (θTSample i) (φTSample i) σSq cBar

/-- Diagonal vector identity $\mathrm{diag}(\overline{\boldsymbol{\Theta}}) =
\sum_{i=1}^{N_w} \lambda_i \boldsymbol{1}$ whenever each matrix `A_tilde i` has unit diagonal. -/
theorem diag_fairThetaBar_eq_sum_fairWeight {N Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    {A_tilde : Fin Nw → Matrix (Fin N) (Fin N) ℂ}
    (hdiag : ∀ (i : Fin Nw) (ℓ : Fin N), A_tilde i ℓ ℓ = 1) :
    Matrix.diag (fairThetaBar q wSample A_tilde) =
      ∑ i : Fin Nw, (fairWeight q wSample i : ℂ) • (1 : Fin N → ℂ) := by
  ext ℓ
  simp [Matrix.diag_apply, hdiag, Finset.sum_apply]

/-- Exact unit-diagonal identity $[\overline{\boldsymbol{\Theta}}]_{\ell\ell} = 1$ whenever at
least one sample point is distinct from `q` and each `A_tilde i` has unit diagonal. -/
theorem diag_fairThetaBar_eq_one {N Nw : ℕ} {q : EuclideanSpace ℝ (Fin 3)}
    {wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)}
    {A_tilde : Fin Nw → Matrix (Fin N) (Fin N) ℂ}
    (h : ∃ i : Fin Nw, q ≠ wSample i)
    (hdiag : ∀ (i : Fin Nw) (ℓ : Fin N), A_tilde i ℓ ℓ = 1) (ℓ : Fin N) :
    fairThetaBar q wSample A_tilde ℓ ℓ = 1 := by
  simp only [fairThetaBar_apply, hdiag, star_one, mul_one]
  rw [← Complex.ofReal_sum, sum_fairWeight_eq_one h, Complex.ofReal_one]

/-- Passive RIS diagonal bound $\mathrm{Re}([\overline{\boldsymbol{\Theta}}]_{\ell\ell}) \le 1$
holding unconditionally whenever each `A_tilde i` has unit diagonal. -/
theorem re_diag_fairThetaBar_le_one {N Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    {A_tilde : Fin Nw → Matrix (Fin N) (Fin N) ℂ}
    (hdiag : ∀ (i : Fin Nw) (ℓ : Fin N), A_tilde i ℓ ℓ = 1) (ℓ : Fin N) :
    (fairThetaBar q wSample A_tilde ℓ ℓ).re ≤ 1 := by
  by_cases h : ∃ i : Fin Nw, q ≠ wSample i
  · rw [diag_fairThetaBar_eq_one h hdiag ℓ, Complex.one_re]
  · push Not at h
    have hz : fairLambdaBar q wSample = 0 := (fairLambdaBar_eq_zero_iff q wSample).mpr h
    simp [fairThetaBar_apply, fairWeight_def, hz]

/-- Exact unit-diagonal identity for `fairThetaBar` instantiated on `tildeAMatrix`. -/
theorem diag_fairThetaBar_tildeAMatrix {N Nw : ℕ} (lam θR φR : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} {wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)}
    (h : ∃ i : Fin Nw, q ≠ wSample i) (θTSample φTSample : Fin Nw → ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (ℓ : Fin N) :
    fairThetaBar q wSample
      (fun i ↦ tildeAMatrix lam θR φR (θTSample i) (φTSample i) σSq cBar) ℓ ℓ = 1 :=
  diag_fairThetaBar_eq_one h (fun i k ↦ tildeAMatrix_diag lam θR φR (θTSample i) (φTSample i)
    σSq cBar k) ℓ

/-- Closed-form Fair-RiFe semidefinite matrix obtained by evaluating `fairThetaBar` on the Gaussian
perturbation spatial correlation matrices `tildeAMatrix` at target angles `(θTSample, φTSample)`. -/
def fairRiFeMatrix {N Nw : ℕ} (lam θR φR : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) (θTSample φTSample : Fin Nw → ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fairThetaBar q wSample
    (fun i ↦ tildeAMatrix lam θR φR (θTSample i) (φTSample i) σSq cBar)

/-- Unfolding identity for `fairRiFeMatrix`. -/
theorem fairRiFeMatrix_def {N Nw : ℕ} (lam θR φR : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) (θTSample φTSample : Fin Nw → ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) :
    fairRiFeMatrix lam θR φR q wSample θTSample φTSample σSq cBar =
      fairThetaBar q wSample
        (fun i ↦ tildeAMatrix lam θR φR (θTSample i) (φTSample i) σSq cBar) := by
  rfl

/-- `fairRiFeMatrix` is positive semidefinite for all parameters and sample sets. -/
theorem posSemidef_fairRiFeMatrix {N Nw : ℕ} (lam θR φR : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) (θTSample φTSample : Fin Nw → ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) :
    (fairRiFeMatrix lam θR φR q wSample θTSample φTSample σSq cBar).PosSemidef :=
  posSemidef_fairThetaBar_tildeAMatrix lam θR φR q wSample θTSample φTSample σSq cBar

/-- `fairRiFeMatrix` is Hermitian for all parameters and sample sets. -/
theorem isHermitian_fairRiFeMatrix {N Nw : ℕ} (lam θR φR : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) (θTSample φTSample : Fin Nw → ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) :
    (fairRiFeMatrix lam θR φR q wSample θTSample φTSample σSq cBar).IsHermitian :=
  (posSemidef_fairRiFeMatrix lam θR φR q wSample θTSample φTSample σSq cBar).isHermitian

/-- Every diagonal entry of `fairRiFeMatrix` equals $1$ whenever at least one sample point is
distinct from `q`. -/
theorem diag_fairRiFeMatrix_eq_one {N Nw : ℕ} (lam θR φR : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} {wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)}
    (h : ∃ i : Fin Nw, q ≠ wSample i) (θTSample φTSample : Fin Nw → ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (ℓ : Fin N) :
    fairRiFeMatrix lam θR φR q wSample θTSample φTSample σSq cBar ℓ ℓ = 1 :=
  diag_fairThetaBar_tildeAMatrix lam θR φR h θTSample φTSample σSq cBar ℓ

/-- Perturbation-agnostic closed-form RIS matrix (`Fair-agnostic`), defined by specializing
`fairRiFeMatrix` to zero orientation variance $\boldsymbol{\sigma}^2 = \mathbf{0}$. -/
def fairAgnosticMatrix {N Nw : ℕ} (lam θR φR : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) (θTSample φTSample : Fin Nw → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fairRiFeMatrix lam θR φR q wSample θTSample φTSample 0 cBar

/-- Unfolding identity for `fairAgnosticMatrix`. -/
theorem fairAgnosticMatrix_def {N Nw : ℕ} (lam θR φR : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) (θTSample φTSample : Fin Nw → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) :
    fairAgnosticMatrix lam θR φR q wSample θTSample φTSample cBar =
      fairRiFeMatrix lam θR φR q wSample θTSample φTSample 0 cBar := by
  rfl

/-- `fairAgnosticMatrix` is positive semidefinite. -/
theorem posSemidef_fairAgnosticMatrix {N Nw : ℕ} (lam θR φR : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)) (θTSample φTSample : Fin Nw → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) :
    (fairAgnosticMatrix lam θR φR q wSample θTSample φTSample cBar).PosSemidef :=
  posSemidef_fairRiFeMatrix lam θR φR q wSample θTSample φTSample 0 cBar

/-- Every diagonal entry of `fairAgnosticMatrix` equals $1$ whenever at least one sample point is
distinct from `q`. -/
theorem diag_fairAgnosticMatrix_eq_one {N Nw : ℕ} (lam θR φR : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} {wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)}
    (h : ∃ i : Fin Nw, q ≠ wSample i) (θTSample φTSample : Fin Nw → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (ℓ : Fin N) :
    fairAgnosticMatrix lam θR φR q wSample θTSample φTSample cBar ℓ ℓ = 1 :=
  diag_fairRiFeMatrix_eq_one lam θR φR h θTSample φTSample 0 cBar ℓ

/-- Explicit rank-one outer-product decomposition of `fairAgnosticMatrix` as the distance-weighted
combination $\sum_{i=1}^{N_w} \lambda_i \tilde{\boldsymbol{a}}_i(\mathbf{0})^*
\tilde{\boldsymbol{a}}_i(\mathbf{0})^{\mathrm{T}}$. -/
theorem fairAgnosticMatrix_eq_sum_vecMulVec {N Nw : ℕ} (lam θR φR : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    (θTSample φTSample : Fin Nw → ℝ) (cBar : Fin N → Fin 2 → ℝ) :
    fairAgnosticMatrix lam θR φR q wSample θTSample φTSample cBar =
      ∑ i : Fin Nw, (fairWeight q wSample i : ℂ) •
        Matrix.vecMulVec (star (tildeA lam θR φR (θTSample i) (φTSample i) 0 cBar))
          (tildeA lam θR φR (θTSample i) (φTSample i) 0 cBar) := by
  rw [fairAgnosticMatrix_def, fairRiFeMatrix_def, fairThetaBar_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [tildeAMatrix_zero_var]
  ext j ℓ
  simp [Matrix.vecMulVec_apply]

/-- For a single target point ($N_w = 1$) at zero orientation variance, `fairRiFeMatrix` has matrix
rank at most $1$. -/
theorem rank_fairRiFeMatrix_single_target_le_one {N : ℕ} (lam θR φR : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (wSample : Fin 1 → EuclideanSpace ℝ (Fin 3))
    (θTSample φTSample : Fin 1 → ℝ) (cBar : Fin N → Fin 2 → ℝ) :
    (fairRiFeMatrix lam θR φR q wSample θTSample φTSample 0 cBar).rank ≤ 1 := by
  rw [← fairAgnosticMatrix_def, fairAgnosticMatrix_eq_sum_vecMulVec, Fin.sum_univ_one]
  have hsmul :
      (fairWeight q wSample 0 : ℂ) •
          Matrix.vecMulVec (star (tildeA lam θR φR (θTSample 0) (φTSample 0) 0 cBar))
            (tildeA lam θR φR (θTSample 0) (φTSample 0) 0 cBar) =
        Matrix.vecMulVec
          ((fairWeight q wSample 0 : ℂ) • star (tildeA lam θR φR (θTSample 0) (φTSample 0) 0 cBar))
          (tildeA lam θR φR (θTSample 0) (φTSample 0) 0 cBar) := by
    ext j ℓ
    simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [hsmul]
  exact Matrix.rank_vecMulVec_le _ _

/-- Single-target rank-one exactness: when $N_w = 1$, $N > 0$, $\boldsymbol{q} \neq
\boldsymbol{w}_0$, and $\boldsymbol{\sigma}^2 = \mathbf{0}$, `fairRiFeMatrix` equals the exact
rank-one outer product and has rank $1$. -/
theorem rank_fairRiFeMatrix_single_target_eq_one {N : ℕ} (hN : 0 < N) (lam θR φR : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} {wSample : Fin 1 → EuclideanSpace ℝ (Fin 3)}
    (hq : q ≠ wSample 0) (θTSample φTSample : Fin 1 → ℝ) (cBar : Fin N → Fin 2 → ℝ) :
    (fairRiFeMatrix lam θR φR q wSample θTSample φTSample 0 cBar).rank = 1 := by
  have hle : (fairRiFeMatrix lam θR φR q wSample θTSample φTSample 0 cBar).rank ≤ 1 :=
    rank_fairRiFeMatrix_single_target_le_one lam θR φR q wSample θTSample φTSample cBar
  have hne_zero : fairRiFeMatrix lam θR φR q wSample θTSample φTSample 0 cBar ≠ 0 := by
    intro hzero
    have hdiag := diag_fairRiFeMatrix_eq_one lam θR φR ⟨0, hq⟩ θTSample φTSample 0 cBar ⟨0, hN⟩
    rw [hzero, Matrix.zero_apply] at hdiag
    exact zero_ne_one hdiag
  have hpos : 0 < (fairRiFeMatrix lam θR φR q wSample θTSample φTSample 0 cBar).rank := by
    by_contra hr
    have hr0 : (fairRiFeMatrix lam θR φR q wSample θTSample φTSample 0 cBar).rank = 0 :=
      Nat.eq_zero_of_not_pos hr
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr0
    apply hne_zero
    ext j ℓ
    have hcol := congr_fun (LinearMap.congr_fun hr0 (Pi.single ℓ 1)) j
    simpa [Matrix.mulVec_single_one] using hcol
  omega

end FairRiFeConstruction

end

end Papers.arxiv_2105_03636
