module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Lekang, Andrew Lamperski,
   "Wasserstein Contraction Bounds on Closed Convex Domains with Applications to Stochastic
   Adaptive Control", arXiv:2109.12198, https://arxiv.org/abs/2109.12198. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2109_12198.AdaptiveSetup
public import Papers.arxiv_2109_12198.ReflectedSDE

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Adaptive Regulation Trace Cancellation, One-Sided Growth, and Section 4 Witness

Formalizes Section 4.3 (`control.tex:185–297`) of Lekang and Lamperski, *Wasserstein Contraction
Bounds on Closed Convex Domains with Applications to Stochastic Adaptive Control*
(`arXiv:2109.12198v1`):

1. **Spectral-norm vs. Frobenius norm**: `spectralNorm_reshapeEquiv_le` and
   `spectralNorm_transpose_reshapeEquiv_le` via `Matrix.spectralNorm_le_frobenius_norm` and
   `Matrix.spectralNorm_transpose` (`control.tex:277`).
2. **Exact 12-term / 8-term trace cancellation (`eq:cancelations`)**:
   `adaptiveDrift_inner_sub_eq` expands `⟪z - z', H(z) - H(z')⟫_ℝ` into the Lyapunov term
   `-(1/2) (x - x')ᵀ Q (x - x')` plus 12 trace terms, cancels the 4 diagonal pairs, and
   regroups the remaining 8 terms into `-xᵀ P B (Θ' - Θ̄)ᵀ (Λ(x) - Λ(x')) + x'ᵀ P B (Θ - Θ̄)ᵀ
   (Λ(x) - Λ(x'))`; `adaptiveDrift_inner_sub_le` drops the nonpositive quadratic form when
   `Q.PosSemidef`.
3. **One-sided growth bound (`eq:oneSided`)**: `norm_toLp_le_inv_sqrt_minEigenvalue`,
   `adaptiveAlpha`, `norm_toLp_adaptiveCross_le`, and `adaptive_oneSided_growth` proving
   `HasOneSidedGrowth` with `κ(r) = α = Matrix.spectralNorm (P * B) * D * L_Λ / λ_min(P)`
   (`control.tex:268–296`).
4. **Concrete `n = 2, ℓ = 1, L = 3` Section 4 witness**: `adaptive_section4_witness` verifies
   joint non-vacuity of `IsHurwitzStable`, `PosDef`, `Aᵀ P + P A = -Q`, domain closedness and
   convexity, `adaptiveLyapunov_foster_bound`, and `HasOneSidedGrowth` on a non-diagonal
   controllable system.

## Main declarations

* `Papers.arxiv_2109_12198.spectralNorm_reshapeEquiv_le`,
  `Papers.arxiv_2109_12198.spectralNorm_transpose_reshapeEquiv_le`.
* `Papers.arxiv_2109_12198.adaptiveDrift_inner_sub_eq`,
  `Papers.arxiv_2109_12198.adaptiveDrift_inner_sub_le`.
* `Papers.arxiv_2109_12198.norm_toLp_le_inv_sqrt_minEigenvalue`,
  `Papers.arxiv_2109_12198.norm_toLp_sub_le_inv_sqrt_minEigenvalue`,
  `Papers.arxiv_2109_12198.adaptiveAlpha`, `Papers.arxiv_2109_12198.adaptiveAlpha_def`,
  `Papers.arxiv_2109_12198.adaptiveAlpha_nonneg`,
  `Papers.arxiv_2109_12198.norm_toLp_adaptiveCross_le`,
  `Papers.arxiv_2109_12198.adaptive_oneSided_growth`.
* `Papers.arxiv_2109_12198.adaptive_section4_witness`.

## Source correspondence

* `control.tex`, Section 4.3 (`eq:cancelations`, `eq:oneSided`, lines 185–297).

In `control.tex:223`, the intermediate display writes `Q_x` for the Lyapunov matrix `Q` appearing
on the surrounding lines (`control.tex:231, 264`). The concluding Section 4 summary theorem
(Theorem 2, `control.tex:301–305`) strictly depends on the refuted Part 2 of Theorem 1
(`thm:genContraction`) and Corollary 1 (`cor:equilibrium`) and is omitted; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_12198

open Filter Matrix Optimization Set
open scoped InnerProductSpace Matrix

/-! ### 1. Matrix Spectral Norm vs. Frobenius Norm -/

section FrobeniusBound

open scoped Matrix.Norms.Frobenius in
/-- The spectral norm of `reshapeEquiv L ell v` is bounded above by the Euclidean norm
`‖WithLp.toLp 2 v‖`. -/
theorem spectralNorm_reshapeEquiv_le (L ell : ℕ) (v : Fin (L * ell) → ℝ) :
    Matrix.spectralNorm (reshapeEquiv L ell v) ≤ ‖WithLp.toLp 2 v‖ :=
  (Matrix.spectralNorm_le_frobenius_norm (reshapeEquiv L ell v)).trans_eq
    (frobenius_norm_reshapeEquiv L ell v)

/-- The spectral norm of `(reshapeEquiv L ell v)ᵀ` is bounded above by the Euclidean norm
`‖WithLp.toLp 2 v‖` (`control.tex:277,280`). -/
theorem spectralNorm_transpose_reshapeEquiv_le (L ell : ℕ) (v : Fin (L * ell) → ℝ) :
    Matrix.spectralNorm (reshapeEquiv L ell v)ᵀ ≤ ‖WithLp.toLp 2 v‖ := by
  rw [Matrix.spectralNorm_transpose]
  exact spectralNorm_reshapeEquiv_le L ell v

end FrobeniusBound

/-! ### 2. Exact 12-Term Trace Expansion and 8-Term Cancellation (`eq:cancelations`) -/

section TraceCancellation

private lemma dotProduct_mulVec_lyapunov_eq {n : ℕ} {A P Q : Matrix (Fin n) (Fin n) ℝ}
    (hPsym : P.IsSymm) (hLyap : Aᵀ * P + P * A = -Q) (v : Fin n → ℝ) :
    v ⬝ᵥ (P *ᵥ (A *ᵥ v)) = -(1 / 2 : ℝ) * (v ⬝ᵥ (Q *ᵥ v)) := by
  have hPA : v ⬝ᵥ (P *ᵥ (A *ᵥ v)) = v ⬝ᵥ ((P * A) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
  have hAP : v ⬝ᵥ (P *ᵥ (A *ᵥ v)) = v ⬝ᵥ ((Aᵀ * P) *ᵥ v) := by
    calc v ⬝ᵥ (P *ᵥ (A *ᵥ v)) = (Pᵀ *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = (Aᵀ *ᵥ (P *ᵥ v)) ⬝ᵥ v := by
            rw [hPsym.eq, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = v ⬝ᵥ ((Aᵀ * P) *ᵥ v) := by rw [dotProduct_comm, Matrix.mulVec_mulVec]
  have h2 : 2 * (v ⬝ᵥ (P *ᵥ (A *ᵥ v))) = -(v ⬝ᵥ (Q *ᵥ v)) := by
    calc 2 * (v ⬝ᵥ (P *ᵥ (A *ᵥ v))) = v ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ v) := by
            rw [Matrix.add_mulVec, dotProduct_add, ← hPA, ← hAP]; ring
      _ = -(v ⬝ᵥ (Q *ᵥ v)) := by rw [hLyap, Matrix.neg_mulVec, dotProduct_neg]
  linarith

private lemma vecMulVec_sub_left {m n : Type*} (a b : m → ℝ) (c : n → ℝ) :
    Matrix.vecMulVec (a - b) c = Matrix.vecMulVec a c - Matrix.vecMulVec b c := by
  ext i j; simp [Matrix.vecMulVec_apply, sub_mul]

private lemma vecMulVec_sub_right {m n : Type*} (a : m → ℝ) (b c : n → ℝ) :
    Matrix.vecMulVec a (b - c) = Matrix.vecMulVec a b - Matrix.vecMulVec a c := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_sub]

/-- **Exact adaptive-drift inner-product difference identity (`control.tex:208–266`)**:
expands `⟪z - z', H(z) - H(z')⟫_ℝ` using `Aᵀ P + P A = -Q`, converts the parameter and state
cross terms into matrix traces, cancels the 4 diagonal trace pairs, and regroups the remaining 8
terms into `-xᵀ P B (Θ' - Θ̄)ᵀ (Λ(x) - Λ(x')) + x'ᵀ P B (Θ - Θ̄)ᵀ (Λ(x) - Λ(x'))`. -/
theorem adaptiveDrift_inner_sub_eq {n L ell : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (P : Matrix (Fin n) (Fin n) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} [Fact P.PosDef]
    (B : Matrix (Fin n) (Fin ell) ℝ) (Λ : (Fin n → ℝ) → Fin L → ℝ)
    (hLyap : Aᵀ * P + P * A = -Q) (θBar : Fin (L * ell) → ℝ)
    (z z' : Matrix.WeightedEuclidean (blockWeightMatrix P (L * ell))) :
    let x := (jointStateSplit P z).1
    let x' := (jointStateSplit P z').1
    let Θ := reshapeEquiv L ell (jointStateSplit P z).2
    let Θ' := reshapeEquiv L ell (jointStateSplit P z').2
    let ΘBar := reshapeEquiv L ell θBar
    ⟪z - z', adaptiveDrift A P B Λ θBar z - adaptiveDrift A P B Λ θBar z'⟫_ℝ =
      -(1 / 2 : ℝ) * ((x - x') ⬝ᵥ (Q *ᵥ (x - x'))) -
        x ⬝ᵥ ((P * B) *ᵥ ((Θ' - ΘBar)ᵀ *ᵥ (Λ x - Λ x'))) +
        x' ⬝ᵥ ((P * B) *ᵥ ((Θ - ΘBar)ᵀ *ᵥ (Λ x - Λ x'))) := by
  dsimp only
  set x := (jointStateSplit P z).1; set θ := (jointStateSplit P z).2
  set x' := (jointStateSplit P z').1; set θ' := (jointStateSplit P z').2
  set Θ := reshapeEquiv L ell θ; set Θ' := reshapeEquiv L ell θ'
  set ΘBar := reshapeEquiv L ell θBar
  have hPsym : P.IsSymm := (Fact.out : P.PosDef).isHermitian.isSymm
  have hsub : z - z' = jointStateMk P (x - x') (θ - θ') := by
    rw [jointStateMk_sub, jointStateMk_jointStateSplit, jointStateMk_jointStateSplit]
  have hHsub : adaptiveDrift A P B Λ θBar z - adaptiveDrift A P B Λ θBar z' =
      jointStateMk P (closedLoopDriftX A B Λ ΘBar Θ x - closedLoopDriftX A B Λ ΘBar Θ' x')
        (adaptiveUpdate P B Λ x - adaptiveUpdate P B Λ x') := by
    rw [adaptiveDrift_def, adaptiveDrift_def, jointStateMk_sub]
  rw [hsub, hHsub, inner_jointStateMk]
  have hdriftX : closedLoopDriftX A B Λ ΘBar Θ x - closedLoopDriftX A B Λ ΘBar Θ' x' =
      A *ᵥ (x - x') - B *ᵥ ((Θ - ΘBar)ᵀ *ᵥ Λ x) + B *ᵥ ((Θ' - ΘBar)ᵀ *ᵥ Λ x') := by
    rw [closedLoopDriftX_def, closedLoopDriftX_def, Matrix.mulVec_sub,
      show ΘBar - Θ = -(Θ - ΘBar) by abel, show ΘBar - Θ' = -(Θ' - ΘBar) by abel]
    simp only [Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.mulVec_neg]; abel
  have hxpart :
      (x - x') ⬝ᵥ (P *ᵥ (closedLoopDriftX A B Λ ΘBar Θ x -
          closedLoopDriftX A B Λ ΘBar Θ' x')) =
        -(1 / 2 : ℝ) * ((x - x') ⬝ᵥ (Q *ᵥ (x - x'))) -
          ((Θ - ΘBar)ᵀ * (Matrix.vecMulVec (Λ x) (x - x') * P * B)).trace +
          ((Θ' - ΘBar)ᵀ * (Matrix.vecMulVec (Λ x') (x - x') * P * B)).trace := by
    rw [hdriftX, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
      dotProduct_mulVec_lyapunov_eq hPsym hLyap (x - x'), Matrix.mulVec_mulVec,
      dotProduct_mul_mulVec_transpose_eq_trace, Matrix.mulVec_mulVec,
      dotProduct_mul_mulVec_transpose_eq_trace]
  have hθpart : (θ - θ') ⬝ᵥ (adaptiveUpdate P B Λ x - adaptiveUpdate P B Λ x') =
      ((Θ - Θ')ᵀ * (Matrix.vecMulVec (Λ x) x * P * B -
        Matrix.vecMulVec (Λ x') x' * P * B)).trace := by
    rw [dotProduct_eq_trace_mul_reshape L ell, map_sub, map_sub,
      reshapeEquiv_adaptiveUpdate_eq_vecMulVec, reshapeEquiv_adaptiveUpdate_eq_vecMulVec]
  have hrhs1 := dotProduct_mul_mulVec_transpose_eq_trace P B Θ' ΘBar x (Λ x - Λ x')
  have hrhs2 := dotProduct_mul_mulVec_transpose_eq_trace P B Θ ΘBar x' (Λ x - Λ x')
  rw [hxpart, hθpart, hrhs1, hrhs2]
  simp only [vecMulVec_sub_left, vecMulVec_sub_right, Matrix.transpose_sub,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
  ring

/-- **One-sided drift cancellation inequality (`control.tex:261–267`)**:
when `Q.PosSemidef`, dropping `-(1/2) (x - x')ᵀ Q (x - x') ≤ 0` yields
`⟪z - z', H(z) - H(z')⟫_ℝ ≤ -xᵀ P B (Θ' - Θ̄)ᵀ (Λ(x) - Λ(x')) + x'ᵀ P B (Θ - Θ̄)ᵀ (Λ(x) - Λ(x'))`.
-/
theorem adaptiveDrift_inner_sub_le {n L ell : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (P : Matrix (Fin n) (Fin n) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} [Fact P.PosDef]
    (B : Matrix (Fin n) (Fin ell) ℝ) (Λ : (Fin n → ℝ) → Fin L → ℝ)
    (hLyap : Aᵀ * P + P * A = -Q) (hQ : Q.PosSemidef) (θBar : Fin (L * ell) → ℝ)
    (z z' : Matrix.WeightedEuclidean (blockWeightMatrix P (L * ell))) :
    let x := (jointStateSplit P z).1
    let x' := (jointStateSplit P z').1
    let Θ := reshapeEquiv L ell (jointStateSplit P z).2
    let Θ' := reshapeEquiv L ell (jointStateSplit P z').2
    let ΘBar := reshapeEquiv L ell θBar
    ⟪z - z', adaptiveDrift A P B Λ θBar z - adaptiveDrift A P B Λ θBar z'⟫_ℝ ≤
      -(x ⬝ᵥ ((P * B) *ᵥ ((Θ' - ΘBar)ᵀ *ᵥ (Λ x - Λ x')))) +
        x' ⬝ᵥ ((P * B) *ᵥ ((Θ - ΘBar)ᵀ *ᵥ (Λ x - Λ x'))) := by
  dsimp only
  have hquad : 0 ≤ ((jointStateSplit P z).1 - (jointStateSplit P z').1) ⬝ᵥ
      (Q *ᵥ ((jointStateSplit P z).1 - (jointStateSplit P z').1)) := by
    simpa [star_trivial] using
      hQ.dotProduct_mulVec_nonneg ((jointStateSplit P z).1 - (jointStateSplit P z').1)
  linarith [adaptiveDrift_inner_sub_eq P B Λ hLyap θBar z z']

end TraceCancellation

/-! ### 3. Norm Comparison and One-Sided Growth Bound (`eq:oneSided`) -/

section OneSidedGrowth

private lemma inner_toLp_eq_dotProduct' {m : ℕ} (u v : Fin m → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]

private lemma norm_sq_toLp_eq_dotProduct {m : ℕ} (u : Fin m → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_dotProduct']

private lemma dotProduct_self_nonneg' {m : ℕ} (u : Fin m → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- State-norm comparison `‖x‖₂ ≤ (√λ_min(P))⁻¹ ‖z‖` for `[x, θ] = jointStateSplit P z`
(`control.tex:293`). -/
theorem norm_toLp_le_inv_sqrt_minEigenvalue {n m : ℕ} [NeZero n]
    (P : Matrix (Fin n) (Fin n) ℝ) [Fact P.PosDef]
    (z : Matrix.WeightedEuclidean (blockWeightMatrix P m)) :
    ‖WithLp.toLp 2 (jointStateSplit P z).1‖ ≤
      (Real.sqrt (Fact.out : P.PosDef).isHermitian.minEigenvalue)⁻¹ * ‖z‖ := by
  have hP : P.PosDef := Fact.out
  have hmin_pos : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hsqrt_pos : 0 < Real.sqrt hP.isHermitian.minEigenvalue := Real.sqrt_pos.mpr hmin_pos
  set x := (jointStateSplit P z).1
  set θ := (jointStateSplit P z).2
  have hquad : hP.isHermitian.minEigenvalue * (x ⬝ᵥ x) ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_weightedEuclidean_blockWeightMatrix P z]
    linarith [hP.isHermitian.minEigenvalue_mul_dotProduct_le x, dotProduct_self_nonneg' θ]
  have hsq : (Real.sqrt hP.isHermitian.minEigenvalue * ‖WithLp.toLp 2 x‖) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hmin_pos.le, norm_sq_toLp_eq_dotProduct]
    exact hquad
  have hmul : Real.sqrt hP.isHermitian.minEigenvalue * ‖WithLp.toLp 2 x‖ ≤ ‖z‖ :=
    le_of_sq_le_sq hsq (norm_nonneg z)
  exact (le_inv_mul_iff₀ hsqrt_pos).mpr hmul

/-- Difference state-norm comparison `‖x - x'‖₂ ≤ (√λ_min(P))⁻¹ ‖z - z'‖`. -/
theorem norm_toLp_sub_le_inv_sqrt_minEigenvalue {n m : ℕ} [NeZero n]
    (P : Matrix (Fin n) (Fin n) ℝ) [Fact P.PosDef]
    (z z' : Matrix.WeightedEuclidean (blockWeightMatrix P m)) :
    ‖WithLp.toLp 2 ((jointStateSplit P z).1 - (jointStateSplit P z').1)‖ ≤
      (Real.sqrt (Fact.out : P.PosDef).isHermitian.minEigenvalue)⁻¹ * ‖z - z'‖ := by
  have hsplit : (jointStateSplit P z).1 - (jointStateSplit P z').1 =
      (jointStateSplit P (z - z')).1 := by
    rw [map_sub, Prod.fst_sub]
  rw [hsplit]
  exact norm_toLp_le_inv_sqrt_minEigenvalue P (z - z')

/-- Adaptive one-sided growth constant
`α = Matrix.spectralNorm (P * B) * D * L_Λ / λ_min(P)` (`control.tex:295`). -/
def adaptiveAlpha {n ell : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (B : Matrix (Fin n) (Fin ell) ℝ) (D L_Λ : ℝ) : ℝ :=
  Matrix.spectralNorm (P * B) * D * L_Λ / hP.isHermitian.minEigenvalue

theorem adaptiveAlpha_def {n ell : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (B : Matrix (Fin n) (Fin ell) ℝ) (D L_Λ : ℝ) :
    adaptiveAlpha hP B D L_Λ =
      Matrix.spectralNorm (P * B) * D * L_Λ / hP.isHermitian.minEigenvalue := by rfl

/-- Nonnegativity of `adaptiveAlpha` when `0 ≤ D` and `0 ≤ L_Λ`. -/
theorem adaptiveAlpha_nonneg {n ell : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (B : Matrix (Fin n) (Fin ell) ℝ) {D L_Λ : ℝ} (hD : 0 ≤ D)
    (hL : 0 ≤ L_Λ) : 0 ≤ adaptiveAlpha hP B D L_Λ :=
  div_nonneg (mul_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _) hD) hL)
    hP.minEigenvalue_pos.le

private lemma spectralNorm_mulVec_toLp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ Matrix.spectralNorm M * ‖WithLp.toLp 2 v‖ :=
  Matrix.norm_toEuclideanLin_le_spectralNorm M (WithLp.toLp 2 v)

/-- Cross-term Euclidean norm bound (`control.tex:274–284`): for `θ₁, θ₂ ∈ 𝒦`,
`‖P B (Θ₁ - Θ₂)ᵀ (Λ(x) - Λ(x'))‖₂ ≤ Matrix.spectralNorm (P * B) * D * L_Λ * ‖x - x'‖₂`. -/
theorem norm_toLp_adaptiveCross_le {n L ell : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin ell) ℝ) (Λ : (Fin n → ℝ) → Fin L → ℝ)
    {𝒦 : Set (Fin (L * ell) → ℝ)} {D L_Λ : ℝ}
    (hD : ∀ θ₁ ∈ 𝒦, ∀ θ₂ ∈ 𝒦, ‖WithLp.toLp 2 (θ₁ - θ₂)‖ ≤ D)
    (hLip : ∀ x y, ‖WithLp.toLp 2 (Λ x - Λ y)‖ ≤ L_Λ * ‖WithLp.toLp 2 (x - y)‖)
    {θ₁ θ₂ : Fin (L * ell) → ℝ} (hθ₁ : θ₁ ∈ 𝒦) (hθ₂ : θ₂ ∈ 𝒦) (x x' : Fin n → ℝ) :
    ‖WithLp.toLp 2 ((P * B) *ᵥ ((reshapeEquiv L ell θ₁ - reshapeEquiv L ell θ₂)ᵀ *ᵥ
        (Λ x - Λ x')))‖ ≤
      Matrix.spectralNorm (P * B) * D * L_Λ * ‖WithLp.toLp 2 (x - x')‖ := by
  have hΘ : Matrix.spectralNorm (reshapeEquiv L ell θ₁ - reshapeEquiv L ell θ₂)ᵀ ≤ D := by
    rw [← map_sub (reshapeEquiv L ell)]
    exact (spectralNorm_transpose_reshapeEquiv_le L ell (θ₁ - θ₂)).trans (hD θ₁ hθ₁ θ₂ hθ₂)
  have hinner :
      ‖WithLp.toLp 2 ((reshapeEquiv L ell θ₁ - reshapeEquiv L ell θ₂)ᵀ *ᵥ (Λ x - Λ x'))‖ ≤
        D * (L_Λ * ‖WithLp.toLp 2 (x - x')‖) :=
    (spectralNorm_mulVec_toLp (reshapeEquiv L ell θ₁ - reshapeEquiv L ell θ₂)ᵀ
      (Λ x - Λ x')).trans
      (mul_le_mul hΘ (hLip x x') (norm_nonneg _) ((Matrix.spectralNorm_nonneg _).trans hΘ))
  calc ‖WithLp.toLp 2 ((P * B) *ᵥ ((reshapeEquiv L ell θ₁ - reshapeEquiv L ell θ₂)ᵀ *ᵥ
          (Λ x - Λ x')))‖
      ≤ Matrix.spectralNorm (P * B) * ‖WithLp.toLp 2
          ((reshapeEquiv L ell θ₁ - reshapeEquiv L ell θ₂)ᵀ *ᵥ (Λ x - Λ x'))‖ :=
        spectralNorm_mulVec_toLp (P * B) _
    _ ≤ Matrix.spectralNorm (P * B) * (D * (L_Λ * ‖WithLp.toLp 2 (x - x')‖)) :=
        mul_le_mul_of_nonneg_left hinner (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm (P * B) * D * L_Λ * ‖WithLp.toLp 2 (x - x')‖ := by ring

/-- **One-sided growth bound for adaptive regulation (`control.tex:268–296`)**: under `Aᵀ P + P
A = -Q` with `Q.PosSemidef`, `θBar ∈ 𝒦`, diameter `D`
on `𝒦`, and `L_Λ`-Lipschitz `Λ`, `adaptiveDrift A P B Λ θBar` satisfies `HasOneSidedGrowth` on
`jointConstraintSet P 𝒦` with constant `κ(r) = α = adaptiveAlpha hP B D L_Λ`. -/
theorem adaptive_oneSided_growth {n L ell : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (P : Matrix (Fin n) (Fin n) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} [Fact P.PosDef]
    (B : Matrix (Fin n) (Fin ell) ℝ) (Λ : (Fin n → ℝ) → Fin L → ℝ)
    {𝒦 : Set (Fin (L * ell) → ℝ)} {θBar : Fin (L * ell) → ℝ} {D L_Λ : ℝ}
    (hLyap : Aᵀ * P + P * A = -Q) (hQ : Q.PosSemidef) (hθBar : θBar ∈ 𝒦)
    (hD : ∀ θ₁ ∈ 𝒦, ∀ θ₂ ∈ 𝒦, ‖WithLp.toLp 2 (θ₁ - θ₂)‖ ≤ D)
    (hD0 : 0 ≤ D) (hL0 : 0 ≤ L_Λ)
    (hLip : ∀ x y, ‖WithLp.toLp 2 (Λ x - Λ y)‖ ≤ L_Λ * ‖WithLp.toLp 2 (x - y)‖) :
    HasOneSidedGrowth (jointConstraintSet P 𝒦) (adaptiveDrift A P B Λ θBar)
      (fun _ ↦ adaptiveAlpha (Fact.out : P.PosDef) B D L_Λ)
      (adaptiveAlpha (Fact.out : P.PosDef) B D L_Λ) := by
  let hP : P.PosDef := Fact.out
  let α := adaptiveAlpha hP B D L_Λ
  have hα : 0 ≤ α := adaptiveAlpha_nonneg hP B hD0 hL0
  rw [HasOneSidedGrowth_iff]
  refine ⟨hα, fun _ _ ↦ hα, fun r _ ↦ (continuous_id.mul continuous_const).intervalIntegrable 0 r,
      fun z hz z' hz' ↦ ?_⟩
  rw [mem_jointConstraintSet_iff] at hz hz'
  set x := (jointStateSplit P z).1; set θ := (jointStateSplit P z).2
  set x' := (jointStateSplit P z').1; set θ' := (jointStateSplit P z').2
  set Θ := reshapeEquiv L ell θ; set Θ' := reshapeEquiv L ell θ'
  set ΘBar := reshapeEquiv L ell θBar
  set y := (P * B) *ᵥ ((Θ - ΘBar)ᵀ *ᵥ (Λ x - Λ x'))
  set y' := (P * B) *ᵥ ((Θ' - ΘBar)ᵀ *ᵥ (Λ x - Λ x'))
  have hy_sub : y - y' = (P * B) *ᵥ ((Θ - Θ')ᵀ *ᵥ (Λ x - Λ x')) := by
    dsimp only [y, y']
    rw [← Matrix.mulVec_sub, ← Matrix.sub_mulVec, ← Matrix.transpose_sub,
      show (Θ - ΘBar) - (Θ' - ΘBar) = Θ - Θ' by abel]
  have hcancel : ⟪z - z', adaptiveDrift A P B Λ θBar z - adaptiveDrift A P B Λ θBar z'⟫_ℝ ≤
      (x' - x) ⬝ᵥ y' + x' ⬝ᵥ (y - y') := by
    have hle := adaptiveDrift_inner_sub_le P B Λ hLyap hQ θBar z z'
    exact hle.trans_eq (by rw [sub_dotProduct, dotProduct_sub]; ring)
  have hdot1 : (x' - x) ⬝ᵥ y' ≤ ‖WithLp.toLp 2 (x - x')‖ * ‖WithLp.toLp 2 y'‖ := by
    rw [← inner_toLp_eq_dotProduct', show x' - x = -(x - x') by abel, WithLp.toLp_neg]
    simpa only [norm_neg] using real_inner_le_norm (-WithLp.toLp 2 (x - x')) (WithLp.toLp 2 y')
  have hdot2 : x' ⬝ᵥ (y - y') ≤ ‖WithLp.toLp 2 x'‖ * ‖WithLp.toLp 2 (y - y')‖ := by
    rw [← inner_toLp_eq_dotProduct']; exact real_inner_le_norm _ _
  have hy'_norm := norm_toLp_adaptiveCross_le P B Λ hD hLip hz' hθBar x x'
  have hy_sub_norm : ‖WithLp.toLp 2 (y - y')‖ ≤
      Matrix.spectralNorm (P * B) * D * L_Λ * ‖WithLp.toLp 2 (x - x')‖ :=
    hy_sub ▸ norm_toLp_adaptiveCross_le P B Λ hD hLip hz hz' x x'
  have hquad_x : (x' - x) ⬝ᵥ y' + x' ⬝ᵥ (y - y') ≤ (Matrix.spectralNorm (P * B) * D * L_Λ) *
      (‖WithLp.toLp 2 (x - x')‖ ^ 2 + ‖WithLp.toLp 2 x'‖ * ‖WithLp.toLp 2 (x - x')‖) := by
    have h1 := hdot1.trans (mul_le_mul_of_nonneg_left hy'_norm (norm_nonneg _))
    have h2 := hdot2.trans (mul_le_mul_of_nonneg_left hy_sub_norm (norm_nonneg _))
    linarith
  have hlam_pos : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hxdiff := norm_toLp_sub_le_inv_sqrt_minEigenvalue P z z'
  have hx'_norm := norm_toLp_le_inv_sqrt_minEigenvalue P z'
  have hxdiff_sq :
      ‖WithLp.toLp 2 (x - x')‖ ^ 2 ≤ (hP.isHermitian.minEigenvalue)⁻¹ * ‖z - z'‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hxdiff 2
    rwa [mul_pow, inv_pow, Real.sq_sqrt hlam_pos.le] at hsq
  have hx'_mul : ‖WithLp.toLp 2 x'‖ * ‖WithLp.toLp 2 (x - x')‖ ≤
      (hP.isHermitian.minEigenvalue)⁻¹ * ‖z - z'‖ * (‖z‖ + ‖z'‖) := by
    have hmul := mul_le_mul hx'_norm hxdiff (norm_nonneg _)
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))
    have hsq' : (Real.sqrt hP.isHermitian.minEigenvalue)⁻¹ *
        (Real.sqrt hP.isHermitian.minEigenvalue)⁻¹ = (hP.isHermitian.minEigenvalue)⁻¹ := by
      rw [← _root_.mul_inv_rev, Real.mul_self_sqrt hlam_pos.le]
    have hsqinv : ((Real.sqrt hP.isHermitian.minEigenvalue)⁻¹ * ‖z'‖) *
        ((Real.sqrt hP.isHermitian.minEigenvalue)⁻¹ * ‖z - z'‖) =
        (hP.isHermitian.minEigenvalue)⁻¹ * ‖z - z'‖ * ‖z'‖ := by
      linear_combination (‖z'‖ * ‖z - z'‖) * hsq'
    have hzz' : (hP.isHermitian.minEigenvalue)⁻¹ * ‖z - z'‖ * ‖z'‖ ≤
        (hP.isHermitian.minEigenvalue)⁻¹ * ‖z - z'‖ * (‖z‖ + ‖z'‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg z))
        (mul_nonneg (inv_nonneg.mpr hlam_pos.le) (norm_nonneg _))
    exact hmul.trans (hsqinv ▸ hzz')
  have hC1 : 0 ≤ Matrix.spectralNorm (P * B) * D * L_Λ :=
    mul_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _) hD0) hL0
  have hfin : (Matrix.spectralNorm (P * B) * D * L_Λ) * (‖WithLp.toLp 2 (x - x')‖ ^ 2 +
        ‖WithLp.toLp 2 x'‖ * ‖WithLp.toLp 2 (x - x')‖) ≤
      α * ‖z - z'‖ ^ 2 + α * ‖z - z'‖ * (‖z‖ + ‖z'‖) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hxdiff_sq hx'_mul) hC1).trans_eq ?_
    simp only [α, adaptiveAlpha_def, div_eq_mul_inv]; ring
  exact hcancel.trans (hquad_x.trans hfin)

end OneSidedGrowth

/-! ### 4. Concrete Non-Diagonal Section 4 Witness (`n = 2, ℓ = 1, L = 3`) -/

section Section4Witness

private lemma sec4_ball_closed_convex :
    let 𝒦 : Set (Fin 3 → ℝ) := {θ | ‖WithLp.toLp 2 θ‖ ≤ 1 / 2}
    IsClosed 𝒦 ∧ Convex ℝ 𝒦 ∧ (0 : Fin 3 → ℝ) ∈ 𝒦 ∧
      ∀ θ₁ ∈ 𝒦, ∀ θ₂ ∈ 𝒦, ‖WithLp.toLp 2 (θ₁ - θ₂)‖ ≤ (1 : ℝ) := by
  dsimp only
  set 𝒦 : Set (Fin 3 → ℝ) := {θ | ‖WithLp.toLp 2 θ‖ ≤ 1 / 2}
  let e : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heq : 𝒦 = e ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) := by
    ext θ
    simp only [𝒦, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq]; exact Metric.isClosed_closedBall.preimage e.continuous
  · rw [heq]
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)).linear_preimage e.toLinearMap
  · simp [𝒦]
  · intro θ₁ h₁ θ₂ h₂
    have hsub : ‖WithLp.toLp 2 (θ₁ - θ₂)‖ = ‖WithLp.toLp 2 θ₁ - WithLp.toLp 2 θ₂‖ := rfl
    rw [hsub]
    calc ‖WithLp.toLp 2 θ₁ - WithLp.toLp 2 θ₂‖
        ≤ ‖WithLp.toLp 2 θ₁‖ + ‖WithLp.toLp 2 θ₂‖ := norm_sub_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add h₁ h₂
      _ = 1 := by norm_num

private lemma sec4_lambda_lip (x y : Fin 2 → ℝ) :
    let Λ : (Fin 2 → ℝ) → Fin 3 → ℝ := fun v ↦ ![v 0, v 1, 1]
    ‖WithLp.toLp 2 (Λ x - Λ y)‖ ≤ (1 : ℝ) * ‖WithLp.toLp 2 (x - y)‖ := by
  dsimp only
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **Concrete `n = 2, ℓ = 1, L = 3` Section 4 adaptive-control witness**: constructs the
genuinely non-diagonal controllable Hurwitz pair `(A, B)`, positive-definite Lyapunov pair `(P, Q)`
solving `Aᵀ P + P A = -Q`, affine feature map `Λ(x) = [x₀, x₁, 1]`, closed convex ball `𝒦` of
radius `1 / 2` (`D = 1`), and simultaneously verifies `A.IsHurwitzStable`, `P.PosDef`, `Q.PosDef`,
joint domain nonemptiness/closedness/convexity, strict positivity of `adaptiveLyapunovLam`,
`adaptiveLyapunovConst`, and `adaptiveAlpha`, `adaptiveLyapunov_foster_bound`, and
`HasOneSidedGrowth`. -/
theorem adaptive_section4_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-2, -3]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1 / 2], ![1 / 2, 1]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 3 / 2], ![3 / 2, 5]]
    let Λ : (Fin 2 → ℝ) → Fin 3 → ℝ := fun x ↦ ![x 0, x 1, 1]
    let 𝒦 : Set (Fin 3 → ℝ) := {θ | ‖WithLp.toLp 2 θ‖ ≤ 1 / 2}
    ∃ (hP : P.PosDef) (hQ : Q.PosDef),
      let : Fact P.PosDef := ⟨hP⟩
      A.IsHurwitzStable ∧
        A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧ P 0 1 ≠ 0 ∧ Q 0 1 ≠ 0 ∧
        Aᵀ * P + P * A = -Q ∧
        (jointConstraintSet P 𝒦).Nonempty ∧
        IsClosed (jointConstraintSet P 𝒦) ∧
        Convex ℝ (jointConstraintSet P 𝒦) ∧
        0 < adaptiveLyapunovLam hP hQ ∧
        0 < adaptiveAlpha hP B 1 1 ∧
        (∀ (Gx : Matrix (Fin 2) (Fin 2) ℝ) (Gθ : Matrix (Fin 3) (Fin 3) ℝ),
          0 < adaptiveLyapunovConst hP hQ Gx Gθ 1 ∧
            ∀ {θ : Fin 3 → ℝ}, θ ∈ 𝒦 → ∀ x : Fin 2 → ℝ,
              -(x ⬝ᵥ (Q *ᵥ x)) + (Gxᵀ * P * Gx).trace + (Gθᵀ * Gθ).trace ≤
                adaptiveLyapunovConst hP hQ Gx Gθ 1 -
                  adaptiveLyapunovLam hP hQ * adaptiveLyapunov P 0 (jointStateMk P x θ)) ∧
        HasOneSidedGrowth (jointConstraintSet P 𝒦) (adaptiveDrift A P B Λ 0)
          (fun _ ↦ adaptiveAlpha hP B 1 1) (adaptiveAlpha hP B 1 1) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-2, -3]]
  set B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  set P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1 / 2], ![1 / 2, 1]]
  set Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 3 / 2], ![3 / 2, 5]]
  set Λ : (Fin 2 → ℝ) → Fin 3 → ℝ := fun x ↦ ![x 0, x 1, 1]
  set 𝒦 : Set (Fin 3 → ℝ) := {θ | ‖WithLp.toLp 2 θ‖ ≤ 1 / 2}
  have hPsym : P.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hP : P.PosDef :=
    (Matrix.isHermitian_iff_isSymm.mpr hPsym).posDef_fin_two_iff_trace_pos_and_det_pos.mpr
      ⟨by simp [P, Matrix.trace_fin_two]; norm_num, by simp [P, Matrix.det_fin_two]; norm_num⟩
  have hQsym : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ : Q.PosDef :=
    (Matrix.isHermitian_iff_isSymm.mpr hQsym).posDef_fin_two_iff_trace_pos_and_det_pos.mpr
      ⟨by simp [Q, Matrix.trace_fin_two]; norm_num, by simp [Q, Matrix.det_fin_two]; norm_num⟩
  let : Fact P.PosDef := ⟨hP⟩
  have hHurwitz : A.IsHurwitzStable := (Matrix.isHurwitzStable_fin_two_iff A).mpr
    ⟨by norm_num [A, Matrix.trace_fin_two], by norm_num [A, Matrix.det_fin_two]⟩
  have hLyap : Aᵀ * P + P * A = -Q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  obtain ⟨h𝒦_closed, h𝒦_conv, h0_mem, hD⟩ := sec4_ball_closed_convex
  have hPB_pos : 0 < Matrix.spectralNorm (P * B) := by
    let u : Fin 1 → ℝ := fun _ ↦ 1
    have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [u]
    have hmul : ‖WithLp.toLp 2 ((P * B) *ᵥ u)‖ ≤ Matrix.spectralNorm (P * B) := by
      simpa [hu_norm] using spectralNorm_mulVec_toLp (P * B) u
    have hentry : (1 / 2 : ℝ) ≤ ‖WithLp.toLp 2 ((P * B) *ᵥ u)‖ := by
      have hval : ((P * B) *ᵥ u) 0 = 1 / 2 := by
        simp [P, B, u, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      calc (1 / 2 : ℝ) = ‖((P * B) *ᵥ u) 0‖ := by rw [hval, Real.norm_of_nonneg (by norm_num)]
        _ ≤ ‖WithLp.toLp 2 ((P * B) *ᵥ u)‖ :=
            PiLp.norm_apply_le (WithLp.toLp 2 ((P * B) *ᵥ u)) (0 : Fin 2)
    linarith
  have hα_pos : 0 < adaptiveAlpha hP B 1 1 := by
    rw [adaptiveAlpha_def, mul_one, mul_one]
    exact div_pos hPB_pos hP.minEigenvalue_pos
  have hgrowth : HasOneSidedGrowth (jointConstraintSet P 𝒦) (adaptiveDrift A P B Λ 0)
      (fun _ ↦ adaptiveAlpha hP B 1 1) (adaptiveAlpha hP B 1 1) :=
    adaptive_oneSided_growth P B Λ hLyap hQ.posSemidef h0_mem hD zero_le_one zero_le_one
      sec4_lambda_lip
  refine ⟨hP, hQ, hHurwitz, by norm_num [A], by norm_num [A], by norm_num [P], by norm_num [Q],
    hLyap, nonempty_jointConstraintSet P ⟨0, h0_mem⟩, isClosed_jointConstraintSet P h𝒦_closed,
    convex_jointConstraintSet P h𝒦_conv, adaptiveLyapunovLam_pos hP hQ, hα_pos,
    fun Gx Gθ ↦ ⟨adaptiveLyapunovConst_pos hP hQ Gx Gθ 1, fun hθ x ↦
      adaptiveLyapunov_foster_bound hP hQ Gx Gθ hD hθ h0_mem x⟩,
    hgrowth⟩

end Section4Witness

end Papers.arxiv_2109_12198
