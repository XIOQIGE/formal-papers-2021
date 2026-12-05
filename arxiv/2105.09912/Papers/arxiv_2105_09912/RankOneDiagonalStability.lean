module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John W. Simpson-Porco, Nima Monshizadeh,
   "Diagonal Stability of Systems with Rank-1 Interconnections and Application to Automatic
   Generation Control in Power Systems", arXiv:2105.09912v1, https://arxiv.org/abs/2105.09912.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DiagonalStability

import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Diagonal Stability of Diagonal Matrices with Rank-1 Interconnections

This module formalizes Section I's output-strictly passive (OSP) composite Lyapunov derivation,
Section II (through Corollary II.3), and the Appendix A correspondence of Simpson-Porco and
Monshizadeh (`arXiv:2105.09912v1`), characterizing Hurwitz stability, small-gain criteria,
exact diagonal stability, and explicit Lyapunov certificates for matrices of the form
`A = -diagonal δ + vecMulVec x y`.

## Main declarations

* `Papers.arxiv_2105_09912.osp_composite_lyapunov_dissipation`,
  `Papers.arxiv_2105_09912.osp_composite_lyapunov_decay_of_isDiagonallyStableWith`:
  composite Lyapunov dissipation inequality and quadratic decay rate for output-strictly passive
  subsystems coupled by gather-and-broadcast rank-one feedback.
* `Papers.arxiv_2105_09912.charpoly_neg_one_add_vecMulVec`,
  `Papers.arxiv_2105_09912.isHurwitzStable_neg_one_add_vecMulVec_iff`:
  characteristic polynomial factorization and exact Hurwitz stability criterion for
  `-1 + vecMulVec x y`.
* `Papers.arxiv_2105_09912.l2_opNorm_vecMulVec`,
  `Papers.arxiv_2105_09912.isDiagonallyStableWith_neg_one_add_of_l2_opNorm_lt_one`,
  `Papers.arxiv_2105_09912.isDiagonallyStableWith_neg_diagonal_add_of_l2_opNorm_lt_one`,
  `Papers.arxiv_2105_09912.smallGain_identity_certificate_counterexample`,
  `Papers.arxiv_2105_09912.isDiagonallyStableWith_neg_one_add_vecMulVec_of_norm_mul_lt_one`,
  `Papers.arxiv_2105_09912.isDiagonallyStableWith_neg_one_add_vecMulVec_neg_self`:
  exact Euclidean operator norm of rank-one matrices, small-gain sufficient conditions, the
  counterexample to `D = I_N` for non-identity `Δ`, and the anti-aligned case `y = -x`.
* `Papers.arxiv_2105_09912.exampleTwoOneMatrix`,
  `Papers.arxiv_2105_09912.exampleTwoOneMatrix_def`,
  `Papers.arxiv_2105_09912.exampleTwoOneMatrix_eq_of`,
  `Papers.arxiv_2105_09912.isHurwitzStable_exampleTwoOneMatrix`,
  `Papers.arxiv_2105_09912.isDiagonallyStable_exampleTwoOneMatrix_iff`,
  `Papers.arxiv_2105_09912.l2_opNorm_exampleTwoOnePerturb`:
  the `2 × 2` parameter-dependent example separating Hurwitz stability (`∀ α`), diagonal stability
  (`|α| < 1`), and small-gain (`|α| < 1 / 2`).
* `Papers.arxiv_2105_09912.rankOne_lyapunov_quad_lower_bound`,
  `Papers.arxiv_2105_09912.posSemidef_neg_lyapunov_sub_smul_diagonal_rankOne`,
  `Papers.arxiv_2105_09912.isDiagonallyStableWith_neg_diagonal_add_vecMulVec`:
  explicit diagonal certificate `d i = y i / |x i|` and quantitative Loewner margin
  `Aᵀ D + D A ⪯ -2 μ Δ D` when `x i ≠ 0` and `y i > 0`.
* `Papers.arxiv_2105_09912.isDiagonallyStable_neg_diagonal_add_vecMulVec_iff`,
  `Papers.arxiv_2105_09912.isDiagonallyStable_neg_diagonal_add_vecMulVec_iff_of_nonneg_left`:
  necessary and sufficient condition `(∑ i, (δ i)⁻¹ * max (x i * y i) 0) < 1` for diagonal
  stability of `-diagonal δ + vecMulVec x y` under a one-sided nonnegativity assumption.

## Source correspondence

- Paper: `arXiv:2105.09912v1` (`main.tex`).
- Section I (Eqs. (2)–(4)):
  `osp_composite_lyapunov_dissipation`, `osp_composite_lyapunov_decay_of_isDiagonallyStableWith`.
- Section II:
  - Eq. (8): `charpoly_neg_one_add_vecMulVec`,
    `isHurwitzStable_neg_one_add_vecMulVec_iff`.
  - Example II.1 (Eqs. (9)–(10)):
    `exampleTwoOneMatrix`, `exampleTwoOneMatrix_def`, `exampleTwoOneMatrix_eq_of`,
    `isHurwitzStable_exampleTwoOneMatrix`, `isDiagonallyStable_exampleTwoOneMatrix_iff`,
    `l2_opNorm_exampleTwoOnePerturb`.
  - Eq. (11) and anti-aligned remark: `l2_opNorm_vecMulVec`,
    `isDiagonallyStableWith_neg_one_add_of_l2_opNorm_lt_one`,
    `isDiagonallyStableWith_neg_diagonal_add_of_l2_opNorm_lt_one`,
    `smallGain_identity_certificate_counterexample`,
    `isDiagonallyStableWith_neg_one_add_vecMulVec_of_norm_mul_lt_one`,
    `isDiagonallyStableWith_neg_one_add_vecMulVec_neg_self`.
  - Theorem II.2 (Eq. (12)):
    `isDiagonallyStable_neg_diagonal_add_vecMulVec_iff`,
    `isDiagonallyStable_neg_diagonal_add_vecMulVec_iff_of_nonneg_left`.
  - Corollary II.3 (Eq. (16)):
    `rankOne_lyapunov_quad_lower_bound`, `posSemidef_neg_lyapunov_sub_smul_diagonal_rankOne`,
    `isDiagonallyStableWith_neg_diagonal_add_vecMulVec`.
- Appendix A:
  - Lemma A.1: directly reused from `PaperLib.Analysis.Matrix.DiagonalStability`
    (`Matrix.isDiagonallyStable_fromBlocks_zero₂₁_iff`,
    `Matrix.isDiagonallyStable_fromBlocks_zero₁₂_iff`).
  - Lemma A.2: directly reused from `PaperLib.Analysis.Matrix.DiagonalStability`
    (`Matrix.isDiagonallyStableWith_diagonal_mul_diagonal_iff`,
    `Matrix.isDiagonallyStableWith_permMatrix_conj_iff`).
-/

public section

namespace Papers.arxiv_2105_09912

open Matrix
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 0. Output-Strictly Passive Gather-and-Broadcast Composite Lyapunov Bound -/

section OSPMotivation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Composite Lyapunov dissipation inequality for gather-and-broadcast OSP subsystems**: if each
subsystem satisfies the output-strict passivity bound `vdot i ≤ -δ i * (y i) ^ 2 + y i * u i`
under gather-and-broadcast feedback `u i = k i * ∑ j, g j * y j`, then for any nonnegative
weights `d`, the weighted derivative `∑ i, d i * vdot i` is bounded above by the symmetric
quadratic form `(1 / 2) * (y ⬝ᵥ ((diagonal d * A + Aᵀ * diagonal d) *ᵥ y))` for
`A = -diagonal δ + vecMulVec k g`. -/
theorem osp_composite_lyapunov_dissipation (δ k g d y vdot : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i)
    (hosp : ∀ i, vdot i ≤ -δ i * y i ^ 2 + y i * (k i * ∑ j, g j * y j)) :
    let A : Matrix ι ι ℝ := -diagonal δ + vecMulVec k g
    (∑ i, d i * vdot i) ≤ (1 / 2 : ℝ) * (y ⬝ᵥ ((diagonal d * A + Aᵀ * diagonal d) *ᵥ y)) := by
  intro A
  have hstep :
      (∑ i, d i * vdot i) ≤ ∑ i, d i * (-δ i * y i ^ 2 + y i * (k i * ∑ j, g j * y j)) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hosp i) (hd i)
  have hquad :
      (1 / 2 : ℝ) * (y ⬝ᵥ ((diagonal d * A + Aᵀ * diagonal d) *ᵥ y)) =
        ∑ i, d i * (-δ i * y i ^ 2 + y i * (k i * ∑ j, g j * y j)) := by
    rw [add_comm (diagonal d * A) (Aᵀ * diagonal d),
      dotProduct_transpose_mul_diagonal_add_mulVec]
    have hmul :
        y ⬝ᵥ ((diagonal d * A) *ᵥ y) =
          ∑ i, d i * (-δ i * y i ^ 2 + y i * (k i * ∑ j, g j * y j)) := by
      dsimp only [A]
      rw [Matrix.mul_add, Matrix.mul_neg, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg]
      have h1 : y ⬝ᵥ ((diagonal d * diagonal δ) *ᵥ y) = ∑ i, d i * δ i * y i ^ 2 := by
        simp only [diagonal_mul_diagonal, mulVec_diagonal, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 :
          y ⬝ᵥ ((diagonal d * vecMulVec k g) *ᵥ y) =
            ∑ i, d i * (y i * (k i * ∑ j, g j * y j)) := by
        rw [← mulVec_mulVec, vecMulVec_mulVec, mulVec_smul, dotProduct_smul, op_smul_eq_smul,
          smul_eq_mul, mul_comm (g ⬝ᵥ y)]
        simp only [mulVec_diagonal, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, h2, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul]; ring
  linarith

/-- **Quadratic output decay from diagonal stability**: if `A = -diagonal δ + vecMulVec k g` is
diagonally stable with weight vector `d`, then there exists `ε > 0` such that the composite
Lyapunov derivative of every gather-and-broadcast OSP system satisfies
`∑ i, d i * vdot i ≤ -ε * ‖WithLp.toLp 2 y‖ ^ 2`. -/
theorem osp_composite_lyapunov_decay_of_isDiagonallyStableWith (δ k g d : ι → ℝ)
    (hstab : (-diagonal δ + vecMulVec k g).IsDiagonallyStableWith d) :
    ∃ ε > (0 : ℝ), ∀ (y vdot : ι → ℝ),
      (∀ i, vdot i ≤ -δ i * y i ^ 2 + y i * (k i * ∑ j, g j * y j)) →
      (∑ i, d i * vdot i) ≤ -ε * ‖WithLp.toLp 2 y‖ ^ 2 := by
  let A : Matrix ι ι ℝ := -diagonal δ + vecMulVec k g
  obtain ⟨c, hc, hbound⟩ := hstab.neg_posDef.exists_pos_mul_dotProduct_le
  refine ⟨c / 2, half_pos hc, fun y vdot hosp ↦ ?_⟩
  have hdiss := osp_composite_lyapunov_dissipation δ k g d y vdot (fun i ↦ (hstab.pos i).le) hosp
  have hneg :
      y ⬝ᵥ ((diagonal d * A + Aᵀ * diagonal d) *ᵥ y) =
        -(y ⬝ᵥ ((-(Aᵀ * diagonal d + diagonal d * A)) *ᵥ y)) := by
    rw [add_comm (diagonal d * A), neg_mulVec, dotProduct_neg, neg_neg]
  have hnorm : ‖WithLp.toLp 2 y‖ ^ 2 = y ⬝ᵥ y := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hc_le := hbound y
  rw [hnorm]
  linarith

end OSPMotivation

/-! ### 1. Characteristic Polynomial and Hurwitz Stability of `-1 + x yᵀ` -/

section HurwitzRankOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Characteristic polynomial factorization of `-1 + vecMulVec x y` on any nonempty finite index
type: `charpoly = (X + 1) ^ (card ι - 1) * (X + C (1 - x ⬝ᵥ y))`. -/
theorem charpoly_neg_one_add_vecMulVec [Nonempty ι] (x y : ι → ℝ) :
    (-1 + vecMulVec x y).charpoly =
      (Polynomial.X + 1) ^ (Fintype.card ι - 1) * (Polynomial.X + Polynomial.C (1 - x ⬝ᵥ y)) := by
  have hinf : (Set.univ \ ({-1} : Set ℝ)).Infinite :=
    Set.infinite_univ.sdiff (Set.finite_singleton (-1 : ℝ))
  refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono fun t ht ↦ ?_)
  have ht1 : t + 1 ≠ 0 := by
    intro h
    exact ht.2 (Set.mem_singleton_iff.mpr (by linarith))
  have hmat :
      t • (1 : Matrix ι ι ℝ) - (-1 + vecMulVec x y) =
        (t + 1) • (1 - vecMulVec ((t + 1)⁻¹ • x) y) := by
    ext i j
    change t * (1 : Matrix ι ι ℝ) i j - (-((1 : Matrix ι ι ℝ) i j) + vecMulVec x y i j) =
      (t + 1) * ((1 : Matrix ι ι ℝ) i j - vecMulVec ((t + 1)⁻¹ • x) y i j)
    by_cases hij : i = j
    · subst hij
      simp only [one_apply_eq, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ht1]
      ring
    · simp only [one_apply_ne hij, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ht1]
      ring
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  have heval_lhs :
      (-1 + vecMulVec x y).charpoly.eval t =
        (t + 1) ^ (Fintype.card ι - 1) * (t + (1 - x ⬝ᵥ y)) := by
    rw [Matrix.eval_charpoly, Matrix.scalar_apply]
    change ((diagonal fun _ ↦ t) - (-1 + vecMulVec x y)).det = _
    have hdiag : (diagonal fun _ : ι ↦ t) = t • (1 : Matrix ι ι ℝ) := by
      ext i j
      change diagonal (fun _ : ι ↦ t) i j = t * (1 : Matrix ι ι ℝ) i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hdiag, hmat, Matrix.det_smul, TauCeti.det_one_sub_vecMulVec]
    have hdot : y ⬝ᵥ ((t + 1)⁻¹ • x) = (t + 1)⁻¹ * (x ⬝ᵥ y) := by
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
    rw [hdot]
    have hpow : (t + 1) ^ Fintype.card ι = (t + 1) ^ (Fintype.card ι - 1) * (t + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hcard]
    rw [hpow, mul_assoc]
    congr 1
    field_simp [ht1]
    ring
  change (-1 + vecMulVec x y).charpoly.eval t = _
  rw [heval_lhs]
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]

/-- **Hurwitz stability of `-1 + vecMulVec x y`**: `-1 + vecMulVec x y` is Hurwitz stable if and
only if `∑ i, x i * y i < 1`. -/
theorem isHurwitzStable_neg_one_add_vecMulVec_iff (x y : ι → ℝ) :
    (-1 + vecMulVec x y).IsHurwitzStable ↔ (∑ i, x i * y i) < 1 := by
  let xC : ι → ℂ := fun i ↦ (x i : ℂ)
  let yC : ι → ℂ := fun i ↦ (y i : ℂ)
  have hmap_mulVec (v : ι → ℂ) :
      ((-1 + vecMulVec x y).map (algebraMap ℝ ℂ)) *ᵥ v = -v + (yC ⬝ᵥ v) • xC := by
    ext i
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, xC, yC, Complex.coe_algebraMap]
    have hsum :
        ∑ j : ι, (((-1 + vecMulVec x y) i j : ℝ) : ℂ) * v j =
          (∑ j : ι, -(if i = j then (1 : ℂ) else 0) * v j) +
            ∑ j : ι, (x i : ℂ) * ((y j : ℂ) * v j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (((-((1 : Matrix ι ι ℝ) i j) + vecMulVec x y i j) : ℝ) : ℂ) * v j = _
      by_cases hij : i = j
      · subst hij; simp [vecMulVec_apply]; ring
      · simp [hij, vecMulVec_apply]; ring
    rw [hsum, ← Finset.mul_sum]
    have hdiag : ∑ j : ι, -(if i = j then (1 : ℂ) else 0) * v j = -v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hij
        simp [Ne.symm hij]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hdiag]
    ring
  rw [isHurwitzStable_iff_forall_eigenvector]
  constructor
  · intro hH
    by_contra hle
    push Not at hle
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hsum0 : ∑ i, x i * y i = 0 := by simp [hx0]
      linarith
    have hxC_ne : xC ≠ 0 := by
      intro h0
      apply hx_ne
      ext i
      exact Complex.ofReal_eq_zero.mp (congrFun h0 i)
    have heig :
        ((-1 + vecMulVec x y).map (algebraMap ℝ ℂ)) *ᵥ xC =
          (((∑ i, x i * y i) - 1 : ℝ) : ℂ) • xC := by
      rw [hmap_mulVec]
      have hdot : yC ⬝ᵥ xC = ((∑ i, x i * y i : ℝ) : ℂ) := by
        simp only [dotProduct, yC, xC, Complex.ofReal_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hdot]
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring
    have hre := hH _ xC hxC_ne heig
    rw [Complex.ofReal_re] at hre
    linarith
  · intro hlt z v hv hmv
    rw [hmap_mulVec] at hmv
    by_cases hdot : yC ⬝ᵥ v = 0
    · rw [hdot, zero_smul, add_zero] at hmv
      have hz : z = -1 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
        have hi_eq := congrFun hmv i
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi_eq
        exact mul_right_cancel₀ hi (by linear_combination -hi_eq)
      rw [hz]
      norm_num
    · have hrel : (yC ⬝ᵥ v) • xC = (z + 1) • v := by
        ext i
        have hi := congrFun hmv i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      have hpair := congrArg (yC ⬝ᵥ ·) hrel
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hpair
      have hyx : yC ⬝ᵥ xC = ((∑ i, x i * y i : ℝ) : ℂ) := by
        simp only [dotProduct, yC, xC, Complex.ofReal_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hyx] at hpair
      have hz1 : z + 1 = ((∑ i, x i * y i : ℝ) : ℂ) :=
        mul_right_cancel₀ hdot (by linear_combination -hpair)
      have hz : z = (((∑ i, x i * y i) - 1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]
        linear_combination hz1
      rw [hz, Complex.ofReal_re]
      linarith

end HurwitzRankOne

/-! ### 2. Rank-One Operator Norm, Small-Gain Criteria, and Anti-Aligned Interconnections -/

section SmallGain

private lemma euclideanSpace_norm_sq_eq_dotProduct {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma real_inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = u ⬝ᵥ v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The Euclidean operator norm of a real rank-one matrix `vecMulVec x y` equals the product of
the Euclidean norms `‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖`. -/
theorem l2_opNorm_vecMulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (x : m → ℝ) (y : n → ℝ) :
    ‖vecMulVec x y‖ = ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hact :
        ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (vecMulVec x y)) v =
          (y ⬝ᵥ v.ofLp) • WithLp.toLp 2 x := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec]
    rw [hact, norm_smul, Real.norm_eq_abs]
    have hcs : |y ⬝ᵥ v.ofLp| ≤ ‖WithLp.toLp 2 y‖ * ‖v‖ := by
      have h := abs_real_inner_le_norm (WithLp.toLp 2 y) v
      have hinner : ⟪WithLp.toLp 2 y, v⟫ = y ⬝ᵥ v.ofLp := by
        simpa only [WithLp.toLp_ofLp] using real_inner_toLp_eq_dotProduct y v.ofLp
      simpa only [hinner] using h
    calc
      |y ⬝ᵥ v.ofLp| * ‖WithLp.toLp 2 x‖
          ≤ (‖WithLp.toLp 2 y‖ * ‖v‖) * ‖WithLp.toLp 2 x‖ :=
        mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
      _ = ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ * ‖v‖ := by ring
  · by_cases hy : WithLp.toLp 2 y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖WithLp.toLp 2 y‖ := norm_pos_iff.mpr hy
      have hmul := (vecMulVec x y).l2_opNorm_mulVec (WithLp.toLp 2 y)
      have hvec :
          (EuclideanSpace.equiv m ℝ).symm (vecMulVec x y *ᵥ (WithLp.toLp 2 y).ofLp) =
            (y ⬝ᵥ y) • WithLp.toLp 2 x := by
        ext i
        simp [Matrix.vecMulVec_mulVec, mul_comm]
      rw [hvec, norm_smul, Real.norm_eq_abs, ← euclideanSpace_norm_sq_eq_dotProduct y,
        abs_of_nonneg (sq_nonneg _), sq] at hmul
      have hmul' :
          (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) * ‖WithLp.toLp 2 y‖ ≤
            ‖vecMulVec x y‖ * ‖WithLp.toLp 2 y‖ := by
        linarith
      exact le_of_mul_le_mul_right hmul' hy_pos

/-- **Small-gain diagonal stability criterion (unit diagonal)**: if `‖S‖ < 1` in the Euclidean
operator norm, then `-1 + S` is diagonally stable with uniform weight `fun _ ↦ 1`. -/
theorem isDiagonallyStableWith_neg_one_add_of_l2_opNorm_lt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : ‖S‖ < 1) :
    (-1 + S).IsDiagonallyStableWith (fun _ ↦ 1) := by
  rw [isDiagonallyStableWith_iff_dotProduct_diagonal_mul]
  refine ⟨fun _ ↦ zero_lt_one, fun v hv ↦ ?_⟩
  rw [diagonal_one, Matrix.one_mul, add_mulVec, neg_mulVec, one_mulVec, dotProduct_add,
    dotProduct_neg]
  have hnorm_pos : 0 < ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [sq_pos_iff, norm_ne_zero_iff]
    intro h0
    exact hv (funext fun i ↦ congrFun (congrArg WithLp.ofLp h0) i)
  have hinner : v ⬝ᵥ (S *ᵥ v) ≤ ‖S‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by
    have hcs : |v ⬝ᵥ (S *ᵥ v)| ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (S *ᵥ v)‖ := by
      simpa only [real_inner_toLp_eq_dotProduct] using
        abs_real_inner_le_norm (WithLp.toLp 2 v) (WithLp.toLp 2 (S *ᵥ v))
    have hSv : ‖WithLp.toLp 2 (S *ᵥ v)‖ ≤ ‖S‖ * ‖WithLp.toLp 2 v‖ :=
      S.l2_opNorm_mulVec (WithLp.toLp 2 v)
    calc
      v ⬝ᵥ (S *ᵥ v) ≤ |v ⬝ᵥ (S *ᵥ v)| := le_abs_self _
      _ ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (S *ᵥ v)‖ := hcs
      _ ≤ ‖WithLp.toLp 2 v‖ * (‖S‖ * ‖WithLp.toLp 2 v‖) :=
        mul_le_mul_of_nonneg_left hSv (norm_nonneg _)
      _ = ‖S‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by ring
  rw [← euclideanSpace_norm_sq_eq_dotProduct v]
  nlinarith

/-- **Small-gain diagonal stability criterion (general positive diagonal)**: if `∀ i, 0 < δ i` and
`‖diagonal (fun i ↦ (δ i)⁻¹) * S‖ < 1`, then `-diagonal δ + S` is diagonally stable with
certificate `fun i ↦ (δ i)⁻¹`. -/
theorem isDiagonallyStableWith_neg_diagonal_add_of_l2_opNorm_lt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    {S : Matrix ι ι ℝ} (hS : ‖diagonal (fun i ↦ (δ i)⁻¹) * S‖ < 1) :
    (-diagonal δ + S).IsDiagonallyStableWith (fun i ↦ (δ i)⁻¹) := by
  have hunit := isDiagonallyStableWith_neg_one_add_of_l2_opNorm_lt_one hS
  have hmul :
      diagonal (fun i ↦ (δ i)⁻¹) * (-diagonal δ + S) =
        -1 + diagonal (fun i ↦ (δ i)⁻¹) * S := by
    rw [Matrix.mul_add, Matrix.mul_neg, diagonal_mul_diagonal]
    have h1 : diagonal (fun i ↦ (δ i)⁻¹ * δ i) = (1 : Matrix ι ι ℝ) := by
      rw [← diagonal_one]
      congr 1
      funext i
      exact inv_mul_cancel₀ (hδ i).ne'
    rw [h1]
  have hscaled :=
    (isDiagonallyStableWith_diagonal_mul_diagonal_iff (-diagonal δ + S) (fun i ↦ (δ i)⁻¹)
      (fun i ↦ inv_pos.mpr (hδ i)) (fun _ ↦ zero_lt_one)).mpr
  refine hscaled ?_
  have hw : (fun i ↦ 1 * (δ i)⁻¹ / (δ i)⁻¹) = fun _ ↦ (1 : ℝ) := by
    funext i
    rw [one_mul, div_self (inv_ne_zero (hδ i).ne')]
  simpa only [diagonal_one, Matrix.mul_one, hmul, hw] using hunit

/-- **Counterexample to the identity certificate `D = I_N` under `‖Δ⁻¹ S‖₂ < 1`**: with
`δ = ![1, 100]` and `S = ![![0, 0], ![50, 0]]`, we have `‖Δ⁻¹ S‖₂ = 1 / 2 < 1`, so
`A = -Δ + S` is diagonally stable with `D = Δ⁻¹`, yet `D = I_2` fails to certify diagonal
stability of `A`. -/
theorem smallGain_identity_certificate_counterexample :
    let δ : Fin 2 → ℝ := ![1, 100]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![50, 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := -diagonal δ + S
    (∀ i, 0 < δ i) ∧
      ‖diagonal (fun i ↦ (δ i)⁻¹) * S‖ < 1 ∧
      ¬ A.IsDiagonallyStableWith (fun _ ↦ 1) ∧
      A.IsDiagonallyStableWith (fun i ↦ (δ i)⁻¹) := by
  intro δ S A
  have hδ : ∀ i, 0 < δ i := fun i ↦ by fin_cases i <;> norm_num [δ]
  have hprod : diagonal (fun i ↦ (δ i)⁻¹) * S = vecMulVec (![0, 1 / 2] : Fin 2 → ℝ) ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [δ, S, Matrix.mul_apply, diagonal_apply, vecMulVec_apply] ; norm_num
  have hnorm : ‖diagonal (fun i ↦ (δ i)⁻¹) * S‖ < 1 := by
    rw [hprod, l2_opNorm_vecMulVec]
    have h1 : ‖WithLp.toLp 2 (![0, 1 / 2] : Fin 2 → ℝ)‖ = 1 / 2 := by
      have hsq : ‖WithLp.toLp 2 (![0, 1 / 2] : Fin 2 → ℝ)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [euclideanSpace_norm_sq_eq_dotProduct, dotProduct, Fin.sum_univ_two]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have h2 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = (1 : ℝ) ^ 2 := by
        rw [euclideanSpace_norm_sq_eq_dotProduct, dotProduct, Fin.sum_univ_two]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    rw [h1, h2]; norm_num
  have hnot : ¬ A.IsDiagonallyStableWith (fun _ ↦ 1) := by
    rw [isDiagonallyStableWith_iff_dotProduct_diagonal_mul]
    rintro ⟨_, hneg⟩
    have hv : (![10, 1] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have h := congrFun h0 1
      norm_num at h
    have hlt := hneg ![10, 1] hv
    have hval :
        (![10, 1] : Fin 2 → ℝ) ⬝ᵥ ((diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) * A) *ᵥ ![10, 1]) = 300 := by
      rw [diagonal_one, Matrix.one_mul, dotProduct, Fin.sum_univ_two]
      simp only [A, S, δ, mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply,
        Matrix.neg_apply, diagonal_apply, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue]
      norm_num
    linarith
  exact ⟨hδ, hnorm, hnot, isDiagonallyStableWith_neg_diagonal_add_of_l2_opNorm_lt_one hδ hnorm⟩

/-- **Rank-one small-gain criterion**: if `‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ < 1`, then
`-1 + vecMulVec x y` is diagonally stable with weight `fun _ ↦ 1`. -/
theorem isDiagonallyStableWith_neg_one_add_vecMulVec_of_norm_mul_lt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x y : ι → ℝ}
    (hxy : ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ < 1) :
    (-1 + vecMulVec x y).IsDiagonallyStableWith (fun _ ↦ 1) :=
  isDiagonallyStableWith_neg_one_add_of_l2_opNorm_lt_one (by rwa [l2_opNorm_vecMulVec])

/-- **Anti-aligned rank-one interconnection**: for every `x : ι → ℝ` (regardless of its norm),
`-1 + vecMulVec x (-x)` is diagonally stable with uniform weight `fun _ ↦ 1`. -/
theorem isDiagonallyStableWith_neg_one_add_vecMulVec_neg_self
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    (-1 + vecMulVec x (-x)).IsDiagonallyStableWith (fun _ ↦ 1) := by
  rw [isDiagonallyStableWith_iff_dotProduct_diagonal_mul]
  refine ⟨fun _ ↦ zero_lt_one, fun v hv ↦ ?_⟩
  rw [diagonal_one, Matrix.one_mul, add_mulVec, neg_mulVec, one_mulVec, vecMulVec_mulVec,
    dotProduct_add, dotProduct_neg]
  have hdot : v ⬝ᵥ (MulOpposite.op (-x ⬝ᵥ v) • x) = -((x ⬝ᵥ v) ^ 2) := by
    rw [dotProduct_smul, op_smul_eq_smul, smul_eq_mul, neg_dotProduct, dotProduct_comm v x]
    ring
  rw [hdot]
  have hvv : 0 < v ⬝ᵥ v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  nlinarith [sq_nonneg (x ⬝ᵥ v)]

end SmallGain

/-! ### 3. Parameter-Dependent `2 × 2` Example Separating Hurwitz, Diagonal, and Small-Gain -/

section ExampleTwoOne

/-- The `2 × 2` parameter-dependent matrix `-1 + α • vecMulVec ![1, -1] ![1, 1]` illustrating the
strict gap between Hurwitz stability, diagonal stability, and small-gain conditions. -/
def exampleTwoOneMatrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -1 + α • vecMulVec ![1, -1] ![1, 1]

/-- Definitional expansion of `exampleTwoOneMatrix`. -/
theorem exampleTwoOneMatrix_def (α : ℝ) :
    exampleTwoOneMatrix α = -1 + α • vecMulVec ![1, -1] ![1, 1] := by rfl

/-- Explicit `2 × 2` entrywise form of `exampleTwoOneMatrix`. -/
theorem exampleTwoOneMatrix_eq_of (α : ℝ) :
    exampleTwoOneMatrix α = Matrix.of ![![-1 + α, α], ![-α, -1 - α]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleTwoOneMatrix] ; ring

/-- `exampleTwoOneMatrix α` is Hurwitz stable for every real parameter `α`. -/
theorem isHurwitzStable_exampleTwoOneMatrix (α : ℝ) :
    (exampleTwoOneMatrix α).IsHurwitzStable := by
  have h : exampleTwoOneMatrix α = -1 + vecMulVec (α • ![1, -1]) ![1, 1] := by
    rw [exampleTwoOneMatrix_def, smul_vecMulVec]
  rw [h, isHurwitzStable_neg_one_add_vecMulVec_iff, Fin.sum_univ_two]
  norm_num

/-- `exampleTwoOneMatrix α` is diagonally stable if and only if `|α| < 1`. -/
theorem isDiagonallyStable_exampleTwoOneMatrix_iff (α : ℝ) :
    (exampleTwoOneMatrix α).IsDiagonallyStable ↔ |α| < 1 := by
  constructor
  · intro h
    have h0 := h.diag_neg 0
    have h1 := h.diag_neg 1
    rw [exampleTwoOneMatrix_eq_of] at h0 h1
    simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [abs_lt]
    constructor <;> linarith
  · intro hα
    rw [abs_lt] at hα
    rw [isDiagonallyStable_iff]
    refine ⟨fun _ ↦ 1, isDiagonallyStableWith_iff.mpr ⟨fun _ ↦ zero_lt_one, ?_⟩⟩
    have hmat :
        -((exampleTwoOneMatrix α)ᵀ * diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) +
            diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) * exampleTwoOneMatrix α) =
          diagonal ![2 * (1 - α), 2 * (1 + α)] := by
      ext i j
      rw [exampleTwoOneMatrix_eq_of]
      fin_cases i <;> fin_cases j <;> simp [-Matrix.transpose_of] <;> ring
    rw [hmat, posDef_diagonal_iff]
    intro i
    fin_cases i <;> simp <;> linarith

/-- The Euclidean operator norm of the rank-one perturbation `α • vecMulVec ![1, -1] ![1, 1]` is
`2 * |α|`, so the small-gain criterion yields the conservative bound `|α| < 1 / 2`. -/
theorem l2_opNorm_exampleTwoOnePerturb (α : ℝ) :
    ‖α • vecMulVec (![1, -1] : Fin 2 → ℝ) ![1, 1]‖ = 2 * |α| := by
  have hsmul :
      α • vecMulVec (![1, -1] : Fin 2 → ℝ) ![1, 1] =
        vecMulVec (α • (![1, -1] : Fin 2 → ℝ)) ![1, 1] :=
    (smul_vecMulVec α _ _).symm
  rw [hsmul, l2_opNorm_vecMulVec]
  have h1 : ‖WithLp.toLp 2 (α • (![1, -1] : Fin 2 → ℝ))‖ = |α| * Real.sqrt 2 := by
    have hsq : ‖WithLp.toLp 2 (α • (![1, -1] : Fin 2 → ℝ))‖ ^ 2 = (|α| * Real.sqrt 2) ^ 2 := by
      rw [euclideanSpace_norm_sq_eq_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have h2 : ‖WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)‖ = Real.sqrt 2 := by
    have hsq : ‖WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)‖ ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [euclideanSpace_norm_sq_eq_dotProduct, dotProduct, Fin.sum_univ_two,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  rw [h1, h2, mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm]

end ExampleTwoOne

/-! ### 4. Explicit Certificate, Quantitative Loewner Bound, and Main Characterization -/

section MainTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Core quadratic-form inequality underlying the explicit diagonal certificate: for `δ > 0`,
`x ≠ 0` entrywise, and `y > 0`, the Lyapunov matrix of `A = -diagonal δ + vecMulVec x y` with
weight `d i = y i / |x i|` satisfies `2 * μ * vᵀ (Δ D) v ≤ vᵀ (-(Aᵀ D + D A)) v`. -/
theorem rankOne_lyapunov_quad_lower_bound (δ x y : ι → ℝ)
    (hδ : ∀ i, 0 < δ i) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, 0 < y i) (v : ι → ℝ) :
    let d : ι → ℝ := fun i ↦ y i / |x i|
    let μ : ℝ := 1 - ∑ i, (δ i)⁻¹ * max (x i * y i) 0
    let A : Matrix ι ι ℝ := -diagonal δ + vecMulVec x y
    2 * μ * (v ⬝ᵥ ((diagonal δ * diagonal d) *ᵥ v)) ≤
      v ⬝ᵥ ((-(Aᵀ * diagonal d + diagonal d * A)) *ᵥ v) := by
  intro d μ A
  let w : ι → ℝ := fun i ↦ y i * v i
  let P : Finset ι := Finset.univ.filter fun i ↦ 0 < x i
  let Q : Finset ι := Finset.univ.filter fun i ↦ ¬(0 < x i)
  have hsplit (f : ι → ℝ) : ∑ i : ι, f i = (∑ i ∈ P, f i) + ∑ i ∈ Q, f i :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < x i) f).symm
  have hQ_neg : ∀ i ∈ Q, x i < 0 := fun i hi ↦
    lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hi).2) (hx i)
  have hP_pos : ∀ i ∈ P, 0 < x i := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hdiag_quad : v ⬝ᵥ ((diagonal δ * diagonal d) *ᵥ v) = ∑ i, d i * δ i * v i ^ 2 := by
    simp only [diagonal_mul_diagonal, mulVec_diagonal, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hA_quad :
      v ⬝ᵥ ((-(Aᵀ * diagonal d + diagonal d * A)) *ᵥ v) =
        2 * ((∑ i, d i * δ i * v i ^ 2) - (∑ i, v i * d i * x i) * (∑ j, y j * v j)) := by
    rw [neg_mulVec, dotProduct_neg, dotProduct_transpose_mul_diagonal_add_mulVec]
    dsimp only [A]
    rw [Matrix.mul_add, Matrix.mul_neg, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg]
    have h1 : v ⬝ᵥ ((diagonal d * diagonal δ) *ᵥ v) = ∑ i, d i * δ i * v i ^ 2 := by
      simp only [diagonal_mul_diagonal, mulVec_diagonal, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 :
        v ⬝ᵥ ((diagonal d * vecMulVec x y) *ᵥ v) =
          (∑ i, v i * d i * x i) * (∑ j, y j * v j) := by
      rw [← mulVec_mulVec, vecMulVec_mulVec, mulVec_smul, dotProduct_smul, op_smul_eq_smul,
        smul_eq_mul, mul_comm (y ⬝ᵥ v)]
      congr 1
      simp only [mulVec_diagonal, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2]; ring
  have hsum_sign : ∑ i, v i * d i * x i = (∑ i ∈ P, w i) - ∑ i ∈ Q, w i := by
    rw [hsplit]
    have hP_eq : ∑ i ∈ P, v i * d i * x i = ∑ i ∈ P, w i :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hxp := hP_pos i hi
        dsimp only [d, w]; rw [abs_of_pos hxp]; field_simp [hxp.ne']
    have hQ_eq : ∑ i ∈ Q, v i * d i * x i = -(∑ i ∈ Q, w i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by
        have hxn := hQ_neg i hi
        dsimp only [d, w]; rw [abs_of_neg hxn]; field_simp [hxn.ne]
    rw [hP_eq, hQ_eq, sub_eq_add_neg]
  have hprod :
      (∑ i, v i * d i * x i) * (∑ j, y j * v j) = (∑ i ∈ P, w i) ^ 2 - (∑ i ∈ Q, w i) ^ 2 := by
    rw [hsum_sign, hsplit w]; ring
  have hsum_pos : ∑ i, (δ i)⁻¹ * max (x i * y i) 0 = ∑ i ∈ P, (δ i)⁻¹ * (x i * y i) := by
    rw [hsplit]
    have hP : ∑ i ∈ P, (δ i)⁻¹ * max (x i * y i) 0 = ∑ i ∈ P, (δ i)⁻¹ * (x i * y i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [max_eq_left (mul_pos (hP_pos i hi) (hy i)).le]
    have hQ : ∑ i ∈ Q, (δ i)⁻¹ * max (x i * y i) 0 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg (hQ_neg i hi).le (hy i).le), mul_zero]
    rw [hP, hQ, add_zero]
  have hcs : (∑ i ∈ P, w i) ^ 2 ≤ (1 - μ) * ∑ i ∈ P, d i * δ i * v i ^ 2 := by
    let f : ι → ℝ := fun i ↦ Real.sqrt ((δ i)⁻¹ * (x i * y i))
    let g : ι → ℝ := fun i ↦ w i / Real.sqrt ((δ i)⁻¹ * (x i * y i))
    have hfg : ∑ i ∈ P, f i * g i = ∑ i ∈ P, w i := Finset.sum_congr rfl fun i hi ↦
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr (hδ i))
        (mul_pos (hP_pos i hi) (hy i)))).ne'
    have hf2 : ∑ i ∈ P, f i ^ 2 = 1 - μ := by
      have h1 : ∑ i ∈ P, f i ^ 2 = ∑ i ∈ P, (δ i)⁻¹ * (x i * y i) :=
        Finset.sum_congr rfl fun i hi ↦
          Real.sq_sqrt (mul_pos (inv_pos.mpr (hδ i)) (mul_pos (hP_pos i hi) (hy i))).le
      rw [h1, ← hsum_pos]; dsimp only [μ]; ring
    have hg2 : ∑ i ∈ P, g i ^ 2 = ∑ i ∈ P, d i * δ i * v i ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hxp := hP_pos i hi
        dsimp only [g, d, w]
        rw [div_pow, Real.sq_sqrt (mul_pos (inv_pos.mpr (hδ i)) (mul_pos hxp (hy i))).le,
          abs_of_pos hxp]
        field_simp [(hδ i).ne', hxp.ne', (hy i).ne']
    simpa only [hfg, hf2, hg2] using Finset.sum_mul_sq_le_sq_mul_sq P f g
  have hμ_le_one : μ ≤ 1 := by
    have hnonneg : 0 ≤ ∑ i, (δ i)⁻¹ * max (x i * y i) 0 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hδ i).le) (le_max_right _ _)
    dsimp only [μ]; linarith
  have hQ_nonneg : 0 ≤ ∑ i ∈ Q, d i * δ i * v i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ by
      have hd_pos : 0 < d i := div_pos (hy i) (abs_pos.mpr (hx i))
      have hδ_pos : 0 < δ i := hδ i
      positivity
  have hQ_bound :
      μ * ∑ i ∈ Q, d i * δ i * v i ^ 2 ≤
        (∑ i ∈ Q, d i * δ i * v i ^ 2) + (∑ i ∈ Q, w i) ^ 2 := by
    nlinarith [sq_nonneg (∑ i ∈ Q, w i)]
  rw [hdiag_quad, hA_quad, hprod, hsplit (fun i ↦ d i * δ i * v i ^ 2)]
  linarith

/-- **Quantitative Loewner Lyapunov bound**: for `δ > 0`, `x ≠ 0` entrywise, and `y > 0`, with
`d i = y i / |x i|` and `μ = 1 - ∑ i, (δ i)⁻¹ * max (x i * y i) 0`, the matrix
`-(Aᵀ * diagonal d + diagonal d * A) - (2 * μ) • (diagonal δ * diagonal d)` is positive
semidefinite (i.e., `Aᵀ D + D A ⪯ -2 μ Δ D`). -/
theorem posSemidef_neg_lyapunov_sub_smul_diagonal_rankOne (δ x y : ι → ℝ)
    (hδ : ∀ i, 0 < δ i) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, 0 < y i) :
    let d : ι → ℝ := fun i ↦ y i / |x i|
    let μ : ℝ := 1 - ∑ i, (δ i)⁻¹ * max (x i * y i) 0
    let A : Matrix ι ι ℝ := -diagonal δ + vecMulVec x y
    (-(Aᵀ * diagonal d + diagonal d * A) - (2 * μ) • (diagonal δ * diagonal d)).PosSemidef := by
  intro d μ A
  have hsymm :
      (-(Aᵀ * diagonal d + diagonal d * A) - (2 * μ) • (diagonal δ * diagonal d)).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_sub,
      (isSymm_neg_transpose_mul_diagonal_add A d).eq, transpose_smul, diagonal_mul_diagonal,
      diagonal_transpose]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg]
  exact rankOne_lyapunov_quad_lower_bound δ x y hδ hx hy v

/-- **Explicit diagonal stability certificate**: for `δ > 0`, `x ≠ 0` entrywise, and `y > 0`, if
`∑ i, (δ i)⁻¹ * max (x i * y i) 0 < 1`, then `-diagonal δ + vecMulVec x y` is diagonally stable
with explicit weight vector `d i = y i / |x i|`. -/
theorem isDiagonallyStableWith_neg_diagonal_add_vecMulVec (δ x y : ι → ℝ)
    (hδ : ∀ i, 0 < δ i) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, 0 < y i)
    (hcond : (∑ i, (δ i)⁻¹ * max (x i * y i) 0) < 1) :
    (-diagonal δ + vecMulVec x y).IsDiagonallyStableWith (fun i ↦ y i / |x i|) := by
  let d : ι → ℝ := fun i ↦ y i / |x i|
  let μ : ℝ := 1 - ∑ i, (δ i)⁻¹ * max (x i * y i) 0
  let A : Matrix ι ι ℝ := -diagonal δ + vecMulVec x y
  have hd_pos : ∀ i, 0 < d i := fun i ↦ div_pos (hy i) (abs_pos.mpr (hx i))
  rw [isDiagonallyStableWith_iff]
  refine ⟨hd_pos, PosDef.of_dotProduct_mulVec_pos
    (isHermitian_neg_transpose_mul_diagonal_add A d) fun v hv ↦ ?_⟩
  rw [star_trivial]
  have hdiag_pos : 0 < v ⬝ᵥ ((diagonal δ * diagonal d) *ᵥ v) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    simp only [diagonal_mul_diagonal, mulVec_diagonal, dotProduct]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · have : v j * (δ j * d j * v j) = δ j * d j * v j ^ 2 := by ring
      rw [this]; exact mul_nonneg (mul_pos (hδ j) (hd_pos j)).le (sq_nonneg _)
    · have : v i * (δ i * d i * v i) = δ i * d i * v i ^ 2 := by ring
      rw [this]; exact mul_pos (mul_pos (hδ i) (hd_pos i)) (sq_pos_of_ne_zero hi)
  exact lt_of_lt_of_le (mul_pos (mul_pos zero_lt_two (sub_pos.mpr hcond)) hdiag_pos)
    (rankOne_lyapunov_quad_lower_bound δ x y hδ hx hy v)

/-- **Main necessary and sufficient diagonal stability theorem (`y ≥ 0`)**: for `δ > 0` and
`y ≥ 0`, `-diagonal δ + vecMulVec x y` is diagonally stable if and only if
`∑ i, (δ i)⁻¹ * max (x i * y i) 0 < 1`. -/
theorem isDiagonallyStable_neg_diagonal_add_vecMulVec_iff (δ x y : ι → ℝ)
    (hδ : ∀ i, 0 < δ i) (hy : ∀ i, 0 ≤ y i) :
    (-diagonal δ + vecMulVec x y).IsDiagonallyStable ↔
      (∑ i, (δ i)⁻¹ * max (x i * y i) 0) < 1 := by
  constructor
  · intro hstab
    let xh : ι → ℝ := fun i ↦ (δ i)⁻¹ * x i
    have hmul :
        diagonal (fun i ↦ (δ i)⁻¹) * (-diagonal δ + vecMulVec x y) = -1 + vecMulVec xh y := by
      ext i j
      rw [Matrix.diagonal_mul]
      change (δ i)⁻¹ * (-diagonal δ i j + vecMulVec x y i j) =
        -(1 : Matrix ι ι ℝ) i j + vecMulVec xh y i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, one_apply_eq, vecMulVec_apply, xh]
        rw [mul_add, mul_neg, inv_mul_cancel₀ (hδ i).ne']
        ring
      · simp [hij, diagonal_apply_ne, one_apply_ne, vecMulVec_apply, xh, mul_assoc]
    have hAI : (-1 + vecMulVec xh y).IsDiagonallyStable := by
      rw [← hmul]
      exact (isDiagonallyStable_diagonal_mul_iff _ fun i ↦ inv_pos.mpr (hδ i)).mpr hstab
    let P := {i : ι // 0 < x i * y i}
    have hsub_eq :
        (-1 + vecMulVec xh y).submatrix (Subtype.val : P → ι) Subtype.val =
          (-1 : Matrix P P ℝ) + vecMulVec (xh ∘ Subtype.val) (y ∘ Subtype.val) := by
      ext i j
      change -(1 : Matrix ι ι ℝ) i.1 j.1 + vecMulVec xh y i.1 j.1 =
        -(1 : Matrix P P ℝ) i j + vecMulVec (xh ∘ Subtype.val) (y ∘ Subtype.val) i j
      by_cases hij : i = j
      · subst hij; simp [vecMulVec_apply]
      · simp [hij, Subtype.val_injective.ne hij, vecMulVec_apply]
    have hP_lt : (∑ i : P, xh i.1 * y i.1) < 1 :=
      (isHurwitzStable_neg_one_add_vecMulVec_iff _ _).mp
        (hsub_eq ▸ (hAI.submatrix Subtype.val_injective).isHurwitzStable)
    have hsum_eq : ∑ i : ι, (δ i)⁻¹ * max (x i * y i) 0 = ∑ i : P, xh i.1 * y i.1 := by
      calc
        ∑ i : ι, (δ i)⁻¹ * max (x i * y i) 0
            = ∑ i ∈ Finset.univ.filter (fun i : ι ↦ 0 < x i * y i), (δ i)⁻¹ * max (x i * y i) 0 :=
          (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
            rw [max_eq_right (not_lt.mp (by simpa using hi)), mul_zero]).symm
        _ = ∑ i ∈ Finset.univ.filter (fun i : ι ↦ 0 < x i * y i), xh i * y i :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [max_eq_left (Finset.mem_filter.mp hi).2.le]; dsimp only [xh]; ring
        _ = ∑ i : P, xh i.1 * y i.1 := by
          refine Finset.sum_subtype (Finset.univ.filter fun i : ι ↦ 0 < x i * y i)
            (fun i ↦ Finset.mem_filter.trans (by simp)) (fun i ↦ xh i * y i)
    rwa [hsum_eq]
  · intro hcond
    let e₁ := Equiv.sumCompl (fun i : ι ↦ 0 < y i)
    let I₁ := {i : ι // 0 < y i}
    have hblock₁ :
        (-diagonal δ + vecMulVec x y).submatrix e₁ e₁ =
          fromBlocks
            (-diagonal (δ ∘ Subtype.val) + vecMulVec (x ∘ Subtype.val) (y ∘ Subtype.val)) 0
            (vecMulVec (x ∘ Subtype.val) (y ∘ Subtype.val)) (diagonal (-(δ ∘ Subtype.val))) := by
      ext a b
      rcases a with i | i <;> rcases b with j | j
      · simp [e₁, submatrix_apply, fromBlocks_apply₁₁, diagonal_apply, vecMulVec_apply,
          Subtype.ext_iff]
      · have hy0 : y j.1 = 0 := le_antisymm (not_lt.mp j.2) (hy j.1)
        have hne : i.1 ≠ j.1 := fun h ↦ j.2 (h ▸ i.2)
        simp [e₁, submatrix_apply, fromBlocks_apply₁₂, vecMulVec_apply, hy0, hne]
      · have hne : i.1 ≠ j.1 := fun h ↦ i.2 (h ▸ j.2)
        simp [e₁, submatrix_apply, fromBlocks_apply₂₁, vecMulVec_apply, hne]
      · have hy0 : y j.1 = 0 := le_antisymm (not_lt.mp j.2) (hy j.1)
        simp [e₁, submatrix_apply, fromBlocks_apply₂₂, diagonal_apply, vecMulVec_apply, hy0,
          Subtype.ext_iff]
    rw [← isDiagonallyStable_submatrix_equiv_iff _ e₁, hblock₁,
      isDiagonallyStable_fromBlocks_zero₁₂_iff]
    refine ⟨?_, (isDiagonallyStable_diagonal_neg_iff _).mpr fun j ↦ hδ j.1⟩
    let δ₁ : I₁ → ℝ := δ ∘ Subtype.val
    let x₁ : I₁ → ℝ := x ∘ Subtype.val
    let y₁ : I₁ → ℝ := y ∘ Subtype.val
    let e₂ := Equiv.sumCompl (fun i : I₁ ↦ x₁ i ≠ 0)
    let J₁ := {i : I₁ // x₁ i ≠ 0}
    have hblock₂ :
        (-diagonal δ₁ + vecMulVec x₁ y₁).submatrix e₂ e₂ =
          fromBlocks
            (-diagonal (δ₁ ∘ Subtype.val) + vecMulVec (x₁ ∘ Subtype.val) (y₁ ∘ Subtype.val))
            (vecMulVec (x₁ ∘ Subtype.val) (y₁ ∘ Subtype.val)) 0
            (diagonal (-(δ₁ ∘ Subtype.val))) := by
      ext a b
      rcases a with i | i <;> rcases b with j | j
      · simp [e₂, submatrix_apply, fromBlocks_apply₁₁, diagonal_apply, vecMulVec_apply,
          Subtype.ext_iff]
      · have hne : i.1 ≠ j.1 := fun h ↦ j.2 (h ▸ i.2)
        simp [e₂, submatrix_apply, fromBlocks_apply₁₂, vecMulVec_apply, hne]
      · have hx0 : x₁ i.1 = 0 := not_not.mp i.2
        have hne : i.1 ≠ j.1 := fun h ↦ i.2 (h ▸ j.2)
        simp [e₂, submatrix_apply, fromBlocks_apply₂₁, vecMulVec_apply, hx0, hne]
      · have hx0 : x₁ i.1 = 0 := not_not.mp i.2
        simp [e₂, submatrix_apply, fromBlocks_apply₂₂, diagonal_apply, vecMulVec_apply, hx0,
          Subtype.ext_iff]
    rw [← isDiagonallyStable_submatrix_equiv_iff _ e₂, hblock₂,
      isDiagonallyStable_fromBlocks_zero₂₁_iff]
    refine ⟨?_, (isDiagonallyStable_diagonal_neg_iff _).mpr fun j ↦ hδ j.1.1⟩
    have hcond_J₁ : (∑ j : J₁, (δ₁ j.1)⁻¹ * max (x₁ j.1 * y₁ j.1) 0) < 1 := by
      let f : J₁ → ι := fun j ↦ j.1.1
      have hf_inj : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
      have hle :
          (∑ j : J₁, (δ₁ j.1)⁻¹ * max (x₁ j.1 * y₁ j.1) 0) ≤
            ∑ i : ι, (δ i)⁻¹ * max (x i * y i) 0 := by
        calc
          ∑ j : J₁, (δ₁ j.1)⁻¹ * max (x₁ j.1 * y₁ j.1) 0
              = ∑ j : J₁, (δ (f j))⁻¹ * max (x (f j) * y (f j)) 0 := rfl
          _ = ∑ i ∈ Finset.univ.image f, (δ i)⁻¹ * max (x i * y i) 0 := by
            rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
          _ ≤ ∑ i : ι, (δ i)⁻¹ * max (x i * y i) 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦
              mul_nonneg (inv_nonneg.mpr (hδ i).le) (le_max_right _ _)
      exact hle.trans_lt hcond
    exact (isDiagonallyStableWith_neg_diagonal_add_vecMulVec
      (δ₁ ∘ Subtype.val) (x₁ ∘ Subtype.val) (y₁ ∘ Subtype.val)
      (fun j ↦ hδ j.1.1) (fun j ↦ j.2) (fun j ↦ j.1.2) hcond_J₁).isDiagonallyStable

/-- **Dual main diagonal stability theorem (`x ≥ 0`)**: for `δ > 0` and `x ≥ 0`,
`-diagonal δ + vecMulVec x y` is diagonally stable if and only if
`∑ i, (δ i)⁻¹ * max (x i * y i) 0 < 1`. -/
theorem isDiagonallyStable_neg_diagonal_add_vecMulVec_iff_of_nonneg_left (δ x y : ι → ℝ)
    (hδ : ∀ i, 0 < δ i) (hx : ∀ i, 0 ≤ x i) :
    (-diagonal δ + vecMulVec x y).IsDiagonallyStable ↔
      (∑ i, (δ i)⁻¹ * max (x i * y i) 0) < 1 := by
  have hT : (vecMulVec x y)ᵀ = vecMulVec y x := by ext i j; simp [vecMulVec_apply, mul_comm]
  rw [← isDiagonallyStable_transpose_iff, transpose_add, transpose_neg, diagonal_transpose, hT,
    isDiagonallyStable_neg_diagonal_add_vecMulVec_iff δ y x hδ hx]
  simp only [mul_comm (y _) (x _)]

end MainTheorem

end Papers.arxiv_2105_09912
