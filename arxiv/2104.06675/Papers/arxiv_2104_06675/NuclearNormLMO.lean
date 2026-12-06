module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Alejandro Carderera, and
   Sebastian Pokutta, "FrankWolfe.jl: A high-performance and flexible toolbox for Frank-Wolfe
   algorithms and Conditional Gradients", arXiv:2104.06675 (2021-04-14),
   https://arxiv.org/abs/2104.06675. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.NuclearNorm
public import Papers.arxiv_2104_06675.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Nuclear Norm Ball Extreme Points, Top-Singular-Vector LMO, and Low-Rank Iterates

Formalizes the matrix nuclear-norm ball geometry and Frank–Wolfe LMO properties described in
Sections 2, 3.1, and 4.2 of Besançon, Carderera, and Pokutta (*FrankWolfe.jl*,
`main.tex`):

1. **Nuclear norm ball (`nuclearNormBall m n τ`)**: `{X : Matrix (Fin m) (Fin n) ℝ | ‖X‖_* ≤ τ}`,
   proved convex, closed, compact, and nonempty for `0 ≤ τ`.
2. **Rank-one outer-product extreme points (Section 3.1)**: for `0 < τ` and nonempty matrix
   dimensions `0 < m, 0 < n`, the extreme points of `nuclearNormBall m n τ` are precisely the
   scaled rank-one outer products `τ • Matrix.vecMulVec u v` with Euclidean unit vectors `u, v`.
3. **Top singular vector LMO (Sections 2 & 4.2, `nuclearNormLMO`)**: using
   `Matrix.canonicalThinSVD D`, the outer product `-(τ • Matrix.vecMulVec u₀ v₀)` formed from the
   leading left and right singular vectors minimizes the Frobenius trace pairing `⟪D, X⟫_ℝ` over
   `nuclearNormBall m n τ`, achieving `-τ * ‖D‖₂`.
4. **Low-rank Frank–Wolfe iterate sparsity (Section 4.2)**: every trajectory moving toward
   rank-`≤ 1` LMO atoms satisfies `(x t).rank ≤ (x 0).rank + t` (and `(x t).rank ≤ t` from `0`).

## Main declarations

- `Papers.arxiv_2104_06675.nuclearNormBall`, `Papers.arxiv_2104_06675.nuclearNormBall_def`,
  `Papers.arxiv_2104_06675.mem_nuclearNormBall_iff`,
  `Papers.arxiv_2104_06675.convex_nuclearNormBall`,
  `Papers.arxiv_2104_06675.isCompact_nuclearNormBall`,
  `Papers.arxiv_2104_06675.nuclearNormBall_nonempty`.
- `extremePoints_nuclearNormBall_eq`: exact extreme-point characterization as
  unit rank-one outer products `τ • Matrix.vecMulVec u v`.
- `Papers.arxiv_2104_06675.nuclearNormLMO`, `Papers.arxiv_2104_06675.nuclearNormLMO_mem`,
  `Papers.arxiv_2104_06675.rank_nuclearNormLMO_le_one`,
  `Papers.arxiv_2104_06675.rank_nuclearNormLMO_eq_one`,
  `Papers.arxiv_2104_06675.frobenius_inner_nuclearNormLMO`,
  `Papers.arxiv_2104_06675.isLinearMin_nuclearNormLMO`,
  `Papers.arxiv_2104_06675.nuclearNormLMO_mem_extremePoints`: top singular vector LMO specification.
- `Papers.arxiv_2104_06675.rank_add_le`,
  `Papers.arxiv_2104_06675.rank_iterate_le_of_step_rank_le_one`,
  `Papers.arxiv_2104_06675.IsVanillaFWSeq.rank_le_of_nuclearNormBall`: iterate rank bound
  `≤ rank(x₀) + t`.

## Source correspondence

- Section 2 (`main.tex`, lines 160–161): `Papers.arxiv_2104_06675.nuclearNormLMO`,
  `Papers.arxiv_2104_06675.isLinearMin_nuclearNormLMO`.
- Section 3.1 (`main.tex`, lines 304–308): `extremePoints_nuclearNormBall_eq`,
  `Papers.arxiv_2104_06675.nuclearNormLMO_mem_extremePoints`.
- Section 4.2 (`main.tex`, lines 438–440, 452–454):
  `Papers.arxiv_2104_06675.frobenius_inner_nuclearNormLMO`,
  `Papers.arxiv_2104_06675.rank_iterate_le_of_step_rank_le_one`,
  `Papers.arxiv_2104_06675.IsVanillaFWSeq.rank_le_of_nuclearNormBall`.
-/

public section

open Finset Set
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2104_06675

section BallGeometry

/-- Closed matrix nuclear-norm ball `{X : Matrix (Fin m) (Fin n) ℝ | Matrix.nuclearNorm X ≤ τ}`. -/
@[expose, nolint defsWithUnderscore]
def nuclearNormBall (m n : ℕ) (τ : ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {X | Matrix.nuclearNorm X ≤ τ}

/-- Definitional unfolding of `nuclearNormBall`. -/
theorem nuclearNormBall_def (m n : ℕ) (τ : ℝ) :
    nuclearNormBall m n τ = {X : Matrix (Fin m) (Fin n) ℝ | Matrix.nuclearNorm X ≤ τ} := rfl

@[simp, grind =]
theorem mem_nuclearNormBall_iff {m n : ℕ} {τ : ℝ} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ nuclearNormBall m n τ ↔ Matrix.nuclearNorm X ≤ τ := Iff.rfl

/-- The matrix nuclear-norm ball `nuclearNormBall m n τ` is convex. -/
theorem convex_nuclearNormBall (m n : ℕ) (τ : ℝ) : Convex ℝ (nuclearNormBall m n τ) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_nuclearNormBall_iff] at hX hY ⊢
  calc Matrix.nuclearNorm (a • X + b • Y)
      ≤ Matrix.nuclearNorm (a • X) + Matrix.nuclearNorm (b • Y) := Matrix.nuclearNorm_add_le _ _
    _ = a * Matrix.nuclearNorm X + b * Matrix.nuclearNorm Y := by
        rw [Matrix.nuclearNorm_smul, Matrix.nuclearNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * τ + b * τ := add_le_add (mul_le_mul_of_nonneg_left hX ha)
        (mul_le_mul_of_nonneg_left hY hb)
    _ = τ := by rw [← add_mul, hab, one_mul]

/-- The matrix nuclear-norm ball `nuclearNormBall m n τ` is compact (under Frobenius topology). -/
theorem isCompact_nuclearNormBall (m n : ℕ) (τ : ℝ) : IsCompact (nuclearNormBall m n τ) := by
  have hsub : nuclearNormBall m n τ ⊆ Metric.closedBall 0 (max τ 0) := by
    intro X hX
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Matrix.frobenius_norm_le_nuclearNorm X).trans
      ((mem_nuclearNormBall_iff.1 hX).trans (le_max_left τ 0))
  have hclosed : IsClosed (nuclearNormBall m n τ) :=
    isClosed_le (Matrix.continuous_nuclearNorm (m := Fin m) (n := Fin n)) continuous_const
  exact (isCompact_closedBall 0 (max τ 0)).of_isClosed_subset hclosed hsub

/-- Nonemptiness of `nuclearNormBall m n τ` for `0 ≤ τ`. -/
theorem nuclearNormBall_nonempty (m n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (nuclearNormBall m n τ).Nonempty :=
  ⟨0, by simp [mem_nuclearNormBall_iff, hτ]⟩

end BallGeometry

section ExtremePoints

private lemma sq_norm_toLp_eq_dot {p : Type*} [Fintype p] (w : p → ℝ) :
    ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]

private lemma frobenius_inner_vecMulVec_left {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ⟪Matrix.vecMulVec u v, A⟫_ℝ = ∑ i : Fin m, ∑ j : Fin n, u i * v j * A i j := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.vecMulVec_apply, mul_assoc]

open scoped Matrix.Norms.L2Operator in
private lemma vecMulVec_opNorm_le_one {m n : ℕ} {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ = 1) (hv : ‖WithLp.toLp 2 v‖ = 1) :
    ‖Matrix.vecMulVec u v‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  have hw_eq : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (Matrix.vecMulVec u v)) w = ⟪WithLp.toLp 2 v, w⟫_ℝ • WithLp.toLp 2 u := by
    ext i
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, PiLp.toLp_apply]
    calc ∑ j : Fin n, u i * v j * w.ofLp j
        = u i * ∑ j : Fin n, w.ofLp j * v j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin n, w.ofLp j * v j) * u i := mul_comm _ _
  rw [hw_eq, norm_smul, hu, mul_one, Real.norm_eq_abs, one_mul]
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 v) w
  rw [hv, one_mul] at hcs
  exact hcs

private lemma eq_unit_of_inner_eq_one {p : ℕ} {a b : EuclideanSpace ℝ (Fin p)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 1) : a = b := by
  have hsq : ‖a - b‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, ha, hb, hab]
    ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))

private lemma eq_neg_unit_of_inner_eq_neg_one {p : ℕ} {a b : EuclideanSpace ℝ (Fin p)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = -1) : a = -b := by
  have hneg : ⟪a, -b⟫_ℝ = 1 := by rw [inner_neg_right, hab, neg_neg]
  exact eq_unit_of_inner_eq_one ha (by rwa [norm_neg]) hneg

private lemma norm_col_toLp_of_transpose_mul_self {p r : ℕ} {U : Matrix (Fin p) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (k : Fin r) :
    ‖WithLp.toLp 2 (fun i : Fin p ↦ U i k)‖ = 1 := by
  have hkk := congrFun (congrFun hU k) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by
    rw [sq_norm_toLp_eq_dot, one_pow]; exact hkk)

private lemma frobenius_smul_right {m n : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]

private lemma frobenius_add_right {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A, B + C⟫_ℝ = ⟪A, B⟫_ℝ + ⟪A, C⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- **Extreme points of the nuclear norm ball (Section 3.1)**: for `0 < τ` and nonempty
dimensions `0 < m, 0 < n`, the extreme points of `nuclearNormBall m n τ` are precisely the
scaled rank-one outer products `τ • Matrix.vecMulVec u v` with unit Euclidean vectors `u, v`. -/
theorem extremePoints_nuclearNormBall_eq {m n : ℕ} [NeZero m] [NeZero n] {τ : ℝ} (hτ : 0 < τ) :
    (nuclearNormBall m n τ).extremePoints ℝ =
      {X | ∃ (u : Fin m → ℝ) (v : Fin n → ℝ),
        ‖WithLp.toLp 2 u‖ = 1 ∧ ‖WithLp.toLp 2 v‖ = 1 ∧
        X = τ • Matrix.vecMulVec u v} := by
  ext X
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hX
    have hX_mem : X ∈ nuclearNormBall m n τ := extremePoints_subset hX
    have hnn_le : Matrix.nuclearNorm X ≤ τ := mem_nuclearNormBall_iff.1 hX_mem
    have hX_ne : X ≠ 0 := by
      intro h0
      subst h0
      let e₀ : Fin m → ℝ := Pi.single 0 1
      let f₀ : Fin n → ℝ := Pi.single 0 1
      have he₀ : ‖WithLp.toLp 2 e₀‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq_norm_toLp_eq_dot, one_pow]
        simp only [dotProduct, e₀]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hf₀ : ‖WithLp.toLp 2 f₀‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq_norm_toLp_eq_dot, one_pow]
        simp only [dotProduct, f₀]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      let A : Matrix (Fin m) (Fin n) ℝ := τ • Matrix.vecMulVec e₀ f₀
      have hA_mem : A ∈ nuclearNormBall m n τ := by
        rw [mem_nuclearNormBall_iff, Matrix.nuclearNorm_smul, abs_of_pos hτ,
          Matrix.nuclearNorm_vecMulVec, he₀, hf₀, mul_one, mul_one]
      have hnegA_mem : -A ∈ nuclearNormBall m n τ := by
        rwa [mem_nuclearNormBall_iff, Matrix.nuclearNorm_neg, ← mem_nuclearNormBall_iff]
      have hmid : (0 : Matrix (Fin m) (Fin n) ℝ) ∈ openSegment ℝ A (-A) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
      have heq := hX.2 hA_mem hnegA_mem hmid
      have h00 := congrFun (congrFun heq 0) 0
      simp only [A, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, e₀, f₀,
        Pi.single_eq_same, mul_one, Matrix.zero_apply] at h00
      linarith
    have hnn_pos : 0 < Matrix.nuclearNorm X :=
      lt_of_le_of_ne (Matrix.nuclearNorm_nonneg X)
        (Ne.symm (mt Matrix.nuclearNorm_eq_zero_iff.1 hX_ne))
    have hnn_eq : Matrix.nuclearNorm X = τ := by
      refine le_antisymm hnn_le ?_
      by_contra hlt
      push Not at hlt
      set S := Matrix.nuclearNorm X
      have h0_mem : (0 : Matrix (Fin m) (Fin n) ℝ) ∈ nuclearNormBall m n τ := by
        simp [mem_nuclearNormBall_iff, hτ.le]
      have hY_mem : (τ / S) • X ∈ nuclearNormBall m n τ := by
        rw [mem_nuclearNormBall_iff, Matrix.nuclearNorm_smul,
          abs_of_nonneg (div_nonneg hτ.le hnn_pos.le), div_mul_cancel₀ τ hnn_pos.ne']
      have hseg : X ∈ openSegment ℝ (0 : Matrix (Fin m) (Fin n) ℝ) ((τ / S) • X) :=
        ⟨1 - S / τ, S / τ, sub_pos.2 ((div_lt_one hτ).2 hlt), div_pos hnn_pos hτ, by ring, by
          have hc : (S / τ) * (τ / S) = 1 := by field_simp [hτ.ne', hnn_pos.ne']
          rw [smul_zero, zero_add, smul_smul, hc, one_smul]⟩
      exact hX_ne (hX.2 h0_mem hY_mem hseg).symm
    obtain ⟨U, V, σ, hU, hV, hσ_pos, hX_svd⟩ := Matrix.exists_compactSVD_pos X
    have hrank_pos : 0 < X.rank := by
      by_contra hr0
      have hr : X.rank = 0 := Nat.eq_zero_of_not_pos hr0
      have hX0 : X = 0 := by
        rw [hX_svd]
        ext i j
        simp [Matrix.mul_apply, hr]
      exact hX_ne hX0
    have hsum_σ : ∑ k : Fin X.rank, σ k = τ := by
      have hsvd_nn : Matrix.nuclearNorm (U * Matrix.diagonal σ * Vᵀ) = ∑ k : Fin X.rank, σ k :=
        Matrix.nuclearNorm_of_svd hU hV (fun k ↦ (hσ_pos k).le)
      rw [← hX_svd, hnn_eq] at hsvd_nn
      exact hsvd_nn.symm
    have hrank_eq_one : X.rank = 1 := by
      by_contra hr_ne
      have hr_gt : 1 < X.rank := lt_of_le_of_ne hrank_pos (Ne.symm hr_ne)
      let k₀ : Fin X.rank := ⟨0, hrank_pos⟩
      let k₁ : Fin X.rank := ⟨1, hr_gt⟩
      have hk_ne : k₁ ≠ k₀ := by simp [k₀, k₁, Fin.ext_iff]
      have hσ0_lt : σ k₀ < τ := by
        have hle1 : σ k₁ ≤ ∑ k ∈ Finset.univ.erase k₀, σ k :=
          Finset.single_le_sum (f := σ) (fun k _ ↦ (hσ_pos k).le)
            (Finset.mem_erase.2 ⟨hk_ne, Finset.mem_univ k₁⟩)
        have hsp := Finset.add_sum_erase Finset.univ σ (Finset.mem_univ k₀)
        linarith [hσ_pos k₁]
      let u₀ : Fin m → ℝ := fun i ↦ U i k₀
      let v₀ : Fin n → ℝ := fun j ↦ V j k₀
      let Y₁ : Matrix (Fin m) (Fin n) ℝ := τ • Matrix.vecMulVec u₀ v₀
      let scale : ℝ := τ / (τ - σ k₀)
      let σ₂ : Fin X.rank → ℝ := fun k ↦ if k = k₀ then 0 else scale * σ k
      let Y₂ : Matrix (Fin m) (Fin n) ℝ := U * Matrix.diagonal σ₂ * Vᵀ
      have hY₁_mem : Y₁ ∈ nuclearNormBall m n τ := by
        rw [mem_nuclearNormBall_iff, Matrix.nuclearNorm_smul, abs_of_pos hτ,
          Matrix.nuclearNorm_vecMulVec, norm_col_toLp_of_transpose_mul_self hU k₀,
          norm_col_toLp_of_transpose_mul_self hV k₀, mul_one, mul_one]
      have hσ₂_nn : ∀ k, 0 ≤ σ₂ k := fun k ↦ by
        simp only [σ₂]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (div_nonneg hτ.le (sub_pos.2 hσ0_lt).le) (hσ_pos k).le
      have hY₂_mem : Y₂ ∈ nuclearNormBall m n τ := by
        rw [mem_nuclearNormBall_iff, Matrix.nuclearNorm_of_svd hU hV hσ₂_nn]
        have hsum_rest : ∑ k : Fin X.rank, σ₂ k =
            scale * (∑ k ∈ Finset.univ.erase k₀, σ k) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
          have hk0 : σ₂ k₀ = 0 := by simp [σ₂]
          rw [hk0, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp [σ₂, (Finset.mem_erase.1 hk).1]
        have hrest_eq : ∑ k ∈ Finset.univ.erase k₀, σ k = τ - σ k₀ := by
          have := Finset.add_sum_erase Finset.univ σ (Finset.mem_univ k₀)
          linarith
        rw [hsum_rest, hrest_eq,
          show scale * (τ - σ k₀) = τ from div_mul_cancel₀ τ (sub_pos.2 hσ0_lt).ne']
      have hseg : X ∈ openSegment ℝ Y₁ Y₂ := by
        refine ⟨σ k₀ / τ, 1 - σ k₀ / τ, div_pos (hσ_pos k₀) hτ,
          sub_pos.2 ((div_lt_one hτ).2 hσ0_lt), add_sub_cancel _ _, ?_⟩
        ext i j
        have hXij : X i j = ∑ k : Fin X.rank, U i k * σ k * V j k := by
          conv_lhs => rw [hX_svd]
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        have hY₂ij : Y₂ i j = ∑ k : Fin X.rank, U i k * σ₂ k * V j k := by
          rw [show Y₂ = U * Matrix.diagonal σ₂ * Vᵀ from rfl, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Y₁, Matrix.vecMulVec_apply,
          hY₂ij, hXij, Finset.mul_sum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
          ← Finset.add_sum_erase _ (fun k ↦ U i k * σ k * V j k) (Finset.mem_univ k₀)]
        have h0_term : (σ k₀ / τ) * (τ * (u₀ i * v₀ j)) +
            (1 - σ k₀ / τ) * (U i k₀ * σ₂ k₀ * V j k₀) = U i k₀ * σ k₀ * V j k₀ := by
          simp only [σ₂, ↓reduceIte, mul_zero, zero_mul, add_zero, u₀, v₀]
          field_simp [hτ.ne']
        have hrest_term : ∑ k ∈ Finset.univ.erase k₀, (1 - σ k₀ / τ) * (U i k * σ₂ k * V j k) =
            ∑ k ∈ Finset.univ.erase k₀, U i k * σ k * V j k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkne : k ≠ k₀ := (Finset.mem_erase.1 hk).1
          simp only [σ₂, hkne, ↓reduceIte, scale]
          have hsub_ne : τ - σ k₀ ≠ 0 := (sub_pos.2 hσ0_lt).ne'
          field_simp [hτ.ne', hsub_ne]
        linarith
      have hY_eq := hX.2 hY₁_mem hY₂_mem hseg
      have hY₁_repr : Y₁ = U * Matrix.diagonal (Pi.single k₀ τ) * Vᵀ := by
        ext i j
        rw [Matrix.mul_apply]
        simp only [Matrix.smul_apply, smul_eq_mul, Y₁, Matrix.vecMulVec_apply, u₀, v₀]
        rw [Finset.sum_eq_single k₀]
        · rw [Matrix.mul_diagonal, Matrix.transpose_apply, Pi.single_eq_same]; ring
        · intro k _ hkne
          rw [Matrix.mul_diagonal, Matrix.transpose_apply, Pi.single_eq_of_ne hkne, mul_zero,
            zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hdiag_eq : Matrix.diagonal (Pi.single k₀ τ) = Matrix.diagonal σ := by
        have hmul := congrArg (fun M ↦ Uᵀ * M * V) hY_eq
        have hL : Uᵀ * Y₁ * V = Matrix.diagonal (Pi.single k₀ τ) := by
          rw [hY₁_repr]
          calc Uᵀ * (U * Matrix.diagonal (Pi.single k₀ τ) * Vᵀ) * V
              = (Uᵀ * U) * Matrix.diagonal (Pi.single k₀ τ) * (Vᵀ * V) := by
                  simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal (Pi.single k₀ τ) := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
        have hR : Uᵀ * X * V = Matrix.diagonal σ := by
          calc Uᵀ * X * V
              = Uᵀ * (U * Matrix.diagonal σ * Vᵀ) * V := congrArg (fun M ↦ Uᵀ * M * V) hX_svd
            _ = (Uᵀ * U) * Matrix.diagonal σ * (Vᵀ * V) := by
                  simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal σ := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
        calc Matrix.diagonal (Pi.single k₀ τ) = Uᵀ * Y₁ * V := hL.symm
          _ = Uᵀ * X * V := hmul
          _ = Matrix.diagonal σ := hR
      have h00 := congrFun (congrFun hdiag_eq k₀) k₀
      simp only [Matrix.diagonal_apply_eq, Pi.single_eq_same] at h00
      linarith
    refine ⟨fun i ↦ U i ⟨0, hrank_pos⟩, fun j ↦ V j ⟨0, hrank_pos⟩,
      norm_col_toLp_of_transpose_mul_self hU ⟨0, hrank_pos⟩,
      norm_col_toLp_of_transpose_mul_self hV ⟨0, hrank_pos⟩, ?_⟩
    have hσ0 : σ ⟨0, hrank_pos⟩ = τ := by
      have h1 : ∑ k : Fin X.rank, σ k = σ ⟨0, hrank_pos⟩ := by
        rw [Finset.sum_eq_single ⟨0, hrank_pos⟩]
        · intro k _ hk; exfalso; apply hk; ext; omega
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    ext i j
    conv_lhs => rw [hX_svd]
    rw [Matrix.mul_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    rw [Finset.sum_eq_single ⟨0, hrank_pos⟩]
    · rw [Matrix.mul_diagonal, Matrix.transpose_apply, hσ0]; ring
    · intro k _ hk; exfalso; apply hk; ext; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨u, v, hu, hv, rfl⟩
    open scoped Matrix.Norms.L2Operator in
    have hX_mem : τ • Matrix.vecMulVec u v ∈ nuclearNormBall m n τ := by
      rw [mem_nuclearNormBall_iff, Matrix.nuclearNorm_smul, abs_of_pos hτ,
        Matrix.nuclearNorm_vecMulVec, hu, hv, mul_one, mul_one]
    refine mem_extremePoints_iff_left.2 ⟨hX_mem, ?_⟩
    intro A hA B hB ⟨a, b, ha, hb, hab, hcomb⟩
    let G : Matrix (Fin m) (Fin n) ℝ := Matrix.vecMulVec u v
    have hG_self : ⟪G, τ • Matrix.vecMulVec u v⟫_ℝ = τ := by
      rw [frobenius_smul_right, frobenius_inner_vecMulVec_left]
      have hsum : ∑ i : Fin m, ∑ j : Fin n, u i * v j * Matrix.vecMulVec u v i j =
          (∑ i : Fin m, u i ^ 2) * (∑ j : Fin n, v j ^ 2) := by
        simp only [Matrix.vecMulVec_apply]
        calc ∑ i : Fin m, ∑ j : Fin n, u i * v j * (u i * v j)
            = ∑ i : Fin m, (u i ^ 2) * ∑ j : Fin n, v j ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ i : Fin m, u i ^ 2) * ∑ j : Fin n, v j ^ 2 := (Finset.sum_mul _ _ _).symm
      have hu_sq : ∑ i : Fin m, u i ^ 2 = 1 := by
        have h := sq_norm_toLp_eq_dot u
        rw [hu, one_pow] at h
        simpa [dotProduct, sq] using h.symm
      have hv_sq : ∑ j : Fin n, v j ^ 2 = 1 := by
        have h := sq_norm_toLp_eq_dot v
        rw [hv, one_pow] at h
        simpa [dotProduct, sq] using h.symm
      rw [hsum, hu_sq, hv_sq, mul_one, mul_one]
    have hG_le (M : Matrix (Fin m) (Fin n) ℝ) (hM : M ∈ nuclearNormBall m n τ) :
        ⟪G, M⟫_ℝ ≤ τ := by
      open scoped Matrix.Norms.L2Operator in
      have hG_op : ‖G‖ ≤ 1 := vecMulVec_opNorm_le_one hu hv
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (le_abs_self _).trans
        ((Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm G M).trans
          (calc ‖G‖ * Matrix.nuclearNorm M ≤ 1 * Matrix.nuclearNorm M :=
                  mul_le_mul_of_nonneg_right hG_op (Matrix.nuclearNorm_nonneg M)
            _ = Matrix.nuclearNorm M := one_mul _
            _ ≤ τ := mem_nuclearNormBall_iff.1 hM))
    have hGA : ⟪G, A⟫_ℝ = τ := by
      have hleA := hG_le A hA
      have hleB := hG_le B hB
      have hlin : a * ⟪G, A⟫_ℝ + b * ⟪G, B⟫_ℝ = τ := by
        rw [← frobenius_smul_right, ← frobenius_smul_right, ← frobenius_add_right]
        have hc : a • A + b • B = τ • Matrix.vecMulVec u v := by
          ext i j; exact congrFun (congrFun hcomb i) j
        rw [hc, hG_self]
      nlinarith
    have eq_of_pair (M : Matrix (Fin m) (Fin n) ℝ) (hM : M ∈ nuclearNormBall m n τ)
        (hGM : ⟪G, M⟫_ℝ = τ) : M = τ • Matrix.vecMulVec u v := by
      obtain ⟨U, V, σ, hU, hV, hσ_pos, hM_svd⟩ := Matrix.exists_compactSVD_pos M
      have hM_nn : Matrix.nuclearNorm M = τ := by
        refine le_antisymm (mem_nuclearNormBall_iff.1 hM) ?_
        open scoped Matrix.Norms.L2Operator in
        have hG_op : ‖G‖ ≤ 1 := vecMulVec_opNorm_le_one hu hv
        open scoped Matrix.Norms.L2Operator in
        have htr := Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm G M
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
          ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hGM, abs_of_pos hτ] at htr
        nlinarith [Matrix.nuclearNorm_nonneg M]
      have hsum_σ : ∑ k : Fin M.rank, σ k = τ := by
        have hsvd_nn : Matrix.nuclearNorm (U * Matrix.diagonal σ * Vᵀ) = ∑ k : Fin M.rank, σ k :=
          Matrix.nuclearNorm_of_svd hU hV (fun k ↦ (hσ_pos k).le)
        rw [← hM_svd, hM_nn] at hsvd_nn
        exact hsvd_nn.symm
      let uL : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 u
      let vL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
      let pL (k : Fin M.rank) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ U i k
      let qL (k : Fin M.rank) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ V j k
      have hpL (k : Fin M.rank) : ‖pL k‖ = 1 := norm_col_toLp_of_transpose_mul_self hU k
      have hqL (k : Fin M.rank) : ‖qL k‖ = 1 := norm_col_toLp_of_transpose_mul_self hV k
      have hGM_svd : ⟪G, M⟫_ℝ = ∑ k : Fin M.rank, σ k * (⟪uL, pL k⟫_ℝ * ⟪vL, qL k⟫_ℝ) := by
        rw [frobenius_inner_vecMulVec_left]
        have hentry (i : Fin m) (j : Fin n) : M i j = ∑ k : Fin M.rank, σ k * (U i k * V j k) := by
          conv_lhs => rw [hM_svd]
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
        simp_rw [hentry, Finset.mul_sum]
        calc ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin M.rank, u i * v j * (σ k * (U i k * V j k))
            = ∑ i : Fin m, ∑ k : Fin M.rank, ∑ j : Fin n,
                σ k * ((u i * U i k) * (v j * V j k)) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ k : Fin M.rank, ∑ i : Fin m, ∑ j : Fin n,
                σ k * ((u i * U i k) * (v j * V j k)) := Finset.sum_comm
          _ = ∑ k : Fin M.rank, σ k * (⟪uL, pL k⟫_ℝ * ⟪vL, qL k⟫_ℝ) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hinner_u : ⟪uL, pL k⟫_ℝ = ∑ i : Fin m, u i * U i k := by
                  rw [PiLp.inner_apply]
                  simp only [RCLike.inner_apply, conj_trivial, uL, pL]
                  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
                have hinner_v : ⟪vL, qL k⟫_ℝ = ∑ j : Fin n, v j * V j k := by
                  rw [PiLp.inner_apply]
                  simp only [RCLike.inner_apply, conj_trivial, vL, qL]
                  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
                rw [hinner_u, hinner_v, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
      have hprod_le (k : Fin M.rank) : ⟪uL, pL k⟫_ℝ * ⟪vL, qL k⟫_ℝ ≤ 1 := by
        have h1 : |⟪uL, pL k⟫_ℝ| ≤ 1 := by
          have hcs := abs_real_inner_le_norm uL (pL k)
          rw [show ‖uL‖ = 1 from hu, hpL k, mul_one] at hcs
          exact hcs
        have h2 : |⟪vL, qL k⟫_ℝ| ≤ 1 := by
          have hcs := abs_real_inner_le_norm vL (qL k)
          rw [show ‖vL‖ = 1 from hv, hqL k, mul_one] at hcs
          exact hcs
        have hprod_abs : |⟪uL, pL k⟫_ℝ * ⟪vL, qL k⟫_ℝ| ≤ 1 := by
          rw [abs_mul]
          nlinarith [abs_nonneg ⟪uL, pL k⟫_ℝ, abs_nonneg ⟪vL, qL k⟫_ℝ]
        exact (le_abs_self _).trans hprod_abs
      have hsum_diff : ∑ k : Fin M.rank, σ k * (1 - ⟪uL, pL k⟫_ℝ * ⟪vL, qL k⟫_ℝ) = 0 := by
        have h1 : ∑ k : Fin M.rank, σ k * (1 - ⟪uL, pL k⟫_ℝ * ⟪vL, qL k⟫_ℝ) =
            (∑ k : Fin M.rank, σ k) - ∑ k : Fin M.rank, σ k * (⟪uL, pL k⟫_ℝ * ⟪vL, qL k⟫_ℝ) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
        linarith [h1, hsum_σ, hGM_svd, hGM]
      have hprod_eq (k : Fin M.rank) : ⟪uL, pL k⟫_ℝ * ⟪vL, qL k⟫_ℝ = 1 := by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg (hσ_pos j).le (sub_nonneg.2 (hprod_le j))).1 hsum_diff k (Finset.mem_univ k)
        linarith [(mul_eq_zero.1 hterm).resolve_left (hσ_pos k).ne']
      have hfactors (k : Fin M.rank) :
          Matrix.vecMulVec (fun i ↦ U i k) (fun j ↦ V j k) = Matrix.vecMulVec u v := by
        have h1 : |⟪uL, pL k⟫_ℝ| ≤ 1 := by
          have hcs := abs_real_inner_le_norm uL (pL k)
          rw [show ‖uL‖ = 1 from hu, hpL k, mul_one] at hcs
          exact hcs
        have h2 : |⟪vL, qL k⟫_ℝ| ≤ 1 := by
          have hcs := abs_real_inner_le_norm vL (qL k)
          rw [show ‖vL‖ = 1 from hv, hqL k, mul_one] at hcs
          exact hcs
        have hpeq := hprod_eq k
        have hcases : (⟪uL, pL k⟫_ℝ = 1 ∧ ⟪vL, qL k⟫_ℝ = 1) ∨
            (⟪uL, pL k⟫_ℝ = -1 ∧ ⟪vL, qL k⟫_ℝ = -1) := by
          rcases abs_le.1 h1 with ⟨h1a, h1b⟩
          rcases abs_le.1 h2 with ⟨h2a, h2b⟩
          by_cases hpos : 0 ≤ ⟪uL, pL k⟫_ℝ
          · left
            exact ⟨by nlinarith, by nlinarith⟩
          · right
            have hneg : ⟪uL, pL k⟫_ℝ < 0 := not_le.1 hpos
            exact ⟨by nlinarith, by nlinarith⟩
        rcases hcases with ⟨hup, hvq⟩ | ⟨hup, hvq⟩
        · have hp_eq := (eq_unit_of_inner_eq_one hu (hpL k) hup).symm
          have hq_eq := (eq_unit_of_inner_eq_one hv (hqL k) hvq).symm
          ext i j
          have hi := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) hp_eq
          have hj := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) hq_eq
          simpa [pL, qL, uL, vL, Matrix.vecMulVec_apply] using congrArg₂ (· * ·) hi hj
        · have hp_eq := eq_neg_unit_of_inner_eq_neg_one hu (hpL k) hup
          have hq_eq := eq_neg_unit_of_inner_eq_neg_one hv (hqL k) hvq
          ext i j
          have hi := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) hp_eq.symm
          have hj := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) hq_eq.symm
          simp only [PiLp.neg_apply] at hi hj
          change U i k * V j k = u i * v j
          have hi' : U i k = -u i := by linarith [hi]
          have hj' : V j k = -v j := by linarith [hj]
          rw [hi', hj']
          ring
      ext i j
      conv_lhs => rw [hM_svd]
      rw [Matrix.mul_apply]
      have hsum_ij : ∑ k : Fin M.rank, (U * Matrix.diagonal σ) i k * Vᵀ k j =
          (∑ k : Fin M.rank, σ k) * Matrix.vecMulVec u v i j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : U i k * V j k = u i * v j := congrFun (congrFun (hfactors k) i) j
        rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        calc U i k * σ k * V j k = σ k * (U i k * V j k) := by ring
          _ = σ k * Matrix.vecMulVec u v i j := by rw [hk]; rfl
      rw [hsum_ij, hsum_σ, Matrix.smul_apply, smul_eq_mul]
    exact eq_of_pair A hA hGA

end ExtremePoints

section TopSingularVectorLMO

/-- Closed-form LMO solution over the nuclear-norm ball `nuclearNormBall m n τ` (`0 < m, 0 < n`):
computes `-(τ • u₀ ⊗ v₀)` from the leading left and right singular vectors `(u₀, v₀)` of
`Matrix.canonicalThinSVD D` (Sections 2, 3.1, and 4.2). -/
@[nolint defsWithUnderscore]
noncomputable def nuclearNormLMO {m n : ℕ} [NeZero m] [NeZero n] (τ : ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  let h0 : 0 < min m n :=
    lt_min (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne n))
  let T := Matrix.canonicalThinSVD D
  (-(τ • Matrix.vecMulVec (fun i : Fin m ↦ T.U i ⟨0, h0⟩) (fun j : Fin n ↦ T.V j ⟨0, h0⟩)))

private lemma nuclearNormLMO_unit_cols {m n : ℕ} [NeZero m] [NeZero n]
    (D : Matrix (Fin m) (Fin n) ℝ) :
    let h0 : 0 < min m n :=
      lt_min (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne n))
    let T := Matrix.canonicalThinSVD D
    ‖WithLp.toLp 2 (fun i : Fin m ↦ T.U i ⟨0, h0⟩)‖ = 1 ∧
      ‖WithLp.toLp 2 (fun j : Fin n ↦ T.V j ⟨0, h0⟩)‖ = 1 := by
  intro h0 T
  have hT := Matrix.isOrderedThinSVD_canonicalThinSVD D
  have hU : T.Uᵀ * T.U = 1 := Matrix.isOrthonormalCols_iff.mp hT.1.1
  have hV : T.Vᵀ * T.V = 1 := Matrix.isOrthonormalCols_iff.mp hT.1.2.1
  exact ⟨norm_col_toLp_of_transpose_mul_self hU ⟨0, h0⟩,
    norm_col_toLp_of_transpose_mul_self hV ⟨0, h0⟩⟩

/-- Feasibility of `nuclearNormLMO τ D` in `nuclearNormBall m n τ` (`0 ≤ τ`). -/
theorem nuclearNormLMO_mem {m n : ℕ} [NeZero m] [NeZero n] {τ : ℝ} (hτ : 0 ≤ τ)
    (D : Matrix (Fin m) (Fin n) ℝ) :
    nuclearNormLMO τ D ∈ nuclearNormBall m n τ := by
  obtain ⟨hu, hv⟩ := nuclearNormLMO_unit_cols D
  rw [mem_nuclearNormBall_iff, nuclearNormLMO, Matrix.nuclearNorm_neg, Matrix.nuclearNorm_smul,
    abs_of_nonneg hτ, Matrix.nuclearNorm_vecMulVec, hu, hv, mul_one, mul_one]

/-- Every output of `nuclearNormLMO τ D` has matrix rank at most `1`. -/
theorem rank_nuclearNormLMO_le_one {m n : ℕ} [NeZero m] [NeZero n] (τ : ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) :
    (nuclearNormLMO τ D).rank ≤ 1 := by
  let h0 : 0 < min m n :=
    lt_min (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne n))
  let T := Matrix.canonicalThinSVD D
  have hsmul : nuclearNormLMO τ D =
      Matrix.vecMulVec (fun i ↦ (-τ) * T.U i ⟨0, h0⟩) (fun j ↦ T.V j ⟨0, h0⟩) := by
    ext i j
    simp [nuclearNormLMO, T, Matrix.vecMulVec_apply, mul_assoc]
  rw [hsmul]
  exact Matrix.rank_vecMulVec_le _ _

/-- For `0 < τ`, `nuclearNormLMO τ D` has exact matrix rank `1`. -/
theorem rank_nuclearNormLMO_eq_one {m n : ℕ} [NeZero m] [NeZero n] {τ : ℝ} (hτ : 0 < τ)
    (D : Matrix (Fin m) (Fin n) ℝ) :
    (nuclearNormLMO τ D).rank = 1 := by
  refine le_antisymm (rank_nuclearNormLMO_le_one τ D) ?_
  have hne : nuclearNormLMO τ D ≠ 0 := by
    intro h0
    obtain ⟨hu, hv⟩ := nuclearNormLMO_unit_cols D
    have hnn : Matrix.nuclearNorm (nuclearNormLMO τ D) = τ := by
      rw [nuclearNormLMO, Matrix.nuclearNorm_neg, Matrix.nuclearNorm_smul, abs_of_pos hτ,
        Matrix.nuclearNorm_vecMulVec, hu, hv, mul_one, mul_one]
    rw [h0, Matrix.nuclearNorm_zero] at hnn
    linarith
  have hsvd := Matrix.exists_compactSVD_pos (nuclearNormLMO τ D)
  obtain ⟨U, V, σ, _, _, _, hX⟩ := hsvd
  exact Nat.pos_of_ne_zero fun hr0 ↦ hne (by
    rw [hX]; ext i j; simp [Matrix.mul_apply, hr0])

/-- Frobenius trace pairing of `D` with `nuclearNormLMO τ D` equals `-τ * ‖D‖₂`, where `‖D‖₂`
is the Euclidean spectral operator norm `‖D.toEuclideanLin.toContinuousLinearMap‖`. -/
theorem frobenius_inner_nuclearNormLMO {m n : ℕ} [NeZero m] [NeZero n] (τ : ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) :
    ⟪D, nuclearNormLMO τ D⟫_ℝ = -τ * ‖D.toEuclideanLin.toContinuousLinearMap‖ := by
  let h0 : 0 < min m n :=
    lt_min (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne n))
  let T := Matrix.canonicalThinSVD D
  have hT := Matrix.isOrderedThinSVD_canonicalThinSVD D
  let u₀ : Fin m → ℝ := fun i ↦ T.U i ⟨0, h0⟩
  let v₀ : Fin n → ℝ := fun j ↦ T.V j ⟨0, h0⟩
  have hDv : D *ᵥ v₀ = T.s ⟨0, h0⟩ • u₀ := hT.1.mulVec_col_V ⟨0, h0⟩
  have hs0 : T.s ⟨0, h0⟩ = ‖D.toEuclideanLin.toContinuousLinearMap‖ :=
    hT.singularValues_zero_eq_l2_opNorm h0
  have hu₀_sq : ∑ i : Fin m, u₀ i * u₀ i = 1 := by
    have h := hT.1.dotProduct_col_U ⟨0, h0⟩ ⟨0, h0⟩
    simpa [dotProduct, u₀] using h
  rw [nuclearNormLMO, inner_neg_right, frobenius_smul_right, real_inner_comm,
    frobenius_inner_vecMulVec_left]
  have hpair : ∑ i : Fin m, ∑ j : Fin n, u₀ i * v₀ j * D i j =
      ‖D.toEuclideanLin.toContinuousLinearMap‖ := by
    calc ∑ i : Fin m, ∑ j : Fin n, u₀ i * v₀ j * D i j
        = ∑ i : Fin m, u₀ i * (D *ᵥ v₀) i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin m, u₀ i * (T.s ⟨0, h0⟩ * u₀ i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hDv]; simp
      _ = T.s ⟨0, h0⟩ * ∑ i : Fin m, u₀ i * u₀ i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ‖D.toEuclideanLin.toContinuousLinearMap‖ := by rw [hu₀_sq, mul_one, hs0]
  rw [hpair]; ring

/-- **`nuclearNormLMO τ D` solves the nuclear-norm ball LMO (`IsLinearMin`)** for all `τ ≥ 0`. -/
theorem isLinearMin_nuclearNormLMO {m n : ℕ} [NeZero m] [NeZero n] {τ : ℝ} (hτ : 0 ≤ τ)
    (D : Matrix (Fin m) (Fin n) ℝ) :
    IsLinearMin (nuclearNormBall m n τ) D (nuclearNormLMO τ D) := by
  refine ⟨nuclearNormLMO_mem hτ D, fun X hX ↦ ?_⟩
  rw [frobenius_inner_nuclearNormLMO]
  have htr : |⟪D, X⟫_ℝ| ≤ ‖D.toEuclideanLin.toContinuousLinearMap‖ * Matrix.nuclearNorm X := by
    open scoped Matrix.Norms.L2Operator in
    have h1 := Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm D X
    open scoped Matrix.Norms.L2Operator in
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.l2_opNorm_def] at h1
    exact h1
  have hneg : -⟪D, X⟫_ℝ ≤ |⟪D, X⟫_ℝ| := neg_le_abs _
  have hmul : ‖D.toEuclideanLin.toContinuousLinearMap‖ * Matrix.nuclearNorm X ≤
      ‖D.toEuclideanLin.toContinuousLinearMap‖ * τ :=
    mul_le_mul_of_nonneg_left (mem_nuclearNormBall_iff.1 hX) (norm_nonneg _)
  linarith

/-- For `0 < τ`, `nuclearNormLMO τ D` is an extreme point of `nuclearNormBall m n τ`. -/
theorem nuclearNormLMO_mem_extremePoints {m n : ℕ} [NeZero m] [NeZero n] {τ : ℝ} (hτ : 0 < τ)
    (D : Matrix (Fin m) (Fin n) ℝ) :
    nuclearNormLMO τ D ∈ (nuclearNormBall m n τ).extremePoints ℝ := by
  rw [extremePoints_nuclearNormBall_eq hτ]
  obtain ⟨hu, hv⟩ := nuclearNormLMO_unit_cols D
  let h0 : 0 < min m n :=
    lt_min (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne n))
  let T := Matrix.canonicalThinSVD D
  refine ⟨fun i ↦ -T.U i ⟨0, h0⟩, fun j ↦ T.V j ⟨0, h0⟩, ?_, hv, ?_⟩
  · have hneg : WithLp.toLp 2 (fun i : Fin m ↦ -T.U i ⟨0, h0⟩) =
        -WithLp.toLp 2 (fun i : Fin m ↦ T.U i ⟨0, h0⟩) := by
      ext i; simp
    rw [hneg, norm_neg]
    exact hu
  · ext i j
    simp [nuclearNormLMO, T, Matrix.vecMulVec_apply]

end TopSingularVectorLMO

section RankBound

/-- Subadditivity of matrix rank over `ℝ`: `(A + B).rank ≤ A.rank + B.rank`. -/
theorem rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hlin : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := by
    ext x i; simp
  rw [Matrix.rank, Matrix.rank, Matrix.rank, hlin]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private lemma rank_smul_le {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)).le

/-- **Low-rank Frank–Wolfe iterate bound (Section 4.2)**: if each step `x (t + 1)` is an affine
combination `x t + γ t • (v t - x t)` with `(v t).rank ≤ 1`, then `(x t).rank ≤ (x 0).rank + t`. -/
theorem rank_iterate_le_of_step_rank_le_one {m n : ℕ} (γ : ℕ → ℝ)
    (x v : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hstep : ∀ t, x (t + 1) = x t + γ t • (v t - x t))
    (hrank : ∀ t, (v t).rank ≤ 1) (t : ℕ) :
    (x t).rank ≤ (x 0).rank + t := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hrew : x (k + 1) = (1 - γ k) • x k + γ k • v k := by
      rw [hstep k]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [hrew]
    calc ((1 - γ k) • x k + γ k • v k).rank
        ≤ ((1 - γ k) • x k).rank + (γ k • v k).rank := rank_add_le _ _
      _ ≤ (x k).rank + (v k).rank := add_le_add (rank_smul_le _ _) (rank_smul_le _ _)
      _ ≤ ((x 0).rank + k) + 1 := add_le_add ih (hrank k)
      _ = (x 0).rank + (k + 1) := by omega

private lemma isVanillaFWSeq_inner_step {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {C : Set X} {g : X → X} {γ : ℕ → ℝ} {x v : ℕ → X}
    (hseq : IsVanillaFWSeq C g γ x v) (k : ℕ) (z : X) :
    ⟪x (k + 1) - x k, z⟫_ℝ = γ k * ⟪v k - x k, z⟫_ℝ := by
  have hk : x (k + 1) - x k = γ k • (v k - x k) := by
    rw [(hseq.2 k).2, add_sub_cancel_left]
  rw [hk, inner_smul_left, conj_trivial]

/-- When an Algorithm 2.1 trajectory over `nuclearNormBall m n τ` (`0 < τ`) uses extreme-point
atoms (in particular, rank-`1` matrices) from `x 0 = 0`, iterate `t` has rank at most `t`. -/
theorem IsVanillaFWSeq.rank_le_of_nuclearNormBall {m n : ℕ} [NeZero m] [NeZero n] {τ : ℝ}
    (hτ : 0 < τ) {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {γ : ℕ → ℝ} {x v : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hseq : IsVanillaFWSeq (nuclearNormBall m n τ) g γ x v)
    (hv_ext : ∀ t, v t ∈ (nuclearNormBall m n τ).extremePoints ℝ) (hx0 : x 0 = 0) (t : ℕ) :
    (x t).rank ≤ t := by
  have hv_rank : ∀ k, (v k).rank ≤ 1 := fun k ↦ by
    have hvk := hv_ext k
    rw [extremePoints_nuclearNormBall_eq hτ] at hvk
    obtain ⟨u, w, _, _, hvw⟩ := hvk
    rw [hvw]
    exact (rank_smul_le _ _).trans (Matrix.rank_vecMulVec_le u w)
  have hstep : ∀ k, x (k + 1) = x k + γ k • (v k - x k) := fun k ↦ by
    let diff : Matrix (Fin m) (Fin n) ℝ := (x (k + 1) - x k) - γ k • (v k - x k)
    have hinner (Z : Matrix (Fin m) (Fin n) ℝ) : ⟪diff, Z⟫_ℝ = 0 := by
      dsimp only [diff]
      rw [inner_sub_left, isVanillaFWSeq_inner_step hseq k Z,
        Matrix.frobenius_inner_smul_left, conj_trivial, sub_self]
    have hsq : ‖diff‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hinner diff
    have hdiff0 : x (k + 1) - x k = γ k • (v k - x k) :=
      sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
    calc x (k + 1) = x k + (x (k + 1) - x k) := by abel
      _ = x k + γ k • (v k - x k) := by rw [hdiff0]
  have hle := rank_iterate_le_of_step_rank_le_one γ x v hstep hv_rank t
  simpa [hx0] using hle

end RankBound

end Papers.arxiv_2104_06675
