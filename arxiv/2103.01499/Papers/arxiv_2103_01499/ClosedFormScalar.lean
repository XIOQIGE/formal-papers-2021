module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolga Ergen, Arda Sahiner, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Demystifying Batch Normalization in ReLU
   Networks: Equivalent Convex Optimization Models and Implicit Regularization",
   arXiv:2103.01499 (v3, ICLR 2022), https://arxiv.org/abs/2103.01499. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2103_01499.ScalingAndDuality

import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Closed-Form Solutions for Overparameterized Scalar BN Networks

Explicit closed-form optimal dual variables and optimal primal weights for scalar-output BN ReLU
networks in the overparameterized full row-rank regime (`n ≤ d` via `rank_eq_rows_le_cols`, or
`(P₀.eval X).rank = n` for deep networks), proving strong duality `p_L^* = d_L^*` and
`p_2^* = d_2^*` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Corresponds to `iclr2022_conference.tex` (`arXiv:2103.01499v3`, ICLR 2022):
Theorem 2.1 (`447-458`),
Theorem 4.1 (`587-599`),
and Lemma C.1 (`1177-1277`, Appendix F.1 `1595-1643`).
-/

public section
noncomputable section
namespace Papers.arxiv_2103_01499

open Matrix NeuralNetwork
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Full Row-Rank Pseudoinverse Right-Inverse -/

/-- A full row-rank `n × m` real matrix automatically satisfies `n ≤ m`. -/
theorem rank_eq_rows_le_cols {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} (hA : A.rank = n) :
    n ≤ m := by
  simpa [hA] using A.rank_le_card_width

/-- If `A ∈ ℝ^{n×m}` has full row rank `n`, then `A.pinv.toEuclideanLin` is a right inverse of
`A.toEuclideanLin` on `EuclideanSpace ℝ (Fin n)`. -/
theorem toEuclideanLin_pinv_cancel {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} (hA : A.rank = n)
    (b : EuclideanSpace ℝ (Fin n)) : A.toEuclideanLin (A.pinv.toEuclideanLin b) = b := by
  have hfin : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin A, hA, finrank_euclideanSpace_fin]
  obtain ⟨x, hx⟩ := show b ∈ LinearMap.range A.toEuclideanLin from
    Submodule.eq_top_of_finrank_eq hfin ▸ Submodule.mem_top
  have hex : ∃ x' : Fin m → ℝ, A *ᵥ x' = b.ofLp :=
    ⟨x.ofLp, by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hx⟩
  have hmul : A *ᵥ (A.pinv *ᵥ b.ofLp) = b.ofLp :=
    (Matrix.isMoorePenroseInverse_pinv A).isInnerInverse.exists_mulVec_eq_iff.mp hex
  ext i; simpa [Matrix.toLpLin_apply] using congrFun hmul i

/-! ### 2. Scalar Dual Characterization and Closed-Form Dual Solution (Lemma C.1) -/

private def dualPart {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    EuclideanSpace ℝ (Fin n) := if β ≤ ‖u‖ then (β / ‖u‖) • u else u
private lemma dualPart_eq_smul {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    dualPart u β = (if β ≤ ‖u‖ then β / ‖u‖ else 1) • u := by
  dsimp only [dualPart]; split_ifs <;> simp
private lemma dualPart_coeff_nonneg {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ if β ≤ ‖u‖ then β / ‖u‖ else 1 := by
  split_ifs; exacts [div_nonneg hβ (norm_nonneg u), zero_le_one]
private lemma norm_dualPart_le {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    ‖dualPart u β‖ ≤ β := by
  dsimp only [dualPart]; split_ifs with h
  · by_cases hu : u = 0; · simp [hu, hβ]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hβ (norm_nonneg u)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
  · exact (lt_of_not_ge h).le
private lemma norm_dualPart_sub_sq_le {n : ℕ} {u w : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hw : ‖w‖ ≤ β) : ‖dualPart u β - u‖ ^ 2 ≤ ‖w - u‖ ^ 2 := by
  dsimp only [dualPart]; split_ifs with h
  · by_cases hu : u = 0; · simp [hu]
    · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hnd : ‖(β / ‖u‖) • u - u‖ = ‖u‖ - β := by
        rw [show (β / ‖u‖) • u - u = (β / ‖u‖ - 1) • u by rw [sub_smul, one_smul], norm_smul,
          Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((div_le_one hnorm).mpr h))]
        field_simp [hnorm.ne']; ring
      rw [hnd]; refine pow_le_pow_left₀ (sub_nonneg.mpr h) ?_ 2
      linarith [norm_sub_norm_le u w, show ‖u - w‖ = ‖w - u‖ from norm_sub_rev u w]
  · simp
private lemma reluVec_reluVec {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    reluVec (reluVec z) = reluVec z := by
  ext i; rw [reluVec_ofLp_apply, reluVec_ofLp_apply, relu_eq_self_of_nonneg (relu_nonneg _)]
private lemma reluVec_smul_sub_smul_neg {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (y : EuclideanSpace ℝ (Fin n)) :
    reluVec (c₁ • reluVec y - c₂ • reluVec (-y)) = c₁ • reluVec y := by
  ext i; simp only [reluVec_ofLp_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
    smul_eq_mul]
  rcases le_total 0 (y.ofLp i) with hy | hy
  · rw [relu_eq_zero_of_nonpos (neg_nonpos.mpr hy), mul_zero, sub_zero,
      relu_eq_self_of_nonneg (mul_nonneg hc₁ (relu_nonneg _))]
  · rw [relu_eq_zero_of_nonpos hy, mul_zero, zero_sub,
      relu_eq_zero_of_nonpos (neg_nonpos.mpr (mul_nonneg hc₂ (relu_nonneg _)))]
private lemma reluVec_neg_smul_sub_smul_neg {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (y : EuclideanSpace ℝ (Fin n)) :
    reluVec (-(c₁ • reluVec y - c₂ • reluVec (-y))) = c₂ • reluVec (-y) := by
  rw [neg_sub]; simpa [neg_neg] using reluVec_smul_sub_smul_neg hc₂ hc₁ (-y)
private lemma inner_reluVec_self {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, reluVec v⟫_ℝ = ‖reluVec v‖ ^ 2 := by
  nth_rw 1 [← reluVec_sub_reluVec_neg v]
  rw [inner_sub_left, real_inner_comm (reluVec v) (reluVec (-v)), inner_reluVec_reluVec_neg,
    sub_zero, real_inner_self_eq_norm_sq]
private lemma inner_reluVec_neg_left {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, reluVec (-v)⟫_ℝ = -‖reluVec (-v)‖ ^ 2 := by
  nth_rw 1 [← neg_neg v]; rw [inner_neg_left, inner_reluVec_self (-v)]
private lemma inner_reluVec_nonneg {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪reluVec a, reluVec b⟫_ℝ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (reluVec_nonneg b i) (reluVec_nonneg a i)

/-- Closed-form optimal scalar dual variable `v*` of Lemma C.1 (`lemma:twolayer_dual`). -/
def closedFormScalarDualVec {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (if β ≤ ‖reluVec y‖ then (β / ‖reluVec y‖) • reluVec y else reluVec y) -
    (if β ≤ ‖reluVec (-y)‖ then (β / ‖reluVec (-y)‖) • reluVec (-y) else reluVec (-y))
lemma closedFormScalarDualVec_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    closedFormScalarDualVec y β =
      (if β ≤ ‖reluVec y‖ then (β / ‖reluVec y‖) • reluVec y else reluVec y) -
        (if β ≤ ‖reluVec (-y)‖ then (β / ‖reluVec (-y)‖) • reluVec (-y) else reluVec (-y)) := by
  rfl
private lemma closedFormScalarDualVec_eq_dualPart {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    closedFormScalarDualVec y β = dualPart (reluVec y) β - dualPart (reluVec (-y)) β := by
  rw [closedFormScalarDualVec_def]; rfl

/-- Exact 4-case piecewise characterization of `closedFormScalarDualVec` matching
`iclr2022_conference.tex:1180-1188`. -/
theorem closedFormScalarDualVec_eq_cases {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    closedFormScalarDualVec y β =
      if β ≤ ‖reluVec y‖ then
        if β ≤ ‖reluVec (-y)‖ then
          (β / ‖reluVec y‖) • reluVec y - (β / ‖reluVec (-y)‖) • reluVec (-y)
        else (β / ‖reluVec y‖) • reluVec y - reluVec (-y)
      else if β ≤ ‖reluVec (-y)‖ then reluVec y - (β / ‖reluVec (-y)‖) • reluVec (-y)
        else y := by
  rw [closedFormScalarDualVec_def]; split_ifs <;> simp [reluVec_sub_reluVec_neg]

private lemma isDeepScalarDualFeasible_of_max_relu_le {n d mPrev : ℕ} (hn : 0 < n)
    (ms : List ℕ) (X : Matrix (Fin n) (Fin d) ℝ) {β : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : max ‖reluVec v‖ ‖reluVec (-v)‖ ≤ β) :
    IsDeepScalarDualFeasible (mPrev := mPrev) ms X β v := by
  rw [isDeepScalarDualFeasible_def]; intro P w γ α hunit
  set z := batchNormVec ((P.eval X).toEuclideanLin w) γ α
  have h1 := abs_inner_reluVec_le v z
  have h2 := (norm_reluVec_le z).trans (norm_batchNormVec_le_one hn _ hunit)
  have hmax : 0 ≤ max ‖reluVec v‖ ‖reluVec (-v)‖ := le_max_of_le_left (norm_nonneg _)
  linarith [mul_le_mul_of_nonneg_left h2 hmax]
private lemma norm_le_of_dualFeasible_unit {n d mPrev : ℕ} (hn : 0 < n) (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hRank : ∃ P₀ : PrefixBNStack d ms mPrev, (P₀.eval X).rank = n)
    {v u : EuclideanSpace ℝ (Fin n)} (hv : IsDeepScalarDualFeasible (mPrev := mPrev) ms X β v)
    (hru : reluVec u = u) (habs : |⟪v, u⟫_ℝ| = ‖u‖ ^ 2) : ‖u‖ ≤ β := by
  by_cases hu : u = 0; · simp [hu, hβ]
  · obtain ⟨P₀, hP₀⟩ := hRank
    have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hfeas := (isDeepScalarDualFeasible_def ms X β v).mp hv P₀
      ((P₀.eval X).pinv.toEuclideanLin u) (closedFormBNParams u).1 (closedFormBNParams u).2
      (closedFormBNParams_sq_add_sq hn u)
    rw [toEuclideanLin_pinv_cancel hP₀ u, batchNormVec_closedFormBNParams hn hu,
      reluVec_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), hru, inner_smul_right, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), habs] at hfeas
    rwa [show ‖u‖⁻¹ * ‖u‖ ^ 2 = ‖u‖ by field_simp [hnorm]] at hfeas

/-- Under `0 < n`, `0 ≤ β`, and existence of a full row-rank prefix activation `P₀.eval X`,
deep scalar dual feasibility reduces to `max ‖(v)_+‖ ‖(-v)_+‖ ≤ β`. -/
theorem isDeepScalarDualFeasible_iff_max_relu_le {n d mPrev : ℕ} (hn : 0 < n)
    (ms : List ℕ) (X : Matrix (Fin n) (Fin d) ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hRank : ∃ P₀ : PrefixBNStack d ms mPrev, (P₀.eval X).rank = n)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsDeepScalarDualFeasible (mPrev := mPrev) ms X β v ↔
      max ‖reluVec v‖ ‖reluVec (-v)‖ ≤ β :=
  ⟨fun hv ↦ max_le
    (norm_le_of_dualFeasible_unit hn ms X hβ hRank hv (reluVec_reluVec v)
      (by rw [inner_reluVec_self, abs_of_nonneg (sq_nonneg _)]))
    (norm_le_of_dualFeasible_unit hn ms X hβ hRank hv (reluVec_reluVec (-v))
      (by rw [inner_reluVec_neg_left, abs_neg, abs_of_nonneg (sq_nonneg _)])),
   fun hv ↦ isDeepScalarDualFeasible_of_max_relu_le hn ms X hv⟩

/-- Two-layer specialization (`ms = []`) of `isDeepScalarDualFeasible_iff_max_relu_le`. -/
theorem isTwoLayerScalarDualFeasible_iff_max_relu_le {n d : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) {β : ℝ} (hβ : 0 ≤ β) (hRank : X.rank = n)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsTwoLayerScalarDualFeasible X β v ↔ max ‖reluVec v‖ ‖reluVec (-v)‖ ≤ β := by
  rw [← isDeepScalarDualFeasible_nil_iff]
  exact isDeepScalarDualFeasible_iff_max_relu_le hn [] X hβ
    ⟨.nil, by rw [PrefixBNStack.eval_nil]; exact hRank⟩ v

/-- `closedFormScalarDualVec y β` satisfies `IsDeepScalarDualFeasible ms X β` for `0 < n` and
`0 ≤ β`. -/
theorem isDeepScalarDualFeasible_closedFormScalarDualVec {n d mPrev : ℕ} (hn : 0 < n)
    (ms : List ℕ) (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    {β : ℝ} (hβ : 0 ≤ β) :
    IsDeepScalarDualFeasible (mPrev := mPrev) ms X β (closedFormScalarDualVec y β) := by
  refine isDeepScalarDualFeasible_of_max_relu_le hn ms X ?_
  rw [closedFormScalarDualVec_eq_dualPart, dualPart_eq_smul, dualPart_eq_smul,
    reluVec_smul_sub_smul_neg (dualPart_coeff_nonneg _ hβ) (dualPart_coeff_nonneg _ hβ) y,
    reluVec_neg_smul_sub_smul_neg (dualPart_coeff_nonneg _ hβ) (dualPart_coeff_nonneg _ hβ) y,
    ← dualPart_eq_smul, ← dualPart_eq_smul]
  exact max_le (norm_dualPart_le (reluVec y) hβ) (norm_dualPart_le (reluVec (-y)) hβ)

/-- Pointwise dual optimality of `closedFormScalarDualVec y β` over all vectors satisfying
`max ‖(v)_+‖ ‖(-v)_+‖ ≤ β` (note `0 ≤ β` follows from `hv`). -/
theorem scalarDualObj_le_closedFormScalarDualVec {n : ℕ} (y v : EuclideanSpace ℝ (Fin n))
    {β : ℝ} (hv : max ‖reluVec v‖ ‖reluVec (-v)‖ ≤ β) :
    scalarDualObj y v ≤ scalarDualObj y (closedFormScalarDualVec y β) := by
  rw [scalarDualObj_def, scalarDualObj_def]
  have h1 : ‖v - y‖ ^ 2 ≥
      ‖reluVec v - reluVec y‖ ^ 2 + ‖reluVec (-v) - reluVec (-y)‖ ^ 2 := by
    have hdecomp : v - y = (reluVec v - reluVec y) - (reluVec (-v) - reluVec (-y)) := by
      nth_rw 1 [← reluVec_sub_reluVec_neg v, ← reluVec_sub_reluVec_neg y]; abel
    rw [hdecomp, norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_reluVec_reluVec_neg, zero_sub,
      show ⟪reluVec y, reluVec (-y)⟫_ℝ = 0 from inner_reluVec_reluVec_neg y, sub_zero]
    linarith [inner_reluVec_nonneg v (-y), inner_reluVec_nonneg y (-v)]
  have h2 : ‖closedFormScalarDualVec y β - y‖ ^ 2 =
      ‖dualPart (reluVec y) β - reluVec y‖ ^ 2 +
        ‖dualPart (reluVec (-y)) β - reluVec (-y)‖ ^ 2 := by
    rw [closedFormScalarDualVec_eq_dualPart]
    have hdecomp : dualPart (reluVec y) β - dualPart (reluVec (-y)) β - y =
        (dualPart (reluVec y) β - reluVec y) - (dualPart (reluVec (-y)) β - reluVec (-y)) := by
      nth_rw 3 [← reluVec_sub_reluVec_neg y]; abel
    have hs : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin n)), c • u - u = (c - 1) • u :=
      fun c u ↦ by rw [sub_smul, one_smul]
    rw [hdecomp, norm_sub_sq_real, dualPart_eq_smul, dualPart_eq_smul, hs, hs,
      inner_smul_left, inner_smul_right, inner_reluVec_reluVec_neg]; ring
  linarith [norm_dualPart_sub_sq_le (u := reluVec y) ((le_max_left _ _).trans hv),
    norm_dualPart_sub_sq_le (u := reluVec (-y)) ((le_max_right _ _).trans hv)]

/-- Deep scalar dual optimal value `d_L^*` equals `scalarDualObj y (closedFormScalarDualVec y β)`
under full row rank of some prefix activation `P₀.eval X` (Lemma C.1). -/
theorem deepScalarDualVal_eq_closedForm {n d mPrev : ℕ} (hn : 0 < n) (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (hRank : ∃ P₀ : PrefixBNStack d ms mPrev, (P₀.eval X).rank = n) :
    deepScalarDualVal (mPrev := mPrev) ms X y β =
      scalarDualObj y (closedFormScalarDualVec y β) := by
  rw [deepScalarDualVal_def]
  refine le_antisymm (csSup_le ⟨_, 0, isDeepScalarDualFeasible_zero ms X hβ, rfl⟩ ?_)
    (le_csSup ⟨(1 / 2 : ℝ) * ‖y‖ ^ 2,
        by rintro _ ⟨v, _, rfl⟩; exact scalarDualObj_le_half_norm_sq y v⟩
      ⟨closedFormScalarDualVec y β,
        isDeepScalarDualFeasible_closedFormScalarDualVec hn ms X y hβ, rfl⟩)
  rintro _ ⟨v, hv, rfl⟩
  exact scalarDualObj_le_closedFormScalarDualVec y v
    ((isDeepScalarDualFeasible_iff_max_relu_le hn ms X hβ hRank v).mp hv)

/-- Two-layer specialization (`ms = []`) of Lemma C.1 (`lemma:twolayer_dual`). -/
theorem twoLayerScalarDualVal_eq_closedForm {n d : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (hRank : X.rank = n) :
    deepScalarDualVal (mPrev := d) [] X y β = scalarDualObj y (closedFormScalarDualVec y β) :=
  deepScalarDualVal_eq_closedForm hn [] X y hβ ⟨.nil, by rw [PrefixBNStack.eval_nil]; exact hRank⟩

/-! ### 3. Closed-Form Weights and Strong Duality (Theorems 2.1 and 4.1) -/

/-- Closed-form last-two-layer parameters `(L*, w₂*)` of Theorems 2.1 and 4.1 for an activation
matrix `A ∈ ℝ^{n×mPrev}`, label vector `y ∈ ℝⁿ`, and regularization parameter `β`. -/
def closedFormScalarLastLayers {n mPrev : ℕ} (A : Matrix (Fin n) (Fin mPrev) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : HiddenBNLayer mPrev 2 × (Fin 2 → ℝ) :=
  let u : Fin 2 → EuclideanSpace ℝ (Fin n) := ![reluVec y, reluVec (-y)]
  (⟨matOfCols fun j ↦ A.pinv.toEuclideanLin (u j),
    fun j ↦ (closedFormBNParams (u j)).1, fun j ↦ (closedFormBNParams (u j)).2⟩,
   ![relu (‖reluVec y‖ - β), -relu (‖reluVec (-y)‖ - β)])
lemma closedFormScalarLastLayers_def {n mPrev : ℕ} (A : Matrix (Fin n) (Fin mPrev) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : closedFormScalarLastLayers A y β =
      (⟨matOfCols fun j : Fin 2 ↦ A.pinv.toEuclideanLin (![reluVec y, reluVec (-y)] j),
        fun j : Fin 2 ↦ (closedFormBNParams (![reluVec y, reluVec (-y)] j)).1,
        fun j : Fin 2 ↦ (closedFormBNParams (![reluVec y, reluVec (-y)] j)).2⟩,
       ![relu (‖reluVec y‖ - β), -relu (‖reluVec (-y)‖ - β)]) := by rfl
@[simp] lemma closedFormScalarLastLayers_colVec_W {n mPrev : ℕ} (A : Matrix (Fin n) (Fin mPrev) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (j : Fin 2) :
    colVec (closedFormScalarLastLayers A y β).1.W j =
      A.pinv.toEuclideanLin (![reluVec y, reluVec (-y)] j) := by
  rw [closedFormScalarLastLayers_def]; simp
@[simp] lemma closedFormScalarLastLayers_γ {n mPrev : ℕ} (A : Matrix (Fin n) (Fin mPrev) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (j : Fin 2) :
    (closedFormScalarLastLayers A y β).1.γ j =
      (closedFormBNParams (![reluVec y, reluVec (-y)] j)).1 := by
  rw [closedFormScalarLastLayers_def]
@[simp] lemma closedFormScalarLastLayers_α {n mPrev : ℕ} (A : Matrix (Fin n) (Fin mPrev) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (j : Fin 2) :
    (closedFormScalarLastLayers A y β).1.α j =
      (closedFormBNParams (![reluVec y, reluVec (-y)] j)).2 := by
  rw [closedFormScalarLastLayers_def]
@[simp] lemma closedFormScalarLastLayers_w₂ {n mPrev : ℕ} (A : Matrix (Fin n) (Fin mPrev) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (j : Fin 2) :
    (closedFormScalarLastLayers A y β).2 j =
      ![relu (‖reluVec y‖ - β), -relu (‖reluVec (-y)‖ - β)] j := by
  rw [closedFormScalarLastLayers_def]

/-- Closed-form deep scalar BN parameters embedding `closedFormScalarLastLayers` at `0, 1`
(via `Fin.castLE hm`) and setting inactive neurons `2 ≤ j` to `W = 0, γ = 1, α = 0, wOut = 0`. -/
def closedFormScalarDeepParams {n d mPrev mLast : ℕ} {ms : List ℕ}
    (P : PrefixBNStack d ms mPrev) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (hm : 2 ≤ mLast) :
    DeepScalarParams d ms mPrev mLast :=
  let p := closedFormScalarLastLayers (P.eval X) y β
  let i0 : Fin mLast := Fin.castLE hm 0; let i1 : Fin mLast := Fin.castLE hm 1
  ⟨P, ⟨matOfCols fun j ↦
      if j = i0 then colVec p.1.W 0 else if j = i1 then colVec p.1.W 1 else 0,
    fun j ↦ if j = i0 then p.1.γ 0 else if j = i1 then p.1.γ 1 else 1,
    fun j ↦ if j = i0 then p.1.α 0 else if j = i1 then p.1.α 1 else 0⟩,
    fun j ↦ if j = i0 then p.2 0 else if j = i1 then p.2 1 else 0⟩
lemma closedFormScalarDeepParams_def {n d mPrev mLast : ℕ} {ms : List ℕ}
    (P : PrefixBNStack d ms mPrev) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (hm : 2 ≤ mLast) :
    closedFormScalarDeepParams P X y β hm =
      let p := closedFormScalarLastLayers (P.eval X) y β
      let i0 : Fin mLast := Fin.castLE hm 0; let i1 : Fin mLast := Fin.castLE hm 1
      ⟨P, ⟨matOfCols fun j ↦
          if j = i0 then colVec p.1.W 0 else if j = i1 then colVec p.1.W 1 else 0,
        fun j ↦ if j = i0 then p.1.γ 0 else if j = i1 then p.1.γ 1 else 1,
        fun j ↦ if j = i0 then p.1.α 0 else if j = i1 then p.1.α 1 else 0⟩,
        fun j ↦ if j = i0 then p.2 0 else if j = i1 then p.2 1 else 0⟩ := by rfl

private lemma castLE_zero_ne_one {mLast : ℕ} (hm : 2 ≤ mLast) :
    Fin.castLE hm (0 : Fin 2) ≠ Fin.castLE hm (1 : Fin 2) := by
  intro h; have hv := congrArg Fin.val h; simp at hv
private lemma closedFormScalarDeepParams_wOut_inactive {n d mPrev mLast : ℕ} {ms : List ℕ}
    (P : PrefixBNStack d ms mPrev) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (hm : 2 ≤ mLast) {j : Fin mLast}
    (hj0 : j ≠ Fin.castLE hm 0) (hj1 : j ≠ Fin.castLE hm 1) :
    (closedFormScalarDeepParams P X y β hm).wOut j = 0 := by
  rw [closedFormScalarDeepParams_def]; dsimp only; split_ifs <;> simp_all
private lemma closedFormScalarDeepParams_castLE {n d mPrev mLast : ℕ} {ms : List ℕ}
    (P : PrefixBNStack d ms mPrev) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (hm : 2 ≤ mLast) (k : Fin 2) :
    colVec (closedFormScalarDeepParams P X y β hm).lastHidden.W (Fin.castLE hm k) =
        (P.eval X).pinv.toEuclideanLin (![reluVec y, reluVec (-y)] k) ∧
      (closedFormScalarDeepParams P X y β hm).lastHidden.γ (Fin.castLE hm k) =
        (closedFormBNParams (![reluVec y, reluVec (-y)] k)).1 ∧
      (closedFormScalarDeepParams P X y β hm).lastHidden.α (Fin.castLE hm k) =
        (closedFormBNParams (![reluVec y, reluVec (-y)] k)).2 ∧
      (closedFormScalarDeepParams P X y β hm).wOut (Fin.castLE hm k) =
        ![relu (‖reluVec y‖ - β), -relu (‖reluVec (-y)‖ - β)] k := by
  fin_cases k <;> simp [closedFormScalarDeepParams_def, Fin.ext_iff]

/-- `closedFormScalarDeepParams` always satisfies the unit-circle BN constraint `IsUnitBN` when
`0 < n`. -/
theorem closedFormScalarDeepParams_isUnitBN {n d mPrev mLast : ℕ} {ms : List ℕ}
    (hn : 0 < n) (P : PrefixBNStack d ms mPrev) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (hm : 2 ≤ mLast) :
    (closedFormScalarDeepParams P X y β hm).lastHidden.IsUnitBN := by
  rw [HiddenBNLayer.isUnitBN_iff]; intro j
  rw [closedFormScalarDeepParams_def]; dsimp only
  split_ifs <;> simp [closedFormBNParams_sq_add_sq hn]

private lemma closedForm_neuron_forward {n mPrev : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin mPrev) ℝ} (hA : A.rank = n)
    {u : EuclideanSpace ℝ (Fin n)} (hu_nn : ∀ i : Fin n, 0 ≤ u.ofLp i) {β : ℝ} (hβ : 0 ≤ β) :
    relu (‖u‖ - β) • reluVec (batchNormVec (A.toEuclideanLin (A.pinv.toEuclideanLin u))
      (closedFormBNParams u).1 (closedFormBNParams u).2) = u - dualPart u β := by
  dsimp only [dualPart]; split_ifs with hle
  · by_cases hu0 : u = 0
    · simp [hu0, le_antisymm (by simpa [hu0] using hle) hβ, relu_zero]
    · have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
      have hru : reluVec u = u := by
        ext i; rw [reluVec_ofLp_apply, relu_eq_self_of_nonneg (hu_nn i)]
      rw [toEuclideanLin_pinv_cancel hA u, batchNormVec_closedFormBNParams hn hu0,
        reluVec_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), hru,
        relu_eq_self_of_nonneg (sub_nonneg.mpr hle), smul_smul,
        show (‖u‖ - β) * ‖u‖⁻¹ = 1 - β / ‖u‖ by field_simp [hnorm], sub_smul, one_smul]
  · rw [relu_eq_zero_of_nonpos (sub_neg.mpr (lt_of_not_ge hle)).le, zero_smul, sub_self]

/-- Exact forward prediction of `closedFormScalarDeepParams P₀ X y β hm` under full row rank
`(P₀.eval X).rank = n`: `f_{θ*, L}(X) = y - closedFormScalarDualVec y β`. -/
theorem closedFormScalarDeepParams_forward {n d mPrev mLast : ℕ} {ms : List ℕ}
    (hn : 0 < n) (P₀ : PrefixBNStack d ms mPrev) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) (hm : 2 ≤ mLast)
    (hRank : (P₀.eval X).rank = n) :
    (closedFormScalarDeepParams P₀ X y β hm).forward X = y - closedFormScalarDualVec y β := by
  rw [DeepScalarParams.forward_def]; set θStar := closedFormScalarDeepParams P₀ X y β hm
  set i0 : Fin mLast := Fin.castLE hm 0; set i1 : Fin mLast := Fin.castLE hm 1
  rw [Fintype.sum_eq_add i0 i1 (castLE_zero_ne_one hm) fun j ⟨h0, h1⟩ ↦ by
    rw [closedFormScalarDeepParams_wOut_inactive P₀ X y β hm h0 h1, zero_smul]]
  obtain ⟨hW0, hγ0, hα0, hw0⟩ := closedFormScalarDeepParams_castLE P₀ X y β hm 0
  obtain ⟨hW1, hγ1, hα1, hw1⟩ := closedFormScalarDeepParams_castLE P₀ X y β hm 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *
  have hpref : θStar.prefixLayers = P₀ := rfl
  rw [colVec_hiddenBNLayer_forward, colVec_hiddenBNLayer_forward, hpref, hw0, hw1, hW0, hW1,
    hγ0, hγ1, hα0, hα1, neg_smul, closedForm_neuron_forward hn hRank (reluVec_nonneg y) hβ,
    closedForm_neuron_forward hn hRank (reluVec_nonneg (-y)) hβ,
    closedFormScalarDualVec_eq_dualPart]
  conv_rhs => lhs; rw [← reluVec_sub_reluVec_neg y]
  abel

private lemma beta_mul_relu_norm_sub {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) {β : ℝ}
    (hβ : 0 ≤ β) : β * relu (‖u‖ - β) = ⟪u, dualPart u β⟫_ℝ - ‖dualPart u β‖ ^ 2 := by
  dsimp only [dualPart]; split_ifs with h
  · by_cases hu : u = 0
    · simp [hu, le_antisymm (by simpa [hu] using h) hβ]
    · have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      rw [relu_eq_self_of_nonneg (sub_nonneg.mpr h), inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hβ (norm_nonneg u)), mul_pow]
      field_simp [hnorm]
  · rw [relu_eq_zero_of_nonpos (sub_neg.mpr (lt_of_not_ge h)).le, mul_zero,
      real_inner_self_eq_norm_sq, sub_self]

/-- Exact objective identity `deepScalarScaledObj X y β θ* = scalarDualObj y v*`. -/
theorem deepScalarScaledObj_closedFormScalarDeepParams {n d mPrev mLast : ℕ} {ms : List ℕ}
    (hn : 0 < n) (P₀ : PrefixBNStack d ms mPrev) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) (hm : 2 ≤ mLast)
    (hRank : (P₀.eval X).rank = n) :
    deepScalarScaledObj X y β (closedFormScalarDeepParams P₀ X y β hm) =
      scalarDualObj y (closedFormScalarDualVec y β) := by
  set θStar := closedFormScalarDeepParams P₀ X y β hm
  set vStar := closedFormScalarDualVec y β
  set p₁ := dualPart (reluVec y) β; set p₂ := dualPart (reluVec (-y)) β
  set i0 : Fin mLast := Fin.castLE hm 0; set i1 : Fin mLast := Fin.castLE hm 1
  obtain ⟨_, _, _, hw0⟩ := closedFormScalarDeepParams_castLE P₀ X y β hm 0
  obtain ⟨_, _, _, hw1⟩ := closedFormScalarDeepParams_castLE P₀ X y β hm 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hw0 hw1
  have hsum : (∑ j : Fin mLast, |θStar.wOut j|) =
      relu (‖reluVec y‖ - β) + relu (‖reluVec (-y)‖ - β) := by
    rw [Fintype.sum_eq_add i0 i1 (castLE_zero_ne_one hm) fun j ⟨h0, h1⟩ ↦ by
        rw [closedFormScalarDeepParams_wOut_inactive P₀ X y β hm h0 h1, abs_zero],
      hw0, hw1, abs_neg, abs_of_nonneg (relu_nonneg _), abs_of_nonneg (relu_nonneg _)]
  have horth_p : ⟪p₁, p₂⟫_ℝ = 0 := by
    simp only [p₁, p₂, dualPart_eq_smul, inner_smul_left, inner_smul_right,
      inner_reluVec_reluVec_neg, mul_zero]
  have horth_12 : ⟪reluVec y, p₂⟫_ℝ = 0 := by
    simp only [p₂, dualPart_eq_smul, inner_smul_right, inner_reluVec_reluVec_neg, mul_zero]
  have horth_21 : ⟪reluVec (-y), p₁⟫_ℝ = 0 := by
    simp only [p₁, dualPart_eq_smul, inner_smul_right,
      real_inner_comm (reluVec y) (reluVec (-y)), inner_reluVec_reluVec_neg, mul_zero]
  have hv_norm : ‖vStar‖ ^ 2 = ‖p₁‖ ^ 2 + ‖p₂‖ ^ 2 := by
    rw [show vStar = p₁ - p₂ from closedFormScalarDualVec_eq_dualPart y β, norm_sub_sq_real,
      horth_p, mul_zero, sub_zero]
  have hy_inner : ⟪y, vStar⟫_ℝ = ⟪reluVec y, p₁⟫_ℝ + ⟪reluVec (-y), p₂⟫_ℝ := by
    rw [show vStar = p₁ - p₂ from closedFormScalarDualVec_eq_dualPart y β]
    nth_rw 1 [← reluVec_sub_reluVec_neg y]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, horth_12, horth_21]; ring
  rw [deepScalarScaledObj_def, scalarDualObj_def,
    closedFormScalarDeepParams_forward hn P₀ X y hβ hm hRank, hsum, mul_add,
    beta_mul_relu_norm_sub (reluVec y) hβ, beta_mul_relu_norm_sub (reluVec (-y)) hβ,
    show (y - vStar) - y = -vStar by abel, show vStar - y = -(y - vStar) by abel, norm_neg,
    norm_neg, norm_sub_sq_real]
  linarith [hv_norm, hy_inner]

/-- **Theorem 4.1 (`theo:deep_closedform`)**: Under `0 < n`, `0 ≤ β`, `2 ≤ mLast`, and
`(P₀.eval X).rank = n`, `θ* = closedFormScalarDeepParams P₀ X y β hm` is unit-BN optimal and
achieves strong duality `p_L^* = d_L^*`. -/
theorem deepScalar_closedForm_optimality {n d mPrev mLast : ℕ} (hn : 0 < n)
    (ms : List ℕ) (P₀ : PrefixBNStack d ms mPrev) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) (hm : 2 ≤ mLast)
    (hRank : (P₀.eval X).rank = n) :
    let θStar := closedFormScalarDeepParams P₀ X y β hm
    θStar.lastHidden.IsUnitBN ∧
      deepScalarScaledObj X y β θStar = scalarDualObj y (closedFormScalarDualVec y β) ∧
      deepScalarScaledObj X y β θStar =
        deepScalarScaledVal (mPrev := mPrev) (mLast := mLast) ms X y β ∧
      deepScalarScaledVal (mPrev := mPrev) (mLast := mLast) ms X y β =
        deepScalarPrimalVal (mPrev := mPrev) (mLast := mLast) ms X y β ∧
      deepScalarPrimalVal (mPrev := mPrev) (mLast := mLast) ms X y β =
        deepScalarDualVal (mPrev := mPrev) ms X y β ∧
      (∀ θ : DeepScalarParams d ms mPrev mLast, θ.lastHidden.IsUnitBN →
        deepScalarScaledObj X y β θStar ≤ deepScalarScaledObj X y β θ) := by
  dsimp only; set θStar := closedFormScalarDeepParams P₀ X y β hm
  have hUnit := closedFormScalarDeepParams_isUnitBN hn P₀ X y β hm
  have hObj := deepScalarScaledObj_closedFormScalarDeepParams hn P₀ X y hβ hm hRank
  have hDualFeas := isDeepScalarDualFeasible_closedFormScalarDualVec (mPrev := mPrev) hn ms X y hβ
  have hScaled_le : deepScalarScaledVal (mPrev := mPrev) (mLast := mLast) ms X y β ≤
      deepScalarScaledObj X y β θStar := by
    rw [deepScalarScaledVal_def]
    exact csInf_le ⟨0, by rintro _ ⟨θ, _, rfl⟩; rw [deepScalarScaledObj_def]; positivity⟩
      ⟨θStar, hUnit, rfl⟩
  have hDual_eq := deepScalarDualVal_eq_closedForm hn ms X y hβ ⟨P₀, hRank⟩
  have : Nonempty (PrefixBNStack d ms mPrev) := ⟨P₀⟩
  have hWeak := deepScalarDualVal_le_scaledVal (mPrev := mPrev) (mLast := mLast) ms X y hβ
  have hEq1 : deepScalarScaledObj X y β θStar =
      deepScalarScaledVal (mPrev := mPrev) (mLast := mLast) ms X y β :=
    le_antisymm (by linarith) hScaled_le
  have hEq2 := (deepScalar_scaling_equivalence (mPrev := mPrev) (mLast := mLast)
    ms X y hβ).symm
  exact ⟨hUnit, hObj, hEq1, hEq2, by linarith,
    fun θ hθ ↦ hObj.trans_le (scalarDualObj_le_deepScalarScaledObj X y hθ hDualFeas)⟩

/-- **Theorem 2.1 (`theo:twolayer_closedform`)**: Two-layer specialization (`ms = []`). -/
theorem twoLayerScalar_closedForm_optimality {n d m₁ : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (hm : 2 ≤ m₁) (hRank : X.rank = n) :
    let θStar := closedFormScalarDeepParams (.nil : PrefixBNStack d [] d) X y β hm
    θStar.lastHidden.IsUnitBN ∧
      deepScalarScaledObj X y β θStar = scalarDualObj y (closedFormScalarDualVec y β) ∧
      deepScalarScaledObj X y β θStar =
        deepScalarScaledVal (mPrev := d) (mLast := m₁) [] X y β ∧
      deepScalarScaledVal (mPrev := d) (mLast := m₁) [] X y β =
        deepScalarPrimalVal (mPrev := d) (mLast := m₁) [] X y β ∧
      deepScalarPrimalVal (mPrev := d) (mLast := m₁) [] X y β =
        deepScalarDualVal (mPrev := d) [] X y β ∧
      (∀ θ : TwoLayerScalarParams d m₁, θ.lastHidden.IsUnitBN →
        deepScalarScaledObj X y β θStar ≤ deepScalarScaledObj X y β θ) :=
  deepScalar_closedForm_optimality hn [] .nil X y hβ hm <| by
    rw [PrefixBNStack.eval_nil]; exact hRank

/-- Strong duality corollary (`p_L^* = d_L^*`) assuming a full row-rank prefix stack `P₀`. -/
theorem deepScalar_strong_duality {n d mPrev mLast : ℕ} (hn : 0 < n) (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (hm : 2 ≤ mLast) (hRank : ∃ P₀ : PrefixBNStack d ms mPrev, (P₀.eval X).rank = n) :
    deepScalarPrimalVal (mPrev := mPrev) (mLast := mLast) ms X y β =
        deepScalarScaledVal (mPrev := mPrev) (mLast := mLast) ms X y β ∧
      deepScalarScaledVal (mPrev := mPrev) (mLast := mLast) ms X y β =
        deepScalarDualVal (mPrev := mPrev) ms X y β := by
  obtain ⟨P₀, hP₀⟩ := hRank
  obtain ⟨_, _, _, h2, h3, _⟩ := deepScalar_closedForm_optimality hn ms P₀ X y hβ hm hP₀
  exact ⟨h2.symm, h2.trans h3⟩

/-- When `reluVec y ≠ 0`, `closedFormBNParams (reluVec y)` agrees literally with the displayed
ratio formula `(‖centerVec (reluVec y)‖ / ‖reluVec y‖, ⟪reluVec y, unitOnesVec n⟫ / ‖reluVec y‖)`
of Theorems 2.1 and 4.1 (`iclr2022_conference.tex:455, 596`). -/
theorem closedFormBNParams_reluVec_of_ne_zero {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : reluVec y ≠ 0) :
    closedFormBNParams (reluVec y) =
      (‖centerVec (reluVec y)‖ / ‖reluVec y‖, ⟪reluVec y, unitOnesVec n⟫_ℝ / ‖reluVec y‖) :=
  closedFormBNParams_of_ne_zero hy

/-- Explicit neuron-by-neuron match of the closed-form BN parameters `(γ*, α*)` in
`closedFormScalarDeepParams` with Theorems 2.1 and 4.1 whenever `reluVec y ≠ 0` and
`reluVec (-y) ≠ 0`. -/
theorem closedFormScalarDeepParams_bn_of_ne_zero {n d mPrev mLast : ℕ} {ms : List ℕ}
    (P : PrefixBNStack d ms mPrev) (X : Matrix (Fin n) (Fin d) ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (β : ℝ) (hm : 2 ≤ mLast)
    (hyPos : reluVec y ≠ 0) (hyNeg : reluVec (-y) ≠ 0) :
    let θStar := closedFormScalarDeepParams P X y β hm
    (θStar.lastHidden.γ (Fin.castLE hm 0), θStar.lastHidden.α (Fin.castLE hm 0)) =
        (‖centerVec (reluVec y)‖ / ‖reluVec y‖, ⟪reluVec y, unitOnesVec n⟫_ℝ / ‖reluVec y‖) ∧
      (θStar.lastHidden.γ (Fin.castLE hm 1), θStar.lastHidden.α (Fin.castLE hm 1)) =
        (‖centerVec (reluVec (-y))‖ / ‖reluVec (-y)‖,
          ⟪reluVec (-y), unitOnesVec n⟫_ℝ / ‖reluVec (-y)‖) := by
  dsimp only
  obtain ⟨_, hγ0, hα0, _⟩ := closedFormScalarDeepParams_castLE P X y β hm 0
  obtain ⟨_, hγ1, hα1, _⟩ := closedFormScalarDeepParams_castLE P X y β hm 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hγ0 hα0 hγ1 hα1
  rw [hγ0, hα0, hγ1, hα1]
  exact ⟨by simpa using closedFormBNParams_reluVec_of_ne_zero hyPos,
    by simpa using closedFormBNParams_reluVec_of_ne_zero hyNeg⟩

end Papers.arxiv_2103_01499
