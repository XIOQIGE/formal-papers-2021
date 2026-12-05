module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyue Zhang, Bingjie Li, "Exterior Point
   Method for Completely Positive Factorization", arXiv:2102.08048 (v1),
   https://arxiv.org/abs/2102.08048. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2102_08048.Defs
public import Papers.arxiv_2102_08048.FactorizationModel
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Smoothness, First-Order Stationarity, and Column-Block Properties

Formalization of Section 2.2 (`lines 283–361`) and Appendix B local splitting (`lines 1590–1612`)
of Zhenyue Zhang and Bingjie Li, *Exterior Point Method for Completely Positive Factorization*
(`arXiv:2102.08048v1`), under standard Lean axioms. Second-order optimality conditions (Theorem 1
and the rest of Appendix B) are formalized in `Papers.«arxiv-2102.08048».SecondOrderOptimality`.

- **Smoothness & local polynomiality**: `hasDerivAt_min_zero_sq`, `contDiff_min_zero_sq`,
  `frobeniusInnerCLM`, `hasFDerivAt_norm_negPart_mul_sq`,
  `hasFDerivAt_norm_mul_transpose_sub_one_sq`, `contDiff_norm_mul_transpose_sub_one_sq`,
  `hasFDerivAt_epmObj`, `contDiff_epmObj`, `polyPieceObj_add_sub_eq`,
  `hasFDerivAt_polyPieceObj`, `contDiff_polyPieceObj`, `signPreservingSet`,
  `negPart_mul_add_eq_on_signPreservingSet`, `norm_negPart_mul_add_sq_on_signPreservingSet`,
  `epmObj_add_eq_on_signPreservingSet`, `epmGrad_add_eq_on_signPreservingSet`,
  `epmObj_eventuallyEq_polyPieceObj`, `contDiffAt_epmObj_of_forall_mul_ne_zero`.
- **First-order & column blocks**: `isStationaryPoint_of_isLocalMin`,
  `IsStationaryPoint.lam_mul_norm_negPart_sq_eq_trace`,
  `IsStationaryPoint.lam_mul_norm_negPart_sq_eq_sum_singularValue`,
  `IsStationaryPoint.epmObj_eq_sum_one_sub_singularValue_pow_four`,
  `IsStationaryPoint.prop_stationary_point`, `IsStationaryPoint.sum_singularValue_gt_one_eq`,
  `IsStationaryPoint.smul_mul_transpose_mul_negPart`,
  `IsStationaryPoint.posPart_transpose_mul_negPart_eq`,
  `IsStationaryPoint.mul_transpose_sub_one_mul_left_of_fromCols`,
  `IsStationaryPoint.rank_le_card_singularValue_eq_one_of_fromCols`,
  `IsStationaryPoint.transpose_mul_negPart_eq_zero_of_fromCols`,
  `IsStationaryPoint.isEntrywiseNonneg_transpose_mul_of_fromCols`,
  `IsStationaryPoint.prop_fromCols`, `IsStationaryPoint.nonneg_row_of_pos_entry_fromCols`,
  `IsStationaryPoint.mem_nonnegImageSet_of_exists_pos_col`,
  `IsStationaryPoint.exists_zero_row_of_not_nonneg_fromCols`,
  `IsStationaryPoint.row_partition_of_fromCols`.

## Formalization notes

- **Appendix B coefficients (`\label{ff_T}`)**: Display (`\label{ff_T}`) omits `λ / 2` before
  `‖(W Δ)_- ⊙ T_0‖_F^2`; the exact splitting is proved in `epmObj_add_eq_on_signPreservingSet`.
-/

public section

namespace Papers.arxiv_2102_08048

open Asymptotics Filter Matrix Set Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix

/-! ### 1. Internal Frobenius Helpers and Smoothness / Local Polynomiality -/

section PrivateHelpers

private lemma min_zero_sq_rem (x h : ℝ) :
    0 ≤ min (x + h) 0 ^ 2 - min x 0 ^ 2 - 2 * min x 0 * h ∧
      min (x + h) 0 ^ 2 - min x 0 ^ 2 - 2 * min x 0 * h ≤ h ^ 2 := by
  rcases le_total x 0 with hx | hx <;> rcases le_total (x + h) 0 with hxh | hxh
  · rw [min_eq_left hx, min_eq_left hxh]
    have heq : (x + h) ^ 2 - x ^ 2 - 2 * x * h = h ^ 2 := by ring
    exact ⟨heq ▸ sq_nonneg h, heq.le⟩
  · rw [min_eq_left hx, min_eq_right hxh]; constructor <;> nlinarith [sq_nonneg (x + h)]
  · rw [min_eq_right hx, min_eq_left hxh]
    constructor <;> nlinarith [sq_nonneg (x + h), sq_nonneg x]
  · rw [min_eq_right hx, min_eq_right hxh]; constructor <;> nlinarith [sq_nonneg h]

private lemma abs_entry_le_norm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (i : m) (j : n) : |M i j| ≤ ‖M‖ :=
  (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <| by
    rw [sq_abs, frobenius_norm_sq_eq_sum_sq]
    exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (M i j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (M i' j'))
        (Finset.mem_univ i))

private lemma frob_inner_tr {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ⟪Aᵀ, Bᵀ⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.sum_comm]; rfl

private lemma frob_smul_left {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left c A B

private lemma frob_eq_trace {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frob_mul_tr_right {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m k ℝ) (C : Matrix n k ℝ) : ⟪A, B * Cᵀ⟫_ℝ = ⟪A * C, B⟫_ℝ := by
  rw [frob_eq_trace, frob_eq_trace, Matrix.transpose_mul, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (Aᵀ * B) Cᵀ, ← Matrix.mul_assoc]

private lemma frob_tr_mul_left {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℝ) (B : Matrix m n ℝ) (C : Matrix k n ℝ) : ⟪Aᵀ * B, C⟫_ℝ = ⟪B, A * C⟫_ℝ := by
  rw [frob_eq_trace, frob_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

private lemma frob_hadamard_right {m n : Type*} [Fintype m] [Fintype n] (A B T : Matrix m n ℝ) :
    ⟪A, B ⊙ T⟫_ℝ = ⟪A ⊙ T, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.hadamard_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isLittleO_sq {E : Type*} [SeminormedAddCommGroup E] (x₀ : E) (C : ℝ) (hC : 0 ≤ C)
    {g : E → ℝ} (hb : ∀ x : E, |g x| ≤ C * ‖x - x₀‖ ^ 2) :
    ∀ c : ℝ, 0 < c → ∀ᶠ x in nhds x₀, |g x| ≤ c * ‖x - x₀‖ := by
  intro c hc; by_cases hC0 : C = 0
  · filter_upwards with x
    have h0 : |g x| = 0 := le_antisymm (by simpa [hC0] using hb x) (abs_nonneg _)
    rw [h0]; positivity
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    filter_upwards [Metric.ball_mem_nhds x₀ (div_pos hc hCpos)] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hCx : C * ‖x - x₀‖ ≤ c := ((lt_div_iff₀' hCpos).mp hx).le
    exact (hb x).trans <| by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hCx (norm_nonneg _)

end PrivateHelpers

section SmoothnessAndDerivatives

/-- Scalar derivative of the squared nonpositive part $t \mapsto \min(t, 0)^2$. -/
theorem hasDerivAt_min_zero_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ min t 0 ^ 2) (2 * min x 0) x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  have hbnd : ∀ y : ℝ, |min y 0 ^ 2 - min x 0 ^ 2 - 2 * min x 0 * (y - x)| ≤ 1 * ‖y - x‖ ^ 2 :=
    fun y ↦ by
      have hb := min_zero_sq_rem x (y - x)
      rw [show min y 0 ^ 2 - min x 0 ^ 2 - 2 * min x 0 * (y - x) =
        min (x + (y - x)) 0 ^ 2 - min x 0 ^ 2 - 2 * min x 0 * (y - x) by simp,
        abs_of_nonneg hb.1, Real.norm_eq_abs, sq_abs, one_mul]; exact hb.2
  filter_upwards [isLittleO_sq x 1 zero_le_one hbnd c hc] with y hy
  simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using hy

/-- The scalar penalty $t \mapsto \min(t, 0)^2$ is $C^1$ on $\mathbb{R}$. -/
theorem contDiff_min_zero_sq : ContDiff ℝ 1 (fun t : ℝ ↦ min t 0 ^ 2) :=
  contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_min_zero_sq x).differentiableAt, by
    rw [show deriv (fun t : ℝ ↦ min t 0 ^ 2) = fun x : ℝ ↦ 2 * min x 0 from
      funext fun x ↦ (hasDerivAt_min_zero_sq x).deriv]
    exact continuous_const.mul (continuous_id.min continuous_const)⟩

/-- Frobenius inner-product continuous linear functional `H ↦ ⟪G, H⟫_ℝ` on `Matrix r rPlus ℝ`
with respect to `Matrix`'s default `Module` instance. -/
noncomputable def frobeniusInnerCLM {r rPlus : Type*} [Fintype r] [Fintype rPlus]
    (G : Matrix r rPlus ℝ) : Matrix r rPlus ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun H ↦ ⟪G, H⟫_ℝ, map_add' := fun H₁ H₂ ↦ inner_add_right G H₁ H₂,
      map_smul' := fun c H ↦ by
        rw [RingHom.id_apply, smul_eq_mul, real_inner_comm, frob_smul_left, real_inner_comm] }
    ‖G‖ (fun H ↦ norm_inner_le_norm G H)

theorem frobeniusInnerCLM_def {r rPlus : Type*} [Fintype r] [Fintype rPlus]
    (G : Matrix r rPlus ℝ) :
    (frobeniusInnerCLM G : Matrix r rPlus ℝ → ℝ) = fun H ↦ ⟪G, H⟫_ℝ := by rfl

@[simp, grind =]
theorem frobeniusInnerCLM_apply {r rPlus : Type*} [Fintype r] [Fintype rPlus]
    (G H : Matrix r rPlus ℝ) : frobeniusInnerCLM G H = ⟪G, H⟫_ℝ := by rfl

private noncomputable def entryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ (abs_entry_le_norm M i j).trans_eq (one_mul ‖M‖).symm)

private lemma entryCLM_apply {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n)
    (M : Matrix m n ℝ) : entryCLM i j M = M i j := rfl

private lemma continuous_entry {m n : Type*} (i : m) (j : n) :
    Continuous (fun M : Matrix m n ℝ ↦ M i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_id)

private lemma hasFDerivAt_of_frob_bound {r rPlus : Type*} [Fintype r] [Fintype rPlus]
    {f : Matrix r rPlus ℝ → ℝ} {G X : Matrix r rPlus ℝ}
    (hb : ∀ c : ℝ, 0 < c → ∀ᶠ Y in nhds X, |f Y - f X - ⟪G, Y - X⟫_ℝ| ≤ c * ‖Y - X‖) :
    HasFDerivAt f (frobeniusInnerCLM G) X := by
  let _inst1 : SeminormedAddCommGroup (Matrix r rPlus ℝ) := Matrix.frobeniusSeminormedAddCommGroup
  let _inst2 : NormedSpace ℝ (Matrix r rPlus ℝ) := Matrix.frobeniusNormedSpace
  rw [hasFDerivAt_iff_isLittleOTVS]
  refine isLittleOTVS_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [hb c hc] with Y hY
  simpa only [frobeniusInnerCLM_apply, Real.norm_eq_abs] using hY

/-- Fréchet derivative $\nabla \|(W X)_-\|_F^2 = 2 W^T (W X)_-$ in the Frobenius inner product. -/
theorem hasFDerivAt_norm_negPart_mul_sq {n r rPlus : Type*} [Fintype n] [Fintype r]
    [Fintype rPlus] (W : Matrix n r ℝ) (X : Matrix r rPlus ℝ) :
    HasFDerivAt (fun Y : Matrix r rPlus ℝ ↦ ‖negPart (W * Y)‖ ^ 2)
      (frobeniusInnerCLM ((2 : ℝ) • (Wᵀ * negPart (W * X)))) X := by
  refine hasFDerivAt_of_frob_bound ?_
  have hrem_eq : ∀ Y : Matrix r rPlus ℝ, ‖negPart (W * Y)‖ ^ 2 - ‖negPart (W * X)‖ ^ 2 -
      ⟪(2 : ℝ) • (Wᵀ * negPart (W * X)), Y - X⟫_ℝ = ∑ i : n, ∑ j : rPlus,
        (min ((W * X) i j + (W * (Y - X)) i j) 0 ^ 2 - min ((W * X) i j) 0 ^ 2 -
          2 * min ((W * X) i j) 0 * (W * (Y - X)) i j) := fun Y ↦ by
    have hlin : ⟪(2 : ℝ) • (Wᵀ * negPart (W * X)), Y - X⟫_ℝ =
        ∑ i : n, ∑ j : rPlus, 2 * min ((W * X) i j) 0 * (W * (Y - X)) i j := by
      rw [frob_smul_left, frob_tr_mul_left, Matrix.frobenius_real_inner_eq_sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).trans <|
        Finset.sum_congr rfl fun j _ ↦ by rw [negPart_apply]; ring
    rw [show W * Y = W * X + W * (Y - X) by rw [← Matrix.mul_add, add_sub_cancel], hlin,
      frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.add_apply]
  simp_rw [hrem_eq]; refine isLittleO_sq X (‖W‖ ^ 2) (sq_nonneg _) fun Y ↦ ?_
  have hnn : 0 ≤ ∑ i : n, ∑ j : rPlus, (min ((W * X) i j + (W * (Y - X)) i j) 0 ^ 2 -
      min ((W * X) i j) 0 ^ 2 - 2 * min ((W * X) i j) 0 * (W * (Y - X)) i j) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (min_zero_sq_rem _ _).1
  have hle : (∑ i : n, ∑ j : rPlus, (min ((W * X) i j + (W * (Y - X)) i j) 0 ^ 2 -
      min ((W * X) i j) 0 ^ 2 - 2 * min ((W * X) i j) 0 * (W * (Y - X)) i j)) ≤
      ‖W * (Y - X)‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ (min_zero_sq_rem _ _).2
  rw [abs_of_nonneg hnn]
  exact hle.trans ((pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul W _) 2).trans_eq
    (mul_pow _ _ 2))

private lemma norm_mul_tr_sub_one_add_sq {r rPlus : Type*} [Fintype r] [DecidableEq r]
    [Fintype rPlus] (X H : Matrix r rPlus ℝ) :
    ‖(X + H) * (X + H)ᵀ - 1‖ ^ 2 - ‖X * Xᵀ - 1‖ ^ 2 = 4 * ⟪(X * Xᵀ - 1) * X, H⟫_ℝ +
      2 * ⟪X * Xᵀ - 1, H * Hᵀ⟫_ℝ + ‖H * Xᵀ + X * Hᵀ + H * Hᵀ‖ ^ 2 := by
  have hexp : (X + H) * (X + H)ᵀ - 1 = (X * Xᵀ - 1) + (H * Xᵀ + X * Hᵀ + H * Hᵀ) := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  have h1 := frob_mul_tr_right (X * Xᵀ - 1) H X
  have h2 : ⟪X * Xᵀ - 1, X * Hᵀ⟫_ℝ = ⟪(X * Xᵀ - 1) * X, H⟫_ℝ := by
    rw [← frob_inner_tr, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]; exact h1
  rw [hexp, norm_add_sq_real (X * Xᵀ - 1) _, inner_add_right, inner_add_right, h1, h2]; ring

/-- Fréchet derivative $\nabla \|X X^T - I_r\|_F^2 = 4 (X X^T - I_r) X$. -/
theorem hasFDerivAt_norm_mul_transpose_sub_one_sq {r rPlus : Type*} [Fintype r] [DecidableEq r]
    [Fintype rPlus] (X : Matrix r rPlus ℝ) :
    HasFDerivAt (fun Y : Matrix r rPlus ℝ ↦ ‖Y * Yᵀ - 1‖ ^ 2)
      (frobeniusInnerCLM ((4 : ℝ) • ((X * Xᵀ - 1) * X))) X := by
  refine hasFDerivAt_of_frob_bound fun c hc ↦ ?_
  let M : ℝ := 2 * ‖X * Xᵀ - 1‖ + (2 * ‖X‖ + 1) ^ 2
  filter_upwards [Metric.ball_mem_nhds X (lt_min zero_lt_one
    (div_pos hc (show 0 < M + 1 by positivity)))] with Y hY
  rw [Metric.mem_ball, dist_eq_norm] at hY; let H : Matrix r rPlus ℝ := Y - X
  have hH1 : ‖H‖ ≤ 1 := (lt_min_iff.mp hY).1.le
  have hrem : ‖Y * Yᵀ - 1‖ ^ 2 - ‖X * Xᵀ - 1‖ ^ 2 - ⟪(4 : ℝ) • ((X * Xᵀ - 1) * X), H⟫_ℝ =
      2 * ⟪X * Xᵀ - 1, H * Hᵀ⟫_ℝ + ‖H * Xᵀ + X * Hᵀ + H * Hᵀ‖ ^ 2 := by
    have hq := norm_mul_tr_sub_one_add_sq X H
    rw [show X + H = Y from add_sub_cancel X Y] at hq; rw [frob_smul_left]; linarith
  have hHHt : ‖H * Hᵀ‖ ≤ ‖H‖ ^ 2 :=
    (Matrix.frobenius_norm_mul H Hᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose, sq])
  have hL : ‖H * Xᵀ + X * Hᵀ + H * Hᵀ‖ ≤ (2 * ‖X‖ + 1) * ‖H‖ := by
    have h1 := (Matrix.frobenius_norm_mul H Xᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])
    have h2 := (Matrix.frobenius_norm_mul X Hᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])
    have h3 : ‖H * Hᵀ‖ ≤ ‖H‖ := hHHt.trans (by nlinarith [norm_nonneg H])
    linarith [norm_add_le (H * Xᵀ + X * Hᵀ) (H * Hᵀ), norm_add_le (H * Xᵀ) (X * Hᵀ)]
  have hcs : |2 * ⟪X * Xᵀ - 1, H * Hᵀ⟫_ℝ| ≤ 2 * ‖X * Xᵀ - 1‖ * ‖H‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    nlinarith [abs_real_inner_le_norm (X * Xᵀ - 1) (H * Hᵀ), norm_nonneg (X * Xᵀ - 1)]
  have htot : |2 * ⟪X * Xᵀ - 1, H * Hᵀ⟫_ℝ + ‖H * Xᵀ + X * Hᵀ + H * Hᵀ‖ ^ 2| ≤ M * ‖H‖ ^ 2 := by
    have h2 : ‖H * Xᵀ + X * Hᵀ + H * Hᵀ‖ ^ 2 ≤ (2 * ‖X‖ + 1) ^ 2 * ‖H‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hL 2).trans_eq (mul_pow _ _ 2)
    have htri := abs_add_le (2 * ⟪X * Xᵀ - 1, H * Hᵀ⟫_ℝ) (‖H * Xᵀ + X * Hᵀ + H * Hᵀ‖ ^ 2)
    rw [abs_of_nonneg (sq_nonneg ‖H * Xᵀ + X * Hᵀ + H * Hᵀ‖)] at htri; dsimp [M]; linarith
  have hMc : M * ‖H‖ ≤ c :=
    (mul_le_mul_of_nonneg_right (by linarith : M ≤ M + 1) (norm_nonneg H)).trans
      ((mul_le_mul_of_nonneg_left (lt_min_iff.mp hY).2.le (by positivity)).trans_eq
        (mul_div_cancel₀ c (by positivity)))
  rw [hrem]
  exact htot.trans (by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hMc (norm_nonneg H))

/-- The quartic Stiefel penalty $X \mapsto \|X X^T - I_r\|_F^2$ is $C^\infty$ smooth. -/
theorem contDiff_norm_mul_transpose_sub_one_sq {r rPlus : Type*} [Fintype r] [DecidableEq r]
    [Fintype rPlus] : ContDiff ℝ (⊤ : ℕ∞) (fun X : Matrix r rPlus ℝ ↦ ‖X * Xᵀ - 1‖ ^ 2) := by
  have heq : (fun X : Matrix r rPlus ℝ ↦ ‖X * Xᵀ - 1‖ ^ 2) = fun X ↦ ∑ i : r, ∑ j : r,
      ((∑ k : rPlus, (entryCLM (m := r) (n := rPlus) i k X) *
        (entryCLM (m := r) (n := rPlus) j k X)) - (1 : Matrix r r ℝ) i j) ^ 2 := by
    ext X; rw [frobenius_norm_sq_eq_sum_sq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, entryCLM_apply]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ContDiff.pow ((ContDiff.sum fun k _ ↦
    (entryCLM (m := r) (n := rPlus) i k).contDiff.mul
      (entryCLM (m := r) (n := rPlus) j k).contDiff).sub contDiff_const) 2

/-- Fréchet derivative of `epmObj`: $\mathrm{D}f(X)[H] = \langle \nabla f(X), H\rangle_F$. -/
theorem hasFDerivAt_epmObj {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (X : Matrix r rPlus ℝ) :
    HasFDerivAt (epmObj W lam) (frobeniusInnerCLM (epmGrad W lam X)) X := by
  rw [show epmObj (rPlus := rPlus) W lam = fun Y ↦
      (1 / 4 : ℝ) * ‖Y * Yᵀ - 1‖ ^ 2 + (lam / 2) * ‖negPart (W * Y)‖ ^ 2 from
    funext (epmObj_def W lam)]
  refine (((hasFDerivAt_norm_mul_transpose_sub_one_sq X).const_mul (1 / 4 : ℝ)).add
    ((hasFDerivAt_norm_negPart_mul_sq W X).const_mul (lam / 2))).congr_fderiv
      (ContinuousLinearMap.ext fun H ↦ ?_)
  change (1 / 4 : ℝ) * ⟪(4 : ℝ) • ((X * Xᵀ - 1) * X), H⟫_ℝ +
      (lam / 2) * ⟪(2 : ℝ) • (Wᵀ * negPart (W * X)), H⟫_ℝ = ⟪epmGrad W lam X, H⟫_ℝ
  rw [epmGrad_def, inner_add_left, frob_smul_left, frob_smul_left, frob_smul_left]; ring

private lemma continuous_epmGrad {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) :
    Continuous (epmGrad (rPlus := rPlus) W lam) := by
  have hneg : Continuous (fun X : Matrix r rPlus ℝ ↦ negPart (W * X)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simpa [negPart_apply, Matrix.mul_apply] using (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (continuous_entry k j)).min continuous_const
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rw [show (fun X : Matrix r rPlus ℝ ↦ epmGrad W lam X i j) = fun X ↦
      (∑ l : r, ((∑ k : rPlus, X i k * X l k) - (1 : Matrix r r ℝ) i l) * X l j) +
        lam * (∑ s : n, W s i * negPart (W * X) s j) by ext X; simp [epmGrad_def, Matrix.mul_apply]]
  exact (continuous_finsetSum _ fun l _ ↦ ((continuous_finsetSum _ fun k _ ↦
    (continuous_entry i k).mul (continuous_entry l k)).sub continuous_const).mul
      (continuous_entry l j)).add (continuous_const.mul (continuous_finsetSum _ fun s _ ↦
        continuous_const.mul ((continuous_apply j).comp ((continuous_apply s).comp hneg))))

private lemma continuous_frobeniusInnerCLM {r rPlus : Type*} [Fintype r] [Fintype rPlus] :
    Continuous (frobeniusInnerCLM : Matrix r rPlus ℝ → Matrix r rPlus ℝ →L[ℝ] ℝ) := by
  rw [show (frobeniusInnerCLM : Matrix r rPlus ℝ → Matrix r rPlus ℝ →L[ℝ] ℝ) =
      fun G ↦ ∑ i : r, ∑ j : rPlus, G i j • entryCLM i j by
    ext G H; rw [frobeniusInnerCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [entryCLM_apply]]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ (continuous_entry i j).smul continuous_const

/-- The exterior point objective `epmObj W lam` is $C^1$ on `Matrix r rPlus ℝ`. -/
theorem contDiff_epmObj {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) :
    ContDiff ℝ 1 (epmObj (rPlus := rPlus) W lam) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨fun X ↦ frobeniusInnerCLM (epmGrad W lam X),
    continuous_frobeniusInnerCLM.comp (continuous_epmGrad W lam), hasFDerivAt_epmObj W lam⟩

/-- Exact quartic increment expansion for the polynomial piece `polyPieceObj W lam T`. -/
theorem polyPieceObj_add_sub_eq {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (T : Matrix n rPlus ℝ)
    (X Δ : Matrix r rPlus ℝ) : polyPieceObj W lam T (X + Δ) - polyPieceObj W lam T X =
      ⟪polyPieceGrad W lam T X, Δ⟫_ℝ + (lam / 2) * ‖(W * Δ) ⊙ T‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪X * Xᵀ - 1, Δ * Δᵀ⟫_ℝ + (1 / 4 : ℝ) * ‖Δ * Xᵀ + X * Δᵀ + Δ * Δᵀ‖ ^ 2 := by
  have hhad : (W * (X + Δ)) ⊙ T = (W * X) ⊙ T + (W * Δ) ⊙ T := by
    ext i j; simp [Matrix.mul_add, add_mul]
  have hpen : ‖(W * (X + Δ)) ⊙ T‖ ^ 2 - ‖(W * X) ⊙ T‖ ^ 2 =
      2 * ⟪Wᵀ * (((W * X) ⊙ T) ⊙ T), Δ⟫_ℝ + ‖(W * Δ) ⊙ T‖ ^ 2 := by
    rw [hhad, norm_add_sq_real ((W * X) ⊙ T) _, frob_hadamard_right ((W * X) ⊙ T) _ T,
      ← frob_tr_mul_left W (((W * X) ⊙ T) ⊙ T) Δ]; ring
  have hgrad : ⟪polyPieceGrad W lam T X, Δ⟫_ℝ =
      ⟪(X * Xᵀ - 1) * X, Δ⟫_ℝ + lam * ⟪Wᵀ * (((W * X) ⊙ T) ⊙ T), Δ⟫_ℝ := by
    rw [polyPieceGrad_def, inner_add_left, frob_smul_left]
  rw [polyPieceObj_def, polyPieceObj_def,
    show (1 / 4 : ℝ) * ‖(X + Δ) * (X + Δ)ᵀ - 1‖ ^ 2 + (lam / 2) * ‖(W * (X + Δ)) ⊙ T‖ ^ 2 -
        ((1 / 4 : ℝ) * ‖X * Xᵀ - 1‖ ^ 2 + (lam / 2) * ‖(W * X) ⊙ T‖ ^ 2) =
      (1 / 4 : ℝ) * (‖(X + Δ) * (X + Δ)ᵀ - 1‖ ^ 2 - ‖X * Xᵀ - 1‖ ^ 2) +
        (lam / 2) * (‖(W * (X + Δ)) ⊙ T‖ ^ 2 - ‖(W * X) ⊙ T‖ ^ 2) by ring,
    norm_mul_tr_sub_one_add_sq X Δ, hpen, hgrad]; ring

/-- Fréchet derivative of the fixed-indicator polynomial piece `polyPieceObj W lam T`. -/
theorem hasFDerivAt_polyPieceObj {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (T : Matrix n rPlus ℝ) (X : Matrix r rPlus ℝ) :
    HasFDerivAt (polyPieceObj W lam T) (frobeniusInnerCLM (polyPieceGrad W lam T X)) X := by
  have hpen : HasFDerivAt (fun Y : Matrix r rPlus ℝ ↦ ‖(W * Y) ⊙ T‖ ^ 2)
      (frobeniusInnerCLM ((2 : ℝ) • (Wᵀ * (((W * X) ⊙ T) ⊙ T)))) X := by
    refine hasFDerivAt_of_frob_bound ?_
    have hrem : ∀ Y : Matrix r rPlus ℝ, ‖(W * Y) ⊙ T‖ ^ 2 - ‖(W * X) ⊙ T‖ ^ 2 -
        ⟪(2 : ℝ) • (Wᵀ * (((W * X) ⊙ T) ⊙ T)), Y - X⟫_ℝ = ‖(W * (Y - X)) ⊙ T‖ ^ 2 := fun Y ↦ by
      have hhad : (W * Y) ⊙ T = (W * X) ⊙ T + (W * (Y - X)) ⊙ T := by
        ext i j; rw [show W * Y = W * X + W * (Y - X) by rw [← Matrix.mul_add, add_sub_cancel]]
        simp [add_mul]
      rw [hhad, norm_add_sq_real ((W * X) ⊙ T) _, frob_smul_left,
        frob_hadamard_right ((W * X) ⊙ T) _ T,
        ← frob_tr_mul_left W (((W * X) ⊙ T) ⊙ T) (Y - X)]; ring
    simp_rw [hrem]; refine isLittleO_sq X ((‖W‖ * ‖T‖) ^ 2) (sq_nonneg _) fun Y ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    have hWT : ‖(W * (Y - X)) ⊙ T‖ ^ 2 ≤ ‖W * (Y - X)‖ ^ 2 * ‖T‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_; rw [Matrix.hadamard_apply, mul_pow]
      exact mul_le_mul_of_nonneg_left (by simpa [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (norm_nonneg T)).mpr (abs_entry_le_norm T i j)) (sq_nonneg _)
    have hW : ‖W * (Y - X)‖ ^ 2 ≤ ‖W‖ ^ 2 * ‖Y - X‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul W _) 2).trans_eq
        (mul_pow _ _ 2)
    exact hWT.trans ((mul_le_mul_of_nonneg_right hW (sq_nonneg _)).trans_eq (by ring))
  rw [show polyPieceObj W lam T = fun Y ↦
      (1 / 4 : ℝ) * ‖Y * Yᵀ - 1‖ ^ 2 + (lam / 2) * ‖(W * Y) ⊙ T‖ ^ 2 from
    funext (polyPieceObj_def W lam T)]
  refine (((hasFDerivAt_norm_mul_transpose_sub_one_sq X).const_mul (1 / 4 : ℝ)).add
    (hpen.const_mul (lam / 2))).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change (1 / 4 : ℝ) * ⟪(4 : ℝ) • ((X * Xᵀ - 1) * X), H⟫_ℝ +
      (lam / 2) * ⟪(2 : ℝ) • (Wᵀ * (((W * X) ⊙ T) ⊙ T)), H⟫_ℝ = ⟪polyPieceGrad W lam T X, H⟫_ℝ
  rw [polyPieceGrad_def, inner_add_left, frob_smul_left, frob_smul_left, frob_smul_left]; ring

/-- Every fixed-indicator polynomial piece `polyPieceObj W lam T` is $C^\infty$ smooth. -/
theorem contDiff_polyPieceObj {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (T : Matrix n rPlus ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (polyPieceObj W lam T) := by
  rw [show polyPieceObj W lam T = fun X ↦
      (1 / 4 : ℝ) * ‖X * Xᵀ - 1‖ ^ 2 + (lam / 2) * ‖(W * X) ⊙ T‖ ^ 2 from
    funext (polyPieceObj_def W lam T)]
  refine (contDiff_const.mul contDiff_norm_mul_transpose_sub_one_sq).add (contDiff_const.mul ?_)
  rw [show (fun X : Matrix r rPlus ℝ ↦ ‖(W * X) ⊙ T‖ ^ 2) = fun X ↦ ∑ i : n, ∑ j : rPlus,
      ((∑ k : r, W i k * (entryCLM (m := r) (n := rPlus) k j X)) * T i j) ^ 2 by
    ext X; rw [frobenius_norm_sq_eq_sum_sq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.hadamard_apply, Matrix.mul_apply, entryCLM_apply]]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ContDiff.pow ((ContDiff.sum fun k _ ↦
    contDiff_const.mul (entryCLM (m := r) (n := rPlus) k j).contDiff).mul contDiff_const) 2

/-- The open neighborhood $N(X)$ of matrices $\tilde{X}$ preserving all strict signs of $W X$. -/
def signPreservingSet {n r rPlus : Type*} [Fintype r] (W : Matrix n r ℝ)
    (X : Matrix r rPlus ℝ) : Set (Matrix r rPlus ℝ) :=
  {Y : Matrix r rPlus ℝ | ∀ i : n, ∀ j : rPlus,
    ((W * X) i j < 0 → (W * Y) i j < 0) ∧ (0 < (W * X) i j → 0 < (W * Y) i j)}

theorem signPreservingSet_def {n r rPlus : Type*} [Fintype r] (W : Matrix n r ℝ)
    (X : Matrix r rPlus ℝ) : signPreservingSet W X = {Y : Matrix r rPlus ℝ | ∀ i : n, ∀ j : rPlus,
      ((W * X) i j < 0 → (W * Y) i j < 0) ∧ (0 < (W * X) i j → 0 < (W * Y) i j)} := by rfl

@[simp, grind =]
theorem mem_signPreservingSet_iff {n r rPlus : Type*} [Fintype r] {W : Matrix n r ℝ}
    {X Y : Matrix r rPlus ℝ} : Y ∈ signPreservingSet W X ↔ ∀ i : n, ∀ j : rPlus,
      ((W * X) i j < 0 → (W * Y) i j < 0) ∧ (0 < (W * X) i j → 0 < (W * Y) i j) := by rfl

/-- Every matrix `X` belongs to `signPreservingSet W X`. -/
theorem self_mem_signPreservingSet {n r rPlus : Type*} [Fintype r] (W : Matrix n r ℝ)
    (X : Matrix r rPlus ℝ) : X ∈ signPreservingSet W X := fun _ _ ↦ ⟨id, id⟩

/-- When `n` and `rPlus` are finite, `signPreservingSet W X` is open. -/
theorem isOpen_signPreservingSet {n r rPlus : Type*} [Finite n] [Fintype r] [Finite rPlus]
    (W : Matrix n r ℝ) (X : Matrix r rPlus ℝ) : IsOpen (signPreservingSet W X) := by
  rw [show signPreservingSet W X = ⋂ i : n, ⋂ j : rPlus,
      {Y : Matrix r rPlus ℝ | (W * X) i j < 0 → (W * Y) i j < 0} ∩
        {Y : Matrix r rPlus ℝ | 0 < (W * X) i j → 0 < (W * Y) i j} by
    ext Y; simp [mem_signPreservingSet_iff]]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
  have hc : Continuous (fun Y : Matrix r rPlus ℝ ↦ (W * Y) i j) := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_entry k j)
  refine IsOpen.inter ?_ ?_
  · by_cases hlt : (W * X) i j < 0
    · simpa [hlt] using isOpen_lt hc continuous_const
    · simp [hlt]
  · by_cases hgt : 0 < (W * X) i j
    · simpa [hgt] using isOpen_lt continuous_const hc
    · simp [hgt]

/-- `signPreservingSet W X` is a neighborhood of `X`. -/
theorem signPreservingSet_mem_nhds {n r rPlus : Type*} [Finite n] [Fintype r] [Finite rPlus]
    (W : Matrix n r ℝ) (X : Matrix r rPlus ℝ) : signPreservingSet W X ∈ nhds X :=
  (isOpen_signPreservingSet W X).mem_nhds (self_mem_signPreservingSet W X)

/-- Appendix B entrywise splitting on `signPreservingSet W X`:
`(W (X + Δ))_- = (W (X + Δ)) ⊙ T_- + (W Δ)_- ⊙ T_0`. -/
theorem negPart_mul_add_eq_on_signPreservingSet {n r rPlus : Type*} [Fintype r]
    {W : Matrix n r ℝ} {X Δ : Matrix r rPlus ℝ} (hmem : X + Δ ∈ signPreservingSet W X) :
    negPart (W * (X + Δ)) =
      (W * (X + Δ)) ⊙ negIndicator (W * X) + negPart (W * Δ) ⊙ zeroIndicator (W * X) := by
  ext i j; have hij := (mem_signPreservingSet_iff.mp hmem) i j
  simp only [Matrix.add_apply, Matrix.hadamard_apply, negPart_apply, negIndicator_apply,
    zeroIndicator_apply]
  rcases lt_trichotomy ((W * X) i j) 0 with hlt | heq | hgt
  · simp [hlt, hlt.ne, min_eq_left (hij.1 hlt).le]
  · have hsum : (W * (X + Δ)) i j = (W * Δ) i j := by
      rw [Matrix.mul_add, Matrix.add_apply, heq, zero_add]
    simp [heq, hsum]
  · simp [not_lt.mpr hgt.le, hgt.ne', min_eq_right (hij.2 hgt).le]

/-- Squared Frobenius norm splitting of `negPart (W * (X + Δ))` on `signPreservingSet W X`. -/
theorem norm_negPart_mul_add_sq_on_signPreservingSet {n r rPlus : Type*} [Fintype n] [Fintype r]
    [Fintype rPlus] {W : Matrix n r ℝ} {X Δ : Matrix r rPlus ℝ}
    (hmem : X + Δ ∈ signPreservingSet W X) :
    ‖negPart (W * (X + Δ))‖ ^ 2 = ‖(W * (X + Δ)) ⊙ negIndicator (W * X)‖ ^ 2 +
      ‖negPart (W * Δ) ⊙ zeroIndicator (W * X)‖ ^ 2 := by
  rw [negPart_mul_add_eq_on_signPreservingSet hmem, norm_add_sq_real]
  have horth : ⟪(W * (X + Δ)) ⊙ negIndicator (W * X),
      negPart (W * Δ) ⊙ zeroIndicator (W * X)⟫_ℝ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hz := congr_fun (congr_fun (hadamard_negIndicator_zeroIndicator (W * X)) i) j
    simp only [Matrix.hadamard_apply, Matrix.zero_apply] at hz ⊢
    calc (W * (X + Δ)) i j * negIndicator (W * X) i j *
          (negPart (W * Δ) i j * zeroIndicator (W * X) i j)
        = (W * (X + Δ)) i j * negPart (W * Δ) i j *
            (negIndicator (W * X) i j * zeroIndicator (W * X) i j) := by ring
      _ = 0 := by rw [hz, mul_zero]
  rw [horth]; ring

/-- Appendix B local objective splitting (`\label{ff_T}` with exact coefficient `lam / 2`):
on `signPreservingSet W X`, `f(X + Δ) = f_-(X + Δ) + (λ / 2) ‖(W Δ)_- ⊙ T_0‖_F^2`. -/
theorem epmObj_add_eq_on_signPreservingSet {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) {X Δ : Matrix r rPlus ℝ}
    (hmem : X + Δ ∈ signPreservingSet W X) : epmObj W lam (X + Δ) =
      polyPieceObj W lam (negIndicator (W * X)) (X + Δ) +
        (lam / 2) * ‖negPart (W * Δ) ⊙ zeroIndicator (W * X)‖ ^ 2 := by
  rw [epmObj_def, polyPieceObj_def, norm_negPart_mul_add_sq_on_signPreservingSet hmem]; ring

/-- Appendix B local gradient splitting (`\label{ff_T}`):
on `signPreservingSet W X`, `∇f(X + Δ) = ∇f_-(X + Δ) + λ W^T ((W Δ)_- ⊙ T_0)`. -/
theorem epmGrad_add_eq_on_signPreservingSet {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) {X Δ : Matrix r rPlus ℝ}
    (hmem : X + Δ ∈ signPreservingSet W X) : epmGrad W lam (X + Δ) =
      polyPieceGrad W lam (negIndicator (W * X)) (X + Δ) +
        lam • (Wᵀ * (negPart (W * Δ) ⊙ zeroIndicator (W * X))) := by
  have hT : ((W * (X + Δ)) ⊙ negIndicator (W * X)) ⊙ negIndicator (W * X) =
      (W * (X + Δ)) ⊙ negIndicator (W * X) := by
    rw [Matrix.hadamard_assoc, hadamard_negIndicator_self]
  rw [epmGrad_def, polyPieceGrad_def, hT, negPart_mul_add_eq_on_signPreservingSet hmem,
    Matrix.mul_add Wᵀ]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Local polynomiality away from zero entries of `W * X₀`. -/
theorem epmObj_eventuallyEq_polyPieceObj {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) {X₀ : Matrix r rPlus ℝ}
    (hX₀ : ∀ i : n, ∀ j : rPlus, (W * X₀) i j ≠ 0) :
    epmObj W lam =ᶠ[nhds X₀] polyPieceObj W lam (negIndicator (W * X₀)) := by
  have hzero : zeroIndicator (W * X₀) = 0 := by ext i j; simp [zeroIndicator_apply, hX₀ i j]
  filter_upwards [signPreservingSet_mem_nhds W X₀] with Y hY
  have hY_add : X₀ + (Y - X₀) ∈ signPreservingSet W X₀ := by simpa using hY
  simpa [add_sub_cancel, hzero] using epmObj_add_eq_on_signPreservingSet W lam hY_add

/-- Smoothness ($C^\infty$) of `epmObj W lam` at any `X₀` where `W * X₀` has no zero entries. -/
theorem contDiffAt_epmObj_of_forall_mul_ne_zero {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) {X₀ : Matrix r rPlus ℝ}
    (hX₀ : ∀ i : n, ∀ j : rPlus, (W * X₀) i j ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (epmObj W lam) X₀ :=
  (contDiff_polyPieceObj W lam (negIndicator (W * X₀))).contDiffAt.congr_of_eventuallyEq
    (epmObj_eventuallyEq_polyPieceObj W lam hX₀)

end SmoothnessAndDerivatives

/-! ### 2. First-Order Condition, Stationary-Point Identities, and Column Blocks -/

section StationaryPointProperties

/-- Lemma 2 (`\label{lma:KKT}`): First-order necessary condition for a local minimum of
`epmObj W lam`. -/
theorem isStationaryPoint_of_isLocalMin {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} {X : Matrix r rPlus ℝ}
    (hmin : IsLocalMin (epmObj W lam) X) : IsStationaryPoint W lam X := by
  have h0 : ⟪epmGrad W lam X, epmGrad W lam X⟫_ℝ = 0 :=
    congrArg (fun f : Matrix r rPlus ℝ →L[ℝ] ℝ ↦ f (epmGrad W lam X))
      (hmin.hasFDerivAt_eq_zero (hasFDerivAt_epmObj W lam X))
  exact (isStationaryPoint_def W lam X).mpr (inner_self_eq_zero.mp h0)

/-- Trace identity from Proposition 1 (`\label{prop:stationary point}`):
$\lambda \|(W X)_-\|_F^2 = \mathrm{tr}(X^T (I_r - X X^T) X)$. -/
theorem IsStationaryPoint.lam_mul_norm_negPart_sq_eq_trace {n r rPlus : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ}
    {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) :
    lam * ‖negPart (W * X)‖ ^ 2 = (Xᵀ * (1 - X * Xᵀ) * X).trace := by
  have hinner : ⟪epmGrad W lam X, X⟫_ℝ = 0 := by
    rw [show epmGrad W lam X = 0 from isStationaryPoint_def W lam X ▸ hX, inner_zero_left]
  rw [epmGrad_def, inner_add_left, frob_smul_left, frob_tr_mul_left] at hinner
  have hpen : ⟪negPart (W * X), W * X⟫_ℝ = ‖negPart (W * X)‖ ^ 2 := by
    nth_rw 2 [← posPart_add_negPart (W * X)]
    rw [inner_add_right, real_inner_comm (posPart (W * X)) (negPart (W * X)),
      frobenius_inner_posPart_negPart, zero_add, real_inner_self_eq_norm_sq]
  have htr : ⟪(X * Xᵀ - 1) * X, X⟫_ℝ = -(Xᵀ * (1 - X * Xᵀ) * X).trace := by
    rw [frob_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
      show (X * Xᵀ - 1)ᵀ = -(1 - X * Xᵀ) by
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.transpose_one]; abel,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
  rw [hpen, htr] at hinner; linarith

private lemma adj_tr_toEuclideanLin_comp {r rPlus : Type*} [Fintype r] [DecidableEq r]
    [Fintype rPlus] (X : Matrix r rPlus ℝ) :
    LinearMap.adjoint Xᵀ.toEuclideanLin ∘ₗ Xᵀ.toEuclideanLin = (X * Xᵀ).toEuclideanLin := by
  let _inst : DecidableEq rPlus := Classical.decEq rPlus
  have hadj : LinearMap.adjoint Xᵀ.toEuclideanLin = X.toEuclideanLin := by
    simpa [show (Xᵀ)ᴴ = X by ext i j; simp] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint Xᵀ).symm
  ext v j; rw [LinearMap.comp_apply, hadj]
  change (X *ᵥ (Xᵀ *ᵥ v.ofLp)) j = ((X * Xᵀ) *ᵥ v.ofLp) j; rw [Matrix.mulVec_mulVec]

private lemma trace_mul_sub_eq_sum_sv {r rPlus : Type*} [Fintype r] [DecidableEq r]
    [Fintype rPlus] [DecidableEq rPlus] (X : Matrix r rPlus ℝ) :
    (Xᵀ * (1 - X * Xᵀ) * X).trace =
      ∑ i : Fin (Fintype.card r), X.singularValue i ^ 2 * (1 - X.singularValue i ^ 2) := by
  let T := Xᵀ.toEuclideanLin
  let e := T.rightSingularBasis.reindex (finCongr finrank_euclideanSpace)
  let U : Matrix r (Fin (Fintype.card r)) ℝ := Matrix.of fun j i ↦ (e i).ofLp j
  have hUUt : U * Uᵀ = 1 := Matrix.ext fun j₁ j₂ ↦ by
    have h := e.sum_inner_mul_inner (EuclideanSpace.single j₁ (1 : ℝ))
      (EuclideanSpace.single j₂ (1 : ℝ))
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, PiLp.single_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, U, mul_comm, eq_comm] using h
  have hUtU : Uᵀ * U = 1 := Matrix.ext fun i₁ i₂ ↦ by
    have h := (orthonormal_iff_ite.mp e.orthonormal) i₁ i₂; rw [PiLp.inner_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, U, RCLike.inner_apply, mul_comm] using h
  let d : Fin (Fintype.card r) → ℝ := fun i ↦ X.singularValue i ^ 2
  have hdiag : (X * Xᵀ) * U = U * Matrix.diagonal d := Matrix.ext fun j i ↦ by
    have hi := T.adjoint_comp_self_rightSingularBasis ⟨i.1, by simp [finrank_euclideanSpace]⟩
    have he_eq : e i = T.rightSingularBasis ⟨i.1, by simp [finrank_euclideanSpace]⟩ := by
      simp only [e, OrthonormalBasis.reindex_apply, finCongr_symm]
      exact congrArg T.rightSingularBasis (Fin.ext rfl)
    rw [← he_eq, adj_tr_toEuclideanLin_comp] at hi
    have hσ : T.singularValues i = X.singularValue i := by
      rw [← Matrix.singularValue_transpose X i, Matrix.singularValue_def]
    rw [show ((X * Xᵀ) * U) j i = ((X * Xᵀ).toEuclideanLin (e i)).ofLp j from rfl,
      congr_fun (congrArg WithLp.ofLp hi) j, hσ]; simp [Matrix.mul_diagonal, U, d, mul_comm]
  have hdecomp : X * Xᵀ = U * Matrix.diagonal d * Uᵀ := by
    rw [← hdiag, Matrix.mul_assoc, hUUt, Matrix.mul_one]
  have hsub : (1 : Matrix r r ℝ) - U * Matrix.diagonal d * Uᵀ =
      U * Matrix.diagonal (fun i ↦ 1 - d i) * Uᵀ := by
    conv_lhs =>
      rw [show (1 : Matrix r r ℝ) = U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUUt],
        ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [Matrix.trace_mul_comm (Xᵀ * (1 - X * Xᵀ)) X, ← Matrix.mul_assoc, hdecomp, hsub]
  simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc, hUtU, Matrix.mul_one]
  rw [← Matrix.mul_assoc Uᵀ, hUtU, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]

/-- Proposition 1 (`\label{prop:stationary point}`, `\label{f}`, penalty representation):
at $X$ stationary, $\lambda \|(W X)_-\|_F^2 = \sum_i \sigma_i(X)^2 (1 - \sigma_i(X)^2)$. -/
theorem IsStationaryPoint.lam_mul_norm_negPart_sq_eq_sum_singularValue {n r rPlus : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus]
    {W : Matrix n r ℝ} {lam : ℝ} {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) :
    lam * ‖negPart (W * X)‖ ^ 2 =
      ∑ i : Fin (Fintype.card r), X.singularValue i ^ 2 * (1 - X.singularValue i ^ 2) :=
  hX.lam_mul_norm_negPart_sq_eq_trace.trans (trace_mul_sub_eq_sum_sv X)

/-- Proposition 1 (`\label{prop:stationary point}`, `\label{f}`, objective value):
at any stationary point $X$, $f(X) = \frac{1}{4} \sum_{i=1}^r (1 - \sigma_i(X)^4)$. -/
theorem IsStationaryPoint.epmObj_eq_sum_one_sub_singularValue_pow_four {n r rPlus : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus]
    {W : Matrix n r ℝ} {lam : ℝ} {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) :
    epmObj W lam X = (1 / 4 : ℝ) * ∑ i : Fin (Fintype.card r), (1 - X.singularValue i ^ 4) := by
  rw [epmObj_def, frobenius_norm_mul_transpose_sub_one_sq,
    show (lam / 2) * ‖negPart (W * X)‖ ^ 2 = (1 / 2 : ℝ) * (lam * ‖negPart (W * X)‖ ^ 2) by ring,
    hX.lam_mul_norm_negPart_sq_eq_sum_singularValue, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Combined Proposition 1 (`\label{prop:stationary point}`, `\label{f}`). -/
theorem IsStationaryPoint.prop_stationary_point {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] {W : Matrix n r ℝ} {lam : ℝ}
    {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) :
    lam * ‖negPart (W * X)‖ ^ 2 =
        ∑ i : Fin (Fintype.card r), X.singularValue i ^ 2 * (1 - X.singularValue i ^ 2) ∧
      epmObj W lam X =
        (1 / 4 : ℝ) * ∑ i : Fin (Fintype.card r), (1 - X.singularValue i ^ 4) :=
  ⟨hX.lam_mul_norm_negPart_sq_eq_sum_singularValue,
    hX.epmObj_eq_sum_one_sub_singularValue_pow_four⟩

/-- Singular-value split identity (`lines 331–333`) for any stationary point $X$:
$\sum_{\sigma_i > 1} \sigma_i^2 (\sigma_i^2 - 1) =
\sum_{\sigma_i < 1} \sigma_i^2 (1 - \sigma_i^2) - \lambda \|(W X)_-\|_F^2$. -/
theorem IsStationaryPoint.sum_singularValue_gt_one_eq {n r rPlus : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] {W : Matrix n r ℝ}
    {lam : ℝ} {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card r) ↦ 1 < X.singularValue i),
        X.singularValue i ^ 2 * (X.singularValue i ^ 2 - 1) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card r) ↦ X.singularValue i < 1),
        X.singularValue i ^ 2 * (1 - X.singularValue i ^ 2)) -
        lam * ‖negPart (W * X)‖ ^ 2 := by
  let g : Fin (Fintype.card r) → ℝ := fun i ↦ X.singularValue i ^ 2 * (1 - X.singularValue i ^ 2)
  have hsplit : ∑ i : Fin (Fintype.card r), g i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card r) ↦ X.singularValue i < 1), g i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card r) ↦ 1 < X.singularValue i), g i) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin (Fintype.card r) ↦ X.singularValue i < 1) g]
    congr 1; refine (Finset.sum_subset (fun i hi ↦ ?_) fun i hi hni ↦ ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi hni
      simp [g, le_antisymm hni hi]
  rw [show ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card r) ↦ 1 < X.singularValue i),
        X.singularValue i ^ 2 * (X.singularValue i ^ 2 - 1) =
      -(∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card r) ↦ 1 < X.singularValue i), g i) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [g]; ring,
    hX.lam_mul_norm_negPart_sq_eq_sum_singularValue, hsplit]; ring

/-- Symmetry identity from Section 2.2: unconditionally at any stationary point $X$,
$\lambda (W X)^T (W X)_- = X^T (I_r - X X^T) X$. -/
theorem IsStationaryPoint.smul_mul_transpose_mul_negPart {n r rPlus : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ}
    {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) :
    lam • ((W * X)ᵀ * negPart (W * X)) = Xᵀ * (1 - X * Xᵀ) * X := by
  have hleft := congrArg (Xᵀ * ·) (isStationaryPoint_iff.mp hX)
  rw [Matrix.mul_add, Matrix.mul_zero, Matrix.mul_smul, ← Matrix.mul_assoc Xᵀ Wᵀ,
    ← Matrix.transpose_mul] at hleft
  calc lam • ((W * X)ᵀ * negPart (W * X)) = -(Xᵀ * ((X * Xᵀ - 1) * X)) :=
        eq_neg_of_add_eq_zero_right hleft
    _ = Xᵀ * (1 - X * Xᵀ) * X := by
        rw [← Matrix.mul_neg, ← Matrix.neg_mul, Matrix.mul_assoc]
        congr 1; ext i j; simp [sub_eq_add_neg]

/-- Equation (`\label{WX}`): when $\lambda \ne 0$ at a stationary point $X$,
$(W X)_+^T (W X)_- = (W X)_-^T (W X)_+$. -/
theorem IsStationaryPoint.posPart_transpose_mul_negPart_eq {n r rPlus : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) :
    (posPart (W * X))ᵀ * negPart (W * X) = (negPart (W * X))ᵀ * posPart (W * X) := by
  have hsymm : (lam • ((W * X)ᵀ * negPart (W * X))).IsSymm := by
    rw [hX.smul_mul_transpose_mul_negPart, Matrix.IsSymm]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.mul_assoc]
  have hmat : (W * X)ᵀ * negPart (W * X) = ((W * X)ᵀ * negPart (W * X))ᵀ :=
    smul_right_injective (Matrix rPlus rPlus ℝ) hlam
      (by simpa [Matrix.transpose_smul] using hsymm.eq.symm)
  have hmat2 : (posPart (W * X) + negPart (W * X))ᵀ * negPart (W * X) =
      (negPart (W * X))ᵀ * (posPart (W * X) + negPart (W * X)) := by
    conv_lhs => rw [posPart_add_negPart, hmat]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, posPart_add_negPart]
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add] at hmat2
  exact add_right_cancel hmat2

/-- First part of Proposition 2 (`\label{prop:X_12}`): if `Matrix.fromCols X₁ X₂` is stationary
and `W * X₁` is entrywise nonnegative, then `(X * Xᵀ - 1) * X₁ = 0`. -/
theorem IsStationaryPoint.mul_transpose_sub_one_mul_left_of_fromCols {n r k₁ k₂ : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] [Fintype k₁] [Fintype k₂] {W : Matrix n r ℝ}
    {lam : ℝ} {X₁ : Matrix r k₁ ℝ} {X₂ : Matrix r k₂ ℝ}
    (hX : IsStationaryPoint W lam (Matrix.fromCols X₁ X₂))
    (hX₁ : (W * X₁).IsEntrywiseNonneg) :
    (Matrix.fromCols X₁ X₂ * (Matrix.fromCols X₁ X₂)ᵀ - 1) * X₁ = 0 := by
  have hneg1 : negPart (W * X₁) = 0 := negPart_eq_zero_iff.mpr hX₁
  ext i j₁; have hij := congr_fun (congr_fun (isStationaryPoint_iff.mp hX) i) (Sum.inl j₁)
  have hneg_col : ∀ s : n, negPart (W * Matrix.fromCols X₁ X₂) s (Sum.inl j₁) = 0 := fun s ↦ by
    rw [negPart_apply, Matrix.mul_fromCols, Matrix.fromCols_apply_inl]
    simpa [negPart_apply] using congr_fun (congr_fun hneg1 s) j₁
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.zero_apply, hneg_col _, mul_zero, Finset.sum_const_zero, add_zero] at hij
  simpa [Matrix.mul_apply, Matrix.fromCols_apply_inl] using hij

private lemma finrank_eigenspace_mul_tr_one_eq_card_sv {r rPlus : Type*} [Fintype r]
    [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] (X : Matrix r rPlus ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (X * Xᵀ).toEuclideanLin 1) =
      (Finset.univ.filter fun i : Fin (Fintype.card r) ↦ X.singularValue i = 1).card := by
  let T := Xᵀ.toEuclideanLin
  have hset : {i : ℕ | T.singularValues i = 1} =
      Fin.val '' {k : Fin (Fintype.card r) | X.singularValue k = 1} := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
    · intro hi; have hlt : i < Fintype.card r := lt_of_not_ge fun hle ↦ by
        have h0 : T.singularValues i = 0 := T.singularValues_of_finrank_le
          (by simpa [finrank_euclideanSpace] using hle)
        linarith
      refine ⟨⟨i, hlt⟩, ?_, rfl⟩
      simpa [← Matrix.singularValue_transpose X i, Matrix.singularValue_def] using hi
    · rintro ⟨k, hk, rfl⟩
      simpa [← Matrix.singularValue_transpose X k, Matrix.singularValue_def] using hk
  have hnc := T.ncard_ofPred_singularValues_eq one_pos
  rw [hset, Set.ncard_image_of_injective _ Fin.val_injective,
    show {k : Fin (Fintype.card r) | X.singularValue k = 1} =
      ↑(Finset.univ.filter fun k : Fin (Fintype.card r) ↦ X.singularValue k = 1) by ext k; simp,
    Set.ncard_coe_finset, adj_tr_toEuclideanLin_comp, one_pow] at hnc
  exact hnc.symm

/-- Rank bound of Proposition 2 (`\label{prop:X_12}`):
unconditionally (even without `lam ≠ 0`), if `Matrix.fromCols X₁ X₂` is stationary and
`W * X₁` is entrywise nonnegative, then
`X₁.rank ≤ #{i | (Matrix.fromCols X₁ X₂).singularValue i = 1}`. -/
theorem IsStationaryPoint.rank_le_card_singularValue_eq_one_of_fromCols {n r k₁ k₂ : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    [DecidableEq k₂] {W : Matrix n r ℝ} {lam : ℝ} {X₁ : Matrix r k₁ ℝ} {X₂ : Matrix r k₂ ℝ}
    (hX : IsStationaryPoint W lam (Matrix.fromCols X₁ X₂))
    (hX₁ : (W * X₁).IsEntrywiseNonneg) : X₁.rank ≤
      (Finset.univ.filter fun i : Fin (Fintype.card r) ↦
        (Matrix.fromCols X₁ X₂).singularValue i = 1).card := by
  let X := Matrix.fromCols X₁ X₂; have hmul0 := hX.mul_transpose_sub_one_mul_left_of_fromCols hX₁
  have hrange : LinearMap.range X₁.toEuclideanLin ≤
      Module.End.eigenspace (X * Xᵀ).toEuclideanLin 1 := by
    rintro _ ⟨v, rfl⟩; rw [Module.End.mem_eigenspace_iff, one_smul]
    have hmv : (X * Xᵀ - 1) *ᵥ (X₁ *ᵥ v.ofLp) = 0 := by
      rw [Matrix.mulVec_mulVec, hmul0, Matrix.zero_mulVec]
    ext j; have hj := congr_fun hmv j
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hj
  rw [← finrank_eigenspace_mul_tr_one_eq_card_sv X, Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact Submodule.finrank_mono hrange

/-- Orthogonality of Proposition 2 (`\label{prop:X_12}`): when `lam ≠ 0`,
`(W * X₁)ᵀ * negPart (W * X₂) = 0`. -/
theorem IsStationaryPoint.transpose_mul_negPart_eq_zero_of_fromCols {n r k₁ k₂ : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] [Fintype k₁] [Fintype k₂] {W : Matrix n r ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) {X₁ : Matrix r k₁ ℝ} {X₂ : Matrix r k₂ ℝ}
    (hX : IsStationaryPoint W lam (Matrix.fromCols X₁ X₂))
    (hX₁ : (W * X₁).IsEntrywiseNonneg) : (W * X₁)ᵀ * negPart (W * X₂) = 0 := by
  have hsym := hX.posPart_transpose_mul_negPart_eq hlam
  have hpos1 := posPart_eq_self_iff.mpr hX₁; have hneg1 := negPart_eq_zero_iff.mpr hX₁
  ext i j; have hij := congr_fun (congr_fun hsym (Sum.inl i)) (Sum.inr j)
  have hpos_inl : ∀ s : n, posPart (W * Matrix.fromCols X₁ X₂) s (Sum.inl i) = (W * X₁) s i :=
    fun s ↦ by
      rw [posPart_apply, Matrix.mul_fromCols, Matrix.fromCols_apply_inl]
      simpa [posPart_apply] using congr_fun (congr_fun hpos1 s) i
  have hneg_inl : ∀ s : n, negPart (W * Matrix.fromCols X₁ X₂) s (Sum.inl i) = 0 := fun s ↦ by
    rw [negPart_apply, Matrix.mul_fromCols, Matrix.fromCols_apply_inl]
    simpa [negPart_apply] using congr_fun (congr_fun hneg1 s) i
  have hneg_inr : ∀ s : n,
      negPart (W * Matrix.fromCols X₁ X₂) s (Sum.inr j) = negPart (W * X₂) s j := fun s ↦ by
    rw [negPart_apply, negPart_apply, Matrix.mul_fromCols, Matrix.fromCols_apply_inr]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hpos_inl, hneg_inl, hneg_inr,
    zero_mul, Finset.sum_const_zero] at hij
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact (Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.transpose_apply, Matrix.mul_apply]).trans hij

/-- Nonnegativity of inner products in Proposition 2 (`\label{prop:X_12}`): when `lam ≠ 0`,
`((W * X₁)ᵀ * (W * X₂)).IsEntrywiseNonneg`. -/
theorem IsStationaryPoint.isEntrywiseNonneg_transpose_mul_of_fromCols {n r k₁ k₂ : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] [Fintype k₁] [Fintype k₂] {W : Matrix n r ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) {X₁ : Matrix r k₁ ℝ} {X₂ : Matrix r k₂ ℝ}
    (hX : IsStationaryPoint W lam (Matrix.fromCols X₁ X₂))
    (hX₁ : (W * X₁).IsEntrywiseNonneg) : ((W * X₁)ᵀ * (W * X₂)).IsEntrywiseNonneg := by
  have horth := hX.transpose_mul_negPart_eq_zero_of_fromCols hlam hX₁
  rw [show (W * X₁)ᵀ * (W * X₂) = (W * X₁)ᵀ * posPart (W * X₂) by
      conv_lhs => rw [← posPart_add_negPart (W * X₂), Matrix.mul_add, horth, add_zero],
    Matrix.isEntrywiseNonneg_iff]
  rw [Matrix.isEntrywiseNonneg_iff] at hX₁
  exact fun i j ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg (hX₁ s i) (posPart_nonneg (W * X₂) s j)

/-- Combined Proposition 2 (`\label{prop:X_12}`) for `X = Matrix.fromCols X₁ X₂`
when `lam ≠ 0`. -/
theorem IsStationaryPoint.prop_fromCols {n r k₁ k₂ : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    {W : Matrix n r ℝ} {lam : ℝ} (hlam : lam ≠ 0) {X₁ : Matrix r k₁ ℝ} {X₂ : Matrix r k₂ ℝ}
    (hX : IsStationaryPoint W lam (Matrix.fromCols X₁ X₂))
    (hX₁ : (W * X₁).IsEntrywiseNonneg) :
    X₁.rank ≤
        (Finset.univ.filter fun i : Fin (Fintype.card r) ↦
          (Matrix.fromCols X₁ X₂).singularValue i = 1).card ∧
      (W * X₁)ᵀ * negPart (W * X₂) = 0 ∧ ((W * X₁)ᵀ * (W * X₂)).IsEntrywiseNonneg :=
  ⟨hX.rank_le_card_singularValue_eq_one_of_fromCols hX₁,
    hX.transpose_mul_negPart_eq_zero_of_fromCols hlam hX₁,
    hX.isEntrywiseNonneg_transpose_mul_of_fromCols hlam hX₁⟩

/-- Row-support corollary (`lines 357–358`): if row `i` of `W * X₁` has a strictly positive entry,
then every entry in row `i` of `W * X₂` is nonnegative. -/
theorem IsStationaryPoint.nonneg_row_of_pos_entry_fromCols {n r k₁ k₂ : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype k₁] [Fintype k₂] {W : Matrix n r ℝ} {lam : ℝ}
    (hlam : lam ≠ 0) {X₁ : Matrix r k₁ ℝ} {X₂ : Matrix r k₂ ℝ}
    (hX : IsStationaryPoint W lam (Matrix.fromCols X₁ X₂))
    (hX₁ : (W * X₁).IsEntrywiseNonneg) {i : n} (hi : ∃ j₁ : k₁, 0 < (W * X₁) i j₁) :
    ∀ j₂ : k₂, 0 ≤ (W * X₂) i j₂ := by
  obtain ⟨j₁, hj₁⟩ := hi; have horth := hX.transpose_mul_negPart_eq_zero_of_fromCols hlam hX₁
  rw [Matrix.isEntrywiseNonneg_iff] at hX₁; intro j₂
  have hsum : ∑ s : n, (W * X₁) s j₁ * negPart (W * X₂) s j₂ = 0 := by
    have h0 := congr_fun (congr_fun horth j₁) j₂; rw [Matrix.mul_apply, Matrix.zero_apply] at h0
    exact h0.symm ▸ Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.transpose_apply]
  have hnonpos : ∀ s ∈ (Finset.univ : Finset n), (W * X₁) s j₁ * negPart (W * X₂) s j₂ ≤ 0 :=
    fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos (hX₁ s j₁) (negPart_nonpos (W * X₂) s j₂)
  rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum i (Finset.mem_univ i))
    with h0 | hneg
  · exact absurd h0 hj₁.ne'
  · simpa [negPart_apply, min_eq_right_iff] using hneg

/-- Positive-column corollary (`line 358`): if `W * X` has a column with all entries strictly
positive and `lam ≠ 0`, then `X ∈ nonnegImageSet rPlus W`. -/
theorem IsStationaryPoint.mem_nonnegImageSet_of_exists_pos_col {n r rPlus : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X)
    (hpos : ∃ j₀ : rPlus, ∀ i : n, 0 < (W * X) i j₀) : X ∈ nonnegImageSet rPlus W := by
  classical
  obtain ⟨j₀, hj₀⟩ := hpos
  let e : Unit ⊕ {j : rPlus // j ≠ j₀} ≃ rPlus :=
    { toFun := Sum.elim (fun _ ↦ j₀) Subtype.val
      invFun := fun j ↦ if hj : j = j₀ then Sum.inl () else Sum.inr ⟨j, hj⟩
      left_inv := fun x ↦ by cases x with | inl _ => simp | inr j => simp [j.2]
      right_inv := fun j ↦ by by_cases hj : j = j₀ <;> simp [hj] }
  let X₁ : Matrix r Unit ℝ := Matrix.of fun a _ ↦ X a j₀
  let X₂ : Matrix r {j : rPlus // j ≠ j₀} ℝ := Matrix.of fun a j ↦ X a j.1
  have hX' : IsStationaryPoint W lam (Matrix.fromCols X₁ X₂) := by
    rw [isStationaryPoint_iff] at hX ⊢; ext a c
    have hmul_sub : Matrix.fromCols X₁ X₂ * (Matrix.fromCols X₁ X₂)ᵀ = X * Xᵀ := by
      ext a₁ a₂; simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Fintype.sum_equiv e _ _ fun x ↦ ?_
      cases x with | inl _ => simp [e, X₁] | inr j => simp [e, X₂]
    have hWX : ∀ i : n, ∀ c', (W * Matrix.fromCols X₁ X₂) i c' = (W * X) i (e c') :=
      fun i c' ↦ by
        cases c' with | inl _ => simp [e, X₁, Matrix.mul_apply] | inr j =>
          simp [e, X₂, Matrix.mul_apply]
    have hLHS : (((Matrix.fromCols X₁ X₂ * (Matrix.fromCols X₁ X₂)ᵀ - 1) *
        Matrix.fromCols X₁ X₂ + lam • (Wᵀ * negPart (W * Matrix.fromCols X₁ X₂)) :
        Matrix r (Unit ⊕ {j : rPlus // j ≠ j₀}) ℝ) a c) =
        (((X * Xᵀ - 1) * X + lam • (Wᵀ * negPart (W * X)) : Matrix r rPlus ℝ) a (e c)) := by
      rw [hmul_sub, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul]; congr 1
      · simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        cases c with | inl _ => simp [e, X₁] | inr j => simp [e, X₂]
      · congr 1; simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [negPart_apply, negPart_apply, hWX s c]
    rw [hLHS]; exact congr_fun (congr_fun hX a) (e c)
  have hX₁_nn : (W * X₁).IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_iff.mpr fun i _ ↦ by
    have : (W * X₁) i () = (W * X) i j₀ := by simp [X₁, Matrix.mul_apply]
    exact this ▸ (hj₀ i).le
  rw [mem_nonnegImageSet_iff, Matrix.isEntrywiseNonneg_iff]; intro i j
  by_cases hj : j = j₀
  · exact hj ▸ (hj₀ i).le
  · have hpos1 : ∃ u : Unit, 0 < (W * X₁) i u := ⟨(), by
      have : (W * X₁) i () = (W * X) i j₀ := by simp [X₁, Matrix.mul_apply]
      exact this ▸ hj₀ i⟩
    simpa [X₂, Matrix.mul_apply] using
      hX'.nonneg_row_of_pos_entry_fromCols hlam hX₁_nn hpos1 ⟨j, hj⟩

/-- Zero-row corollary (`line 358`): if `W * X₂` is not entrywise nonnegative, then `W * X₁` must
have at least one identically zero row. -/
theorem IsStationaryPoint.exists_zero_row_of_not_nonneg_fromCols {n r k₁ k₂ : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype k₁] [Fintype k₂] {W : Matrix n r ℝ} {lam : ℝ}
    (hlam : lam ≠ 0) {X₁ : Matrix r k₁ ℝ} {X₂ : Matrix r k₂ ℝ}
    (hX : IsStationaryPoint W lam (Matrix.fromCols X₁ X₂))
    (hX₁ : (W * X₁).IsEntrywiseNonneg) (hX₂ : ¬ (W * X₂).IsEntrywiseNonneg) :
    ∃ i : n, ∀ j₁ : k₁, (W * X₁) i j₁ = 0 := by
  rw [Matrix.isEntrywiseNonneg_iff] at hX₁ hX₂; push Not at hX₂; obtain ⟨i, j₂, hij₂⟩ := hX₂
  refine ⟨i, fun j₁ ↦ ?_⟩; by_contra hne
  exact hij₂.not_ge (hX.nonneg_row_of_pos_entry_fromCols hlam hX₁
    ⟨j₁, lt_of_le_of_ne (hX₁ i j₁) (Ne.symm hne)⟩ j₂)

/-- Row-partition corollary (`lines 358–360`): splitting rows into
`I₁ = {i | ∃ j₁, 0 < (W * X₁) i j₁}` and its complement yields nonnegative `W₁ * X₁`
(with nonzero rows) and `W₁ * X₂`, and `W₂ * X₁ = 0`. -/
theorem IsStationaryPoint.row_partition_of_fromCols {n r k₁ k₂ : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype k₁] [Fintype k₂] {W : Matrix n r ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    {X₁ : Matrix r k₁ ℝ} {X₂ : Matrix r k₂ ℝ}
    (hX : IsStationaryPoint W lam (Matrix.fromCols X₁ X₂))
    (hX₁ : (W * X₁).IsEntrywiseNonneg) :
    let I₁ : Set n := {i : n | ∃ j₁ : k₁, 0 < (W * X₁) i j₁}
    let W₁ : Matrix I₁ r ℝ := W.submatrix Subtype.val id
    let W₂ : Matrix (↥I₁ᶜ) r ℝ := W.submatrix Subtype.val id
    (W₁ * X₁).IsEntrywiseNonneg ∧ (W₁ * X₂).IsEntrywiseNonneg ∧
      (∀ i : I₁, ∃ j₁ : k₁, (W₁ * X₁) i j₁ ≠ 0) ∧ W₂ * X₁ = 0 := by
  intro I₁ W₁ W₂; rw [Matrix.isEntrywiseNonneg_iff] at hX₁
  refine ⟨Matrix.isEntrywiseNonneg_iff.mpr fun i j₁ ↦ ?_,
    Matrix.isEntrywiseNonneg_iff.mpr fun i j₂ ↦ ?_, fun i ↦ ?_, ?_⟩
  · simpa [W₁, Matrix.mul_apply] using hX₁ i.1 j₁
  · simpa [W₁, Matrix.mul_apply] using
      hX.nonneg_row_of_pos_entry_fromCols hlam (Matrix.isEntrywiseNonneg_iff.mpr hX₁) i.2 j₂
  · obtain ⟨j₁, hj₁⟩ := i.2; exact ⟨j₁, by simpa [W₁, Matrix.mul_apply] using hj₁.ne'⟩
  · ext i j₁; have hi : ¬ ∃ j₁' : k₁, 0 < (W * X₁) i.1 j₁' := i.2; push Not at hi
    simpa [W₂, Matrix.mul_apply] using le_antisymm (hi j₁) (hX₁ i.1 j₁)

end StationaryPointProperties

end Papers.arxiv_2102_08048
