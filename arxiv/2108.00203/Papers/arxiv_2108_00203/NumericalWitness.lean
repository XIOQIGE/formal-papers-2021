module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Aïcha Balhag, Zaki Chbani,
   and Hassan Riahi, "Damped inertial dynamics with vanishing Tikhonov regularization: strong
   asymptotic convergence towards the minimum norm solution", arXiv:2108.00203v1 (2021),
   https://arxiv.org/abs/2108.00203 (J. Differential Equations, 2022, DOI
   https://doi.org/10.1016/j.jde.2021.12.005). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2108_00203.CauchyWellPosed
public import Papers.arxiv_2108_00203.TikhonovTrajectory

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Twenty-Dimensional Non-Strongly-Convex Benchmark and Full-Pipeline Witness

Formalization of the 20-dimensional degenerate convex quadratic benchmark objective and joint
intended-domain non-vacuity instantiation of the `(TRIGS)` dynamical system from Section 5 of
Attouch, Balhag, Chbani, and Riahi (`arXiv:2108.00203v1`):

* **Benchmark objective and minimum-norm vector**: `Papers.arxiv_2108_00203.benchmarkObj` and
  `Papers.arxiv_2108_00203.benchmarkMinNorm` on `EuclideanSpace ℝ (Fin 20)`, with `_def` and
  `_apply`
  lemmas.
* **Analytic, variational, and Tikhonov properties**: nonnegativity, convexity, smoothness,
  explicit gradient formulas, global `2`-Lipschitz gradient bound, 10-dimensional affine minimizer
  subspace, failure of strong convexity, minimum-norm minimizer `(1/2, \dots, 1/2)`, and
  closed-form Tikhonov trajectory `((2 + \varepsilon(t))^{-1}, \dots, (2 + \varepsilon(t))^{-1})`.
* **Joint full-pipeline `(TRIGS)` witnesses**:
  `Papers.arxiv_2108_00203.benchmarkObj_trigs_joint_witness`
  for all `\delta > 0`, `0 < p < 2`, `t_0 > 0`, and `(x_0, v_0)`, and
  `Papers.arxiv_2108_00203.benchmarkObj_two_thirds_witness` at the compromise exponent `p = 2 /
  3`.

## Main declarations

* `Papers.arxiv_2108_00203.benchmarkObj`, `Papers.arxiv_2108_00203.benchmarkObj_def`,
  `Papers.arxiv_2108_00203.benchmarkObj_apply`, `Papers.arxiv_2108_00203.benchmarkMinNorm`,
  `Papers.arxiv_2108_00203.benchmarkMinNorm_def`,
  `Papers.arxiv_2108_00203.benchmarkMinNorm_apply`.
* `Papers.arxiv_2108_00203.benchmarkObj_nonneg`,
  `Papers.arxiv_2108_00203.benchmarkObj_benchmarkMinNorm`,
  `Papers.arxiv_2108_00203.convexOn_benchmarkObj`,
  `Papers.arxiv_2108_00203.contDiff_top_benchmarkObj`,
  `Papers.arxiv_2108_00203.contDiff_benchmarkObj`,
  `Papers.arxiv_2108_00203.hasGradientAt_benchmarkObj`,
  `Papers.arxiv_2108_00203.gradient_benchmarkObj`,
  `Papers.arxiv_2108_00203.gradient_benchmarkObj_apply`,
  `Papers.arxiv_2108_00203.norm_gradient_benchmarkObj_sub_le`,
  `Papers.arxiv_2108_00203.isLipschitzOnBounded_gradient_benchmarkObj`.
* `Papers.arxiv_2108_00203.argminSet_benchmarkObj`,
  `Papers.arxiv_2108_00203.isConvexC1Min_benchmarkObj`,
  `Papers.arxiv_2108_00203.not_strongConvexOn_benchmarkObj`,
  `Papers.arxiv_2108_00203.trigsMinNorm_benchmarkObj`,
  `Papers.arxiv_2108_00203.sInf_range_benchmarkObj`,
  `Papers.arxiv_2108_00203.trigsTikhonovPoint_benchmarkObj`.
* `Papers.arxiv_2108_00203.benchmarkObj_trigs_joint_witness`,
  `Papers.arxiv_2108_00203.benchmarkObj_two_thirds_witness`.

## Source correspondence

* `ABCR_Strong_Tikhonov_July_30_2021-JDE.tex`, Section 5
  (`\label{num}`, lines 1154–1179):
  - 20D benchmark objective, affine minimizer set, minimum-norm projection, and Tikhonov curve
    (lines 1156–1163): `benchmarkObj`, `benchmarkMinNorm`, `convexOn_benchmarkObj`,
    `not_strongConvexOn_benchmarkObj`, `argminSet_benchmarkObj`, `isConvexC1Min_benchmarkObj`,
    `trigsMinNorm_benchmarkObj`, `trigsTikhonovPoint_benchmarkObj`.
  - Polynomial schedule `\varepsilon(t) = t^{-p}` and `p = 2 / 3` compromise convergence rates
    (lines 1168–1176): `benchmarkObj_trigs_joint_witness`, `benchmarkObj_two_thirds_witness`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2108_00203

/-! ### 1. Twenty-dimensional benchmark objective and minimum-norm vector -/

/-- Degenerate convex quadratic benchmark objective on `EuclideanSpace ℝ (Fin 20)` given by
`f(x) = \frac{1}{2} \sum_{i=0}^{9} (x_{2i} + x_{2i+1} - 1)^2`. -/
@[expose] def benchmarkObj (x : EuclideanSpace ℝ (Fin 20)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 10, (x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩ - 1) ^ 2

/-- Function-level defining formula for `Papers.arxiv_2108_00203.benchmarkObj`. -/
theorem benchmarkObj_def :
    benchmarkObj = fun x : EuclideanSpace ℝ (Fin 20) ↦
      (1 / 2 : ℝ) * ∑ i : Fin 10, (x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩ - 1) ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2108_00203.benchmarkObj`. -/
@[simp, grind =]
theorem benchmarkObj_apply (x : EuclideanSpace ℝ (Fin 20)) :
    benchmarkObj x =
      (1 / 2 : ℝ) * ∑ i : Fin 10, (x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩ - 1) ^ 2 :=
  rfl

/-- Constant vector `(1/2, \dots, 1/2)` in `EuclideanSpace ℝ (Fin 20)`, which is the minimum-norm
global minimizer of `benchmarkObj`. -/
@[expose] def benchmarkMinNorm : EuclideanSpace ℝ (Fin 20) :=
  WithLp.toLp 2 (fun _ : Fin 20 ↦ (1 / 2 : ℝ))

/-- Defining formula for `Papers.arxiv_2108_00203.benchmarkMinNorm`. -/
theorem benchmarkMinNorm_def :
    benchmarkMinNorm = WithLp.toLp 2 (fun _ : Fin 20 ↦ (1 / 2 : ℝ)) := rfl

/-- Coordinate evaluation formula for `Papers.arxiv_2108_00203.benchmarkMinNorm`. -/
@[simp, grind =] theorem benchmarkMinNorm_apply (k : Fin 20) : benchmarkMinNorm k = (1 / 2 : ℝ) :=
  rfl

/-! ### 2. Analytic, variational, and Tikhonov properties -/

private def fin10ProdFin2EquivFin20 : Fin 10 × Fin 2 ≃ Fin 20 where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv k := by ext; dsimp; omega

private lemma sum_fin20_pairs (F : Fin 20 → ℝ) :
    (∑ k : Fin 20, F k) =
      ∑ i : Fin 10, (F ⟨2 * i.val, by omega⟩ + F ⟨2 * i.val + 1, by omega⟩) := by
  rw [← fin10ProdFin2EquivFin20.sum_comp F, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]; rfl

private lemma fin20_partner_lt (k : Fin 20) :
    (if k.val % 2 = 0 then k.val + 1 else k.val - 1) < 20 := by
  split_ifs <;> omega

private lemma fin20_partner_even (i : Fin 10) :
    (⟨if (2 * i.val) % 2 = 0 then 2 * i.val + 1 else 2 * i.val - 1,
      fin20_partner_lt ⟨2 * i.val, by omega⟩⟩ : Fin 20) = ⟨2 * i.val + 1, by omega⟩ := by
  ext; have heven : (2 * i.val) % 2 = 0 := by omega
  simp [heven]

private lemma fin20_partner_odd (i : Fin 10) :
    (⟨if (2 * i.val + 1) % 2 = 0 then (2 * i.val + 1) + 1 else (2 * i.val + 1) - 1,
      fin20_partner_lt ⟨2 * i.val + 1, by omega⟩⟩ : Fin 20) = ⟨2 * i.val, by omega⟩ := by
  ext; simp

/-- `benchmarkObj` is nonnegative everywhere on `EuclideanSpace ℝ (Fin 20)`. -/
theorem benchmarkObj_nonneg (x : EuclideanSpace ℝ (Fin 20)) : 0 ≤ benchmarkObj x := by
  rw [benchmarkObj_apply]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `benchmarkObj` vanishes at `benchmarkMinNorm`. -/
theorem benchmarkObj_benchmarkMinNorm : benchmarkObj benchmarkMinNorm = 0 := by
  rw [benchmarkObj_apply]; simp only [benchmarkMinNorm_apply]; norm_num

/-- `benchmarkObj` is globally convex on `Set.univ`. -/
theorem convexOn_benchmarkObj : ConvexOn ℝ Set.univ benchmarkObj := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [benchmarkObj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [mul_left_comm a (1 / 2 : ℝ), mul_left_comm b (1 / 2 : ℝ), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set u := x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩ - 1
  set v := y ⟨2 * i.val, by omega⟩ + y ⟨2 * i.val + 1, by omega⟩ - 1
  have hid : a * x ⟨2 * i.val, by omega⟩ + b * y ⟨2 * i.val, by omega⟩ +
      (a * x ⟨2 * i.val + 1, by omega⟩ + b * y ⟨2 * i.val + 1, by omega⟩) - 1 = a * u + b * v := by
    calc _ = a * (x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩) +
          b * (y ⟨2 * i.val, by omega⟩ + y ⟨2 * i.val + 1, by omega⟩) - (a + b) := by
          rw [hab]; ring
      _ = a * u + b * v := by dsimp only [u, v]; ring
  rw [hid]
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    conv_lhs => rw [← mul_one (a * u ^ 2), ← mul_one (b * v ^ 2), ← hab]
    ring
  nlinarith [sq_nonneg (u - v), mul_nonneg ha hb]

/-- `benchmarkObj` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 20)`. -/
theorem contDiff_top_benchmarkObj : ContDiff ℝ ⊤ benchmarkObj := by
  have hp (k : Fin 20) : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 20) ↦ x k) := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  rw [benchmarkObj_def]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  exact (((hp ⟨2 * i.val, by omega⟩).add (hp ⟨2 * i.val + 1, by omega⟩)).sub contDiff_const).pow 2

/-- `benchmarkObj` is of class `C¹` on `EuclideanSpace ℝ (Fin 20)`. -/
theorem contDiff_benchmarkObj : ContDiff ℝ 1 benchmarkObj :=
  contDiff_top_benchmarkObj.of_le le_top

/-- Explicit pointwise `HasGradientAt` formula for `benchmarkObj` on `EuclideanSpace ℝ (Fin 20)`. -/
theorem hasGradientAt_benchmarkObj (x : EuclideanSpace ℝ (Fin 20)) :
    HasGradientAt benchmarkObj
      (WithLp.toLp 2 (fun k : Fin 20 ↦
        x k + x ⟨if k.val % 2 = 0 then k.val + 1 else k.val - 1, by split_ifs <;> omega⟩ - 1))
      x := by
  let p : Fin 20 → (EuclideanSpace ℝ (Fin 20) →L[ℝ] ℝ) := EuclideanSpace.proj
  have hp (k : Fin 20) (w : EuclideanSpace ℝ (Fin 20)) : p k w = w k := by simp [p]
  have hterm (i : Fin 10) :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 20) ↦
          (1 / 2 : ℝ) * (z ⟨2 * i.val, by omega⟩ + z ⟨2 * i.val + 1, by omega⟩ - 1) ^ 2)
        ((x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩ - 1) •
          (p ⟨2 * i.val, by omega⟩ + p ⟨2 * i.val + 1, by omega⟩)) x := by
    have hlin : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 20) ↦
          z ⟨2 * i.val, by omega⟩ + z ⟨2 * i.val + 1, by omega⟩ - 1)
        (p ⟨2 * i.val, by omega⟩ + p ⟨2 * i.val + 1, by omega⟩) x :=
      (((p ⟨2 * i.val, by omega⟩).hasFDerivAt (x := x)).add
        ((p ⟨2 * i.val + 1, by omega⟩).hasFDerivAt (x := x))).sub_const 1
    refine ((hlin.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext w; simp only [smul_apply, add_apply, smul_eq_mul, nsmul_eq_mul, hp]; ring
  have hsum_eq : benchmarkObj = fun z : EuclideanSpace ℝ (Fin 20) ↦
      ∑ i : Fin 10,
        (1 / 2 : ℝ) * (z ⟨2 * i.val, by omega⟩ + z ⟨2 * i.val + 1, by omega⟩ - 1) ^ 2 := by
    ext z; rw [benchmarkObj_apply, Finset.mul_sum]
  have hfd : HasFDerivAt benchmarkObj
      (∑ i : Fin 10, (x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩ - 1) •
        (p ⟨2 * i.val, by omega⟩ + p ⟨2 * i.val + 1, by omega⟩)) x := by
    rw [hsum_eq]; exact HasFDerivAt.fun_sum fun i _ ↦ hterm i
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hfd.congr_fderiv ?_
  ext w
  rw [sum_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, sum_fin20_pairs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_apply, add_apply, smul_eq_mul, hp, RCLike.inner_apply, conj_trivial,
    fin20_partner_even, fin20_partner_odd]
  ring

/-- Explicit vector formula for `gradient benchmarkObj x`. -/
theorem gradient_benchmarkObj (x : EuclideanSpace ℝ (Fin 20)) :
    gradient benchmarkObj x =
      WithLp.toLp 2 (fun k : Fin 20 ↦
        x k + x ⟨if k.val % 2 = 0 then k.val + 1 else k.val - 1, by split_ifs <;> omega⟩ - 1) :=
  (hasGradientAt_benchmarkObj x).gradient

/-- Coordinate evaluation formula for `gradient benchmarkObj x`. -/
@[simp, grind =]
theorem gradient_benchmarkObj_apply (x : EuclideanSpace ℝ (Fin 20)) (k : Fin 20) :
    gradient benchmarkObj x k =
      x k + x ⟨if k.val % 2 = 0 then k.val + 1 else k.val - 1, by split_ifs <;> omega⟩ - 1 := by
  rw [gradient_benchmarkObj]

/-- `gradient benchmarkObj` is globally `2`-Lipschitz on `EuclideanSpace ℝ (Fin 20)`. -/
theorem norm_gradient_benchmarkObj_sub_le (x y : EuclideanSpace ℝ (Fin 20)) :
    ‖gradient benchmarkObj x - gradient benchmarkObj y‖ ≤ 2 * ‖x - y‖ := by
  have hsq : ‖gradient benchmarkObj x - gradient benchmarkObj y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      sum_fin20_pairs, sum_fin20_pairs, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, gradient_benchmarkObj_apply, Real.norm_eq_abs, sq_abs,
      fin20_partner_even, fin20_partner_odd]
    set a := x ⟨2 * i.val, by omega⟩ - y ⟨2 * i.val, by omega⟩
    set b := x ⟨2 * i.val + 1, by omega⟩ - y ⟨2 * i.val + 1, by omega⟩
    have hlhs :
        (x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩ - 1 -
          (y ⟨2 * i.val, by omega⟩ + y ⟨2 * i.val + 1, by omega⟩ - 1)) ^ 2 +
        (x ⟨2 * i.val + 1, by omega⟩ + x ⟨2 * i.val, by omega⟩ - 1 -
          (y ⟨2 * i.val + 1, by omega⟩ + y ⟨2 * i.val, by omega⟩ - 1)) ^ 2 =
        2 * (a + b) ^ 2 := by dsimp only [a, b]; ring
    rw [hlhs]; nlinarith [sq_nonneg (a - b)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- `gradient benchmarkObj` is Lipschitz on bounded sets (`IsLipschitzOnBounded`). -/
theorem isLipschitzOnBounded_gradient_benchmarkObj :
    IsLipschitzOnBounded (gradient benchmarkObj) :=
  isLipschitzOnBounded_iff.mpr fun _ ↦
    ⟨2, by norm_num, fun x _ y _ ↦ norm_gradient_benchmarkObj_sub_le x y⟩

/-- Exact characterization of the global minimizer set of `benchmarkObj` as the 10-dimensional
affine subspace `{x | ∀ i : Fin 10, x_{2i} + x_{2i+1} = 1}`. -/
theorem argminSet_benchmarkObj :
    ConvexTikhonov.argminSet (fun x ↦ (benchmarkObj x : EReal)) =
      {x : EuclideanSpace ℝ (Fin 20) |
        ∀ i : Fin 10, x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩ = 1} := by
  ext x
  rw [ConvexTikhonov.mem_argminSet_coe_iff, isMinOn_univ_iff, Set.mem_ofPred_eq]
  constructor
  · intro hmin i
    have hle : benchmarkObj x ≤ 0 := by
      simpa only [benchmarkObj_benchmarkMinNorm] using hmin benchmarkMinNorm
    rw [benchmarkObj_apply] at hle
    have hsum_eq :
        ∑ j : Fin 10, (x ⟨2 * j.val, by omega⟩ + x ⟨2 * j.val + 1, by omega⟩ - 1) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hi_sq : (x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩ - 1) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_eq i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi_sq]
  · intro hx y
    have hx0 : benchmarkObj x = 0 := by rw [benchmarkObj_apply]; simp [hx]
    rw [hx0]; exact benchmarkObj_nonneg y

/-- `benchmarkObj` satisfies the standing objective assumptions `IsConvexC1Min`. -/
theorem isConvexC1Min_benchmarkObj : IsConvexC1Min benchmarkObj := by
  refine isConvexC1Min_iff.mpr ⟨convexOn_benchmarkObj, contDiff_benchmarkObj, benchmarkMinNorm, ?_⟩
  rw [argminSet_benchmarkObj, Set.mem_ofPred_eq]
  intro i; simp only [benchmarkMinNorm_apply]; norm_num

/-- `benchmarkObj` fails to be `\mu`-strongly convex on `Set.univ` for every positive modulus
`\mu > 0`. -/
theorem not_strongConvexOn_benchmarkObj {μ : ℝ} (hμ : 0 < μ) :
    ¬ StrongConvexOn Set.univ μ benchmarkObj := by
  intro hsc
  obtain ⟨xStar, -, huniq⟩ :=
    ConvexTikhonov.strongConvexOn_existsUnique_isMinOn_of_continuous hμ hsc
      contDiff_benchmarkObj.continuous
  let xAlt : EuclideanSpace ℝ (Fin 20) :=
    WithLp.toLp 2 (fun k : Fin 20 ↦ if k.val % 2 = 0 then (1 : ℝ) else 0)
  have hxAlt_min : IsMinOn benchmarkObj Set.univ xAlt := by
    rw [← ConvexTikhonov.mem_argminSet_coe_iff, argminSet_benchmarkObj, Set.mem_ofPred_eq]
    intro i; have heven : (2 * i.val) % 2 = 0 := by omega
    simp [xAlt, heven]
  have hbm_min : IsMinOn benchmarkObj Set.univ benchmarkMinNorm := by
    rw [← ConvexTikhonov.mem_argminSet_coe_iff, argminSet_benchmarkObj, Set.mem_ofPred_eq]
    intro i; simp only [benchmarkMinNorm_apply]; norm_num
  have heq : xAlt = benchmarkMinNorm :=
    (huniq xAlt hxAlt_min).trans (huniq benchmarkMinNorm hbm_min).symm
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 20) ↦ z 0) heq
  norm_num [xAlt] at h0

/-- The minimum-norm global minimizer `trigsMinNorm benchmarkObj` equals `benchmarkMinNorm`
(`(1/2, \dots, 1/2)`). -/
theorem trigsMinNorm_benchmarkObj :
    trigsMinNorm benchmarkObj = benchmarkMinNorm := by
  have hf := isConvexC1Min_benchmarkObj
  have hbm_mem :
      benchmarkMinNorm ∈ ConvexTikhonov.argminSet (fun x ↦ (benchmarkObj x : EReal)) := by
    rw [argminSet_benchmarkObj, Set.mem_ofPred_eq]
    intro i; simp only [benchmarkMinNorm_apply]; norm_num
  have hnorm_le : ∀ y ∈ ConvexTikhonov.argminSet (fun x ↦ (benchmarkObj x : EReal)),
      ‖benchmarkMinNorm‖ ≤ ‖y‖ := by
    intro y hy
    rw [argminSet_benchmarkObj, Set.mem_ofPred_eq] at hy
    have hsq : ‖benchmarkMinNorm‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, sum_fin20_pairs, sum_fin20_pairs]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [benchmarkMinNorm_apply, Real.norm_eq_abs, sq_abs]
      have hid : y ⟨2 * i.val, by omega⟩ ^ 2 + y ⟨2 * i.val + 1, by omega⟩ ^ 2 =
          ((y ⟨2 * i.val, by omega⟩ + y ⟨2 * i.val + 1, by omega⟩) ^ 2 +
            (y ⟨2 * i.val, by omega⟩ - y ⟨2 * i.val + 1, by omega⟩) ^ 2) / 2 := by ring
      rw [hid, hy i]
      nlinarith [sq_nonneg (y ⟨2 * i.val, by omega⟩ - y ⟨2 * i.val + 1, by omega⟩)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg y) hsq
  rw [trigsMinNorm_def]
  exact ((ConvexTikhonov.eq_minNormArgmin_iff ⟨benchmarkMinNorm, hbm_mem⟩
    hf.isComplete_argminSet hf.convex_argminSet).mpr ⟨hbm_mem, hnorm_le⟩).symm

/-- Global infimal value `sInf (Set.range benchmarkObj) = 0`. -/
theorem sInf_range_benchmarkObj : sInf (Set.range benchmarkObj) = 0 := by
  rw [sInf_range_eq_trigsMinNorm isConvexC1Min_benchmarkObj, trigsMinNorm_benchmarkObj,
    benchmarkObj_benchmarkMinNorm]

/-- Closed-form Tikhonov point of `benchmarkObj` whenever `0 < ε t`:
`trigsTikhonovPoint benchmarkObj ε t = ((2 + ε t)⁻¹, \dots, (2 + ε t)⁻¹)`. -/
theorem trigsTikhonovPoint_benchmarkObj {ε : ℝ → ℝ} {t : ℝ} (hε : 0 < ε t) :
    trigsTikhonovPoint benchmarkObj ε t = WithLp.toLp 2 (fun _ : Fin 20 ↦ (2 + ε t)⁻¹) := by
  symm
  rw [trigsTikhonovPoint_apply]
  refine ConvexTikhonov.eq_tikhonovPoint_of_grad_add_smul_eq_zero convexOn_benchmarkObj
    hasGradientAt_benchmarkObj hε ?_
  have h2e : 2 + ε t ≠ 0 := by linarith
  ext k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  field_simp [h2e]; ring

/-! ### 3. Joint full-pipeline `(TRIGS)` non-vacuity witnesses -/

/-- **Joint intended-domain non-vacuity witness for the `(TRIGS)` pipeline**:
for any `\delta > 0`, `0 < p < 2`, `t_0 > 0`, and initial state
`(x_0, v_0) : EuclideanSpace ℝ (Fin 20) × EuclideanSpace ℝ (Fin 20)`, there exists a globally
unique `(TRIGS)` trajectory `x` on `[t_0, +\infty)` for the 20-dimensional non-strongly-convex
objective `benchmarkObj` with polynomial Tikhonov schedule `\varepsilon(t) = t^{-p}` satisfying
simultaneously global energy monotonicity, finite viscous dissipation, the `(\mathcal{H}_1)`
Lyapunov bound, `O(t^{-p})` objective-value decay, `O(t^{-(2-p)/2})` squared distance decay to the
Tikhonov curve, and strong convergence to `benchmarkMinNorm`. -/
theorem benchmarkObj_trigs_joint_witness {δ p t₀ : ℝ} (hδ : 0 < δ) (hp₀ : 0 < p) (hp₂ : p < 2)
    (ht₀ : 0 < t₀) (x₀ v₀ : EuclideanSpace ℝ (Fin 20)) :
    ∃ x x' x'' : ℝ → EuclideanSpace ℝ (Fin 20),
      x t₀ = x₀ ∧ x' t₀ = v₀ ∧
      IsTrigsSol benchmarkObj (fun t ↦ t ^ (-p)) δ x x' x'' t₀ ∧
      (∀ y y' y'' : ℝ → EuclideanSpace ℝ (Fin 20),
        y t₀ = x₀ → y' t₀ = v₀ →
        IsTrigsSol benchmarkObj (fun t ↦ t ^ (-p)) δ y y' y'' t₀ →
        ∀ t ≥ t₀, y t = x t ∧ y' t = x' t ∧ y'' t = x'' t) ∧
      AntitoneOn (trigsGlobalEnergy benchmarkObj (fun t ↦ t ^ (-p)) x x') (Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ Real.sqrt (t ^ (-p)) * ‖x' t‖ ^ 2) (Set.Ici t₀) volume ∧
      (∃ a c lam t₁,
        IsControlledDecayH1 δ lam a c (fun t ↦ t ^ (-p)) t₀ t₁ ∧
        ∀ t ≥ t₁,
          lyapunovEnergy benchmarkObj (fun s ↦ s ^ (-p))
              (fun s ↦ lam * Real.sqrt (s ^ (-p))) x x' t ≤
            lyapEnergyRhs δ lam a c (fun s ↦ s ^ (-p)) t₀ t₁
              (‖trigsMinNorm benchmarkObj‖ ^ 2)
              (lyapunovEnergy benchmarkObj (fun s ↦ s ^ (-p))
                (fun s ↦ lam * Real.sqrt (s ^ (-p))) x x' t₁) t) ∧
      Asymptotics.IsBigO atTop
        (fun t ↦ benchmarkObj (x t) - sInf (Set.range benchmarkObj)) (fun t ↦ t ^ (-p)) ∧
      Asymptotics.IsBigO atTop
        (fun t ↦ ‖x t - trigsTikhonovPoint benchmarkObj (fun s ↦ s ^ (-p)) t‖ ^ 2)
        (fun t ↦ t ^ (-((2 - p) / 2))) ∧
      Tendsto x atTop (𝓝 benchmarkMinNorm) := by
  have hf := isConvexC1Min_benchmarkObj
  have hLip := isLipschitzOnBounded_gradient_benchmarkObj
  let ε : ℝ → ℝ := fun t ↦ t ^ (-p)
  have hε : IsTikhonovSchedule ε t₀ := isTikhonovSchedule_rpow_neg hp₀ ht₀
  obtain ⟨x, x', x'', hx₀, hv₀, hsol, hanti, hint, huniq⟩ :=
    existsUnique_trigsSol hf hLip hε hδ x₀ v₀
  obtain ⟨a, c, lam, t₁, hH1⟩ := exists_h1_rpow_neg hδ hp₀ hp₂ ht₀
  let τ : ℝ → ℝ := fun s ↦ lam * Real.sqrt (ε s)
  have hlyap : ∀ t ≥ t₁, lyapunovEnergy benchmarkObj ε τ x x' t ≤
      lyapEnergyRhs δ lam a c ε t₀ t₁ (‖trigsMinNorm benchmarkObj‖ ^ 2)
        (lyapunovEnergy benchmarkObj ε τ x x' t₁) t :=
    fun t ht ↦ trigs_lyapunov_bound hf hH1 hsol ht
  have he₁_nn : 0 ≤ lyapunovEnergy benchmarkObj ε τ x x' t₁ :=
    lyapunovEnergy_nonneg hf.convexOn hf.continuous τ x x' (hε.pos hH1.le_start)
  obtain ⟨t₂, ht₁₂, C, hC, hrhs_bound⟩ :=
    lyapEnergyRhs_rpow_neg_bound hp₀ hp₂ ht₀ hH1 (sq_nonneg _) he₁_nn
  have hE_bound (t : ℝ) (ht : max t₂ 1 ≤ t) :
      lyapunovEnergy benchmarkObj ε τ x x' t ≤ C * t ^ (-(p + 2) / 2) :=
    (hlyap t (ht₁₂.trans ((le_max_left _ _).trans ht))).trans
      (hrhs_bound t ((le_max_left _ _).trans ht))
  have hE_div_bound (t : ℝ) (ht : max t₂ 1 ≤ t) :
      lyapunovEnergy benchmarkObj ε τ x x' t / ε t ≤ C * t ^ (-((2 - p) / 2)) := by
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht)
    have hdiv := div_le_div_of_nonneg_right (hE_bound t ht) (Real.rpow_pos_of_pos ht_pos (-p)).le
    have hexp : C * t ^ (-(p + 2) / 2) / t ^ (-p) = C * t ^ (-((2 - p) / 2)) := by
      rw [mul_div_assoc, ← Real.rpow_sub ht_pos]; congr 2; ring
    exact hdiv.trans_eq hexp
  have hval_O : Asymptotics.IsBigO atTop
      (fun t ↦ benchmarkObj (x t) - sInf (Set.range benchmarkObj)) (fun t ↦ t ^ (-p)) := by
    refine Asymptotics.IsBigO.of_bound (C + ‖trigsMinNorm benchmarkObj‖ ^ 2 / 2) ?_
    filter_upwards [eventually_ge_atTop (max t₂ 1)] with t ht
    have ht₀_le : t₀ ≤ t := hH1.le_start.trans (ht₁₂.trans ((le_max_left _ _).trans ht))
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht1
    have hgap_nn : 0 ≤ benchmarkObj (x t) - sInf (Set.range benchmarkObj) := by
      rw [sInf_range_benchmarkObj, sub_zero]; exact benchmarkObj_nonneg (x t)
    have hpow_le : t ^ (-(p + 2) / 2) ≤ t ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have hval_le := sub_sInf_le_lyapunovEnergy_add hf τ x x' (hε.pos ht₀_le)
    have hE_le : lyapunovEnergy benchmarkObj ε τ x x' t ≤ C * t ^ (-p) :=
      (hE_bound t ht).trans (mul_le_mul_of_nonneg_left hpow_le hC.le)
    rw [Real.norm_of_nonneg hgap_nn, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le (-p))]
    dsimp only [ε] at hval_le; linarith
  have hdist_O : Asymptotics.IsBigO atTop
      (fun t ↦ ‖x t - trigsTikhonovPoint benchmarkObj ε t‖ ^ 2)
      (fun t ↦ t ^ (-((2 - p) / 2))) := by
    refine Asymptotics.IsBigO.of_bound (2 * C) ?_
    filter_upwards [eventually_ge_atTop (max t₂ 1)] with t ht
    have ht₀_le : t₀ ≤ t := hH1.le_start.trans (ht₁₂.trans ((le_max_left _ _).trans ht))
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht)
    have hdist_le := norm_sub_trigsTikhonovPoint_sq_le hf.convexOn hf.continuous τ x x'
      (hε.pos ht₀_le)
    have hdiv_le := hE_div_bound t ht
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    rw [mul_div_assoc] at hdist_le; linarith
  have htend : Tendsto x atTop (𝓝 benchmarkMinNorm) := by
    have hlim_rhs : Tendsto (fun t : ℝ ↦ C * t ^ (-((2 - p) / 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < (2 - p) / 2)).const_mul C
    have hlim_div : Tendsto (fun t ↦ lyapunovEnergy benchmarkObj ε τ x x' t / ε t)
        atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hlim_rhs
      · filter_upwards [eventually_ge_atTop t₀] with t ht
        exact div_nonneg (lyapunovEnergy_nonneg hf.convexOn hf.continuous τ x x' (hε.pos ht))
          (hε.pos ht).le
      · filter_upwards [eventually_ge_atTop (max t₂ 1)] with t ht
        exact hE_div_bound t ht
    rw [← trigsMinNorm_benchmarkObj]
    exact tendsto_trigsMinNorm_of_tendsto_lyapunovEnergy_div hf hε hlim_div
  exact ⟨x, x', x'', hx₀, hv₀, hsol, huniq, hanti, hint, ⟨a, c, lam, t₁, hH1, hlyap⟩,
    hval_O, hdist_O, htend⟩

/-- **Compromise-exponent instantiation at `p = 2 / 3`, `\delta = 1`, `t_0 = 1`, `(0, 0)`**:
unique global non-stationary `(TRIGS)` trajectory on `[1, +\infty)` for `benchmarkObj` with
`\varepsilon(t) = t^{-2/3}`, achieving the balanced `O(t^{-2/3})` rate for both `benchmarkObj (x t)`
and `‖x t - trigsTikhonovPoint benchmarkObj (fun s ↦ s ^ (-(2 / 3 : ℝ))) t‖ ^ 2`, and converging
strongly to `benchmarkMinNorm ≠ 0`. -/
theorem benchmarkObj_two_thirds_witness :
    benchmarkMinNorm ≠ 0 ∧ ∃ x x' x'' : ℝ → EuclideanSpace ℝ (Fin 20),
      x 1 = 0 ∧ x' 1 = 0 ∧ IsTrigsSol benchmarkObj (fun t ↦ t ^ (-(2 / 3 : ℝ))) 1 x x' x'' 1 ∧
      (∀ y y' y'' : ℝ → EuclideanSpace ℝ (Fin 20), y 1 = 0 → y' 1 = 0 →
        IsTrigsSol benchmarkObj (fun t ↦ t ^ (-(2 / 3 : ℝ))) 1 y y' y'' 1 →
        ∀ t ≥ 1, y t = x t ∧ y' t = x' t ∧ y'' t = x'' t) ∧
      AntitoneOn (trigsGlobalEnergy benchmarkObj (fun t ↦ t ^ (-(2 / 3 : ℝ))) x x') (Set.Ici 1) ∧
      IntegrableOn (fun t ↦ Real.sqrt (t ^ (-(2 / 3 : ℝ))) * ‖x' t‖ ^ 2) (Set.Ici 1) volume ∧
      Asymptotics.IsBigO atTop (fun t ↦ benchmarkObj (x t)) (fun t ↦ t ^ (-(2 / 3 : ℝ))) ∧
      Asymptotics.IsBigO atTop
        (fun t ↦ ‖x t - trigsTikhonovPoint benchmarkObj (fun s ↦ s ^ (-(2 / 3 : ℝ))) t‖ ^ 2)
        (fun t ↦ t ^ (-(2 / 3 : ℝ))) ∧
      Tendsto x atTop (𝓝 benchmarkMinNorm) := by
  have hne : benchmarkMinNorm ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 20) ↦ z 0) h0
    simp only [benchmarkMinNorm_apply, PiLp.zero_apply] at hc; norm_num at hc
  obtain ⟨x, x', x'', hx₀, hv₀, hsol, huniq, hanti, hint, -, hval_O, hdist_O, htend⟩ :=
    benchmarkObj_trigs_joint_witness (δ := 1) (p := 2 / 3) (t₀ := 1)
      one_pos (by norm_num) (by norm_num) one_pos 0 0
  rw [sInf_range_benchmarkObj] at hval_O; simp only [sub_zero] at hval_O
  rw [show -((2 - (2 / 3 : ℝ)) / 2) = -(2 / 3 : ℝ) by ring] at hdist_O
  exact ⟨hne, x, x', x'', hx₀, hv₀, hsol, huniq, hanti, hint, hval_O, hdist_O, htend⟩

end Papers.arxiv_2108_00203

end
