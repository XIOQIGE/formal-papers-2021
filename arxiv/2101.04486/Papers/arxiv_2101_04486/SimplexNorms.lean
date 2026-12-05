module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Müller, Yurii Nesterov, and Vladimir Shikhman, "Dynamic pricing under nested logit demand",
arXiv:2101.04486 (arXiv:2101.04486v1), https://arxiv.org/abs/2101.04486.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Strong

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Simplex Geometry, Dual $\ell_1 / \ell_\infty$ Strong Smoothness, and Pinsker Bound

Supporting definitions and inequalities for Sections 1–2 of Müller–Nesterov–Shikhman
(`arXiv:2101.04486v1`): the finite $\ell_1$ and $\ell_\infty$ norms on
`EuclideanSpace ℝ (Fin n)` (via `EuclideanSpace.l1Norm` and `‖WithLp.ofLp x‖`), the
$(n - 1)$-dimensional probability simplex $\triangle$ and its barycenter (via `Convex.probSimplex`
and `Convex.simplexBarycenter`), strong smoothness (`IsStronglySmoothLinf`) and $\ell_1$-strong
convexity (`IsStronglyConvexL1`) bridged with `TauCeti.IsSmoothWrt`, `TauCeti.IsStronglyConvexWrt`,
and `TauCeti.IsDualNormPair`, and Pinsker's $\ell_1$ strong-convexity bound for positively weighted
Shannon entropy on $\triangle$.

## Main declarations

* `Papers.«arxiv-2101.04486».l1Norm`, `Papers.«arxiv-2101.04486».linfNorm`,
  `Papers.«arxiv-2101.04486».exists_abs_eq_linfNorm`, `Papers.«arxiv-2101.04486».norm_le_l1Norm`,
  `Papers.«arxiv-2101.04486».linfNorm_le_norm`,
  `Papers.«arxiv-2101.04486».abs_inner_le_l1Norm_mul_linfNorm`,
  `Papers.«arxiv-2101.04486».isDualNormPair_l1Norm_linfNorm`.
* `Papers.«arxiv-2101.04486».probSimplex`, `Papers.«arxiv-2101.04486».simplexBarycenter`,
  `Papers.«arxiv-2101.04486».convex_probSimplex`,
  `Papers.«arxiv-2101.04486».apply_le_one_of_mem_probSimplex`.
* `Papers.«arxiv-2101.04486».IsStronglySmoothLinf`,
  `Papers.«arxiv-2101.04486».IsModulusOfSmoothnessLinf`,
  `Papers.«arxiv-2101.04486».IsStronglySmoothLinf.isSmoothWrt`,
  `Papers.«arxiv-2101.04486».isStronglySmoothLinf_iff_isSmoothWrt_of_convexOn`,
  `Papers.«arxiv-2101.04486».isStronglySmoothLinf_fenchelConjugate_of_isStronglyConvexWrt`.
* `Papers.«arxiv-2101.04486».IsStronglyConvexL1`,
  `Papers.«arxiv-2101.04486».IsModulusOfStrongConvexityL1`,
  `Papers.«arxiv-2101.04486».IsStronglyConvexL1.isStronglyConvexWrt`,
  `Papers.«arxiv-2101.04486».IsStronglyConvexL1.strongConvexOn`,
  `Papers.«arxiv-2101.04486».weighted_negEntropy_strongConvex_l1`,
  `Papers.«arxiv-2101.04486».weighted_negEntropy_strongConvex_l1_apply`,
  `Papers.«arxiv-2101.04486».negEntropy_strongConvex_l1`.

## Source correspondence

From `main.tex` (`arXiv:2101.04486v1`), Sections 1–2:

* Norms and probability simplex $\triangle$ (Section 1).
* Definitions 2.3 and 2.4 (Section 2).
* Weighted-entropy $\ell_1$-strong convexity core step for Lemma 2.5.

## Source notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2101_04486

open Finset Real MeasureTheory InformationTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

section NormsAndSimplex
variable {n : ℕ}

/-- $\ell_1$ norm $\|x\|_1 = \sum_i |x_i|$ on `EuclideanSpace ℝ (Fin n)`. -/
abbrev l1Norm (x : EuclideanSpace ℝ (Fin n)) : ℝ := EuclideanSpace.l1Norm x

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def (x : EuclideanSpace ℝ (Fin n)) : l1Norm x = ∑ i : Fin n, |x i| :=
  EuclideanSpace.l1Norm_def x

/-- Evaluation formula for `l1Norm`. -/
@[simp, grind =]
theorem l1Norm_apply (x : EuclideanSpace ℝ (Fin n)) : l1Norm x = ∑ i : Fin n, |x i| :=
  EuclideanSpace.l1Norm_def x

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ l1Norm x :=
  EuclideanSpace.l1Norm_nonneg x

/-- Euclidean norm is at most the $\ell_1$ norm: `‖x‖ ≤ l1Norm x`. -/
theorem norm_le_l1Norm (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ l1Norm x :=
  EuclideanSpace.norm_le_l1Norm x

/-- $\ell_\infty$ norm $\|x\|_\infty = \max_i |x_i|$ on `EuclideanSpace ℝ (Fin n)` (zero when
`n = 0`). -/
abbrev linfNorm (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖WithLp.ofLp x‖

/-- Definitional unfolding of `linfNorm`. -/
theorem linfNorm_def (x : EuclideanSpace ℝ (Fin n)) : linfNorm x = ‖WithLp.ofLp x‖ := rfl

/-- Nonnegativity of `linfNorm`. -/
theorem linfNorm_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ linfNorm x :=
  norm_nonneg (WithLp.ofLp x)

/-- Every coordinate satisfies `|x i| ≤ linfNorm x`. -/
theorem abs_apply_le_linfNorm (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ linfNorm x :=
  EuclideanSpace.abs_apply_le_pi_norm x i

/-- On a nonempty finite coordinate space (`NeZero n`), `linfNorm x` is attained at some
coordinate index. -/
theorem exists_abs_eq_linfNorm [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ∃ i : Fin n, |x i| = linfNorm x :=
  EuclideanSpace.exists_abs_eq_pi_norm x

/-- Evaluation formula for `linfNorm` when `NeZero n`. -/
@[simp, grind =]
theorem linfNorm_of_pos [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    linfNorm x = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |x i|) := by
  obtain ⟨i, hi⟩ := exists_abs_eq_linfNorm x
  exact le_antisymm
    (hi ▸ Finset.le_sup' (fun j : Fin n ↦ |x j|) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun j _ ↦ abs_apply_le_linfNorm x j)

/-- Hölder inequality `|⟪x, y⟫| ≤ l1Norm x * linfNorm y`. -/
theorem abs_inner_le_l1Norm_mul_linfNorm (x y : EuclideanSpace ℝ (Fin n)) :
    abs ⟪x, y⟫ ≤ l1Norm x * linfNorm y := by
  rw [PiLp.inner_apply]
  calc
    abs (∑ i : Fin n, ⟪x i, y i⟫) ≤ ∑ i : Fin n, abs ⟪x i, y i⟫ :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |x i| * |y i| :=
      Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, abs_mul, mul_comm]
    _ ≤ ∑ i : Fin n, |x i| * linfNorm y :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (abs_apply_le_linfNorm y i) (abs_nonneg _)
    _ = l1Norm x * linfNorm y := by rw [← Finset.sum_mul, l1Norm_def]

/-- Supremum bound `linfNorm x ≤ ‖x‖` relating $\ell_\infty$ and Euclidean norms. -/
theorem linfNorm_le_norm (x : EuclideanSpace ℝ (Fin n)) : linfNorm x ≤ ‖x‖ :=
  EuclideanSpace.pi_norm_le_norm x

/-- The $\ell_1$ and $\ell_\infty$ norms form a dual-norm pair on `EuclideanSpace ℝ (Fin n)`. -/
theorem isDualNormPair_l1Norm_linfNorm :
    TauCeti.IsDualNormPair (l1Norm (n := n)) linfNorm := by
  refine TauCeti.IsDualNormPair.of_exists_dual_eq l1Norm_nonneg linfNorm_nonneg
    EuclideanSpace.l1Norm_smul
    (fun c v ↦ by simp only [linfNorm, WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs])
    (fun x v ↦ (le_abs_self _).trans (abs_inner_le_l1Norm_mul_linfNorm x v))
    (fun x ↦ ?_) (fun v ↦ ?_)
  · refine ⟨WithLp.toLp 2 (fun i : Fin n ↦ Real.signOne (x i)), ?_, ?_⟩
    · rw [linfNorm, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; simp [Real.norm_eq_abs]
    · rw [PiLp.inner_apply, l1Norm_def]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply]
  · by_cases hn : n = 0
    · subst hn
      have hv0 : v = 0 := Subsingleton.elim _ _
      subst hv0
      have hle : linfNorm (0 : EuclideanSpace ℝ (Fin 0)) ≤ 0 := by
        have h := linfNorm_le_norm (0 : EuclideanSpace ℝ (Fin 0))
        rwa [norm_zero] at h
      exact ⟨0, by simp, le_antisymm (linfNorm_nonneg 0) hle⟩
    · have : NeZero n := ⟨hn⟩
      obtain ⟨i₀, hi₀⟩ := exists_abs_eq_linfNorm v
      refine ⟨Real.signOne (v i₀) • EuclideanSpace.single i₀ (1 : ℝ), ?_, ?_⟩
      · simp only [l1Norm, EuclideanSpace.l1Norm_smul, Real.abs_signOne, one_mul,
          EuclideanSpace.l1Norm_single, abs_one, le_refl]
      · rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
        simp [hi₀]

/-- The $(n - 1)$-dimensional probability simplex $\triangle \subset \mathbb{R}^n$. -/
abbrev probSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := Convex.probSimplex (Fin n)

/-- Barycenter `(1 / n, ..., 1 / n)` of `probSimplex n`. -/
abbrev simplexBarycenter (n : ℕ) : EuclideanSpace ℝ (Fin n) := Convex.simplexBarycenter (Fin n)

/-- Definitional unfolding of `probSimplex`. -/
theorem probSimplex_def (n : ℕ) :
    probSimplex n = {q | (∀ i, 0 ≤ q i) ∧ ∑ i : Fin n, q i = 1} :=
  Convex.probSimplex_def (Fin n)

/-- Membership characterization for `probSimplex`. -/
@[grind =]
theorem mem_probSimplex_iff {q : EuclideanSpace ℝ (Fin n)} :
    q ∈ probSimplex n ↔ (∀ i, 0 ≤ q i) ∧ ∑ i : Fin n, q i = 1 :=
  Convex.mem_probSimplex_iff

/-- Convexity of the probability simplex `probSimplex n`. -/
theorem convex_probSimplex (n : ℕ) : Convex ℝ (probSimplex n) :=
  Convex.convex_probSimplex (Fin n)

/-- Every simplex vector satisfies `q i ≤ 1`. -/
theorem apply_le_one_of_mem_probSimplex {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ probSimplex n)
    (i : Fin n) : q i ≤ 1 :=
  Convex.coord_le_one_of_mem_probSimplex hq i

/-- Coordinate evaluation of `simplexBarycenter n`. -/
theorem simplexBarycenter_apply (n : ℕ) (i : Fin n) :
    simplexBarycenter n i = (n : ℝ)⁻¹ := by
  simp

/-- For `NeZero n`, `simplexBarycenter n` lies in `probSimplex n`. -/
theorem simplexBarycenter_mem_probSimplex [NeZero n] :
    simplexBarycenter n ∈ probSimplex n :=
  Convex.simplexBarycenter_mem_probSimplex

/-- Strong smoothness of `E : EuclideanSpace ℝ (Fin n) → ℝ` with modulus `B ≥ 0` with respect to
$\|\cdot\|_\infty$ (measured via the dual $\ell_1$ norm of the gradient):
$\|\nabla E(v) - \nabla E(\bar v)\|_1 \le B \|v - \bar v\|_\infty$. -/
def IsStronglySmoothLinf (B : ℝ) (E : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 ≤ B ∧ Differentiable ℝ E ∧
    ∀ v w : EuclideanSpace ℝ (Fin n), l1Norm (gradient E v - gradient E w) ≤ B * linfNorm (v - w)

/-- Definitional unfolding of `IsStronglySmoothLinf`. -/
theorem isStronglySmoothLinf_def (B : ℝ) (E : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStronglySmoothLinf B E = (0 ≤ B ∧ Differentiable ℝ E ∧
      ∀ v w : EuclideanSpace ℝ (Fin n),
        l1Norm (gradient E v - gradient E w) ≤ B * linfNorm (v - w)) := by
  rw [IsStronglySmoothLinf]

/-- Characterization of `IsStronglySmoothLinf`. -/
@[simp, grind =]
theorem isStronglySmoothLinf_iff {B : ℝ} {E : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStronglySmoothLinf B E ↔
      0 ≤ B ∧ Differentiable ℝ E ∧
      ∀ v w : EuclideanSpace ℝ (Fin n),
        l1Norm (gradient E v - gradient E w) ≤ B * linfNorm (v - w) := by
  rw [IsStronglySmoothLinf]

/-- Any function strongly smooth in $\|\cdot\|_\infty$ (`IsStronglySmoothLinf B E`) satisfies
`TauCeti.IsSmoothWrt Set.univ linfNorm B E` (the quadratic Bregman upper bound). -/
theorem IsStronglySmoothLinf.isSmoothWrt {B : ℝ} {E : EuclideanSpace ℝ (Fin n) → ℝ}
    (hE : IsStronglySmoothLinf B E) :
    TauCeti.IsSmoothWrt Set.univ linfNorm B E := by
  rcases hE with ⟨hB, hdiff, hlip⟩
  refine ⟨fun x _ ↦ hdiff x, fun x _ y _ ↦ ?_⟩
  have hcont_grad : Continuous (gradient E) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨B, hB⟩) fun v w ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact (norm_le_l1Norm _).trans ((hlip v w).trans
      (mul_le_mul_of_nonneg_left (linfNorm_le_norm _) hB))
  let φ : ℝ → ℝ := fun t ↦ E (x + t • (y - x))
  let φ' : ℝ → ℝ := fun t ↦ ⟪gradient E (x + t • (y - x)), y - x⟫
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t _ ↦ by
    have hline : HasDerivAt (fun r : ℝ ↦ x + r • (y - x)) (y - x) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
    exact (hdiff (x + t • (y - x))).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  have hint_phi' : IntervalIntegrable φ' volume 0 1 :=
    ((hcont_grad.comp (by fun_prop)).inner continuous_const).intervalIntegrable 0 1
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ φ' t - ⟪gradient E x, y - x⟫) volume 0 1 :=
    hint_phi'.sub intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t * (B * linfNorm (y - x) ^ 2)) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, φ' t = E y - E x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_phi']; simp [φ]
  have hbreg_int :
      bregmanDivergence E y x = ∫ t in (0 : ℝ)..1, (φ' t - ⟪gradient E x, y - x⟫) := by
    rw [(hdiff x).hasGradientAt.hasFDerivAt.bregmanDivergence_eq,
      InnerProductSpace.toDual_apply_apply,
      intervalIntegral.integral_sub hint_phi' intervalIntegrable_const,
      hftc, intervalIntegral.integral_const, sub_zero, one_smul]
  have hmono :
      ∫ t in (0 : ℝ)..1, (φ' t - ⟪gradient E x, y - x⟫) ≤
        ∫ t in (0 : ℝ)..1, t * (B * linfNorm (y - x) ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t ht ↦ ?_
    have h1 : φ' t - ⟪gradient E x, y - x⟫ =
        ⟪gradient E (x + t • (y - x)) - gradient E x, y - x⟫ := by
      simp only [φ', inner_sub_left]
    have h2 : ⟪gradient E (x + t • (y - x)) - gradient E x, y - x⟫ ≤
        l1Norm (gradient E (x + t • (y - x)) - gradient E x) * linfNorm (y - x) :=
      (le_abs_self _).trans (abs_inner_le_l1Norm_mul_linfNorm _ _)
    have h3 : l1Norm (gradient E (x + t • (y - x)) - gradient E x) ≤
        B * (t * linfNorm (y - x)) := by
      have hlip_t := hlip (x + t • (y - x)) x
      rw [add_sub_cancel_left] at hlip_t
      have hsmul : linfNorm (t • (y - x)) = t * linfNorm (y - x) := by
        simp only [linfNorm, WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      rwa [hsmul] at hlip_t
    have h4 := mul_le_mul_of_nonneg_right h3 (linfNorm_nonneg (y - x))
    linarith [show B * (t * linfNorm (y - x)) * linfNorm (y - x) =
      t * (B * linfNorm (y - x) ^ 2) by ring]
  have hrhs : ∫ t in (0 : ℝ)..1, t * (B * linfNorm (y - x) ^ 2) =
      B / 2 * linfNorm (y - x) ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]; ring
  linarith

/-- Converse bridge for convex functions: if `E` is convex on `Set.univ` and
`TauCeti.IsSmoothWrt Set.univ linfNorm B E` with `0 ≤ B`, then `IsStronglySmoothLinf B E`. -/
theorem isStronglySmoothLinf_of_isSmoothWrt_of_convexOn {B : ℝ}
    {E : EuclideanSpace ℝ (Fin n) → ℝ} (hB : 0 ≤ B) (hconv : ConvexOn ℝ Set.univ E)
    (hsm : TauCeti.IsSmoothWrt Set.univ linfNorm B E) :
    IsStronglySmoothLinf B E := by
  have hdiff : Differentiable ℝ E := fun x ↦ hsm.differentiableAt (Set.mem_univ x)
  refine ⟨hB, hdiff, fun v w ↦ ?_⟩
  have hsq : (l1Norm (gradient E v - gradient E w)) ^ 2 ≤ (B * linfNorm (v - w)) ^ 2 := by
    rcases hB.eq_or_lt with rfl | hB_pos
    · have hco := TauCeti.dual_norm_gradient_sub_sq_le_two_mul_bregman
        isDualNormPair_l1Norm_linfNorm.symm one_pos hconv (hsm.mono_modulus zero_le_one) v w
      have hbreg := hsm.bregmanDivergence_le (Set.mem_univ w) (Set.mem_univ v)
      simp only [zero_div, zero_mul] at hbreg
      nlinarith [sq_nonneg (l1Norm (gradient E v - gradient E w))]
    · have hco := TauCeti.dual_norm_gradient_sub_sq_le_two_mul_bregman
        isDualNormPair_l1Norm_linfNorm.symm hB_pos hconv hsm v w
      have hbreg := hsm.bregmanDivergence_le (Set.mem_univ w) (Set.mem_univ v)
      have hmul := mul_le_mul_of_nonneg_left hbreg (by positivity : (0 : ℝ) ≤ 2 * B)
      have hid : 2 * B * (B / 2 * linfNorm (v - w) ^ 2) = (B * linfNorm (v - w)) ^ 2 := by ring
      linarith
  exact (sq_le_sq₀ (l1Norm_nonneg _) (mul_nonneg hB (linfNorm_nonneg (v - w)))).1 hsq

/-- For convex `E` and `0 ≤ B`, `IsStronglySmoothLinf B E` is equivalent to
`TauCeti.IsSmoothWrt Set.univ linfNorm B E`. -/
theorem isStronglySmoothLinf_iff_isSmoothWrt_of_convexOn {B : ℝ}
    {E : EuclideanSpace ℝ (Fin n) → ℝ} (hB : 0 ≤ B) (hconv : ConvexOn ℝ Set.univ E) :
    IsStronglySmoothLinf B E ↔ TauCeti.IsSmoothWrt Set.univ linfNorm B E :=
  ⟨IsStronglySmoothLinf.isSmoothWrt, isStronglySmoothLinf_of_isSmoothWrt_of_convexOn hB hconv⟩

/-- Fenchel conjugate duality for $\ell_1 / \ell_\infty$: if `F` is lower semicontinuous and
`β`-strongly convex on `Set.univ` with respect to `l1Norm` (`0 < β`), and `E` is differentiable and
represents `F⋆` everywhere, then `E` is `(1 / β)`-strongly smooth with respect to `linfNorm`. -/
theorem isStronglySmoothLinf_fenchelConjugate_of_isStronglyConvexWrt {β : ℝ}
    {F E : EuclideanSpace ℝ (Fin n) → ℝ} (hβ : 0 < β)
    (hF : TauCeti.IsStronglyConvexWrt Set.univ l1Norm β F) (hF_lsc : LowerSemicontinuous F)
    (hE : ∀ v, (E v : EReal) =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun q ↦ (F q : EReal)) v)
    (hE_diff : Differentiable ℝ E) :
    IsStronglySmoothLinf (1 / β) E := by
  have hsm := TauCeti.isSmoothWrt_fenchelConjugate_of_isStronglyConvexWrt
    isDualNormPair_l1Norm_linfNorm hβ hF hF_lsc hE hE_diff
  have hconv : ConvexOn ℝ Set.univ E := by
    refine ⟨convex_univ, fun v _ w _ a b ha hb hab ↦ ?_⟩
    rw [← EReal.coe_le_coe_iff, hE (a • v + b • w)]
    refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin n))) fun q ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsub (z : EuclideanSpace ℝ (Fin n)) : ⟪q, z⟫ - F q ≤ E z := by
      have h := TauCeti.sub_le_fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin n))) (fun u ↦ (F u : EReal)) q z
      rwa [← hE z, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
    have hinner : ⟪q, a • v + b • w⟫ = a * ⟪q, v⟫ + b * ⟪q, w⟫ := by
      simp only [inner_add_right, real_inner_smul_right]
    have hF_comb : (a + b) * F q = F q := by rw [hab, one_mul]
    simp only [smul_eq_mul]
    nlinarith [hsub v, hsub w]
  exact isStronglySmoothLinf_of_isSmoothWrt_of_convexOn (by positivity) hconv hsm

/-- Strong convexity of `F : EuclideanSpace ℝ (Fin n) → ℝ` on `D` with modulus `β > 0` with
respect to $\|\cdot\|_1$, defined via `TauCeti.IsStronglyConvexWrt D l1Norm β F`. -/
def IsStronglyConvexL1 (D : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < β ∧ TauCeti.IsStronglyConvexWrt D l1Norm β F

/-- Definitional unfolding of `IsStronglyConvexL1`. -/
theorem isStronglyConvexL1_def (D : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStronglyConvexL1 D β F = (0 < β ∧ TauCeti.IsStronglyConvexWrt D l1Norm β F) := by
  rw [IsStronglyConvexL1]

/-- Characterization of `IsStronglyConvexL1`. -/
@[simp, grind =]
theorem isStronglyConvexL1_iff {D : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStronglyConvexL1 D β F ↔
      0 < β ∧ Convex ℝ D ∧ ∀ q ∈ D, ∀ r ∈ D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        F (a • q + b • r) ≤ a * F q + b * F r - (β / 2) * a * b * l1Norm (q - r) ^ 2 := by
  rw [isStronglyConvexL1_def, TauCeti.isStronglyConvexWrt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h q hq r hr a b ha hb hab ↦ ?_, fun h q hq r hr a b ha hb hab ↦ ?_⟩
  · have := h hq hr ha hb hab; linarith
  · have := h q hq r hr a b ha hb hab; linarith

/-- Extract `TauCeti.IsStronglyConvexWrt D l1Norm β F` from `IsStronglyConvexL1 D β F`. -/
theorem IsStronglyConvexL1.isStronglyConvexWrt {D : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsStronglyConvexL1 D β F) :
    TauCeti.IsStronglyConvexWrt D l1Norm β F := hF.2

/-- Any function strongly convex with respect to $\|\cdot\|_1$ with modulus $\beta$ is also
strongly convex (`StrongConvexOn`) with respect to the Euclidean norm $\|\cdot\|_2$ with the same
modulus $\beta$. -/
theorem IsStronglyConvexL1.strongConvexOn {D : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsStronglyConvexL1 D β F) :
    StrongConvexOn D β F := by
  rw [← TauCeti.isStronglyConvexWrt_norm_iff]
  exact hF.isStronglyConvexWrt.mono_norm hF.1.le fun v ↦ ⟨norm_nonneg v, norm_le_l1Norm v⟩

/-- `B` is the modulus of strong smoothness of `E` with respect to $\|\cdot\|_\infty$
(Definition 2.3: the smallest constant `B ≥ 0` with
`IsStronglySmoothLinf B E`). -/
def IsModulusOfSmoothnessLinf (B : ℝ) (E : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsLeast {B' : ℝ | IsStronglySmoothLinf B' E} B

/-- Definitional unfolding of `IsModulusOfSmoothnessLinf`. -/
theorem isModulusOfSmoothnessLinf_def (B : ℝ) (E : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsModulusOfSmoothnessLinf B E = IsLeast {B' : ℝ | IsStronglySmoothLinf B' E} B := by
  rw [IsModulusOfSmoothnessLinf]

/-- Characterization of `IsModulusOfSmoothnessLinf`. -/
@[simp, grind =]
theorem isModulusOfSmoothnessLinf_iff {B : ℝ} {E : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsModulusOfSmoothnessLinf B E ↔
      IsStronglySmoothLinf B E ∧ ∀ B' : ℝ, IsStronglySmoothLinf B' E → B ≤ B' := by
  rw [isModulusOfSmoothnessLinf_def]
  rfl

/-- `β` is the modulus of strong convexity of `F` on `D` with respect to $\|\cdot\|_1$
(Definition 2.4: the biggest constant `β > 0` with
`IsStronglyConvexL1 D β F`). -/
def IsModulusOfStrongConvexityL1 (D : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsGreatest {β' : ℝ | IsStronglyConvexL1 D β' F} β

/-- Definitional unfolding of `IsModulusOfStrongConvexityL1`. -/
theorem isModulusOfStrongConvexityL1_def (D : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsModulusOfStrongConvexityL1 D β F = IsGreatest {β' : ℝ | IsStronglyConvexL1 D β' F} β := by
  rw [IsModulusOfStrongConvexityL1]

/-- Characterization of `IsModulusOfStrongConvexityL1`. -/
@[simp, grind =]
theorem isModulusOfStrongConvexityL1_iff {D : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsModulusOfStrongConvexityL1 D β F ↔
      IsStronglyConvexL1 D β F ∧ ∀ β' : ℝ, IsStronglyConvexL1 D β' F → β' ≤ β := by
  rw [isModulusOfStrongConvexityL1_def]
  rfl

end NormsAndSimplex

section PinskerEntropy
variable {n : ℕ}

private lemma probMeasure_of_simplex [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ probSimplex n) :
    ∃ ρ : Measure (Fin n), IsProbabilityMeasure ρ ∧ ∀ i : Fin n, ρ.real {i} = q i := by
  have hq' := mem_probSimplex_iff.1 hq
  let w : Fin n → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (q i)
  let ρ : Measure (Fin n) := Measure.sum fun i ↦ w i • Measure.dirac i
  have hmass : ρ Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one, tsum_fintype, w]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hq'.1 i), hq'.2, ENNReal.ofReal_one]
  have : IsProbabilityMeasure ρ := ⟨hmass⟩
  refine ⟨ρ, inferInstance, fun i ↦ ?_⟩
  rw [measureReal_def, Measure.sum_apply _ (MeasurableSet.singleton i), tsum_fintype]
  have hs : ∑ j : Fin n, (w j • Measure.dirac j) {i} = (w i • Measure.dirac i) {i} :=
    Finset.sum_eq_single i (fun j _ hji ↦ by
      simp [smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton i), Ne.symm hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rw [hs]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton i), smul_eq_mul, mul_one]
  exact ENNReal.toReal_ofReal (hq'.1 i)

private lemma half_l1Norm_sq_le_sum_mul_log_div {q r : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ probSimplex n) (hr : r ∈ probSimplex n) (hqr : ∀ i, r i = 0 → q i = 0) :
    (1 / 2 : ℝ) * l1Norm (q - r) ^ 2 ≤ ∑ i : Fin n, q i * Real.log (q i / r i) := by
  let _ : MeasurableSpace (Fin n) := ⊤
  have : MeasurableSingletonClass (Fin n) := ⟨fun _ ↦ trivial⟩
  obtain ⟨ρ, hρ_prob, hρ⟩ := probMeasure_of_simplex hq
  obtain ⟨σ, hσ_prob, hσ⟩ := probMeasure_of_simplex hr
  have hac : ρ ≪ σ := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hσi : σ {i} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hi)) hs
    have hρi : ρ.real {i} = 0 := by
      rw [hρ i, hqr i (by rw [← hσ i, measureReal_def, hσi, ENNReal.toReal_zero])]
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top ρ {i}] using hρi
  have htoReal : (klDiv ρ σ).toReal = ∑ i : Fin n, q i * Real.log (q i / r i) := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_eq_mul, llr, hρ i]
    by_cases hri : r i = 0
    · simp [hqr i hri]
    · have hσi : σ {i} ≠ 0 :=
        fun h0 ↦ hri (by rw [← hσ i, measureReal_def, h0, ENNReal.toReal_zero])
      rw [Measure.rnDeriv_eq_measure_singleton_div hσi (measure_ne_top σ {i}),
        ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, hρ i, hσ i]
  have hpinsker := InformationTheory.probTvDist_le_sqrt_half_klDiv
    (klDiv_ne_top hac Integrable.of_finite)
  have htv : probTvDist ρ σ = (1 / 2 : ℝ) * l1Norm (q - r) := by
    rw [InformationTheory.probTvDist_eq_half_sum_abs, l1Norm_def]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [hρ i, hσ i]
  have hsq : probTvDist ρ σ ^ 2 ≤ (klDiv ρ σ).toReal / 2 :=
    (pow_le_pow_left₀ (probTvDist_nonneg ρ σ) hpinsker 2).trans_eq
      (Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg zero_le_two))
  rw [htv, htoReal] at hsq; linarith

private lemma beta_mul_sum_log_div_le {w : Fin n → ℝ} {β : ℝ} (hw : ∀ i, β ≤ w i)
    {q m : EuclideanSpace ℝ (Fin n)} (hq : q ∈ probSimplex n) (hm : m ∈ probSimplex n)
    (hqm : ∀ i, m i = 0 → q i = 0) :
    β * ∑ i : Fin n, q i * Real.log (q i / m i) ≤
      ∑ i : Fin n, w i * (m i * InformationTheory.klFun (q i / m i)) := by
  have hq' := mem_probSimplex_iff.1 hq; have hm' := mem_probSimplex_iff.1 hm
  have h1 : β * ∑ i : Fin n, q i * Real.log (q i / m i) =
      ∑ i : Fin n, β * (m i * InformationTheory.klFun (q i / m i)) := by
    rw [← Finset.mul_sum]; congr 1
    have hsum : ∑ i : Fin n, m i * InformationTheory.klFun (q i / m i) =
        ∑ i : Fin n, (q i * Real.log (q i / m i) + m i - q i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hmi : m i = 0
      · simp [hmi, hqm i hmi, InformationTheory.klFun_apply]
      · rw [InformationTheory.klFun_apply]; field_simp [hmi]
    rw [hsum]; simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, hm'.2,
      hq'.2]
    ring
  rw [h1]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i)
    (mul_nonneg (hm'.1 i) (InformationTheory.klFun_nonneg (div_nonneg (hq'.1 i) (hm'.1 i))))

private lemma l1Norm_sub_convex_combo (a b : ℝ) (q r m : EuclideanSpace ℝ (Fin n))
    (hb : 0 ≤ b) (hab : a + b = 1) (hm : ∀ i, m i = a * q i + b * r i) :
    l1Norm (q - m) = b * l1Norm (q - r) := by
  simp only [l1Norm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiff : q i - m i = b * (q i - r i) := by
    have : a = 1 - b := by linarith
    rw [hm, this]; ring
  rw [PiLp.sub_apply, hdiff, abs_mul, abs_of_nonneg hb]; rfl

/-- **Weighted-entropy $\ell_1$ strong convexity on the simplex**:
if `0 < β` and `β ≤ w i` for all `i`, then `q ↦ ∑ i, w i * (q i * Real.log (q i))` is
`β`-strongly convex with respect to `l1Norm` on `probSimplex n`. -/
theorem weighted_negEntropy_strongConvex_l1 (w : Fin n → ℝ) {β : ℝ} (hβ : 0 < β)
    (hw : ∀ i, β ≤ w i) :
    IsStronglyConvexL1 (probSimplex n) β
      (fun q : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, w i * (q i * Real.log (q i))) := by
  rw [isStronglyConvexL1_iff]
  refine ⟨hβ, convex_probSimplex n, fun q hq r hr a b ha hb hab ↦ ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp
  by_cases hb0 : b = 0
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hq' := mem_probSimplex_iff.1 hq; have hr' := mem_probSimplex_iff.1 hr
  let m : EuclideanSpace ℝ (Fin n) := a • q + b • r
  have hm_mem : m ∈ probSimplex n := convex_probSimplex n hq hr ha hb hab
  have hm_eq : ∀ i, m i = a * q i + b * r i := fun _ ↦ rfl
  have hzero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : a * x + b * y = 0) : x = 0 ∧ y = 0 :=
    ⟨(mul_eq_zero.mp (by nlinarith)).resolve_left ha0,
      (mul_eq_zero.mp (by nlinarith)).resolve_left hb0⟩
  have hqm : ∀ i, m i = 0 → q i = 0 := fun i hi ↦ (hzero (hq'.1 i) (hr'.1 i) hi).1
  have hrm : ∀ i, m i = 0 → r i = 0 := fun i hi ↦ (hzero (hq'.1 i) (hr'.1 i) hi).2
  have hid_main :
      a * (∑ i : Fin n, w i * (m i * InformationTheory.klFun (q i / m i))) +
        b * (∑ i : Fin n, w i * (m i * InformationTheory.klFun (r i / m i))) =
      a * (∑ i : Fin n, w i * (q i * Real.log (q i))) +
        b * (∑ i : Fin n, w i * (r i * Real.log (r i))) -
          ∑ i : Fin n, w i * (m i * Real.log (m i)) := by
    have hterm {x : ℝ} (i : Fin n) (hmi : m i ≠ 0) :
        m i * InformationTheory.klFun (x / m i) =
          x * Real.log x - x * Real.log (m i) + m i - x := by
      rw [InformationTheory.klFun_apply]
      have hlog : x * Real.log (x / m i) = x * Real.log x - x * Real.log (m i) := by
        by_cases hx0 : x = 0
        · simp [hx0]
        · rw [Real.log_div hx0 hmi, mul_sub]
      calc m i * (x / m i * Real.log (x / m i) + 1 - x / m i)
          = x * Real.log (x / m i) + m i - x := by field_simp [hmi]
        _ = x * Real.log x - x * Real.log (m i) + m i - x := by rw [hlog]
    have hcomb (i : Fin n) :
        a * (m i * InformationTheory.klFun (q i / m i)) +
          b * (m i * InformationTheory.klFun (r i / m i)) =
        a * (q i * Real.log (q i)) + b * (r i * Real.log (r i)) - m i * Real.log (m i) := by
      by_cases hmi : m i = 0
      · simp [hmi, hqm i hmi, hrm i hmi, InformationTheory.klFun_apply]
      · rw [hterm i hmi, hterm i hmi]
        have hmi' : a * q i + b * r i = m i := (hm_eq i).symm
        calc a * (q i * Real.log (q i) - q i * Real.log (m i) + m i - q i) +
              b * (r i * Real.log (r i) - r i * Real.log (m i) + m i - r i)
            = a * (q i * Real.log (q i)) + b * (r i * Real.log (r i)) -
                (a * q i + b * r i) * Real.log (m i) +
                (a + b) * m i - (a * q i + b * r i) := by ring
          _ = a * (q i * Real.log (q i)) + b * (r i * Real.log (r i)) -
                m i * Real.log (m i) := by rw [hmi', hab, one_mul]; ring
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by linarith [congrArg (w i * ·) (hcomb i)]
  have hpq := half_l1Norm_sq_le_sum_mul_log_div hq hm_mem hqm
  have hpr := half_l1Norm_sq_le_sum_mul_log_div hr hm_mem hrm
  rw [l1Norm_sub_convex_combo a b q r m hb hab hm_eq] at hpq
  rw [l1Norm_sub_convex_combo b a r q m ha (by linarith)
    (fun i ↦ by rw [hm_eq]; ring)] at hpr
  have hqr_sym : l1Norm (r - q) = l1Norm (q - r) :=
    Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _
  rw [hqr_sym] at hpr
  have hq1 : a * (β * ((1 / 2 : ℝ) * (b * l1Norm (q - r)) ^ 2)) ≤
      a * (∑ i : Fin n, w i * (m i * InformationTheory.klFun (q i / m i))) :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hpq hβ.le).trans
      (beta_mul_sum_log_div_le hw hq hm_mem hqm)) ha
  have hr1 : b * (β * ((1 / 2 : ℝ) * (a * l1Norm (q - r)) ^ 2)) ≤
      b * (∑ i : Fin n, w i * (m i * InformationTheory.klFun (r i / m i))) :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hpr hβ.le).trans
      (beta_mul_sum_log_div_le hw hr hm_mem hrm)) hb
  have hid_ab :
      a * (β * ((1 / 2 : ℝ) * (b * l1Norm (q - r)) ^ 2)) +
        b * (β * ((1 / 2 : ℝ) * (a * l1Norm (q - r)) ^ 2)) =
      (β / 2) * a * b * l1Norm (q - r) ^ 2 := by
    rw [show (β / 2) * a * b * l1Norm (q - r) ^ 2 =
      (β / 2) * a * b * (a + b) * l1Norm (q - r) ^ 2 by rw [hab, mul_one]]; ring
  linarith

/-- Pointwise evaluation form of `weighted_negEntropy_strongConvex_l1` on `probSimplex n`. -/
theorem weighted_negEntropy_strongConvex_l1_apply (w : Fin n → ℝ) {β : ℝ} (hβ : 0 < β)
    (hw : ∀ i, β ≤ w i) {q r : EuclideanSpace ℝ (Fin n)}
    (hqr : q ∈ probSimplex n ∧ r ∈ probSimplex n) {a b : ℝ}
    (hab : 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1) :
    (∑ i : Fin n, w i * ((a * q i + b * r i) * Real.log (a * q i + b * r i))) ≤
      a * (∑ i : Fin n, w i * (q i * Real.log (q i))) +
        b * (∑ i : Fin n, w i * (r i * Real.log (r i))) -
          (β / 2) * a * b * l1Norm (q - r) ^ 2 := by
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    (isStronglyConvexL1_iff.1 (weighted_negEntropy_strongConvex_l1 w hβ hw)).2.2
      q hqr.1 r hqr.2 a b hab.1 hab.2.1 hab.2.2

/-- Unweighted negative Shannon entropy `Convex.negEntropy` is `1`-strongly convex on
`probSimplex n` with respect to `l1Norm`. -/
theorem negEntropy_strongConvex_l1 :
    IsStronglyConvexL1 (probSimplex n) 1 (Convex.negEntropy (ι := Fin n)) := by
  simpa only [one_mul, ← Convex.negEntropy_def] using
    weighted_negEntropy_strongConvex_l1 (fun _ : Fin n ↦ (1 : ℝ)) zero_lt_one (fun _ ↦ le_rfl)

end PinskerEntropy

end Papers.arxiv_2101_04486

end
