module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James T. Campbell, Alexandra Deane, and Anthony Quas, "The Lightning Model", arXiv:2101.09383,
https://arxiv.org/abs/2101.09383. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer Operator, Piecewise Polynomial Subspace, and Spectral Bound

Self-contained formalization of Section 3 of James T. Campbell, Alexandra Deane, and Anthony Quas,
*The Lightning Model* (`Lightning_Model_revise_jtp.tex`,
arXiv:2101.09383), in `namespace Papers.arxiv_2101_09383`.

## Main declarations

- **Integral operator**: `lightningOp`, `lightningOp_def`, `lightningOp_zero`,
  `lightningOp_const_one`, `lightningOp_one`, `lightningOp_smul`, `lightningOp_neg`,
  `lightningOp_add`, `lightningOp_sub`, `lightningOp_sum`, `lightningOp_congr_on`,
  `lightningOp_congr_Icc`, `lightningOp_nonneg`, `lightningOp_mono`, `lightningOp_mono_right`,
  `continuousOn_lightningOp`.
- **Path-continuation functions & `ex:polys`**: `pathProbFn`, `pathProbFn_zero`, `pathProbFn_succ`,
  `continuousOn_pathProbFn`, `intervalIntegrable_pathProbFn`, `pathProbFn_nonneg`,
  `pathProbFn_le_one`, `pathProbFn_mono`, `pathProbFn_antitone`, `pathProbFn_mono_eps`,
  `pathProbFn_one_eq_of_gt`, `pathProbFn_one_eq_of_le`, `pathProbFn_two_eq_I0`,
  `pathProbFn_two_eq_I1`, `pathProbFn_two_eq_I2`.
- **Partition, basis & subspace**: `numIntervals`, `numIntervals_def`, `splitPt`, `splitPt_def`,
  `partInterval`, `partInterval_def`, `numIntervals_pos`, `numIntervals_mul_sub_one_nonneg`,
  `numIntervals_mul_sub_one_lt`, `partInterval_subset_Icc`, `partInterval_disjoint`,
  `pairwise_disjoint_partInterval`, `iUnion_partInterval_eq_Icc`,
  `exists_unique_mem_partInterval`, `BasisIdx`, `basisIdxEquivSigma`, `instFintypeBasisIdx`,
  `card_basisIdx`, `basisIdxCast`, `basisFn`, `basisFn_def`, `piecePolySpace`,
  `mem_piecePolySpace_iff`, `basisFn_mem_piecePolySpace`, `piecePolySpace_eq_span_basisFn`,
  `linearIndependent_basisFn`.
- **Invariance (`lem:inv`, Corollary 3.5), matrix $A$, & $\epsilon_0 = 0.1481$ bound**:
  `lightningOp_basisFn_smallj`, `lightningOp_basisFn_bigj`, `lightningOp_basisFn_bigj_eq_const`,
  `lightningOp_mem_piecePolySpace`, `pathProbFn_mem_piecePolySpace`, `opMatrix`, `opMatrix_def`,
  `opMatrix_nonneg`, `lightningOp_basisFn_eq_sum_opMatrix`, `pathProbFn_eq_sum_matrix_pow`,
  `pathProbFn_eq_matrix_pow`, `numIntervals_eps0`, `card_basisIdx_seven`, `certVecQ`, `opMatrixQ`,
  `certVecQ_pos`, `certVecQ_ge_one`, `opMatrixQ_mulVec_lt`, `opMatrix_cast_eps0`,
  `opMatrix_mulVec_lt_at_eps0`, `eigenvalue_norm_lt_at_eps0`, `eigenvalue_norm_le_at_eps0`,
  `eigenvalue_norm_lt_threshold_at_eps0`, `pathProbFn_le_pow_at_eps0`.

## Source correspondence

Corresponds to `Lightning_Model_revise_jtp.tex` lines 342–539:
$F_n^\epsilon$ (line 343), `` (lines 355–374), partition $I_0,\dots,I_{M-1}$
(lines 379–384), $\mathscr{L}^\epsilon$ and $\mathcal{F}^\epsilon$ (lines 423–426),
`` with `\eqref{eq:smallj}` and `\eqref{eq:bigj}` (lines 429–470), Corollary 3.5
(lines 480–485), matrix $A$ and `\eqref{eq:probeval}` (lines 487–497), and spectral radius bound
at $\epsilon_0 = 0.1481$ (lines 522–538).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_09383

open MeasureTheory intervalIntegral
open scoped Matrix

/-! ### Linear Integral Operator -/

section LightningOp

/-- Transfer integral operator $(\mathscr{L}^\epsilon f)(x) = \int_0^{\min(x + \epsilon, 1)}
f(t)\,dt$. -/
noncomputable def lightningOp (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..min (x + ε) 1, f t

/-- Definitional unfolding for `lightningOp`. -/
theorem lightningOp_def (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    lightningOp ε f x = ∫ t in (0 : ℝ)..min (x + ε) 1, f t := rfl

@[simp, grind =]
theorem lightningOp_zero (ε : ℝ) (x : ℝ) : lightningOp ε 0 x = 0 := by simp [lightningOp]

@[simp, grind =]
theorem lightningOp_const_one (ε x : ℝ) : lightningOp ε (fun _ ↦ 1) x = min (x + ε) 1 := by
  simp [lightningOp]

@[simp]
theorem lightningOp_one (ε x : ℝ) : lightningOp ε 1 x = min (x + ε) 1 :=
  lightningOp_const_one ε x

/-- Scalar multiplication law for `lightningOp`. -/
theorem lightningOp_smul (ε c x : ℝ) (f : ℝ → ℝ) :
    lightningOp ε (c • f) x = c * lightningOp ε f x := by
  simp only [lightningOp, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]

/-- Negation law for `lightningOp`. -/
theorem lightningOp_neg (ε x : ℝ) (f : ℝ → ℝ) : lightningOp ε (-f) x = -lightningOp ε f x := by
  simp only [lightningOp, Pi.neg_apply, intervalIntegral.integral_neg]

/-- Additivity of `lightningOp` on interval-integrable functions. -/
theorem lightningOp_add {ε x : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (min (x + ε) 1))
    (hg : IntervalIntegrable g volume 0 (min (x + ε) 1)) :
    lightningOp ε (f + g) x = lightningOp ε f x + lightningOp ε g x := by
  simpa [lightningOp] using intervalIntegral.integral_add hf hg

/-- Subtractivity of `lightningOp` on interval-integrable functions. -/
theorem lightningOp_sub {ε x : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (min (x + ε) 1))
    (hg : IntervalIntegrable g volume 0 (min (x + ε) 1)) :
    lightningOp ε (f - g) x = lightningOp ε f x - lightningOp ε g x := by
  simpa [lightningOp] using intervalIntegral.integral_sub hf hg

/-- Finite-sum linearity of `lightningOp` on interval-integrable functions. -/
theorem lightningOp_sum {ι : Type*} {s : Finset ι} {ε x : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ k ∈ s, IntervalIntegrable (f k) volume 0 (min (x + ε) 1)) :
    lightningOp ε (fun t ↦ ∑ k ∈ s, f k t) x = ∑ k ∈ s, lightningOp ε (f k) x := by
  classical
  have hsum := intervalIntegral.integral_finsetSum hf
  simpa [lightningOp, Finset.sum_apply] using hsum

/-- Congruence of `lightningOp` when two functions agree on `[[0, min (x + ε) 1]]`. -/
theorem lightningOp_congr_on {ε x : ℝ} {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.uIcc 0 (min (x + ε) 1))) :
    lightningOp ε f x = lightningOp ε g x := intervalIntegral.integral_congr hfg

/-- Congruence of `lightningOp` on `[0, 1]` when `0 ≤ ε` and functions agree on `[0, 1]`. -/
theorem lightningOp_congr_Icc {ε x : ℝ} (hε : 0 ≤ ε) (hx : x ∈ Set.Icc 0 1) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Icc 0 1)) : lightningOp ε f x = lightningOp ε g x := by
  refine lightningOp_congr_on (hfg.mono ?_)
  rw [Set.uIcc_of_le (le_min (add_nonneg hx.1 hε) zero_le_one)]
  exact fun _ ht ↦ ⟨ht.1, ht.2.trans (min_le_right _ _)⟩

/-- Positivity of `lightningOp` for nonnegative integrands when `0 ≤ min (x + ε) 1`. -/
theorem lightningOp_nonneg {ε x : ℝ} {f : ℝ → ℝ} (hx : 0 ≤ min (x + ε) 1)
    (hf : ∀ t ∈ Set.Icc 0 (min (x + ε) 1), 0 ≤ f t) : 0 ≤ lightningOp ε f x :=
  intervalIntegral.integral_nonneg hx hf

/-- Monotonicity of `lightningOp` in the integrand on `[0, min (x + ε) 1]`. -/
theorem lightningOp_mono {ε x : ℝ} {f g : ℝ → ℝ} (hx : 0 ≤ min (x + ε) 1)
    (hf : IntervalIntegrable f volume 0 (min (x + ε) 1))
    (hg : IntervalIntegrable g volume 0 (min (x + ε) 1))
    (hfg : ∀ t ∈ Set.Icc 0 (min (x + ε) 1), f t ≤ g t) :
    lightningOp ε f x ≤ lightningOp ε g x := intervalIntegral.integral_mono_on hx hf hg hfg

/-- Monotonicity of `x ↦ lightningOp ε f x` for nonnegative integrable `f`. -/
theorem lightningOp_mono_right {ε x y : ℝ} {f : ℝ → ℝ} (hx : 0 ≤ min (x + ε) 1) (hxy : x ≤ y)
    (hf_int : IntervalIntegrable f volume 0 (min (y + ε) 1))
    (hf : ∀ t ∈ Set.Icc 0 (min (y + ε) 1), 0 ≤ f t) :
    lightningOp ε f x ≤ lightningOp ε f y := by
  refine intervalIntegral.integral_mono_interval le_rfl hx (min_le_min (by linarith) le_rfl) ?_
    hf_int
  exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ hf t ⟨ht.1.le, ht.2⟩)

/-- Continuity of `lightningOp ε f` on `[0, 1]` when `0 ≤ ε` and `f` is integrable on `[0, 1]`. -/
theorem continuousOn_lightningOp {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) : ContinuousOn (lightningOp ε f) (Set.Icc 0 1) := by
  have hprim : ContinuousOn (fun b ↦ ∫ t in (0 : ℝ)..b, f t) (Set.Icc 0 1) := by
    simpa [Set.uIcc_of_le zero_le_one] using continuousOn_primitive_interval' hf Set.left_mem_uIcc
  exact hprim.comp ((continuous_id.add continuous_const).min continuous_const).continuousOn
    fun _ hx ↦ ⟨le_min (add_nonneg hx.1 hε) zero_le_one, min_le_right _ _⟩

end LightningOp

/-! ### Path-Continuation Functions and Example 3.2 -/

section PathProbFn

/-- Path-continuation functions $F_n^\epsilon$: $F_0^\epsilon(y) = 1$ and
$F_{n+1}^\epsilon = \mathscr{L}^\epsilon F_n^\epsilon$. -/
noncomputable def pathProbFn (ε : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, y => lightningOp ε (pathProbFn ε n) y

@[simp, grind =] theorem pathProbFn_zero (ε y : ℝ) : pathProbFn ε 0 y = 1 := rfl
@[simp, grind =] theorem pathProbFn_succ (ε : ℝ) (n : ℕ) (y : ℝ) :
    pathProbFn ε (n + 1) y = lightningOp ε (pathProbFn ε n) y := rfl

/-- For `0 ≤ ε`, each `pathProbFn ε n` is continuous on `[0, 1]`. -/
theorem continuousOn_pathProbFn {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ n : ℕ, ContinuousOn (pathProbFn ε n) (Set.Icc 0 1)
  | 0 => continuousOn_const
  | n + 1 => continuousOn_lightningOp hε
    ((continuousOn_pathProbFn hε n).intervalIntegrable_of_Icc zero_le_one)

/-- For `0 ≤ ε`, `pathProbFn ε n` is interval-integrable between any `a, b ∈ [0, 1]`. -/
theorem intervalIntegrable_pathProbFn {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    IntervalIntegrable (pathProbFn ε n) volume a b :=
  ((continuousOn_pathProbFn hε n).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

/-- For `0 ≤ ε` and `y ∈ [0, 1]`, `0 ≤ pathProbFn ε n y`. -/
theorem pathProbFn_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (n : ℕ) {y : ℝ}, y ∈ Set.Icc 0 1 → 0 ≤ pathProbFn ε n y
  | 0, _, _ => zero_le_one
  | n + 1, _, hy => lightningOp_nonneg (le_min (add_nonneg hy.1 hε) zero_le_one) fun _ ht ↦
    pathProbFn_nonneg hε n ⟨ht.1, ht.2.trans (min_le_right _ _)⟩

/-- For `0 ≤ ε` and `y ∈ [0, 1]`, `pathProbFn ε n y ≤ 1`. -/
theorem pathProbFn_le_one {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (n : ℕ) {y : ℝ}, y ∈ Set.Icc 0 1 → pathProbFn ε n y ≤ 1
  | 0, _, _ => le_rfl
  | n + 1, y, hy => by
    have hbd : min (y + ε) 1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min (add_nonneg hy.1 hε) zero_le_one, min_le_right _ _⟩
    calc
      pathProbFn ε (n + 1) y ≤ lightningOp ε (fun _ ↦ 1) y :=
        lightningOp_mono hbd.1
          (intervalIntegrable_pathProbFn hε n (Set.left_mem_Icc.mpr zero_le_one) hbd)
          intervalIntegrable_const fun _ ht ↦ pathProbFn_le_one hε n ⟨ht.1, ht.2.trans hbd.2⟩
      _ = min (y + ε) 1 := lightningOp_const_one ε y
      _ ≤ 1 := min_le_right _ _

/-- For `0 ≤ ε`, `pathProbFn ε n` is monotone increasing on `[0, 1]`. -/
theorem pathProbFn_mono {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    MonotoneOn (pathProbFn ε n) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  cases n with
  | zero => simp
  | succ m =>
    have hybd : min (y + ε) 1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min (add_nonneg hy.1 hε) zero_le_one, min_le_right _ _⟩
    exact lightningOp_mono_right (le_min (add_nonneg hx.1 hε) zero_le_one) hxy
      (intervalIntegrable_pathProbFn hε m (Set.left_mem_Icc.mpr zero_le_one) hybd) fun _ ht ↦
      pathProbFn_nonneg hε m ⟨ht.1, ht.2.trans hybd.2⟩

/-- For `0 ≤ ε` and `y ∈ [0, 1]`, `n ↦ pathProbFn ε n y` is antitone. -/
theorem pathProbFn_antitone {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (n : ℕ) {y : ℝ}, y ∈ Set.Icc 0 1 → pathProbFn ε (n + 1) y ≤ pathProbFn ε n y
  | 0, y, hy => pathProbFn_le_one hε 1 hy
  | n + 1, y, hy => by
    have hbd : min (y + ε) 1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min (add_nonneg hy.1 hε) zero_le_one, min_le_right _ _⟩
    exact lightningOp_mono hbd.1
      (intervalIntegrable_pathProbFn hε (n + 1) (Set.left_mem_Icc.mpr zero_le_one) hbd)
      (intervalIntegrable_pathProbFn hε n (Set.left_mem_Icc.mpr zero_le_one) hbd)
      fun _ ht ↦ pathProbFn_antitone hε n ⟨ht.1, ht.2.trans hbd.2⟩

/-- Monotonicity of `pathProbFn ε n y` with respect to `ε`. -/
theorem pathProbFn_mono_eps {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    ∀ (n : ℕ) {y : ℝ}, y ∈ Set.Icc 0 1 → pathProbFn ε₁ n y ≤ pathProbFn ε₂ n y
  | 0, _, _ => le_rfl
  | n + 1, y, hy => by
    have hε₂ : 0 ≤ ε₂ := hε₁.trans hε
    have hbd₁ : min (y + ε₁) 1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min (add_nonneg hy.1 hε₁) zero_le_one, min_le_right _ _⟩
    have hbd₂ : min (y + ε₂) 1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min (add_nonneg hy.1 hε₂) zero_le_one, min_le_right _ _⟩
    calc
      pathProbFn ε₁ (n + 1) y ≤ ∫ t in (0 : ℝ)..min (y + ε₁) 1, pathProbFn ε₂ n t :=
        intervalIntegral.integral_mono_on hbd₁.1
          (intervalIntegrable_pathProbFn hε₁ n (Set.left_mem_Icc.mpr zero_le_one) hbd₁)
          (intervalIntegrable_pathProbFn hε₂ n (Set.left_mem_Icc.mpr zero_le_one) hbd₁)
          fun _ ht ↦ pathProbFn_mono_eps hε₁ hε n ⟨ht.1, ht.2.trans hbd₁.2⟩
      _ ≤ ∫ t in (0 : ℝ)..min (y + ε₂) 1, pathProbFn ε₂ n t :=
        intervalIntegral.integral_mono_interval le_rfl hbd₁.1 (min_le_min (by linarith) le_rfl)
          ((ae_restrict_iff' measurableSet_Ioc).mpr
            (ae_of_all _ fun _ ht ↦ pathProbFn_nonneg hε₂ n ⟨ht.1.le, ht.2.trans hbd₂.2⟩))
          (intervalIntegrable_pathProbFn hε₂ n (Set.left_mem_Icc.mpr zero_le_one) hbd₂)

/-- Explicit value of $F_1^\epsilon(y)$ for $y \in (1 - \epsilon, 1]$ (Example `ex:polys`). -/
theorem pathProbFn_one_eq_of_gt {ε y : ℝ} (hy : y ∈ Set.Ioc (1 - ε) 1) :
    pathProbFn ε 1 y = 1 := by
  simp [pathProbFn, min_eq_right (by linarith [hy.1] : 1 ≤ y + ε)]

/-- Explicit value of $F_1^\epsilon(y)$ for $y \in [0, 1 - \epsilon]$ (Example `ex:polys`). -/
theorem pathProbFn_one_eq_of_le {ε y : ℝ} (hy : y ∈ Set.Icc 0 (1 - ε)) :
    pathProbFn ε 1 y = ε + y := by
  rw [pathProbFn_succ, lightningOp_def, min_eq_left (by linarith [hy.2] : y + ε ≤ 1)]
  simp [add_comm]

private lemma integral_pathProbFn_one_split {ε b : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hb : b ∈ Set.Ioc (1 - ε) 1) :
    ∫ t in (0 : ℝ)..b, pathProbFn ε 1 t = ε * (1 - ε) + (1 - ε) ^ 2 / 2 + (b - (1 - ε)) := by
  have hs0 : (0 : ℝ) ≤ 1 - ε := by linarith
  have hs1 : (1 - ε : ℝ) ≤ 1 := by linarith
  have hcongr1 : Set.EqOn (pathProbFn ε 1) (fun t ↦ ε + t) (Set.uIcc 0 (1 - ε)) := fun t ht ↦
    pathProbFn_one_eq_of_le (by rwa [Set.uIcc_of_le hs0] at ht)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_pathProbFn hε0.le 1 (Set.left_mem_Icc.mpr zero_le_one) ⟨hs0, hs1⟩)
    (intervalIntegrable_pathProbFn hε0.le 1 ⟨hs0, hs1⟩ ⟨hs0.trans hb.1.le, hb.2⟩),
    intervalIntegral.integral_congr hcongr1,
    intervalIntegral.integral_add (f := fun _ ↦ ε) (g := fun t ↦ t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_congr_Ioo_of_le hb.1.le fun _ ht ↦
      pathProbFn_one_eq_of_gt ⟨ht.1, ht.2.le.trans hb.2⟩]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_id, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_one]
  ring

/-- Value of $F_2^\epsilon(y)$ on $(1 - \epsilon, 1]$ for $0 < \epsilon < 1/2$ (`ex:polys`). -/
theorem pathProbFn_two_eq_I0 {ε y : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hy : y ∈ Set.Ioc (1 - ε) 1) : pathProbFn ε 2 y = -ε ^ 2 / 2 + ε + 1 / 2 := by
  change ∫ t in (0 : ℝ)..min (y + ε) 1, pathProbFn ε 1 t = _
  rw [min_eq_right (by linarith [hy.1] : 1 ≤ y + ε),
    integral_pathProbFn_one_split hε0 hε1 ⟨by linarith, le_rfl⟩]; ring

/-- Value of $F_2^\epsilon(y)$ on $(1 - 2\epsilon, 1 - \epsilon]$ for $0 < \epsilon < 1/2$
(`ex:polys`). -/
theorem pathProbFn_two_eq_I1 {ε y : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hy : y ∈ Set.Ioc (1 - 2 * ε) (1 - ε)) :
    pathProbFn ε 2 y = -ε ^ 2 / 2 + 2 * ε - 1 / 2 + y := by
  have hy1 : y + ε ≤ 1 := by linarith [hy.2]
  change ∫ t in (0 : ℝ)..min (y + ε) 1, pathProbFn ε 1 t = _
  rw [min_eq_left hy1, integral_pathProbFn_one_split hε0 hε1 ⟨by linarith [hy.1], hy1⟩]; ring

/-- Value of $F_2^\epsilon(y)$ on $[0, 1 - 2\epsilon]$ for $0 < \epsilon$ (`ex:polys`). -/
theorem pathProbFn_two_eq_I2 {ε y : ℝ} (hε0 : 0 < ε) (hy : y ∈ Set.Icc 0 (1 - 2 * ε)) :
    pathProbFn ε 2 y = 3 * ε ^ 2 / 2 + 2 * ε * y + y ^ 2 / 2 := by
  have hy1 : y + ε ≤ 1 := by linarith [hy.2]
  have hcongr : Set.EqOn (pathProbFn ε 1) (fun t ↦ ε + t) (Set.uIcc 0 (y + ε)) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith [hy.1])] at ht
    exact pathProbFn_one_eq_of_le ⟨ht.1, ht.2.trans (by linarith [hy.2])⟩
  change ∫ t in (0 : ℝ)..min (y + ε) 1, pathProbFn ε 1 t = _
  rw [min_eq_left hy1, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add (f := fun _ ↦ ε) (g := fun t ↦ t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_id, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  ring

end PathProbFn

/-! ### Partition, Basis Functions, and Subspace $\mathcal{F}^\epsilon$ -/

section Partition

/-- Number of subintervals $M = \lceil 1 / \epsilon \rceil$ in the partition of $[0, 1]$. -/
noncomputable def numIntervals (ε : ℝ) : ℕ := Nat.ceil (1 / ε)

/-- Definitional unfolding for `numIntervals`. -/
theorem numIntervals_def (ε : ℝ) : numIntervals ε = Nat.ceil (1 / ε) := rfl

/-- Partition endpoints $s_j = 1 - j \epsilon$. -/
def splitPt (ε : ℝ) (j : ℕ) : ℝ := 1 - (j : ℝ) * ε

/-- Definitional unfolding for `splitPt`. -/
theorem splitPt_def (ε : ℝ) (j : ℕ) : splitPt ε j = 1 - (j : ℝ) * ε := rfl

@[simp] theorem splitPt_zero (ε : ℝ) : splitPt ε 0 = 1 := by simp [splitPt]

/-- Step relation `splitPt ε (j + 1) = splitPt ε j - ε`. -/
theorem splitPt_succ (ε : ℝ) (j : ℕ) : splitPt ε (j + 1) = splitPt ε j - ε := by
  simp only [splitPt, Nat.cast_add, Nat.cast_one]; ring

/-- For `0 ≤ ε`, `splitPt ε` is antitone. -/
theorem splitPt_antitone {ε : ℝ} (hε : 0 ≤ ε) : Antitone (splitPt ε) := fun a b hab ↦ by
  simp only [splitPt]; have : (a : ℝ) ≤ b := Nat.cast_le.mpr hab; nlinarith

/-- Partition subintervals $I_j$: $(s_{j+1}, s_j]$ for $j + 1 < M$, and $[0, s_j]$ otherwise. -/
noncomputable def partInterval (ε : ℝ) (j : ℕ) : Set ℝ :=
  if j + 1 < numIntervals ε then Set.Ioc (splitPt ε (j + 1)) (splitPt ε j)
  else Set.Icc 0 (splitPt ε j)

/-- Definitional unfolding for `partInterval`. -/
theorem partInterval_def (ε : ℝ) (j : ℕ) :
    partInterval ε j =
      if j + 1 < numIntervals ε then Set.Ioc (splitPt ε (j + 1)) (splitPt ε j)
      else Set.Icc 0 (splitPt ε j) := rfl

/-- For `0 < ε`, `0 < numIntervals ε`. -/
theorem numIntervals_pos {ε : ℝ} (hε0 : 0 < ε) : 0 < numIntervals ε :=
  Nat.ceil_pos.mpr (one_div_pos.mpr hε0)

/-- For `0 < ε`, `0 ≤ M * ε - 1`. -/
theorem numIntervals_mul_sub_one_nonneg {ε : ℝ} (hε0 : 0 < ε) :
    0 ≤ (numIntervals ε : ℝ) * ε - 1 := by
  rw [numIntervals]
  have h : 1 ≤ (Nat.ceil (1 / ε) : ℝ) * ε := (div_le_iff₀ hε0).mp (Nat.le_ceil (1 / ε))
  linarith

/-- For `0 < ε`, `M * ε - 1 < ε`. -/
theorem numIntervals_mul_sub_one_lt {ε : ℝ} (hε0 : 0 < ε) :
    (numIntervals ε : ℝ) * ε - 1 < ε := by
  rw [numIntervals]
  have hmul := (mul_lt_mul_iff_of_pos_right hε0).mpr
    (Nat.ceil_lt_add_one (one_div_nonneg.mpr hε0.le))
  rw [add_mul, one_div_mul_cancel hε0.ne', one_mul] at hmul; linarith

/-- For `0 < ε`, `0 < splitPt ε (numIntervals ε - 1)`. -/
theorem splitPt_last_pos {ε : ℝ} (hε0 : 0 < ε) : 0 < splitPt ε (numIntervals ε - 1) := by
  rw [splitPt, Nat.cast_sub (numIntervals_pos hε0), Nat.cast_one]
  linarith [numIntervals_mul_sub_one_lt hε0]

/-- For `0 < ε`, `splitPt ε (numIntervals ε - 1) ≤ ε`. -/
theorem splitPt_last_le {ε : ℝ} (hε0 : 0 < ε) : splitPt ε (numIntervals ε - 1) ≤ ε := by
  rw [splitPt, Nat.cast_sub (numIntervals_pos hε0), Nat.cast_one]
  linarith [numIntervals_mul_sub_one_nonneg hε0]

/-- For `0 < ε`, `splitPt ε (numIntervals ε) ≤ 0`. -/
theorem splitPt_numIntervals_nonpos {ε : ℝ} (hε0 : 0 < ε) : splitPt ε (numIntervals ε) ≤ 0 := by
  rw [splitPt]; linarith [numIntervals_mul_sub_one_nonneg hε0]

/-- Each partition interval `partInterval ε j` is contained in `[0, 1]`. -/
theorem partInterval_subset_Icc {ε : ℝ} (hε0 : 0 < ε) (j : ℕ) :
    partInterval ε j ⊆ Set.Icc 0 1 := by
  intro x hx
  have hle1 : splitPt ε j ≤ 1 := by
    rw [splitPt]; have := mul_nonneg (Nat.cast_nonneg j) hε0.le; linarith
  rw [partInterval] at hx; split_ifs at hx with hlt
  · have hpos : 0 < splitPt ε (j + 1) := lt_of_lt_of_le (splitPt_last_pos hε0)
      (splitPt_antitone hε0.le (Nat.le_sub_one_of_lt hlt))
    exact ⟨(hpos.trans hx.1).le, hx.2.trans hle1⟩
  · exact ⟨hx.1, hx.2.trans hle1⟩

/-- Distinct subintervals `partInterval ε j` and `partInterval ε k` (`j, k < M`) are disjoint. -/
theorem partInterval_disjoint {ε : ℝ} (hε0 : 0 < ε) {j k : ℕ}
    (hj : j < numIntervals ε) (hk : k < numIntervals ε) (hjk : j ≠ k) :
    Disjoint (partInterval ε j) (partInterval ε k) := by
  wlog hlt : j < k generalizing j k
  · exact (this hk hj hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
  rw [Set.disjoint_left]; intro x hxj hxk
  rw [partInterval, ite_eq_left (lt_of_le_of_lt hlt hk)] at hxj
  have hxk_le : x ≤ splitPt ε k := by rw [partInterval] at hxk; split_ifs at hxk <;> exact hxk.2
  linarith [hxj.1, splitPt_antitone hε0.le hlt]

/-- Pairwise disjointness of `fun j : Fin (numIntervals ε) ↦ partInterval ε j`. -/
theorem pairwise_disjoint_partInterval {ε : ℝ} (hε0 : 0 < ε) :
    Pairwise (fun j k : Fin (numIntervals ε) ↦ Disjoint (partInterval ε j) (partInterval ε k)) :=
  fun j k hjk ↦ partInterval_disjoint hε0 j.isLt k.isLt (Fin.val_ne_of_ne hjk)

/-- The subintervals `{I_0, ..., I_{M-1}}` cover `[0, 1]`. -/
theorem iUnion_partInterval_eq_Icc {ε : ℝ} (hε0 : 0 < ε) :
    (⋃ j : Fin (numIntervals ε), partInterval ε j) = Set.Icc 0 1 := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ partInterval_subset_Icc hε0 j.1) ?_
  intro x hx
  by_cases hlast : x ≤ splitPt ε (numIntervals ε - 1)
  · refine Set.mem_iUnion.mpr ⟨⟨numIntervals ε - 1, Nat.sub_lt (numIntervals_pos hε0) one_pos⟩,
      ?_⟩
    rw [partInterval, ite_eq_right (by have := numIntervals_pos hε0; dsimp; omega)]
    exact ⟨hx.1, hlast⟩
  · have hcast : ((numIntervals ε - 1 : ℕ) : ℝ) = (numIntervals ε : ℝ) - 1 := by
      rw [Nat.cast_sub (numIntervals_pos hε0), Nat.cast_one]
    have hdiv_lt : (1 - x) / ε < ((numIntervals ε - 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hε0, hcast]; have := lt_of_not_ge hlast; rw [splitPt, hcast] at this; linarith
    let j : ℕ := Nat.floor ((1 - x) / ε)
    have hj_le : (j : ℝ) ≤ (1 - x) / ε := Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.2) hε0.le)
    have hj1 : j + 1 < numIntervals ε := by
      have : j < numIntervals ε - 1 := by exact_mod_cast lt_of_le_of_lt hj_le hdiv_lt
      omega
    refine Set.mem_iUnion.mpr ⟨⟨j, lt_trans (Nat.lt_succ_self j) hj1⟩, ?_⟩
    rw [partInterval, ite_eq_left hj1, Set.mem_Ioc, splitPt, splitPt, Nat.cast_add, Nat.cast_one]
    have h1 := (div_lt_iff₀ hε0).mp (Nat.lt_floor_add_one ((1 - x) / ε))
    have h2 := (le_div_iff₀ hε0).mp hj_le
    constructor <;> linarith

/-- Each `x ∈ [0, 1]` belongs to a unique partition interval `partInterval ε j`. -/
theorem exists_unique_mem_partInterval {ε x : ℝ} (hε0 : 0 < ε) (hx : x ∈ Set.Icc 0 1) :
    ∃! j : Fin (numIntervals ε), x ∈ partInterval ε j := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((iUnion_partInterval_eq_Icc hε0).symm ▸ hx)
  refine ⟨j, hj, fun k hk ↦ ?_⟩
  by_contra hkj; exact (pairwise_disjoint_partInterval hε0 (Ne.symm hkj)).le_bot ⟨hj, hk⟩

/-- Each `partInterval ε j` is measurable. -/
theorem measurableSet_partInterval (ε : ℝ) (j : ℕ) : MeasurableSet (partInterval ε j) := by
  rw [partInterval]; split_ifs <;> simp

/-- For `0 < ε` and `j < M`, `partInterval ε j` is infinite. -/
theorem partInterval_infinite {ε : ℝ} (hε0 : 0 < ε) {j : ℕ} (hj : j < numIntervals ε) :
    (partInterval ε j).Infinite := by
  rw [partInterval]; split_ifs with hlt
  · exact (Set.Ioo_infinite (by rw [splitPt_succ]; linarith)).mono Set.Ioo_subset_Ioc_self
  · exact Set.Icc_infinite (splitPt_last_pos hε0 |>.trans_le (by
      have : j = numIntervals ε - 1 := by omega
      rw [this]))

end Partition

/-! ### Basis Functions and Piecewise Polynomial Subspace $\mathcal{F}^\epsilon$ -/

section Subspace

/-- Index type for $\{h_{j,i} : 0 \le j < M,\, 0 \le i \le j\}$ of $\mathcal{F}^\epsilon$. -/
abbrev BasisIdx (M : ℕ) := {p : Fin M × ℕ // p.2 ≤ p.1.1}

/-- Equivalence between `BasisIdx M` and `(j : Fin M) × Fin (j.1 + 1)`. -/
def basisIdxEquivSigma (M : ℕ) : BasisIdx M ≃ (j : Fin M) × Fin (j.1 + 1) where
  toFun p := ⟨p.1.1, ⟨p.1.2, Nat.lt_succ_of_le p.2⟩⟩
  invFun q := ⟨(q.1, q.2.1), Nat.le_of_lt_succ q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type instance for `BasisIdx M`. -/
instance instFintypeBasisIdx (M : ℕ) : Fintype (BasisIdx M) :=
  Fintype.ofEquiv ((j : Fin M) × Fin (j.1 + 1)) (basisIdxEquivSigma M).symm

/-- Cardinality of `BasisIdx M` is `M * (M + 1) / 2`. -/
theorem card_basisIdx (M : ℕ) : Fintype.card (BasisIdx M) = M * (M + 1) / 2 := by
  rw [Fintype.card_congr (basisIdxEquivSigma M), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h2 : 2 * ∑ j : Fin M, (j.1 + 1) = M * (M + 1) := by
    induction M with
    | zero => simp
    | succ m ih =>
      simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      linarith
  exact Nat.eq_div_of_mul_eq_right (by norm_num) h2

/-- Reindexing equivalence between `BasisIdx M` and `BasisIdx N` induced by `M = N`. -/
def basisIdxCast {M N : ℕ} (h : M = N) : BasisIdx M ≃ BasisIdx N where
  toFun p := ⟨(p.1.1.cast h, p.1.2), by simpa using p.2⟩
  invFun q := ⟨(q.1.1.cast h.symm, q.1.2), by simpa using q.2⟩
  left_inv p := by ext <;> rfl
  right_inv q := by ext <;> rfl

/-- Basis function $h_{j,i}(x) = (x - s_{j+1})^i \mathbf{1}_{I_j}(x)$. -/
noncomputable def basisFn (ε : ℝ) (j i : ℕ) (x : ℝ) : ℝ :=
  (partInterval ε j).indicator (fun t ↦ (t - splitPt ε (j + 1)) ^ i) x

/-- Definitional unfolding for `basisFn`. -/
theorem basisFn_def (ε : ℝ) (j i : ℕ) (x : ℝ) :
    basisFn ε j i x = (partInterval ε j).indicator (fun t ↦ (t - splitPt ε (j + 1)) ^ i) x :=
  rfl

/-- Evaluation of `basisFn ε j i x` when `x ∈ partInterval ε j`. -/
theorem basisFn_eq_of_mem {ε : ℝ} {j i : ℕ} {x : ℝ} (hx : x ∈ partInterval ε j) :
    basisFn ε j i x = (x - splitPt ε (j + 1)) ^ i := Set.indicator_of_mem hx _

/-- Vanishing of `basisFn ε j i x` when `x ∉ partInterval ε j`. -/
theorem basisFn_eq_zero_of_notMem {ε : ℝ} {j i : ℕ} {x : ℝ} (hx : x ∉ partInterval ε j) :
    basisFn ε j i x = 0 := Set.indicator_of_notMem hx _

/-- Each `basisFn ε j i` (`0 < ε`, `j < M`) is nonnegative everywhere. -/
theorem basisFn_nonneg {ε : ℝ} (hε0 : 0 < ε) {j : ℕ} (hj : j < numIntervals ε) (i : ℕ) (x : ℝ) :
    0 ≤ basisFn ε j i x := by
  by_cases hx : x ∈ partInterval ε j
  · rw [basisFn_eq_of_mem hx]; refine pow_nonneg ?_ i
    rw [partInterval] at hx; split_ifs at hx
    · linarith [hx.1]
    · have hj_eq : j = numIntervals ε - 1 := by omega
      have hsp : splitPt ε (j + 1) ≤ 0 := by
        rw [hj_eq, Nat.sub_add_cancel (numIntervals_pos hε0)]; exact splitPt_numIntervals_nonpos hε0
      linarith [hx.1]
  · rw [basisFn_eq_zero_of_notMem hx]

/-- Every `basisFn ε j i` is interval-integrable on any bounded interval. -/
theorem intervalIntegrable_basisFn (ε : ℝ) (j i : ℕ) (a b : ℝ) :
    IntervalIntegrable (basisFn ε j i) volume a b :=
  (((continuous_id.sub continuous_const).pow i).continuousOn.integrableOn_uIcc.indicator
    (measurableSet_partInterval ε j)).intervalIntegrable

/-- The finite-dimensional subspace $\mathcal{F}^\epsilon$ of functions $f : [0, 1] \to \mathbb{R}$
whose restriction to each $I_j$ ($j < M$) agrees with a polynomial of degree at most $j$. -/
def piecePolySpace (ε : ℝ) : Submodule ℝ (Set.Icc (0 : ℝ) 1 → ℝ) where
  carrier := {f : Set.Icc (0 : ℝ) 1 → ℝ | ∀ j < numIntervals ε, ∃ P : Polynomial ℝ,
    P.natDegree ≤ j ∧ ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ partInterval ε j → f x = P.eval (x : ℝ)}
  zero_mem' _ _ := ⟨0, by simp, fun _ _ ↦ by simp⟩
  add_mem' {f g} hf hg j hj := by
    change ∀ j < numIntervals ε, _ at hf hg
    obtain ⟨P, hPdeg, hP⟩ := hf j hj; obtain ⟨Q, hQdeg, hQ⟩ := hg j hj
    exact ⟨P + Q, (Polynomial.natDegree_add_le P Q).trans (max_le hPdeg hQdeg), fun x hx ↦ by
      simp [hP x hx, hQ x hx]⟩
  smul_mem' c {f} hf j hj := by
    change ∀ j < numIntervals ε, _ at hf
    obtain ⟨P, hPdeg, hP⟩ := hf j hj
    refine ⟨Polynomial.C c * P, Polynomial.natDegree_mul_le.trans (by simpa using hPdeg),
      fun x hx ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hP x hx, Polynomial.eval_mul, Polynomial.eval_C]

@[simp, grind =]
theorem mem_piecePolySpace_iff (ε : ℝ) (f : Set.Icc (0 : ℝ) 1 → ℝ) :
    f ∈ piecePolySpace ε ↔ ∀ j < numIntervals ε, ∃ P : Polynomial ℝ,
      P.natDegree ≤ j ∧
        ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ partInterval ε j → f x = P.eval (x : ℝ) :=
  Iff.rfl

/-- For `0 < ε`, each restricted basis function `basisFn ε p.1.1.1 p.1.2` lies in
`piecePolySpace ε`. -/
theorem basisFn_mem_piecePolySpace {ε : ℝ} (hε0 : 0 < ε) (p : BasisIdx (numIntervals ε)) :
    (fun x : Set.Icc (0 : ℝ) 1 ↦ basisFn ε p.1.1.1 p.1.2 x) ∈ piecePolySpace ε := by
  rw [mem_piecePolySpace_iff]
  intro j hj
  by_cases hjp : j = p.1.1.1
  · subst hjp
    refine ⟨(Polynomial.X - Polynomial.C (splitPt ε (p.1.1.1 + 1))) ^ p.1.2, ?_, fun x hx ↦ ?_⟩
    · refine Polynomial.natDegree_pow_le.trans ?_
      have hdeg : (Polynomial.X - Polynomial.C (splitPt ε (p.1.1.1 + 1))).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
      nlinarith [p.2]
    · rw [basisFn_eq_of_mem hx]
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  · refine ⟨0, by simp, fun x hx ↦ ?_⟩
    rw [basisFn_eq_zero_of_notMem
      ((partInterval_disjoint hε0 hj p.1.1.isLt hjp).notMem_of_mem_left hx)]
    simp only [Polynomial.eval_zero]

private lemma exists_coords_of_mem_piecePolySpace {ε : ℝ} (hε0 : 0 < ε)
    {f : Set.Icc (0 : ℝ) 1 → ℝ} (hf : f ∈ piecePolySpace ε) :
    ∃ c : BasisIdx (numIntervals ε) → ℝ, ∀ x : Set.Icc (0 : ℝ) 1,
      f x = ∑ p : BasisIdx (numIntervals ε), c p * basisFn ε p.1.1.1 p.1.2 x := by
  rw [mem_piecePolySpace_iff] at hf
  choose P hPdeg hP using fun j : Fin (numIntervals ε) ↦ hf j.1 j.isLt
  let Q (j : Fin (numIntervals ε)) : Polynomial ℝ :=
    (P j).comp (Polynomial.X + Polynomial.C (splitPt ε (j.1 + 1)))
  refine ⟨fun p ↦ (Q p.1.1).coeff p.1.2, fun x ↦ ?_⟩
  obtain ⟨j₀, hj₀, _⟩ := exists_unique_mem_partInterval hε0 x.2
  rw [Fintype.sum_equiv (basisIdxEquivSigma (numIntervals ε))
    (fun p : BasisIdx (numIntervals ε) ↦ (Q p.1.1).coeff p.1.2 * basisFn ε p.1.1.1 p.1.2 x)
    (fun q : (j : Fin (numIntervals ε)) × Fin (j.1 + 1) ↦
      (Q q.1).coeff q.2.1 * basisFn ε q.1.1 q.2.1 x) (fun _ ↦ rfl),
    Fintype.sum_sigma, Finset.sum_eq_single j₀]
  · have hQdeg : (Q j₀).natDegree < j₀.1 + 1 := Nat.lt_succ_of_le <|
      (Polynomial.natDegree_comp_le).trans <| (Nat.mul_le_mul_left _
        (Polynomial.natDegree_X_add_C _).le).trans (by simpa only [mul_one] using hPdeg j₀)
    have heval : (Q j₀).eval ((x : ℝ) - splitPt ε (j₀.1 + 1)) = (P j₀).eval (x : ℝ) := by
      simp [Q, Polynomial.eval_comp]
    rw [hP j₀ x hj₀, ← heval, Polynomial.eval_eq_sum_range' hQdeg,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ (Q j₀).coeff i * ((x : ℝ) - splitPt ε (j₀.1 + 1)) ^ i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [basisFn_eq_of_mem hj₀]
  · intro j _ hjj₀
    exact Finset.sum_eq_zero fun i _ ↦ by
      simp [basisFn_eq_zero_of_notMem
        ((pairwise_disjoint_partInterval hε0 hjj₀).notMem_of_mem_right hj₀)]
  · intro hmem; exact absurd (Finset.mem_univ j₀) hmem

/-- For `0 < ε`, `piecePolySpace ε` equals the linear span of `basisFn ε j i` on `[0, 1]`. -/
theorem piecePolySpace_eq_span_basisFn {ε : ℝ} (hε0 : 0 < ε) :
    piecePolySpace ε = Submodule.span ℝ (Set.range
      fun p : BasisIdx (numIntervals ε) ↦ fun x : Set.Icc (0 : ℝ) 1 ↦
        basisFn ε p.1.1.1 p.1.2 x) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨c, hc⟩ := exists_coords_of_mem_piecePolySpace hε0 hf
    have hf_eq : f = ∑ p : BasisIdx (numIntervals ε),
        c p • (fun x : Set.Icc (0 : ℝ) 1 ↦ basisFn ε p.1.1.1 p.1.2 x) := by
      ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact hc x
    rw [hf_eq]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact basisFn_mem_piecePolySpace hε0 p

/-- For `0 < ε`, the basis functions `basisFn ε j i` (`0 ≤ i ≤ j < M`) are linearly
independent on `[0, 1]`. -/
theorem linearIndependent_basisFn {ε : ℝ} (hε0 : 0 < ε) :
    LinearIndependent ℝ (fun p : BasisIdx (numIntervals ε) ↦
      fun x : Set.Icc (0 : ℝ) 1 ↦ basisFn ε p.1.1.1 p.1.2 x) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum p hps
  let j := p.1.1
  let g' : BasisIdx (numIntervals ε) → ℝ := fun q ↦ if q ∈ s then g q else 0
  let c : ℕ → ℝ := fun i ↦ if hi : i ≤ j.1 then g' ⟨(j, i), hi⟩ else 0
  let R : Polynomial ℝ := ∑ i ∈ Finset.range (j.1 + 1), Polynomial.C (c i) * Polynomial.X ^ i
  have hroot : ∀ x ∈ partInterval ε j.1, R.IsRoot (x - splitPt ε (j.1 + 1)) := by
    intro x hx
    have hpt := congrFun hsum ⟨x, partInterval_subset_Icc hε0 j.1 hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
    have hsum_sigma :
        ∑ q : (k : Fin (numIntervals ε)) × Fin (k.1 + 1),
            g' ⟨(q.1, q.2.1), Nat.le_of_lt_succ q.2.2⟩ * basisFn ε q.1.1 q.2.1 x = 0 := by
      rw [← Fintype.sum_equiv (basisIdxEquivSigma (numIntervals ε))
        (fun q : BasisIdx (numIntervals ε) ↦ g' q * basisFn ε q.1.1.1 q.1.2 x)
        (fun q : (k : Fin (numIntervals ε)) × Fin (k.1 + 1) ↦
          g' ⟨(q.1, q.2.1), Nat.le_of_lt_succ q.2.2⟩ * basisFn ε q.1.1 q.2.1 x) (fun _ ↦ rfl)]
      simpa [g', Finset.sum_ite_mem] using hpt
    rw [Fintype.sum_sigma, Finset.sum_eq_single j] at hsum_sigma
    · have heval : R.eval (x - splitPt ε (j.1 + 1)) =
          ∑ i ∈ Finset.range (j.1 + 1), c i * (x - splitPt ε (j.1 + 1)) ^ i := by
        change (Polynomial.evalRingHom (x - splitPt ε (j.1 + 1))) R = _
        rw [map_sum]
        simp [Polynomial.evalRingHom]
      rw [Polynomial.IsRoot, heval, ← Fin.sum_univ_eq_sum_range _ (j.1 + 1)]
      have hcongr : ∑ i : Fin (j.1 + 1), c i.1 * (x - splitPt ε (j.1 + 1)) ^ i.1 =
          ∑ i : Fin (j.1 + 1),
            g' ⟨(j, i.1), Nat.le_of_lt_succ i.2⟩ * basisFn ε j.1 i.1 x :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [c, dite_eq_left (Nat.le_of_lt_succ i.2), basisFn_eq_of_mem hx]
      rw [hcongr]; exact hsum_sigma
    · intro k _ hkj
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [basisFn_eq_zero_of_notMem
          ((pairwise_disjoint_partInterval hε0 hkj).notMem_of_mem_right hx)]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hinf : {y : ℝ | R.IsRoot y}.Infinite := by
    refine Set.Infinite.mono ?_ ((partInterval_infinite hε0 j.isLt).image
      (sub_left_injective (b := splitPt ε (j.1 + 1))).injOn)
    rintro _ ⟨x, hx, rfl⟩
    exact hroot x hx
  have hcoeff := congrArg (fun P : Polynomial ℝ ↦ P.coeff p.1.2)
    (Polynomial.eq_zero_of_infinite_isRoot R hinf)
  have hcoeff_sum : R.coeff p.1.2 =
      ∑ i ∈ Finset.range (j.1 + 1), (Polynomial.C (c i) * Polynomial.X ^ i).coeff p.1.2 :=
    map_sum (Polynomial.lcoeff ℝ p.1.2)
      (fun i ↦ Polynomial.C (c i) * Polynomial.X ^ i) (Finset.range (j.1 + 1))
  have hp_lt : p.1.2 ∈ Finset.range (j.1 + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le p.2)
  rw [hcoeff_sum, Polynomial.coeff_zero] at hcoeff
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, hp_lt, ↓reduceIte] at hcoeff
  have hp_eq : (⟨(j, p.1.2), p.2⟩ : BasisIdx (numIntervals ε)) = p :=
    Subtype.ext (Prod.ext rfl rfl)
  have himp : p.1.2 ≤ j.1 → g p = 0 := by
    simpa [c, dite_eq_left p.2, g', hp_eq, hps] using hcoeff
  exact himp p.2

end Subspace

/-! ### Invariance (`lem:inv`, Corollary 3.5), Matrix $A$, and Spectral Bound -/

section Invariance

private lemma sum_range_basisFn_zero {ε : ℝ} (hε0 : 0 < ε) {m : ℕ} (hm : m ≤ numIntervals ε)
    {k₀ : Fin (numIntervals ε)} {x : ℝ} (hk₀ : x ∈ partInterval ε k₀.1) :
    ∑ k ∈ Finset.range m, basisFn ε k 0 x = if k₀.1 < m then 1 else 0 := by
  split_ifs with hkm
  · rw [Finset.sum_eq_single k₀.1]
    · simp [basisFn_eq_of_mem hk₀]
    · intro k hk hkk₀
      have hkM : k < numIntervals ε := (Finset.mem_range.mp hk).trans_le hm
      rw [basisFn_eq_zero_of_notMem
        ((partInterval_disjoint hε0 hkM k₀.isLt hkk₀).notMem_of_mem_right hk₀)]
    · intro habs; exact absurd (Finset.mem_range.mpr hkm) habs
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    rw [basisFn_eq_zero_of_notMem
      ((partInterval_disjoint hε0 (hk_lt.trans_le hm) k₀.isLt (by omega)).notMem_of_mem_right hk₀)]

private lemma integral_basisFn_smallj_of_le {ε : ℝ} {j : ℕ} (hj1 : j + 1 < numIntervals ε)
    (i : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ splitPt ε (j + 1)) :
    ∫ t in (0 : ℝ)..b, basisFn ε j i t = 0 := by
  have h0 : Set.EqOn (basisFn ε j i) (fun _ ↦ 0) (Set.uIcc 0 b) := fun t ht ↦ by
    rw [Set.uIcc_of_le hb0] at ht
    refine basisFn_eq_zero_of_notMem ?_
    rw [partInterval, ite_eq_left hj1]
    exact fun hmem ↦ by linarith [ht.2, hmem.1]
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

private lemma integral_basisFn_smallj_of_mem {ε : ℝ} (hε0 : 0 < ε) {j : ℕ}
    (hj1 : j + 1 < numIntervals ε) (i : ℕ) {b : ℝ} (hba : splitPt ε (j + 1) ≤ b)
    (hbc : b ≤ splitPt ε j) :
    ∫ t in (0 : ℝ)..b, basisFn ε j i t = (b - splitPt ε (j + 1)) ^ (i + 1) / (i + 1 : ℝ) := by
  have ha0 : 0 ≤ splitPt ε (j + 1) := (splitPt_last_pos hε0).le.trans
    (splitPt_antitone hε0.le (Nat.le_sub_one_of_lt hj1))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_basisFn ε j i 0 (splitPt ε (j + 1)))
    (intervalIntegrable_basisFn ε j i (splitPt ε (j + 1)) b),
    integral_basisFn_smallj_of_le hj1 i ha0 le_rfl, zero_add]
  have hcongr : (Set.Ioo (splitPt ε (j + 1)) b).EqOn (basisFn ε j i)
      (fun t ↦ (t - splitPt ε (j + 1)) ^ i) := fun t ht ↦ by
    refine basisFn_eq_of_mem ?_
    rw [partInterval, ite_eq_left hj1]; exact ⟨ht.1, ht.2.le.trans hbc⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hba hcongr,
    intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ i) (splitPt ε (j + 1)), sub_self,
    integral_pow, zero_pow (Nat.succ_ne_zero i), sub_zero]

private lemma integral_basisFn_smallj_of_ge {ε : ℝ} (hε0 : 0 < ε) {j : ℕ}
    (hj1 : j + 1 < numIntervals ε) (i : ℕ) {b : ℝ} (hbc : splitPt ε j ≤ b) :
    ∫ t in (0 : ℝ)..b, basisFn ε j i t = ε ^ (i + 1) / (i + 1 : ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_basisFn ε j i 0 (splitPt ε j))
    (intervalIntegrable_basisFn ε j i (splitPt ε j) b),
    integral_basisFn_smallj_of_mem hε0 hj1 i (by rw [splitPt_succ]; linarith) le_rfl]
  have hcongr : (Set.Ioo (splitPt ε j) b).EqOn (basisFn ε j i) (fun _ ↦ 0) := fun t ht ↦ by
    refine basisFn_eq_zero_of_notMem ?_
    rw [partInterval, ite_eq_left hj1]; exact fun hmem ↦ by linarith [ht.1, hmem.2]
  rw [intervalIntegral.integral_congr_Ioo_of_le hbc hcongr, intervalIntegral.integral_zero,
    add_zero, splitPt_succ]; ring_nf

/-- Explicit formula `\eqref{eq:smallj}` in Lemma `lem:inv` for `j + 1 < numIntervals ε`. -/
theorem lightningOp_basisFn_smallj {ε : ℝ} (hε0 : 0 < ε) {j : ℕ} (hj1 : j + 1 < numIntervals ε)
    (i : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    lightningOp ε (basisFn ε j i) x =
      (1 / (i + 1 : ℝ)) * (∑ k ∈ Finset.range (j + 1), ε ^ (i + 1) * basisFn ε k 0 x +
        basisFn ε (j + 1) (i + 1) x) := by
  obtain ⟨k₀, hk₀, _⟩ := exists_unique_mem_partInterval hε0 hx
  have hsum_range : ∑ k ∈ Finset.range (j + 1), ε ^ (i + 1) * basisFn ε k 0 x =
      if k₀.1 < j + 1 then ε ^ (i + 1) else 0 := by
    rw [← Finset.mul_sum, sum_range_basisFn_zero hε0 hj1.le hk₀]; split_ifs <;> simp
  rw [hsum_range]
  rcases lt_trichotomy k₀.1 (j + 1) with hk_lt | hk_eq | hk_gt
  · have hnot1 : x ∉ partInterval ε (j + 1) :=
      (partInterval_disjoint hε0 hj1 k₀.isLt (Nat.ne_of_gt hk_lt)).notMem_of_mem_right hk₀
    have hx_gt : splitPt ε (k₀.1 + 1) < x := by
      have h := hk₀; rw [partInterval, ite_eq_left (lt_of_le_of_lt hk_lt hj1)] at h; exact h.1
    have hsp_le : splitPt ε (j + 1) ≤ splitPt ε (k₀.1 + 1) := splitPt_antitone hε0.le hk_lt
    have hsp1 : splitPt ε j ≤ 1 := by
      rw [splitPt]; have := mul_nonneg (Nat.cast_nonneg j) hε0.le; linarith
    have hspx : splitPt ε j ≤ min (x + ε) 1 :=
      le_min (by have := splitPt_succ ε j; linarith) hsp1
    rw [lightningOp_def, integral_basisFn_smallj_of_ge hε0 hj1 i hspx,
      ite_eq_left hk_lt, basisFn_eq_zero_of_notMem hnot1]; ring
  · have hx_mem : x ∈ partInterval ε (j + 1) := by simpa [hk_eq] using hk₀
    have hx_le : x ≤ splitPt ε (j + 1) := by
      have h := hx_mem; rw [partInterval] at h; split_ifs at h <;> exact h.2
    have hsp_le : splitPt ε (j + 2) ≤ x := by
      have h := hx_mem; rw [partInterval] at h; split_ifs at h with hj2
      · exact h.1.le
      · have hj2_eq : j + 2 = numIntervals ε := by omega
        have hsp0 : splitPt ε (j + 2) ≤ 0 := by rw [hj2_eq]; exact splitPt_numIntervals_nonpos hε0
        exact hsp0.trans h.1
    have h1 : x + ε ≤ splitPt ε j := by have := splitPt_succ ε j; linarith
    have hspj1 : splitPt ε j ≤ 1 := by
      rw [splitPt]; have := mul_nonneg (Nat.cast_nonneg j) hε0.le; linarith
    have hba : splitPt ε (j + 1) ≤ x + ε := by have := splitPt_succ ε (j + 1); linarith
    rw [lightningOp_def, min_eq_left (h1.trans hspj1),
      integral_basisFn_smallj_of_mem hε0 hj1 i hba h1,
      ite_eq_right (by omega), basisFn_eq_of_mem hx_mem, zero_add]
    have hdiff : x + ε - splitPt ε (j + 1) = x - splitPt ε (j + 2) := by
      have := splitPt_succ ε (j + 1); linarith
    rw [hdiff]; ring
  · have hnot1 : x ∉ partInterval ε (j + 1) :=
      (partInterval_disjoint hε0 hj1 k₀.isLt (Nat.ne_of_lt hk_gt)).notMem_of_mem_right hk₀
    have hx_le : x ≤ splitPt ε k₀.1 := by
      have h := hk₀; rw [partInterval] at h; split_ifs at h <;> exact h.2
    have hmin_le : min (x + ε) 1 ≤ splitPt ε (j + 1) := (min_le_left _ _).trans <| by
      have hsp := splitPt_antitone hε0.le hk_gt; have hs := splitPt_succ ε (j + 1); linarith
    rw [lightningOp_def, integral_basisFn_smallj_of_le hj1 i
      (le_min (add_nonneg hx.1 hε0.le) zero_le_one) hmin_le,
      ite_eq_right (by omega), basisFn_eq_zero_of_notMem hnot1]; ring

/-- Value of $\mathscr{L}^\epsilon h_{M-1,i}(x)$ on $[0, 1]$ (`\eqref{eq:bigj}`). -/
theorem lightningOp_basisFn_bigj_eq_const {ε : ℝ} (hε0 : 0 < ε) (i : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    lightningOp ε (basisFn ε (numIntervals ε - 1) i) x =
      (ε ^ (i + 1) - ((numIntervals ε : ℝ) * ε - 1) ^ (i + 1)) / (i + 1 : ℝ) := by
  let M := numIntervals ε
  have hM : 0 < M := numIntervals_pos hε0
  have hlast_pos : 0 < splitPt ε (M - 1) := splitPt_last_pos hε0
  have hlast_le_one : splitPt ε (M - 1) ≤ 1 := by
    rw [splitPt]; have := mul_nonneg (Nat.cast_nonneg (M - 1)) hε0.le; linarith
  have hle_min : splitPt ε (M - 1) ≤ min (x + ε) 1 :=
    le_min (by linarith [hx.1, splitPt_last_le hε0]) hlast_le_one
  rw [lightningOp_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_basisFn ε (M - 1) i 0 (splitPt ε (M - 1)))
    (intervalIntegrable_basisFn ε (M - 1) i (splitPt ε (M - 1)) (min (x + ε) 1))]
  have hcongr1 : Set.EqOn (basisFn ε (M - 1) i)
      (fun t ↦ (t - splitPt ε M) ^ i) (Set.uIcc 0 (splitPt ε (M - 1))) := fun t ht ↦ by
    rw [Set.uIcc_of_le hlast_pos.le] at ht
    rw [basisFn_eq_of_mem (by rw [partInterval, ite_eq_right (by omega)]; exact ht),
      Nat.sub_add_cancel hM]
  have hcongr2 : (Set.Ioo (splitPt ε (M - 1)) (min (x + ε) 1)).EqOn
      (basisFn ε (M - 1) i) (fun _ ↦ 0) := fun t ht ↦
    basisFn_eq_zero_of_notMem (by
      rw [partInterval, ite_eq_right (by omega)]; exact fun hmem ↦ by linarith [ht.1, hmem.2])
  rw [intervalIntegral.integral_congr hcongr1,
    intervalIntegral.integral_congr_Ioo_of_le hle_min hcongr2, intervalIntegral.integral_zero,
    add_zero, intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ i) (splitPt ε M), integral_pow]
  have h0 : 0 - splitPt ε M = (M : ℝ) * ε - 1 := by rw [splitPt]; ring
  have h1 : splitPt ε (M - 1) - splitPt ε M = ε := by
    rw [splitPt, splitPt, Nat.cast_sub hM, Nat.cast_one]; ring
  rw [h0, h1]

/-- Explicit basis expansion `\eqref{eq:bigj}` in Lemma `lem:inv` for `j = numIntervals ε - 1`. -/
theorem lightningOp_basisFn_bigj {ε : ℝ} (hε0 : 0 < ε) (i : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    lightningOp ε (basisFn ε (numIntervals ε - 1) i) x =
      ((ε ^ (i + 1) - ((numIntervals ε : ℝ) * ε - 1) ^ (i + 1)) / (i + 1 : ℝ)) *
        ∑ k ∈ Finset.range (numIntervals ε), basisFn ε k 0 x := by
  obtain ⟨k₀, hk₀, _⟩ := exists_unique_mem_partInterval hε0 hx
  rw [sum_range_basisFn_zero hε0 le_rfl hk₀, ite_eq_left k₀.isLt,
    mul_one, lightningOp_basisFn_bigj_eq_const hε0 i hx]

/-- Matrix representation $A$ of $\mathscr{L}^\epsilon$ in the basis $\{h_{j,i}\}$ of
$\mathcal{F}^\epsilon$. -/
noncomputable def opMatrix (ε : ℝ) :
    Matrix (BasisIdx (numIntervals ε)) (BasisIdx (numIntervals ε)) ℝ :=
  Matrix.of fun p q ↦
    if q.1.1.1 + 1 < numIntervals ε then
      if p.1.2 = 0 ∧ p.1.1.1 ≤ q.1.1.1 then ε ^ (q.1.2 + 1) / (q.1.2 + 1 : ℝ)
      else if p.1.1.1 = q.1.1.1 + 1 ∧ p.1.2 = q.1.2 + 1 then 1 / (q.1.2 + 1 : ℝ)
      else 0
    else if p.1.2 = 0 then
      (ε ^ (q.1.2 + 1) - ((numIntervals ε : ℝ) * ε - 1) ^ (q.1.2 + 1)) / (q.1.2 + 1 : ℝ)
    else 0

/-- Definitional unfolding for `opMatrix`. -/
theorem opMatrix_def (ε : ℝ) (p q : BasisIdx (numIntervals ε)) :
    opMatrix ε p q =
      if q.1.1.1 + 1 < numIntervals ε then
        if p.1.2 = 0 ∧ p.1.1.1 ≤ q.1.1.1 then ε ^ (q.1.2 + 1) / (q.1.2 + 1 : ℝ)
        else if p.1.1.1 = q.1.1.1 + 1 ∧ p.1.2 = q.1.2 + 1 then 1 / (q.1.2 + 1 : ℝ)
        else 0
      else if p.1.2 = 0 then
        (ε ^ (q.1.2 + 1) - ((numIntervals ε : ℝ) * ε - 1) ^ (q.1.2 + 1)) / (q.1.2 + 1 : ℝ)
      else 0 := rfl

/-- All entries of `opMatrix ε` are nonnegative when `0 < ε`. -/
theorem opMatrix_nonneg {ε : ℝ} (hε0 : 0 < ε) (p q : BasisIdx (numIntervals ε)) :
    0 ≤ opMatrix ε p q := by
  rw [opMatrix_def]; split_ifs
  · positivity
  · positivity
  · rfl
  · exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (numIntervals_mul_sub_one_nonneg hε0)
      (numIntervals_mul_sub_one_lt hε0).le _)) (by positivity)
  · rfl

/-- Basis expansion of `lightningOp ε (basisFn ε q.1.1.1 q.1.2)` via columns of `opMatrix ε`. -/
theorem lightningOp_basisFn_eq_sum_opMatrix {ε : ℝ} (hε0 : 0 < ε)
    (q : BasisIdx (numIntervals ε)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    lightningOp ε (basisFn ε q.1.1.1 q.1.2) x =
      ∑ p : BasisIdx (numIntervals ε), opMatrix ε p q * basisFn ε p.1.1.1 p.1.2 x := by
  let j := q.1.1.1; let i := q.1.2
  rw [Fintype.sum_equiv (basisIdxEquivSigma (numIntervals ε))
    (fun p : BasisIdx (numIntervals ε) ↦ opMatrix ε p q * basisFn ε p.1.1.1 p.1.2 x)
    (fun r : (k : Fin (numIntervals ε)) × Fin (k.1 + 1) ↦
      opMatrix ε ⟨(r.1, r.2.1), Nat.le_of_lt_succ r.2.2⟩ q * basisFn ε r.1.1 r.2.1 x)
    (fun _ ↦ rfl), Fintype.sum_sigma]
  by_cases hj1 : j + 1 < numIntervals ε
  · rw [lightningOp_basisFn_smallj hε0 hj1 i hx]
    have hinner : ∀ k : Fin (numIntervals ε),
        ∑ i' : Fin (k.1 + 1),
            opMatrix ε ⟨(k, i'.1), Nat.le_of_lt_succ i'.2⟩ q * basisFn ε k.1 i'.1 x =
          (if k.1 ≤ j then (ε ^ (i + 1) / (i + 1 : ℝ)) * basisFn ε k.1 0 x else 0) +
            (if k.1 = j + 1 then (1 / (i + 1 : ℝ)) * basisFn ε (j + 1) (i + 1) x else 0) := by
      intro k; by_cases hkj : k.1 ≤ j
      · have hne : k.1 ≠ q.1.1.1 + 1 := by omega
        rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ k.1⟩]
        · rw [opMatrix_def, ite_eq_left hj1, ite_eq_left ⟨rfl, hkj⟩, ite_eq_left hkj,
            ite_eq_right hne, add_zero]
        · intro i' _ hi'0
          have hi'_ne : i'.1 ≠ 0 := Fin.val_ne_of_ne hi'0
          rw [opMatrix_def, ite_eq_left hj1, ite_eq_right (fun h ↦ hi'_ne h.1),
            ite_eq_right (fun h ↦ hne h.1), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hkj1 : k.1 = j + 1
        · rw [Finset.sum_eq_single ⟨i + 1, by omega⟩]
          · rw [opMatrix_def, ite_eq_left hj1, ite_eq_right (fun h ↦ hkj h.2),
              ite_eq_left ⟨hkj1, rfl⟩, ite_eq_right hkj, ite_eq_left hkj1, zero_add]
            dsimp only; rw [hkj1]
          · intro i' _ hi'_ne
            have h1 : i'.1 ≠ q.1.2 + 1 := Fin.val_ne_of_ne hi'_ne
            rw [opMatrix_def, ite_eq_left hj1, ite_eq_right (fun h ↦ hkj h.2),
              ite_eq_right (fun h ↦ h1 h.2), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hkj, ite_eq_right hkj1, add_zero]
          refine Finset.sum_eq_zero fun i' _ ↦ ?_
          rw [opMatrix_def, ite_eq_left hj1, ite_eq_right (fun h ↦ hkj h.2),
            ite_eq_right (fun h ↦ hkj1 h.1), zero_mul]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hsum1 :
        ∑ k : Fin (numIntervals ε), (if k.1 ≤ j then (ε ^ (i + 1) / (i + 1 : ℝ)) *
            basisFn ε k.1 0 x else 0) =
          (1 / (i + 1 : ℝ)) * ∑ k ∈ Finset.range (j + 1), ε ^ (i + 1) * basisFn ε k 0 x := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦
          if k ≤ j then (ε ^ (i + 1) / (i + 1 : ℝ)) * basisFn ε k 0 x else 0) (numIntervals ε),
        ← Nat.add_sub_of_le hj1.le, Finset.sum_range_add]
      have htail : ∑ k ∈ Finset.range (numIntervals ε - (j + 1)),
          (if j + 1 + k ≤ j then (ε ^ (i + 1) / (i + 1 : ℝ)) * basisFn ε (j + 1 + k) 0 x
            else 0) = 0 := Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)
      rw [htail, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
    have hsum2 :
        ∑ k : Fin (numIntervals ε), (if k.1 = j + 1 then (1 / (i + 1 : ℝ)) *
            basisFn ε (j + 1) (i + 1) x else 0) =
          (1 / (i + 1 : ℝ)) * basisFn ε (j + 1) (i + 1) x := by
      rw [Finset.sum_eq_single ⟨j + 1, hj1⟩]
      · simp
      · intro k _ hk; simp [Fin.val_ne_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, hsum2, mul_add]
  · have hj_eq : j = numIntervals ε - 1 := by have := q.1.1.isLt; omega
    have hinner : ∀ k : Fin (numIntervals ε),
        ∑ i' : Fin (k.1 + 1),
            opMatrix ε ⟨(k, i'.1), Nat.le_of_lt_succ i'.2⟩ q * basisFn ε k.1 i'.1 x =
          ((ε ^ (i + 1) - ((numIntervals ε : ℝ) * ε - 1) ^ (i + 1)) / (i + 1 : ℝ)) *
            basisFn ε k.1 0 x := by
      intro k
      rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ k.1⟩]
      · rw [opMatrix_def, ite_eq_right hj1, ite_eq_left rfl]
      · intro i' _ hi'0
        have hi'_ne : i'.1 ≠ 0 := Fin.val_ne_of_ne hi'0
        rw [opMatrix_def, ite_eq_right hj1, ite_eq_right hi'_ne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ basisFn ε k 0 x) (numIntervals ε)]
    change lightningOp ε (basisFn ε j i) x = _
    rw [hj_eq, lightningOp_basisFn_bigj hε0 i hx]

private lemma lightningOp_linearComb_basisFn {ε : ℝ} (hε0 : 0 < ε)
    (c : BasisIdx (numIntervals ε) → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    lightningOp ε (fun t ↦ ∑ q : BasisIdx (numIntervals ε), c q * basisFn ε q.1.1.1 q.1.2 t) x =
      ∑ p : BasisIdx (numIntervals ε), (opMatrix ε *ᵥ c) p * basisFn ε p.1.1.1 p.1.2 x := by
  rw [lightningOp_sum fun q _ ↦ (intervalIntegrable_basisFn ε q.1.1.1 q.1.2 0 _).const_mul (c q)]
  have hsmul : ∑ q : BasisIdx (numIntervals ε),
        lightningOp ε (fun t ↦ c q * basisFn ε q.1.1.1 q.1.2 t) x =
      ∑ q : BasisIdx (numIntervals ε),
        c q * ∑ p : BasisIdx (numIntervals ε), opMatrix ε p q * basisFn ε p.1.1.1 p.1.2 x :=
    Finset.sum_congr rfl fun q _ ↦ by
      rw [← lightningOp_basisFn_eq_sum_opMatrix hε0 q hx]
      exact lightningOp_smul ε (c q) x (basisFn ε q.1.1.1 q.1.2)
  rw [hsmul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Lemma `lem:inv`: for `0 < ε`, `piecePolySpace ε` is invariant under `lightningOp ε`. -/
theorem lightningOp_mem_piecePolySpace {ε : ℝ} (hε0 : 0 < ε) {f : ℝ → ℝ}
    (hf : (fun x : Set.Icc (0 : ℝ) 1 ↦ f x) ∈ piecePolySpace ε) :
    (fun x : Set.Icc (0 : ℝ) 1 ↦ lightningOp ε f x) ∈ piecePolySpace ε := by
  obtain ⟨c, hc⟩ := exists_coords_of_mem_piecePolySpace hε0 hf
  have heq : (fun x : Set.Icc (0 : ℝ) 1 ↦ lightningOp ε f x) =
      ∑ p : BasisIdx (numIntervals ε),
        (opMatrix ε *ᵥ c) p • (fun x : Set.Icc (0 : ℝ) 1 ↦ basisFn ε p.1.1.1 p.1.2 x) := by
    ext x
    rw [lightningOp_congr_Icc hε0.le x.2 (fun t ht ↦ by simpa using hc ⟨t, ht⟩),
      lightningOp_linearComb_basisFn hε0 c x.2]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (basisFn_mem_piecePolySpace hε0 p)

/-- Corollary 3.5: for `0 < ε` and `n : ℕ`, `pathProbFn ε n` restricted to `[0, 1]` lies in
`piecePolySpace ε`. -/
theorem pathProbFn_mem_piecePolySpace {ε : ℝ} (hε0 : 0 < ε) :
    ∀ n : ℕ, (fun x : Set.Icc (0 : ℝ) 1 ↦ pathProbFn ε n x) ∈ piecePolySpace ε
  | 0 => by rw [mem_piecePolySpace_iff]; exact fun j _ ↦ ⟨1, by simp, fun _ _ ↦ by simp⟩
  | n + 1 => lightningOp_mem_piecePolySpace hε0 (pathProbFn_mem_piecePolySpace hε0 n)

/-- Basis coordinate expansion of `pathProbFn ε n` on `[0, 1]` via `opMatrix ε ^ n`. -/
theorem pathProbFn_eq_sum_matrix_pow {ε : ℝ} (hε0 : 0 < ε) :
    ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      pathProbFn ε n x = ∑ p : BasisIdx (numIntervals ε),
        ((opMatrix ε ^ n) *ᵥ fun q : BasisIdx (numIntervals ε) ↦
          if q.1.2 = 0 then (1 : ℝ) else 0) p * basisFn ε p.1.1.1 p.1.2 x
  | 0, x, hx => by
    let u : BasisIdx (numIntervals ε) → ℝ := fun q ↦ if q.1.2 = 0 then 1 else 0
    obtain ⟨k₀, hk₀, _⟩ := exists_unique_mem_partInterval hε0 hx
    rw [pow_zero, Matrix.one_mulVec, Fintype.sum_equiv (basisIdxEquivSigma (numIntervals ε))
      (fun p : BasisIdx (numIntervals ε) ↦ u p * basisFn ε p.1.1.1 p.1.2 x)
      (fun r : (j : Fin (numIntervals ε)) × Fin (j.1 + 1) ↦
        u ⟨(r.1, r.2.1), Nat.le_of_lt_succ r.2.2⟩ * basisFn ε r.1.1 r.2.1 x) (fun _ ↦ rfl),
      Fintype.sum_sigma, Finset.sum_eq_single k₀]
    · rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ k₀.1⟩]
      · simp [u, basisFn_eq_of_mem hk₀]
      · intro i _ hi0; simp [u, show i.1 ≠ 0 from fun h ↦ hi0 (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hkk₀
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [basisFn_eq_zero_of_notMem
          ((pairwise_disjoint_partInterval hε0 hkk₀).notMem_of_mem_right hk₀)]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  | n + 1, x, hx => by
    let u : BasisIdx (numIntervals ε) → ℝ := fun q ↦ if q.1.2 = 0 then 1 else 0
    have hcongr : Set.EqOn (pathProbFn ε n)
        (fun t ↦ ∑ p : BasisIdx (numIntervals ε),
          ((opMatrix ε ^ n) *ᵥ u) p * basisFn ε p.1.1.1 p.1.2 t) (Set.Icc 0 1) :=
      fun t ht ↦ pathProbFn_eq_sum_matrix_pow hε0 n ht
    rw [pathProbFn_succ, lightningOp_congr_Icc hε0.le hx hcongr,
      lightningOp_linearComb_basisFn hε0 _ hx, pow_succ', ← Matrix.mulVec_mulVec]

/-- Equation `\eqref{eq:probeval}`: $F_n^\epsilon(1)$ equals the `(0, 0)`-entry of
`opMatrix ε ^ n *ᵥ initVec`. -/
theorem pathProbFn_eq_matrix_pow {ε : ℝ} (hε0 : 0 < ε) (n : ℕ) :
    pathProbFn ε n 1 =
      ((opMatrix ε ^ n) *ᵥ fun q : BasisIdx (numIntervals ε) ↦
        if q.1.2 = 0 then (1 : ℝ) else 0) ⟨(⟨0, numIntervals_pos hε0⟩, 0), le_rfl⟩ := by
  have h1_mem0 : (1 : ℝ) ∈ partInterval ε 0 := by
    rw [partInterval]; split_ifs <;> simp [splitPt, hε0]
  let p₀ : BasisIdx (numIntervals ε) := ⟨(⟨0, numIntervals_pos hε0⟩, 0), le_rfl⟩
  rw [pathProbFn_eq_sum_matrix_pow hε0 n (Set.right_mem_Icc.mpr zero_le_one),
    Finset.sum_eq_single p₀]
  · simp [p₀, basisFn_eq_of_mem h1_mem0]
  · intro p _ hpp₀
    have hp_ne : p.1.1.1 ≠ 0 := fun h0 ↦ hpp₀ (Subtype.ext (Prod.ext (Fin.ext (by
      dsimp [p₀]; exact h0)) (by dsimp [p₀]; have := p.2; omega)))
    simp [basisFn_eq_zero_of_notMem ((partInterval_disjoint hε0 p.1.1.isLt
      (numIntervals_pos hε0) hp_ne).notMem_of_mem_right h1_mem0)]
  · intro h; exact absurd (Finset.mem_univ p₀) h

end Invariance

/-! ### Spectral Radius and Growth Bound at $\epsilon_0 = 0.1481$ -/

section SpectralBound

/-- At $\epsilon_0 = 1481 / 10000$, `numIntervals (1481 / 10000) = 7`. -/
theorem numIntervals_eps0 : numIntervals (1481 / 10000) = 7 := by
  rw [numIntervals, Nat.ceil_eq_iff (by norm_num)]; norm_num

/-- At $M = 7$, `Fintype.card (BasisIdx 7) = 28`. -/
theorem card_basisIdx_seven : Fintype.card (BasisIdx 7) = 28 := by rw [card_basisIdx]

/-- Rational positive approximate Perron eigenvector at $\epsilon_0 = 1481 / 10000$, ordered
lexicographically by `(j, i)`. -/
def certVecQ (p : BasisIdx 7) : ℚ :=
  [522512, 315092, 1400538, 148842, 844571, 1876999, 59482, 398955, 1131893, 1677033, 20317,
   159436, 534678, 1011307, 1123778, 5644, 54457, 213676, 477716, 677676, 602434, 1000, 15129,
   72983, 190912, 320117, 363288, 269127].getD (p.1.1.1 * (p.1.1.1 + 1) / 2 + p.1.2) 0

/-- Exact rational representation of `opMatrix (1481 / 10000)`. -/
def opMatrixQ : Matrix (BasisIdx 7) (BasisIdx 7) ℚ :=
  Matrix.of fun p q ↦
    let eps : ℚ := 1481 / 10000
    if q.1.1.1 + 1 < 7 then
      if p.1.2 = 0 ∧ p.1.1.1 ≤ q.1.1.1 then eps ^ (q.1.2 + 1) / (q.1.2 + 1 : ℚ)
      else if p.1.1.1 = q.1.1.1 + 1 ∧ p.1.2 = q.1.2 + 1 then 1 / (q.1.2 + 1 : ℚ)
      else 0
    else if p.1.2 = 0 then (eps ^ (q.1.2 + 1) - (7 * eps - 1) ^ (q.1.2 + 1)) / (q.1.2 + 1 : ℚ)
    else 0

/-- Every entry of `certVecQ` is strictly positive. -/
theorem certVecQ_pos (p : BasisIdx 7) : 0 < certVecQ p := by revert p; decide

/-- Every entry of `certVecQ` is at least `1`. -/
theorem certVecQ_ge_one (p : BasisIdx 7) : 1 ≤ certVecQ p := by revert p; decide

/-- Verified rational inequality `(opMatrixQ *ᵥ certVecQ) p < (3731 / 10000 : ℚ) * certVecQ p`. -/
theorem opMatrixQ_mulVec_lt (p : BasisIdx 7) :
    (opMatrixQ *ᵥ certVecQ) p < (3731 / 10000 : ℚ) * certVecQ p := by
  change (∑ q : BasisIdx 7, opMatrixQ p q * certVecQ q) < _
  rw [Fintype.sum_equiv (basisIdxEquivSigma 7)
    (fun q : BasisIdx 7 ↦ opMatrixQ p q * certVecQ q)
    (fun r : (j : Fin 7) × Fin (j.1 + 1) ↦
      opMatrixQ p ((basisIdxEquivSigma 7).symm r) * certVecQ ((basisIdxEquivSigma 7).symm r))
    (fun _ ↦ rfl), Fintype.sum_sigma]
  let r := basisIdxEquivSigma 7 p
  have hp : p = (basisIdxEquivSigma 7).symm r := rfl
  rw [hp]
  rcases r with ⟨k, i'⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    basisIdxEquivSigma, Equiv.coe_fn_symm_mk, opMatrixQ, certVecQ, Matrix.of_apply]
  fin_cases k <;> fin_cases i' <;> norm_num

/-- Reindexed `opMatrix (1481 / 10000)` coincides with the real cast of `opMatrixQ`. -/
theorem opMatrix_cast_eps0 :
    (opMatrix (1481 / 10000 : ℝ)).reindex (basisIdxCast numIntervals_eps0)
      (basisIdxCast numIntervals_eps0) = opMatrixQ.map ((↑) : ℚ → ℝ) := by
  ext p q
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, opMatrix, opMatrixQ,
    Matrix.of_apply, basisIdxCast, Equiv.coe_fn_symm_mk, Fin.val_cast]
  rw [numIntervals_eps0]; split_ifs <;> push_cast <;> rfl

/-- Real sub-eigenvector inequality at $\epsilon_0 = 1481 / 10000$ on `BasisIdx 7`. -/
theorem opMatrix_mulVec_lt_at_eps0 (p : BasisIdx 7) :
    (((opMatrix (1481 / 10000 : ℝ)).reindex (basisIdxCast numIntervals_eps0)
      (basisIdxCast numIntervals_eps0)) *ᵥ fun q ↦ (certVecQ q : ℝ)) p <
      (3731 / 10000 : ℝ) * (certVecQ p : ℝ) := by
  rw [opMatrix_cast_eps0]
  have hcast : ((opMatrixQ.map ((↑) : ℚ → ℝ)) *ᵥ fun q ↦ (certVecQ q : ℝ)) p =
      ((opMatrixQ *ᵥ certVecQ) p : ℝ) := by
    simpa [Function.comp_def] using
      (RingHom.map_mulVec (Rat.castHom ℝ) opMatrixQ certVecQ p).symm
  rw [hcast]
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
    Rat.cast_lt (K := ℝ).mpr (opMatrixQ_mulVec_lt p)

private lemma exists_max_ratio_mulVec_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ p q, 0 ≤ A p q) {w : ι → ℝ} (hw : ∀ p, 0 < w p) {r : ℝ}
    (hAw : ∀ p, (A *ᵥ w) p < r * w p) {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (heig : A.map Complex.ofReal *ᵥ v = μ • v) : ‖μ‖ < r := by
  obtain ⟨p₀, _, hp₀⟩ :=
    Finset.exists_max_image Finset.univ (fun p ↦ ‖v p‖ / w p) Finset.univ_nonempty
  let t : ℝ := ‖v p₀‖ / w p₀
  have hv_le : ∀ q, ‖v q‖ ≤ t * w q := fun q ↦ (div_le_iff₀ (hw q)).mp (hp₀ q (Finset.mem_univ q))
  have ht_pos : 0 < t := by
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hv
    exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hq₀) (hw q₀)) (hp₀ q₀ (Finset.mem_univ q₀))
  have htw : t * w p₀ = ‖v p₀‖ := div_mul_cancel₀ _ (hw p₀).ne'
  have hrow := congrFun heig p₀
  simp only [Pi.smul_apply, smul_eq_mul] at hrow
  have hbound : ‖μ‖ * ‖v p₀‖ < r * ‖v p₀‖ := calc
    ‖μ‖ * ‖v p₀‖ = ‖μ * v p₀‖ := (norm_mul μ (v p₀)).symm
    _ = ‖(A.map Complex.ofReal *ᵥ v) p₀‖ := by rw [hrow]
    _ = ‖∑ q, (A p₀ q : ℂ) * v q‖ := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ q, ‖(A p₀ q : ℂ) * v q‖ := norm_sum_le _ _
    _ = ∑ q, A p₀ q * ‖v q‖ := Finset.sum_congr rfl fun q _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA p₀ q)]
    _ ≤ ∑ q, A p₀ q * (t * w q) :=
      Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hv_le q) (hA p₀ q)
    _ = t * (A *ᵥ w) p₀ := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    _ < t * (r * w p₀) := mul_lt_mul_of_pos_left (hAw p₀) ht_pos
    _ = r * ‖v p₀‖ := by rw [← htw]; ring
  exact lt_of_mul_lt_mul_right hbound (norm_nonneg (v p₀))

/-- Every complex eigenvalue `μ` of `opMatrix (1481 / 10000)` satisfies `‖μ‖ < 3731 / 10000`. -/
theorem eigenvalue_norm_lt_at_eps0 {μ : ℂ}
    {v : BasisIdx (numIntervals (1481 / 10000)) → ℂ} (hv : v ≠ 0)
    (heig : (opMatrix (1481 / 10000 : ℝ)).map Complex.ofReal *ᵥ v = μ • v) :
    ‖μ‖ < 3731 / 10000 := by
  let e := basisIdxCast numIntervals_eps0
  have hne : Nonempty (BasisIdx (numIntervals (1481 / 10000))) :=
    ⟨⟨(⟨0, numIntervals_pos (by norm_num)⟩, 0), le_rfl⟩⟩
  refine exists_max_ratio_mulVec_lt (opMatrix_nonneg (by norm_num))
    (w := fun p ↦ (certVecQ (e p) : ℝ))
    (fun p ↦ by exact_mod_cast certVecQ_pos (e p)) (fun p ↦ ?_) hv heig
  have hrow : (opMatrix (1481 / 10000 : ℝ) *ᵥ fun q ↦ (certVecQ (e q) : ℝ)) p =
      (((opMatrix (1481 / 10000 : ℝ)).reindex e e) *ᵥ fun q ↦ (certVecQ q : ℝ)) (e p) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e
      (fun q ↦ opMatrix (1481 / 10000 : ℝ) p q * (certVecQ (e q) : ℝ))
      (fun q ↦ opMatrix (1481 / 10000 : ℝ) (e.symm (e p)) (e.symm q) * (certVecQ q : ℝ))
      (fun q ↦ by simp [e])
  rw [hrow]; exact opMatrix_mulVec_lt_at_eps0 (e p)

/-- Every complex eigenvalue `μ` of the reindexed matrix on `BasisIdx 7` satisfies
`‖μ‖ < 3731 / 10000`. -/
theorem eigenvalue_norm_le_at_eps0 {μ : ℂ} {v : BasisIdx 7 → ℂ} (hv : v ≠ 0)
    (heig : ((opMatrix (1481 / 10000 : ℝ)).reindex (basisIdxCast numIntervals_eps0)
      (basisIdxCast numIntervals_eps0)).map Complex.ofReal *ᵥ v = μ • v) :
    ‖μ‖ < 3731 / 10000 := by
  have hne : Nonempty (BasisIdx 7) := ⟨⟨(⟨0, by decide⟩, 0), le_rfl⟩⟩
  exact exists_max_ratio_mulVec_lt
    (fun p q ↦ by
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      exact opMatrix_nonneg (by norm_num) _ _)
    (fun p ↦ by exact_mod_cast certVecQ_pos p) opMatrix_mulVec_lt_at_eps0 hv heig

/-- Every complex eigenvalue `μ` at $\epsilon_0 = 1481 / 10000$ satisfies
`‖μ‖ < 373246 / 1000000`. -/
theorem eigenvalue_norm_lt_threshold_at_eps0 {μ : ℂ} {v : BasisIdx 7 → ℂ} (hv : v ≠ 0)
    (heig : ((opMatrix (1481 / 10000 : ℝ)).reindex (basisIdxCast numIntervals_eps0)
      (basisIdxCast numIntervals_eps0)).map Complex.ofReal *ᵥ v = μ • v) :
    ‖μ‖ < 373246 / 1000000 :=
  (eigenvalue_norm_le_at_eps0 hv heig).trans (by norm_num)

private lemma mulVec_pow_le_of_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ p q, 0 ≤ A p q) {w : ι → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hAw : ∀ p, (A *ᵥ w) p ≤ r * w p) {u : ι → ℝ} (hu : ∀ p, u p ≤ w p) :
    ∀ (n : ℕ) (p : ι), ((A ^ n) *ᵥ u) p ≤ r ^ n * w p
  | 0, p => by simpa using hu p
  | n + 1, p => by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc
      (A *ᵥ ((A ^ n) *ᵥ u)) p = ∑ q, A p q * ((A ^ n) *ᵥ u) q := rfl
      _ ≤ ∑ q, A p q * (r ^ n * w q) :=
        Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_left (mulVec_pow_le_of_mulVec_le hA hr hAw hu n q) (hA p q)
      _ = r ^ n * (A *ᵥ w) p := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ ≤ r ^ n * (r * w p) := mul_le_mul_of_nonneg_left (hAw p) (pow_nonneg hr n)
      _ = r ^ (n + 1) * w p := by ring

/-- Exponential decay of $F_n^{\epsilon_0}(1)$ at $\epsilon_0 = 1481 / 10000$: there exists `C > 0`
such that `pathProbFn (1481 / 10000) n 1 ≤ C * (3731 / 10000) ^ n` for all `n : ℕ`. -/
theorem pathProbFn_le_pow_at_eps0 :
    ∃ C > 0, ∀ n : ℕ, pathProbFn (1481 / 10000) n 1 ≤ C * (3731 / 10000 : ℝ) ^ n := by
  let e := basisIdxCast numIntervals_eps0
  let p₀ : BasisIdx (numIntervals (1481 / 10000)) :=
    ⟨(⟨0, numIntervals_pos (by norm_num)⟩, 0), le_rfl⟩
  let w : BasisIdx (numIntervals (1481 / 10000)) → ℝ := fun p ↦ (certVecQ (e p) : ℝ)
  let u : BasisIdx (numIntervals (1481 / 10000)) → ℝ := fun q ↦ if q.1.2 = 0 then 1 else 0
  have hw_lt : ∀ p, (opMatrix (1481 / 10000 : ℝ) *ᵥ w) p ≤ (3731 / 10000 : ℝ) * w p := fun p ↦ by
    have hrow : (opMatrix (1481 / 10000 : ℝ) *ᵥ w) p =
        (((opMatrix (1481 / 10000 : ℝ)).reindex e e) *ᵥ fun q ↦ (certVecQ q : ℝ)) (e p) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, w]
      exact Fintype.sum_equiv e
        (fun q ↦ opMatrix (1481 / 10000 : ℝ) p q * (certVecQ (e q) : ℝ))
        (fun q ↦ opMatrix (1481 / 10000 : ℝ) (e.symm (e p)) (e.symm q) * (certVecQ q : ℝ))
        (fun q ↦ by simp [e])
    rw [hrow]; exact (opMatrix_mulVec_lt_at_eps0 (e p)).le
  have hu_le : ∀ p, u p ≤ w p := fun p ↦ by
    dsimp [w, u]
    have hge : (1 : ℝ) ≤ (certVecQ (e p) : ℝ) := by exact_mod_cast certVecQ_ge_one (e p)
    split_ifs <;> linarith
  refine ⟨w p₀, by dsimp [w]; exact_mod_cast certVecQ_pos (e p₀), fun n ↦ ?_⟩
  rw [pathProbFn_eq_matrix_pow (by norm_num) n]
  calc
    ((opMatrix (1481 / 10000 : ℝ) ^ n) *ᵥ u) p₀
      ≤ (3731 / 10000 : ℝ) ^ n * w p₀ :=
        mulVec_pow_le_of_mulVec_le (opMatrix_nonneg (by norm_num)) (by norm_num) hw_lt hu_le n p₀
    _ = w p₀ * (3731 / 10000 : ℝ) ^ n := mul_comm _ _

end SpectralBound

end Papers.arxiv_2101_09383
