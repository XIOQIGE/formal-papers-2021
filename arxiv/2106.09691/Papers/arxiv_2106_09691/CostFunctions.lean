module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Gedda, Larisa Beilina, and Ruomu
   Tan, "Interactive Change Point Detection using optimisation approach and Bayesian statistics
   applied to real world applications", arXiv:2106.09691v1 (submitted 2021-06-17),
   https://arxiv.org/abs/2106.09691v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.RidgePrecision
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Change Point Detection: Grids, Jumps, Local Extrema, and Parametric Cost Functions

Formalization of the discrete time grid, continuous-time jump functional, segment index sets,
$\varepsilon$-neighborhood local extrema, and parametric segment cost functions (Gaussian $L_2$,
Laplace $L_1$, univariate and multivariate Gaussian log-likelihood $c_{\mathrm{Normal}}$,
ordinary linear regression, autoregressive $\mathrm{AR}(p)$, Ridge, and Lasso) from Sections 2.1
and 2.2.2 of Gedda, Beilina, and Tan (`arXiv:2106.09691v1`, submitted 2021-06-17).

Built directly on `ProbabilityTheory.finsetSampleMean`, `ProbabilityTheory.centralSampleMedian`,
and `ProbabilityTheory.ridgePrecision` / `ProbabilityTheory.ridge_completion_of_square`.

## Main declarations

- `ChangePoint.equidistantGrid`, `ChangePoint.HasJumpAt`, `ChangePoint.segIndices`,
  `ChangePoint.IsEpsLocalExtr`, `ChangePoint.isLocalExtr_iff_exists_isEpsLocalExtr`:
  discrete time grid, jump limit, half-open segment indices `(a, b]`, and $\varepsilon$-ball
  characterization of local extrema.
- `ChangePoint.segMean`, `ChangePoint.segMeanVec`, `ChangePoint.costL2`, `ChangePoint.costL2Vec`,
  `ChangePoint.costL2_le_sum_sq_sub_const`, `ChangePoint.costL2_split_eq`,
  `ChangePoint.costL2_superadditive`, `ChangePoint.costL2Vec_fin_one_eq_costL2`:
  mean-shift $L_2$ cost, parallel-axis optimality, exact split identity, and superadditivity.
- `ChangePoint.segMedian`, `ChangePoint.costL1`, `ChangePoint.costL1_le_sum_abs_sub`,
  `ChangePoint.costL1_superadditive`: median $L_1$ cost, order-statistic pairing optimality, and
  superadditivity.
- `ChangePoint.segVar`, `ChangePoint.costNormal`, `ChangePoint.costNormal_le_gaussian_negLogLik`,
  `ChangePoint.costNormal_superadditive`, `ChangePoint.segCov`, `ChangePoint.costNormalVec`,
  `ChangePoint.segCov_posSemidef`, `ChangePoint.costNormalVec_eq_log_det_add_dim`,
  `ChangePoint.costNormalVec_fin_one_eq_costNormal`: univariate and multivariate Gaussian
  mean-and-variance MLE cost functions.
- `ChangePoint.linearRegObj`, `ChangePoint.ridgeObj`, `ChangePoint.lassoObj`,
  `ChangePoint.costLinReg`, `ChangePoint.costRidge`, `ChangePoint.costLasso`,
  `ChangePoint.arCovariate`, `ChangePoint.costAR`, `ChangePoint.costAR4`,
  `ChangePoint.costLinReg_superadditive`, `ChangePoint.costAR_superadditive`,
  `ChangePoint.costRidge_superadditive_add_gamma`,
  `ChangePoint.costRidge_lengthScaled_superadditive`,
  `ChangePoint.costLasso_superadditive_add_gamma`,
  `ChangePoint.costLasso_lengthScaled_superadditive`,
  `ChangePoint.exists_costRidge_split_gt`, `ChangePoint.exists_costLasso_split_gt`,
  `ChangePoint.exists_costLasso_split_gt_of_pos`,
  `ChangePoint.existsUnique_isMinOn_ridgeObj`, `ChangePoint.exists_isMinOn_lassoObj`:
  linear, autoregressive, Ridge, and Lasso regression costs, monotonicity, superadditivity,
  sharpness witnesses for fixed-$\gamma$ splitting, and existence/uniqueness of minimizers.

## Source correspondence

From Section 2 of `arXiv:2106.09691v1` (submitted 2021-06-17):

- Section 2.1 (Equation (2.1), Definition 1 footnote):
  `equidistantGrid`, `HasJumpAt`, `segIndices`, `IsEpsLocalExtr`,
  `isLocalExtr_iff_exists_isEpsLocalExtr`.
- Section 2.2.2 (Equation (2.6)): `segMean`, `segMeanVec`, `costL2`, `costL2Vec`,
  `costL2_le_sum_sq_sub_const`, `costL2_split_eq`, `costL2_superadditive`,
  `costL2Vec_fin_one_eq_costL2`.
- Section 2.2.2 (Equation (2.7)): `segMedian`, `costL1`, `costL1_le_sum_abs_sub`,
  `costL1_superadditive`.
- Section 2.2.2 (Equations (2.8)–(2.9)):
  `segVar`, `costNormal`, `costNormal_eq_mul_log_add_len`, `costNormal_le_gaussian_negLogLik`,
  `costNormal_superadditive`, `segCov`, `costNormalVec`, `segCov_posSemidef`,
  `costNormalVec_eq_log_det_add_dim`, `costNormalVec_fin_one_eq_costNormal`.
- Section 2.2.2 (Equations (2.10)–(2.13)): `linearRegObj`, `ridgeObj`, `lassoObj`, `costLinReg`,
  `costRidge`, `costLasso`, `arCovariate`, `costAR`, `costAR4`, `costRidge_zero_gamma`,
  `costLasso_zero_gamma`, `costLinReg_le_costRidge`, `costRidge_mono_gamma`,
  `costLinReg_le_costLasso`, `costLasso_mono_gamma`, `costLinReg_le_costL2`,
  `costRidge_le_costL2`, `costLasso_le_costL2`, `costLinReg_eq_zero_of_affine`,
  `costLinReg_superadditive`, `costAR_superadditive`, `costRidge_superadditive_add_gamma`,
  `costRidge_lengthScaled_superadditive`, `costLasso_superadditive_add_gamma`,
  `costLasso_lengthScaled_superadditive`, `exists_costRidge_split_gt`,
  `exists_costLasso_split_gt`, `exists_costLasso_split_gt_of_pos`,
  `existsUnique_isMinOn_ridgeObj`, `exists_isMinOn_lassoObj`.
-/

public section

open Filter Matrix ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2106_09691

namespace ChangePoint

/-! ### Section 1: Discrete Time Grid, Jump Limit, Segment Indices, and Local Extrema -/

section GridAndSegments

/-- Equidistant time grid on $[0, T]$ with $n$ points and step $dt = T / (n - 1)$, mapping index
$i$ to $t_i = i \cdot T / (n - 1)$. -/
@[expose] noncomputable def equidistantGrid (T : ℝ) (n : ℕ) (i : ℕ) : ℝ :=
  (i : ℝ) * (T / ((n - 1 : ℕ) : ℝ))
/-- Unfolding lemma for `ChangePoint.equidistantGrid`. -/
lemma equidistantGrid_def (T : ℝ) (n : ℕ) :
    equidistantGrid T n = fun i : ℕ ↦ (i : ℝ) * (T / ((n - 1 : ℕ) : ℝ)) := rfl
@[simp, grind =] lemma equidistantGrid_zero (T : ℝ) (n : ℕ) :
    equidistantGrid T n 0 = 0 := by simp [equidistantGrid]
@[simp, grind =] lemma equidistantGrid_succ (T : ℝ) (n i : ℕ) :
    equidistantGrid T n (i + 1) = equidistantGrid T n i + T / ((n - 1 : ℕ) : ℝ) := by
  simp only [equidistantGrid, Nat.cast_add, Nat.cast_one]; ring
/-- The final grid index $n - 1$ lands at $T$ whenever $1 < n$. -/
lemma equidistantGrid_last (T : ℝ) {n : ℕ} (hn : 1 < n) : equidistantGrid T n (n - 1) = T := by
  have hne : (((n - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [equidistantGrid, mul_div_cancel₀ T hne]
/-- For $0 < T$ and $1 < n$, `ChangePoint.equidistantGrid T n` is strictly increasing. -/
theorem strictMono_equidistantGrid {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 < n) :
    StrictMono (equidistantGrid T n) := fun _ _ hij ↦
  mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (div_pos hT (Nat.cast_pos.mpr (by omega)))

/-- Right-hand symmetric jump predicate $[y_t] = \lim_{s \to 0^+} (y(t + s) - y(t - s)) = J$. -/
def HasJumpAt (y : ℝ → ℝ) (t J : ℝ) : Prop :=
  Tendsto (fun s ↦ y (t + s) - y (t - s)) (𝓝[>] 0) (𝓝 J)
/-- Unfolding lemma for `ChangePoint.HasJumpAt`. -/
lemma hasJumpAt_def (y : ℝ → ℝ) (t J : ℝ) :
    HasJumpAt y t J ↔ Tendsto (fun s ↦ y (t + s) - y (t - s)) (𝓝[>] 0) (𝓝 J) := Iff.rfl
/-- Uniqueness of the jump value at a point $t$. -/
theorem hasJumpAt_unique {y : ℝ → ℝ} {t J₁ J₂ : ℝ}
    (h₁ : HasJumpAt y t J₁) (h₂ : HasJumpAt y t J₂) : J₁ = J₂ := tendsto_nhds_unique h₁ h₂
/-- A function continuous at $t$ has zero jump at $t$. -/
theorem hasJumpAt_zero_of_continuousAt {y : ℝ → ℝ} {t : ℝ} (hc : ContinuousAt y t) :
    HasJumpAt y t 0 := by
  rw [hasJumpAt_def]
  have hadd : Tendsto (fun s : ℝ ↦ t + s) (𝓝[>] 0) (𝓝 (t + 0)) :=
    (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun s : ℝ ↦ t - s) (𝓝[>] 0) (𝓝 (t - 0)) :=
    (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [add_zero] at hadd
  rw [sub_zero] at hsub
  simpa [sub_self] using (hc.tendsto.comp hadd).sub (hc.tendsto.comp hsub)
/-- A step function jumping from $c_1$ on $(-\infty, t_0)$ to $c_2$ on $[t_0, \infty)$ has jump
$c_2 - c_1$ at $t_0$. -/
theorem hasJumpAt_stepFunction (t₀ c₁ c₂ : ℝ) :
    HasJumpAt (fun x ↦ if x < t₀ then c₁ else c₂) t₀ (c₂ - c₁) := by
  rw [hasJumpAt_def]
  refine tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ?_)
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have h1 : ¬ t₀ + s < t₀ := by linarith
  have h2 : t₀ - s < t₀ := by linarith
  simp [h1, h2]

/-- Discrete segment index set $\{a + 1, \dots, b\} = \mathrm{Finset.Ioc}\ a\ b$. -/
@[expose] def segIndices (a b : ℕ) : Finset ℕ := Finset.Ioc a b
/-- Unfolding lemma for `ChangePoint.segIndices`. -/
lemma segIndices_def (a b : ℕ) : segIndices a b = Finset.Ioc a b := rfl
/-- Membership characterization for `ChangePoint.segIndices`. -/
@[simp, grind =] lemma mem_segIndices {a b t : ℕ} : t ∈ segIndices a b ↔ a < t ∧ t ≤ b :=
  Finset.mem_Ioc
/-- Cardinality of `ChangePoint.segIndices a b` equals $b - a$. -/
@[simp, grind =] lemma card_segIndices (a b : ℕ) : (segIndices a b).card = b - a :=
  Nat.card_Ioc a b
/-- On an inverted or zero-length interval ($b \le a$), `ChangePoint.segIndices a b` is empty. -/
lemma segIndices_eq_empty {a b : ℕ} (h : b ≤ a) : segIndices a b = ∅ :=
  Finset.Ioc_eq_empty (not_lt.mpr h)
/-- On a nonempty interval $a < b$, `ChangePoint.segIndices a b` is nonempty. -/
lemma segIndices_nonempty {a b : ℕ} (h : a < b) : (segIndices a b).Nonempty :=
  Finset.nonempty_Ioc.mpr h
/-- Adjacent segment index sets $(a, c]$ and $(c, b]$ are disjoint. -/
lemma disjoint_segIndices (a c b : ℕ) : Disjoint (segIndices a c) (segIndices c b) := by
  rw [Finset.disjoint_left]; intro t ht1 ht2; simp only [mem_segIndices] at ht1 ht2; omega
/-- Adjacent segments $(a, c]$ and $(c, b]$ partition $(a, b]$ whenever $a \le c \le b$. -/
lemma segIndices_disjUnion {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    segIndices a c ∪ segIndices c b = segIndices a b := by
  ext t; simp only [Finset.mem_union, mem_segIndices]; omega
/-- Splitting a finite sum over `ChangePoint.segIndices a b` at $a \le c \le b$. -/
lemma sum_segIndices_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) :
    ∑ t ∈ segIndices a b, f t = ∑ t ∈ segIndices a c, f t + ∑ t ∈ segIndices c b, f t := by
  rw [← segIndices_disjUnion hac hcb, Finset.sum_union (disjoint_segIndices a c b)]

/-- Explicit $\varepsilon$-ball local extremum predicate: $f(x_0) \le f(x)$ for all
$|x - x_0| < \varepsilon$, or $f(x) \le f(x_0)$ for all $|x - x_0| < \varepsilon$. -/
def IsEpsLocalExtr (f : ℝ → ℝ) (x₀ ε : ℝ) : Prop :=
  (∀ x, |x - x₀| < ε → f x₀ ≤ f x) ∨ (∀ x, |x - x₀| < ε → f x ≤ f x₀)
/-- Unfolding lemma for `ChangePoint.IsEpsLocalExtr`. -/
lemma isEpsLocalExtr_def (f : ℝ → ℝ) (x₀ ε : ℝ) :
    IsEpsLocalExtr f x₀ ε ↔
      (∀ x, |x - x₀| < ε → f x₀ ≤ f x) ∨ (∀ x, |x - x₀| < ε → f x ≤ f x₀) := Iff.rfl
/-- Exact equivalence between Mathlib's `IsLocalExtr` on $\mathbb{R}$ and existence of a positive
radius $\varepsilon > 0$ witnessing `ChangePoint.IsEpsLocalExtr`. -/
theorem isLocalExtr_iff_exists_isEpsLocalExtr (f : ℝ → ℝ) (x₀ : ℝ) :
    IsLocalExtr f x₀ ↔ ∃ ε > 0, IsEpsLocalExtr f x₀ ε := by
  constructor
  · rintro (hmin | hmax)
    · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmin
      exact ⟨ε, hε, Or.inl fun x hx ↦ hball (by simpa [Real.dist_eq] using hx)⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmax
      exact ⟨ε, hε, Or.inr fun x hx ↦ hball (by simpa [Real.dist_eq] using hx)⟩
  · rintro ⟨ε, hε, hmin | hmax⟩
    · exact Or.inl <| Metric.eventually_nhds_iff.mpr
        ⟨ε, hε, fun x hx ↦ hmin x (by simpa [Real.dist_eq] using hx)⟩
    · exact Or.inr <| Metric.eventually_nhds_iff.mpr
        ⟨ε, hε, fun x hx ↦ hmax x (by simpa [Real.dist_eq] using hx)⟩

end GridAndSegments

/-! ### Section 2: Segment Mean and $L_2$ Cost Function -/

section CostL2

/-- Empirical mean of a real signal $y$ over $(a, b]$, reusing
`ProbabilityTheory.finsetSampleMean`. -/
@[expose] noncomputable def segMean (y : ℕ → ℝ) (a b : ℕ) : ℝ := finsetSampleMean (segIndices a b) y
/-- Unfolding lemma for `ChangePoint.segMean`. -/
lemma segMean_def (y : ℕ → ℝ) (a b : ℕ) :
    segMean y a b = finsetSampleMean (segIndices a b) y := rfl
/-- Evaluation formula for `ChangePoint.segMean`. -/
@[simp, grind =] lemma segMean_apply (y : ℕ → ℝ) (a b : ℕ) :
    segMean y a b = (∑ t ∈ segIndices a b, y t) / ((b - a : ℕ) : ℝ) := by
  simp [segMean, finsetSampleMean_apply]

/-- Multivariate segment mean $\bar{y}_{a:b} = (b - a)^{-1} \sum_{t = a + 1}^b y_t$ in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def segMeanVec {d : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin d)) (a b : ℕ) :
    EuclideanSpace ℝ (Fin d) := ((b - a : ℕ) : ℝ)⁻¹ • ∑ t ∈ segIndices a b, y t
/-- Unfolding lemma for `ChangePoint.segMeanVec`. -/
lemma segMeanVec_def {d : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin d)) (a b : ℕ) :
    segMeanVec y a b = ((b - a : ℕ) : ℝ)⁻¹ • ∑ t ∈ segIndices a b, y t := rfl
/-- Coordinatewise evaluation of `ChangePoint.segMeanVec` agrees with `ChangePoint.segMean`. -/
lemma segMeanVec_apply_coord {d : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin d)) (a b : ℕ) (i : Fin d) :
    segMeanVec y a b i = segMean (fun t ↦ y t i) a b := by
  simp only [segMeanVec, segMean_apply, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
  congr 1; change (EuclideanSpace.proj i) (∑ t ∈ segIndices a b, y t) = _; rw [map_sum]; rfl

/-- Multivariate $L_2$ cost $c_{L2}(y_{a:b}) = \sum_{t = a + 1}^b \|y_t - \bar{y}_{a:b}\|_2^2$. -/
@[expose] noncomputable def costL2Vec {d : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin d)) (a b : ℕ) : ℝ :=
  ∑ t ∈ segIndices a b, ‖y t - segMeanVec y a b‖ ^ 2
/-- Unfolding lemma for `ChangePoint.costL2Vec`. -/
lemma costL2Vec_def {d : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin d)) (a b : ℕ) :
    costL2Vec y a b = ∑ t ∈ segIndices a b, ‖y t - segMeanVec y a b‖ ^ 2 := rfl

/-- Univariate $L_2$ cost $c_{L2}(y_{a:b}) = \sum_{t = a + 1}^b (y_t - \bar{y}_{a:b})^2$. -/
@[expose] noncomputable def costL2 (y : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ t ∈ segIndices a b, (y t - segMean y a b) ^ 2
/-- Unfolding lemma for `ChangePoint.costL2`. -/
lemma costL2_def (y : ℕ → ℝ) (a b : ℕ) :
    costL2 y a b = ∑ t ∈ segIndices a b, (y t - segMean y a b) ^ 2 := rfl

/-- Centered deviations over a segment sum to zero. -/
lemma sum_sub_segMean (y : ℕ → ℝ) (a b : ℕ) :
    ∑ t ∈ segIndices a b, (y t - segMean y a b) = 0 := by
  by_cases h : a < b
  · have hne : ((b - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, card_segIndices, nsmul_eq_mul,
      segMean_apply, mul_div_cancel₀ _ hne, sub_self]
  · rw [segIndices_eq_empty (not_lt.mp h), Finset.sum_empty]

/-- Nonnegativity of `ChangePoint.costL2`. -/
theorem costL2_nonneg (y : ℕ → ℝ) (a b : ℕ) : 0 ≤ costL2 y a b :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For $a < b$, `ChangePoint.costL2 y a b = 0` iff the signal is constant on $(a, b]$. -/
theorem costL2_eq_zero_iff_const (y : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    costL2 y a b = 0 ↔ ∀ s ∈ segIndices a b, ∀ t ∈ segIndices a b, y s = y t := by
  constructor
  · intro h0 s hs t ht
    rw [costL2_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h0
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (h0 s hs))).trans
      (sub_eq_zero.mp (sq_eq_zero_iff.mp (h0 t ht))).symm
  · intro hconst
    obtain ⟨t₀, ht₀⟩ := segIndices_nonempty hab
    have hmean : segMean y a b = y t₀ := by
      rw [segMean_def, finsetSampleMean_apply, Finset.sum_congr rfl fun t ht ↦ hconst t ht t₀ ht₀,
        Finset.sum_const, nsmul_eq_mul]
      have hne : ((segIndices a b).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (segIndices_nonempty hab).card_ne_zero
      exact mul_div_cancel_left₀ (y t₀) hne
    rw [costL2_def]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [hmean, hconst t ht t₀ ht₀, sub_self, zero_pow two_ne_zero]

/-- Shift invariance of `ChangePoint.costL2`. -/
theorem costL2_add_const (y : ℕ → ℝ) (c : ℝ) (a b : ℕ) :
    costL2 (fun t ↦ y t + c) a b = costL2 y a b := by
  by_cases h : a < b
  · simp only [costL2_def, segMean_def, finsetSampleMean_add_const (segIndices_nonempty h)]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp [costL2_def, segIndices_eq_empty (not_lt.mp h)]

/-- Quadratic scaling of `ChangePoint.costL2`. -/
theorem costL2_const_mul (c : ℝ) (y : ℕ → ℝ) (a b : ℕ) :
    costL2 (fun t ↦ c * y t) a b = c ^ 2 * costL2 y a b := by
  simp only [costL2_def, segMean_def, finsetSampleMean_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact parallel-axis identity for a segment:
$\sum_{t = a + 1}^b (y_t - \mu)^2 = c_{L2}(y_{a:b}) + (b - a)(\bar{y}_{a:b} - \mu)^2$. -/
theorem sum_sq_sub_const_eq_costL2_add (y : ℕ → ℝ) (a b : ℕ) (μ : ℝ) :
    ∑ t ∈ segIndices a b, (y t - μ) ^ 2 =
      costL2 y a b + ((b - a : ℕ) : ℝ) * (segMean y a b - μ) ^ 2 := by
  have hterm : ∀ t : ℕ, (y t - μ) ^ 2 =
      (y t - segMean y a b) ^ 2 + 2 * (segMean y a b - μ) * (y t - segMean y a b) +
        (segMean y a b - μ) ^ 2 := fun _ ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_segMean, mul_zero,
    add_zero, Finset.sum_const, card_segIndices, nsmul_eq_mul, ← costL2_def]

/-- Gaussian mean MLE optimality: `ChangePoint.segMean y a b` minimizes $\sum (y_t - \mu)^2$. -/
theorem costL2_le_sum_sq_sub_const (y : ℕ → ℝ) (a b : ℕ) (μ : ℝ) :
    costL2 y a b ≤ ∑ t ∈ segIndices a b, (y t - μ) ^ 2 := by
  rw [sum_sq_sub_const_eq_costL2_add]
  linarith [show 0 ≤ ((b - a : ℕ) : ℝ) * (segMean y a b - μ) ^ 2 by positivity]

/-- Exact parallel-axis split identity for `ChangePoint.costL2` across $a < c < b$:
$c_{L2}(y_{a:b}) = c_{L2}(y_{a:c}) + c_{L2}(y_{c:b}) + \frac{(c - a)(b - c)}{b - a}
(\bar{y}_{a:c} - \bar{y}_{c:b})^2$. -/
theorem costL2_split_eq (y : ℕ → ℝ) {a c b : ℕ} (hac : a < c) (hcb : c < b) :
    costL2 y a b = costL2 y a c + costL2 y c b +
      (((c - a : ℕ) : ℝ) * ((b - c : ℕ) : ℝ) / ((b - a : ℕ) : ℝ)) *
        (segMean y a c - segMean y c b) ^ 2 := by
  have hlen : ((b - a : ℕ) : ℝ) = ((c - a : ℕ) : ℝ) + ((b - c : ℕ) : ℝ) := by
    exact_mod_cast (show b - a = (c - a) + (b - c) by omega)
  have hba_ne : ((b - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hca_ne : ((c - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbc_ne : ((b - c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean_ab : segMean y a b =
      (((c - a : ℕ) : ℝ) * segMean y a c + ((b - c : ℕ) : ℝ) * segMean y c b) /
        ((b - a : ℕ) : ℝ) := by
    rw [segMean_apply, sum_segIndices_split y hac.le hcb.le]
    simp only [segMean_apply, mul_div_cancel₀ _ hca_ne, mul_div_cancel₀ _ hbc_ne]
  have hsplit : costL2 y a b =
      ∑ t ∈ segIndices a c, (y t - segMean y a b) ^ 2 +
        ∑ t ∈ segIndices c b, (y t - segMean y a b) ^ 2 := by
    rw [costL2_def, sum_segIndices_split _ hac.le hcb.le]
  rw [hsplit, sum_sq_sub_const_eq_costL2_add, sum_sq_sub_const_eq_costL2_add, hmean_ab]
  have hrem :
      ((c - a : ℕ) : ℝ) * (segMean y a c -
        (((c - a : ℕ) : ℝ) * segMean y a c + ((b - c : ℕ) : ℝ) * segMean y c b) /
          ((b - a : ℕ) : ℝ)) ^ 2 +
      ((b - c : ℕ) : ℝ) * (segMean y c b -
        (((c - a : ℕ) : ℝ) * segMean y a c + ((b - c : ℕ) : ℝ) * segMean y c b) /
          ((b - a : ℕ) : ℝ)) ^ 2 =
      (((c - a : ℕ) : ℝ) * ((b - c : ℕ) : ℝ) / ((b - a : ℕ) : ℝ)) *
        (segMean y a c - segMean y c b) ^ 2 := by
    field_simp [hba_ne]; rw [hlen]; ring
  linarith

/-- Superadditivity of `ChangePoint.costL2`: splitting a segment at $a \le c \le b$ cannot increase
the sum of $L_2$ costs. -/
theorem costL2_superadditive (y : ℕ → ℝ) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    costL2 y a c + costL2 y c b ≤ costL2 y a b := by
  have h1 := costL2_le_sum_sq_sub_const y a c (segMean y a b)
  have h2 := costL2_le_sum_sq_sub_const y c b (segMean y a b)
  have hsplit : costL2 y a b =
      ∑ t ∈ segIndices a c, (y t - segMean y a b) ^ 2 +
        ∑ t ∈ segIndices c b, (y t - segMean y a b) ^ 2 := by
    rw [costL2_def, sum_segIndices_split _ hac hcb]
  linarith

/-- In dimension $d = 1$, `ChangePoint.costL2Vec` coincides with `ChangePoint.costL2`. -/
theorem costL2Vec_fin_one_eq_costL2 (y : ℕ → EuclideanSpace ℝ (Fin 1)) (a b : ℕ) :
    costL2Vec y a b = costL2 (fun t ↦ y t 0) a b := by
  simp only [costL2Vec_def, costL2_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  simp [PiLp.sub_apply, segMeanVec_apply_coord]

end CostL2

/-! ### Section 3: Segment Median and $L_1$ Cost Function -/

section CostL1

/-- Segment tuple extracting $(y_{a + 1}, \dots, y_b)$ as a `Fin (b - a) → ℝ`. -/
@[expose] def segTuple (y : ℕ → ℝ) (a b : ℕ) : Fin (b - a) → ℝ := fun i ↦ y (a + 1 + i.1)
/-- Unfolding lemma for `ChangePoint.segTuple`. -/
lemma segTuple_def (y : ℕ → ℝ) (a b : ℕ) : segTuple y a b = fun i ↦ y (a + 1 + i.1) := rfl
@[simp, grind =] lemma segTuple_apply (y : ℕ → ℝ) (a b : ℕ) (i : Fin (b - a)) :
    segTuple y a b i = y (a + 1 + i.1) := rfl

private lemma sum_segIndices_eq_sum_fin {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ t ∈ segIndices a b, f t = ∑ i : Fin (b - a), f (a + 1 + i.1) := by
  refine Finset.sum_bij (fun t ht ↦ ⟨t - (a + 1), by simp only [mem_segIndices] at ht; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro t₁ ht₁ t₂ ht₂ h
    simp only [mem_segIndices] at ht₁ ht₂
    have hval : t₁ - (a + 1) = t₂ - (a + 1) := congrArg Fin.val h
    omega
  · intro i _
    exact ⟨a + 1 + i.1, by simp only [mem_segIndices]; omega, Fin.ext (by dsimp; omega)⟩
  · intro t ht; simp only [mem_segIndices] at ht; dsimp only; congr 1; omega

/-- Central sample median $\tilde{y}_{a:b}$ of a segment $(a, b]$, computed via
`ProbabilityTheory.centralSampleMedian` on `ChangePoint.segTuple y a b` (returning $0$ if
$b \le a$). -/
@[expose] noncomputable def segMedian (y : ℕ → ℝ) (a b : ℕ) : ℝ :=
  if h : a < b then
    have : NeZero (b - a) := ⟨Nat.sub_ne_zero_of_lt h⟩
    centralSampleMedian (segTuple y a b)
  else 0
/-- Unfolding lemma for `ChangePoint.segMedian` on a nonempty segment $a < b$. -/
lemma segMedian_of_lt (y : ℕ → ℝ) {a b : ℕ} (h : a < b) :
    have : NeZero (b - a) := ⟨Nat.sub_ne_zero_of_lt h⟩
    segMedian y a b = centralSampleMedian (segTuple y a b) := by simp [segMedian, h]
/-- On an empty segment ($b \le a$), `ChangePoint.segMedian` returns $0$. -/
lemma segMedian_of_le (y : ℕ → ℝ) {a b : ℕ} (h : b ≤ a) : segMedian y a b = 0 := by
  simp [segMedian, not_lt.mpr h]

/-- $L_1$ cost function $c_{L1}(y_{a:b}) = \sum_{t = a + 1}^b |y_t - \tilde{y}_{a:b}|$. -/
@[expose] noncomputable def costL1 (y : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ t ∈ segIndices a b, |y t - segMedian y a b|
/-- Unfolding lemma for `ChangePoint.costL1`. -/
lemma costL1_def (y : ℕ → ℝ) (a b : ℕ) :
    costL1 y a b = ∑ t ∈ segIndices a b, |y t - segMedian y a b| := rfl

/-- Nonnegativity of `ChangePoint.costL1`. -/
theorem costL1_nonneg (y : ℕ → ℝ) (a b : ℕ) : 0 ≤ costL1 y a b :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Shift invariance of `ChangePoint.costL1`. -/
theorem costL1_add_const (y : ℕ → ℝ) (c : ℝ) (a b : ℕ) :
    costL1 (fun t ↦ y t + c) a b = costL1 y a b := by
  by_cases h : a < b
  · have : NeZero (b - a) := ⟨Nat.sub_ne_zero_of_lt h⟩
    have hmed : segMedian (fun t ↦ y t + c) a b = segMedian y a b + c := by
      rw [segMedian_of_lt _ h, segMedian_of_lt _ h]
      exact centralSampleMedian_add_const (segTuple y a b) c
    simp only [costL1_def, hmed]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  · simp [costL1_def, segIndices_eq_empty (not_lt.mp h)]

/-- Positive homogeneity (with absolute value) of `ChangePoint.costL1`. -/
theorem costL1_const_mul (c : ℝ) (y : ℕ → ℝ) (a b : ℕ) :
    costL1 (fun t ↦ c * y t) a b = |c| * costL1 y a b := by
  by_cases h : a < b
  · have : NeZero (b - a) := ⟨Nat.sub_ne_zero_of_lt h⟩
    have hmed : segMedian (fun t ↦ c * y t) a b = c * segMedian y a b := by
      rw [segMedian_of_lt _ h, segMedian_of_lt _ h]
      rcases le_total 0 c with hc | hc
      · exact centralSampleMedian_smul hc (segTuple y a b)
      · have hneg : segTuple (fun t ↦ c * y t) a b =
            -(fun i : Fin (b - a) ↦ (-c) * segTuple y a b i) := by ext i; simp [segTuple]
        rw [hneg, centralSampleMedian_neg, centralSampleMedian_smul (neg_nonneg.mpr hc)]; ring
    simp only [costL1_def, hmed, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_sub, abs_mul]
  · simp [costL1_def, segIndices_eq_empty (not_lt.mp h)]

/-- For $a < b$, `ChangePoint.costL1 y a b = 0` iff the signal is constant on $(a, b]$. -/
theorem costL1_eq_zero_iff_const (y : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    costL1 y a b = 0 ↔ ∀ s ∈ segIndices a b, ∀ t ∈ segIndices a b, y s = y t := by
  constructor
  · intro h0 s hs t ht
    rw [costL1_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at h0
    exact (sub_eq_zero.mp (abs_eq_zero.mp (h0 s hs))).trans
      (sub_eq_zero.mp (abs_eq_zero.mp (h0 t ht))).symm
  · intro hconst
    have : NeZero (b - a) := ⟨Nat.sub_ne_zero_of_lt hab⟩
    obtain ⟨t₀, ht₀⟩ := segIndices_nonempty hab
    have hmed : segMedian y a b = y t₀ := by
      rw [segMedian_of_lt _ hab,
        show segTuple y a b = fun _ ↦ y t₀ from funext fun i ↦
          hconst _ (by simp only [mem_segIndices]; omega) t₀ ht₀,
        centralSampleMedian_const]
    rw [costL1_def]
    exact Finset.sum_eq_zero fun t ht ↦ by rw [hmed, hconst t ht t₀ ht₀, sub_self, abs_zero]

private lemma sum_abs_sub_mid_le_of_monotone {N : ℕ} [NeZero N] {s : Fin N → ℝ}
    (hs : Monotone s) (m : ℝ) :
    ∑ k : Fin N,
        |s k - (s ⟨(N - 1) / 2, by have := NeZero.pos N; omega⟩ +
          s ⟨N / 2, by have := NeZero.pos N; omega⟩) / 2| ≤
      ∑ k : Fin N, |s k - m| := by
  have hN : 0 < N := NeZero.pos N
  let k₁ : Fin N := ⟨(N - 1) / 2, by omega⟩
  let k₂ : Fin N := ⟨N / 2, by omega⟩
  let med : ℝ := (s k₁ + s k₂) / 2
  change ∑ k : Fin N, |s k - med| ≤ ∑ k : Fin N, |s k - m|
  have hlow : ∀ k : Fin N, 2 * k.1 < N → s k ≤ med := fun k hk ↦ by
    have h1 : s k ≤ s k₁ := hs (Fin.mk_le_mk.mpr (by omega))
    have h2 : s k ≤ s k₂ := hs (Fin.mk_le_mk.mpr (by omega))
    dsimp only [med]; linarith
  have hhigh : ∀ k : Fin N, N ≤ 2 * k.1 + 1 → med ≤ s k := fun k hk ↦ by
    have h1 : s k₁ ≤ s k := hs (Fin.mk_le_mk.mpr (by omega))
    have h2 : s k₂ ≤ s k := hs (Fin.mk_le_mk.mpr (by omega))
    dsimp only [med]; linarith
  have hpair : ∀ k : Fin N, |s k - med| + |s k.rev - med| ≤ |s k - m| + |s k.rev - m| := by
    intro k
    have hrev : k.rev.1 = N - (k.1 + 1) := Fin.val_rev k
    by_cases hlt : 2 * k.1 + 1 < N
    · have hL : |s k - med| + |s k.rev - med| = s k.rev - s k := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hlow k (by omega))),
          abs_of_nonneg (sub_nonneg.mpr (hhigh k.rev (by omega)))]; ring
      have h1 := le_abs_self (m - s k); rw [abs_sub_comm] at h1
      linarith [le_abs_self (s k.rev - m)]
    · by_cases hgt : N < 2 * k.1 + 1
      · have hL : |s k - med| + |s k.rev - med| = s k - s k.rev := by
          rw [abs_of_nonneg (sub_nonneg.mpr (hhigh k (by omega))),
            abs_of_nonpos (sub_nonpos.mpr (hlow k.rev (by omega)))]; ring
        have h2 := le_abs_self (m - s k.rev); rw [abs_sub_comm] at h2
        linarith [le_abs_self (s k - m)]
      · have hsk : s k = med := le_antisymm (hlow k (by omega)) (hhigh k (by omega))
        rw [show k.rev = k from Fin.ext (by omega), hsk, sub_self, abs_zero, add_zero]
        positivity
  have hrev_sum : ∀ c : ℝ, ∑ k : Fin N, |s k.rev - c| = ∑ k : Fin N, |s k - c| := fun c ↦
    Equiv.sum_comp Fin.revPerm (fun k : Fin N ↦ |s k - c|)
  have hsum2 : 2 * ∑ k : Fin N, |s k - med| ≤ 2 * ∑ k : Fin N, |s k - m| := by
    calc 2 * ∑ k : Fin N, |s k - med|
        = ∑ k : Fin N, (|s k - med| + |s k.rev - med|) := by
          rw [Finset.sum_add_distrib, hrev_sum med]; ring
      _ ≤ ∑ k : Fin N, (|s k - m| + |s k.rev - m|) := Finset.sum_le_sum fun k _ ↦ hpair k
      _ = 2 * ∑ k : Fin N, |s k - m| := by rw [Finset.sum_add_distrib, hrev_sum m]; ring
  linarith

/-- Median $L_1$ optimality: `ChangePoint.segMedian y a b` minimizes
$\sum_{t = a + 1}^b |y_t - m|$ over all $m \in \mathbb{R}$. -/
theorem costL1_le_sum_abs_sub (y : ℕ → ℝ) (a b : ℕ) (m : ℝ) :
    costL1 y a b ≤ ∑ t ∈ segIndices a b, |y t - m| := by
  by_cases h : a < b
  · have : NeZero (b - a) := ⟨Nat.sub_ne_zero_of_lt h⟩
    rw [costL1_def, sum_segIndices_eq_sum_fin, sum_segIndices_eq_sum_fin, segMedian_of_lt _ h]
    let x : Fin (b - a) → ℝ := segTuple y a b
    let σ : Equiv.Perm (Fin (b - a)) := Tuple.sort x
    have hsort : ∀ c : ℝ, ∑ i : Fin (b - a), |x i - c| = ∑ k : Fin (b - a), |x (σ k) - c| :=
      fun c ↦ (Equiv.sum_comp σ (fun i ↦ |x i - c|)).symm
    change ∑ i : Fin (b - a), |x i - centralSampleMedian x| ≤ ∑ i : Fin (b - a), |x i - m|
    rw [hsort (centralSampleMedian x), hsort m, centralSampleMedian_def,
      TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact sum_abs_sub_mid_le_of_monotone (Tuple.monotone_sort x) m
  · simp [costL1_def, segIndices_eq_empty (not_lt.mp h)]

/-- Superadditivity of `ChangePoint.costL1`: splitting a segment at $a \le c \le b$ cannot increase
the sum of $L_1$ costs. -/
theorem costL1_superadditive (y : ℕ → ℝ) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    costL1 y a c + costL1 y c b ≤ costL1 y a b := by
  have h1 := costL1_le_sum_abs_sub y a c (segMedian y a b)
  have h2 := costL1_le_sum_abs_sub y c b (segMedian y a b)
  have hsplit : costL1 y a b =
      ∑ t ∈ segIndices a c, |y t - segMedian y a b| +
        ∑ t ∈ segIndices c b, |y t - segMedian y a b| := by
    rw [costL1_def, sum_segIndices_split _ hac hcb]
  linarith

end CostL1

/-! ### Section 4: Univariate and Multivariate Gaussian Cost Functions ($c_{\mathrm{Normal}}$) -/

section CostNormal

/-- Univariate empirical MLE segment variance $\hat{\sigma}^2_{a:b} = c_{L2}(y_{a:b}) / (b - a)$. -/
@[expose] noncomputable def segVar (y : ℕ → ℝ) (a b : ℕ) : ℝ := costL2 y a b / ((b - a : ℕ) : ℝ)
/-- Unfolding lemma for `ChangePoint.segVar`. -/
lemma segVar_def (y : ℕ → ℝ) (a b : ℕ) : segVar y a b = costL2 y a b / ((b - a : ℕ) : ℝ) := rfl
/-- Nonnegativity of `ChangePoint.segVar`. -/
lemma segVar_nonneg (y : ℕ → ℝ) (a b : ℕ) : 0 ≤ segVar y a b :=
  div_nonneg (costL2_nonneg y a b) (Nat.cast_nonneg _)

/-- Univariate Gaussian mean-and-variance MLE cost
$c_{\mathrm{Normal}}(y_{a:b}) = (b - a) \log \hat{\sigma}^2_{a:b} +
(\hat{\sigma}^2_{a:b})^{-1} c_{L2}(y_{a:b})$. -/
@[expose] noncomputable def costNormal (y : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ((b - a : ℕ) : ℝ) * Real.log (segVar y a b) + (segVar y a b)⁻¹ * costL2 y a b
/-- Unfolding lemma for `ChangePoint.costNormal`. -/
lemma costNormal_def (y : ℕ → ℝ) (a b : ℕ) :
    costNormal y a b =
      ((b - a : ℕ) : ℝ) * Real.log (segVar y a b) + (segVar y a b)⁻¹ * costL2 y a b := rfl

/-- Simplification of `ChangePoint.costNormal` when the empirical variance is positive:
$c_{\mathrm{Normal}}(y_{a:b}) = (b - a) (\log \hat{\sigma}^2_{a:b} + 1)$. -/
theorem costNormal_eq_mul_log_add_len (y : ℕ → ℝ) (a b : ℕ) (hv : 0 < segVar y a b) :
    costNormal y a b = ((b - a : ℕ) : ℝ) * (Real.log (segVar y a b) + 1) := by
  have hcl2_ne : costL2 y a b ≠ 0 := fun h0 ↦ by
    rw [segVar_def, h0, zero_div] at hv; exact lt_irrefl 0 hv
  have hba_ne : ((b - a : ℕ) : ℝ) ≠ 0 := fun h0 ↦ by
    rw [segVar_def, h0, div_zero] at hv; exact lt_irrefl 0 hv
  rw [costNormal_def, segVar_def,
    show (costL2 y a b / ((b - a : ℕ) : ℝ))⁻¹ * costL2 y a b = ((b - a : ℕ) : ℝ) by
      field_simp [hcl2_ne, hba_ne]]
  ring

/-- Gaussian joint $(\mu, v)$ MLE optimality: for $a < b$ with positive empirical variance,
$c_{\mathrm{Normal}}(y_{a:b}) \le (b - a) \log v + v^{-1} \sum_{t = a + 1}^b (y_t - \mu)^2$ for
every $\mu \in \mathbb{R}$ and $v > 0$. -/
theorem costNormal_le_gaussian_negLogLik (y : ℕ → ℝ) {a b : ℕ} (hab : a < b)
    (hv : 0 < segVar y a b) (μ : ℝ) {v : ℝ} (hv_pos : 0 < v) :
    costNormal y a b ≤
      ((b - a : ℕ) : ℝ) * Real.log v + v⁻¹ * ∑ t ∈ segIndices a b, (y t - μ) ^ 2 := by
  have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hv hv_pos)
  rw [Real.log_div hv.ne' hv_pos.ne'] at hlog
  have hstep := mul_le_mul_of_nonneg_left hlog hba_pos.le
  have hvar : ((b - a : ℕ) : ℝ) * (segVar y a b / v) = v⁻¹ * costL2 y a b := by
    rw [segVar_def]; field_simp [hba_pos.ne', hv_pos.ne']
  have hss := mul_le_mul_of_nonneg_left (costL2_le_sum_sq_sub_const y a b μ)
    (inv_nonneg.mpr hv_pos.le)
  rw [costNormal_eq_mul_log_add_len y a b hv]
  linarith

/-- Superadditivity of `ChangePoint.costNormal`: splitting a segment at $a < c < b$ with positive
sub-segment variances cannot increase the sum of Gaussian costs. -/
theorem costNormal_superadditive (y : ℕ → ℝ) {a c b : ℕ} (hac : a < c) (hcb : c < b)
    (hvac : 0 < segVar y a c) (hvcb : 0 < segVar y c b) :
    costNormal y a c + costNormal y c b ≤ costNormal y a b := by
  have hca_pos : (0 : ℝ) < ((c - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbc_pos : (0 : ℝ) < ((b - c : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcl2_ac : 0 < costL2 y a c := (div_pos_iff_of_pos_right hca_pos).mp hvac
  have hcl2_cb : 0 < costL2 y c b := (div_pos_iff_of_pos_right hbc_pos).mp hvcb
  have hvab : 0 < segVar y a b :=
    div_pos (by linarith [costL2_superadditive y hac.le hcb.le]) hba_pos
  have h1 := costNormal_le_gaussian_negLogLik y hac hvac (segMean y a b) hvab
  have h2 := costNormal_le_gaussian_negLogLik y hcb hvcb (segMean y a b) hvab
  have hlen : ((b - a : ℕ) : ℝ) = ((c - a : ℕ) : ℝ) + ((b - c : ℕ) : ℝ) := by
    exact_mod_cast (show b - a = (c - a) + (b - c) by omega)
  have hsplit : ∑ t ∈ segIndices a c, (y t - segMean y a b) ^ 2 +
      ∑ t ∈ segIndices c b, (y t - segMean y a b) ^ 2 = costL2 y a b := by
    rw [← sum_segIndices_split _ hac.le hcb.le, ← costL2_def]
  rw [costNormal_def y a b, hlen, add_mul, ← hsplit, mul_add]
  linarith

/-- Multivariate empirical segment covariance matrix
$\hat{\Sigma}_{a:b} = (b - a)^{-1} \sum_{t = a + 1}^b (y_t - \bar{y}_{a:b})
(y_t - \bar{y}_{a:b})^\top$. -/
@[expose]
noncomputable def segCov {d : ℕ} (y : ℕ → Fin d → ℝ) (a b : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ((b - a : ℕ) : ℝ)⁻¹ •
    ∑ t ∈ segIndices a b,
      vecMulVec (fun i ↦ y t i - segMean (fun s ↦ y s i) a b)
        (fun i ↦ y t i - segMean (fun s ↦ y s i) a b)
/-- Unfolding lemma for `ChangePoint.segCov`. -/
lemma segCov_def {d : ℕ} (y : ℕ → Fin d → ℝ) (a b : ℕ) :
    segCov y a b =
      ((b - a : ℕ) : ℝ)⁻¹ •
        ∑ t ∈ segIndices a b,
          vecMulVec (fun i ↦ y t i - segMean (fun s ↦ y s i) a b)
            (fun i ↦ y t i - segMean (fun s ↦ y s i) a b) := rfl

/-- Multivariate Gaussian mean-and-covariance MLE cost
$c_{\mathrm{Normal}}(y_{a:b}) = (b - a) \log \det \hat{\Sigma}_{a:b} +
\sum_{t = a + 1}^b (y_t - \bar{y}_{a:b})^\top \hat{\Sigma}_{a:b}^{-1} (y_t - \bar{y}_{a:b})$. -/
@[expose] noncomputable def costNormalVec {d : ℕ} (y : ℕ → Fin d → ℝ) (a b : ℕ) : ℝ :=
  ((b - a : ℕ) : ℝ) * Real.log (segCov y a b).det +
    ∑ t ∈ segIndices a b,
      dotProduct (fun i ↦ y t i - segMean (fun s ↦ y s i) a b)
        ((segCov y a b)⁻¹ *ᵥ (fun i ↦ y t i - segMean (fun s ↦ y s i) a b))
/-- Unfolding lemma for `ChangePoint.costNormalVec`. -/
lemma costNormalVec_def {d : ℕ} (y : ℕ → Fin d → ℝ) (a b : ℕ) :
    costNormalVec y a b =
      ((b - a : ℕ) : ℝ) * Real.log (segCov y a b).det +
        ∑ t ∈ segIndices a b,
          dotProduct (fun i ↦ y t i - segMean (fun s ↦ y s i) a b)
            ((segCov y a b)⁻¹ *ᵥ (fun i ↦ y t i - segMean (fun s ↦ y s i) a b)) := rfl

/-- The empirical segment covariance matrix `ChangePoint.segCov y a b` is positive semidefinite. -/
theorem segCov_posSemidef {d : ℕ} (y : ℕ → Fin d → ℝ) (a b : ℕ) : (segCov y a b).PosSemidef := by
  rw [segCov_def]
  refine PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.PosSemidef)
    (fun _ _ h1 h2 ↦ h1.add h2) PosSemidef.zero fun t _ ↦ ?_
  let u : Fin d → ℝ := fun i ↦ y t i - segMean (fun s ↦ y s i) a b
  change (vecMulVec u u).PosSemidef
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [isHermitian_iff_isSymm]; ext i j; simp [vecMulVec_apply, mul_comm]
  · have hquad : v ⬝ᵥ (vecMulVec u u *ᵥ v) = (u ⬝ᵥ v) ^ 2 := by
      simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, sq]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [star_trivial, hquad]; exact sq_nonneg (u ⬝ᵥ v)

/-- When $a < b$ and $\hat{\Sigma}_{a:b}$ is positive definite, the quadratic-form sum in
`ChangePoint.costNormalVec` collapses to $(b - a) d$, giving
$c_{\mathrm{Normal}}(y_{a:b}) = (b - a)(\log \det \hat{\Sigma}_{a:b} + d)$. -/
theorem costNormalVec_eq_log_det_add_dim {d : ℕ} (y : ℕ → Fin d → ℝ) {a b : ℕ} (hab : a < b)
    (hpd : (segCov y a b).PosDef) :
    costNormalVec y a b = ((b - a : ℕ) : ℝ) * (Real.log (segCov y a b).det + d) := by
  have hba_ne : ((b - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S : Matrix (Fin d) (Fin d) ℝ := segCov y a b
  let u : ℕ → Fin d → ℝ := fun t i ↦ y t i - segMean (fun s ↦ y s i) a b
  have hSinv_symm : S⁻¹.IsSymm := (isHermitian_iff_isSymm.mp hpd.isHermitian).inv
  have hquad_tr : ∀ t : ℕ, u t ⬝ᵥ (S⁻¹ *ᵥ u t) = (S⁻¹ * vecMulVec (u t) (u t)).trace := fun t ↦ by
    simp only [dotProduct, mulVec, trace, diag_apply, Matrix.mul_apply, vecMulVec_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show S⁻¹ j i = S⁻¹ i j by simpa using congrFun (congrFun hSinv_symm.eq i) j]; ring
  have hsum_quad : ∑ t ∈ segIndices a b, u t ⬝ᵥ (S⁻¹ *ᵥ u t) = ((b - a : ℕ) : ℝ) * d := by
    simp_rw [hquad_tr]
    rw [← trace_sum, ← Finset.mul_sum]
    have hsum_cov : ∑ t ∈ segIndices a b, vecMulVec (u t) (u t) = ((b - a : ℕ) : ℝ) • S := by
      dsimp [S, u]; rw [segCov_def, smul_smul, mul_inv_cancel₀ hba_ne, one_smul]
    rw [hsum_cov, Matrix.mul_smul, trace_smul,
      S.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hpd.det_pos.ne'), trace_one, Fintype.card_fin,
      smul_eq_mul]
  rw [costNormalVec_def]
  change ((b - a : ℕ) : ℝ) * Real.log S.det + ∑ t ∈ segIndices a b, u t ⬝ᵥ (S⁻¹ *ᵥ u t) = _
  rw [hsum_quad]; ring

/-- In dimension $d = 1$, `ChangePoint.costNormalVec` coincides with `ChangePoint.costNormal`
whenever $a < b$ and the empirical variance is positive. -/
theorem costNormalVec_fin_one_eq_costNormal (y : ℕ → Fin 1 → ℝ) {a b : ℕ} (hab : a < b)
    (hv : 0 < segVar (fun t ↦ y t 0) a b) :
    costNormalVec y a b = costNormal (fun t ↦ y t 0) a b := by
  have hcov : segCov y a b = Matrix.of (fun _ _ : Fin 1 ↦ segVar (fun t ↦ y t 0) a b) := by
    ext i j; fin_cases i; fin_cases j
    simp only [segCov_def, segVar_def, costL2_def, Matrix.smul_apply, Matrix.sum_apply,
      vecMulVec_apply, smul_eq_mul, Matrix.of_apply, sq, div_eq_inv_mul]; rfl
  have hpd : (segCov y a b).PosDef := by
    rw [hcov]
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv0 ↦ ?_
    · rw [isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl
    · have hv_ne : v 0 ≠ 0 := fun h0 ↦ hv0 (funext fun i ↦ by fin_cases i; exact h0)
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply]
      nlinarith [mul_self_pos.mpr hv_ne]
  rw [costNormalVec_eq_log_det_add_dim y hab hpd, costNormal_eq_mul_log_add_len _ a b hv,
    hcov, det_fin_one, Matrix.of_apply]
  norm_num

end CostNormal

/-! ### Section 5: Linear Regression, AR($p$), Ridge, and Lasso Cost Functions -/

section RegressionCosts

/-- Squared residual objective for linear regression with intercept $\beta_0$ and slope vector
$\beta \in \mathbb{R}^p$ over segment $(a, b]$. -/
@[expose] def linearRegObj {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    (β₀ : ℝ) (β : Fin p → ℝ) : ℝ :=
  ∑ t ∈ segIndices a b, (y t - (β₀ + ∑ j, β j * x t j)) ^ 2
/-- Unfolding lemma for `ChangePoint.linearRegObj`. -/
lemma linearRegObj_def {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    (β₀ : ℝ) (β : Fin p → ℝ) :
    linearRegObj y x a b β₀ β = ∑ t ∈ segIndices a b, (y t - (β₀ + ∑ j, β j * x t j)) ^ 2 := rfl
/-- Nonnegativity of `ChangePoint.linearRegObj`. -/
lemma linearRegObj_nonneg {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    (β₀ : ℝ) (β : Fin p → ℝ) : 0 ≤ linearRegObj y x a b β₀ β :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Ridge-penalized linear regression objective with regularization parameter $\gamma$. -/
@[expose] def ridgeObj {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    (γ : ℝ) (β₀ : ℝ) (β : Fin p → ℝ) : ℝ :=
  linearRegObj y x a b β₀ β + γ * ∑ j, (β j) ^ 2
/-- Unfolding lemma for `ChangePoint.ridgeObj`. -/
lemma ridgeObj_def {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    (γ : ℝ) (β₀ : ℝ) (β : Fin p → ℝ) :
    ridgeObj y x a b γ β₀ β = linearRegObj y x a b β₀ β + γ * ∑ j, (β j) ^ 2 := rfl
/-- Nonnegativity of `ChangePoint.ridgeObj` for $0 \le \gamma$. -/
lemma ridgeObj_nonneg {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) (β₀ : ℝ) (β : Fin p → ℝ) : 0 ≤ ridgeObj y x a b γ β₀ β :=
  add_nonneg (linearRegObj_nonneg y x a b β₀ β)
    (mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Lasso-penalized linear regression objective with regularization parameter $\gamma$. -/
@[expose] def lassoObj {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    (γ : ℝ) (β₀ : ℝ) (β : Fin p → ℝ) : ℝ :=
  linearRegObj y x a b β₀ β + γ * ∑ j, |β j|
/-- Unfolding lemma for `ChangePoint.lassoObj`. -/
lemma lassoObj_def {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    (γ : ℝ) (β₀ : ℝ) (β : Fin p → ℝ) :
    lassoObj y x a b γ β₀ β = linearRegObj y x a b β₀ β + γ * ∑ j, |β j| := rfl
/-- Nonnegativity of `ChangePoint.lassoObj` for $0 \le \gamma$. -/
lemma lassoObj_nonneg {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) (β₀ : ℝ) (β : Fin p → ℝ) : 0 ≤ lassoObj y x a b γ β₀ β :=
  add_nonneg (linearRegObj_nonneg y x a b β₀ β)
    (mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Optimal linear regression segment cost
$c_{\mathrm{LinReg}}(y_{a:b}) = \inf_{\beta_0, \beta} \sum_{t = a + 1}^b
(y_t - (\beta_0 + \beta^\top x_t))^2$. -/
@[expose] noncomputable def costLinReg {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ) : ℝ :=
  sInf (Set.range fun θ : ℝ × (Fin p → ℝ) ↦ linearRegObj y x a b θ.1 θ.2)
/-- Unfolding lemma for `ChangePoint.costLinReg`. -/
lemma costLinReg_def {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ) :
    costLinReg y x a b =
      sInf (Set.range fun θ : ℝ × (Fin p → ℝ) ↦ linearRegObj y x a b θ.1 θ.2) := rfl

/-- Optimal Ridge regression segment cost with parameter $\gamma$. -/
@[expose]
noncomputable def costRidge {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ) (γ : ℝ) : ℝ :=
  sInf (Set.range fun θ : ℝ × (Fin p → ℝ) ↦ ridgeObj y x a b γ θ.1 θ.2)
/-- Unfolding lemma for `ChangePoint.costRidge`. -/
lemma costRidge_def {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ) (γ : ℝ) :
    costRidge y x a b γ =
      sInf (Set.range fun θ : ℝ × (Fin p → ℝ) ↦ ridgeObj y x a b γ θ.1 θ.2) := rfl

/-- Optimal Lasso regression segment cost with parameter $\gamma$. -/
@[expose]
noncomputable def costLasso {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ) (γ : ℝ) : ℝ :=
  sInf (Set.range fun θ : ℝ × (Fin p → ℝ) ↦ lassoObj y x a b γ θ.1 θ.2)
/-- Unfolding lemma for `ChangePoint.costLasso`. -/
lemma costLasso_def {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ) (γ : ℝ) :
    costLasso y x a b γ =
      sInf (Set.range fun θ : ℝ × (Fin p → ℝ) ↦ lassoObj y x a b γ θ.1 θ.2) := rfl

/-- Autoregressive lag-$p$ covariate vector $\tilde{x}_t = (y_{t - 1}, \dots, y_{t - p})$. -/
@[expose] def arCovariate (p : ℕ) (y : ℕ → ℝ) (t : ℕ) : Fin p → ℝ := fun j ↦ y (t - (j.1 + 1))
/-- Unfolding lemma for `ChangePoint.arCovariate`. -/
lemma arCovariate_def (p : ℕ) (y : ℕ → ℝ) (t : ℕ) :
    arCovariate p y t = fun j ↦ y (t - (j.1 + 1)) := rfl
@[simp, grind =] lemma arCovariate_apply (p : ℕ) (y : ℕ → ℝ) (t : ℕ) (j : Fin p) :
    arCovariate p y t j = y (t - (j.1 + 1)) := rfl

/-- Autoregressive $\mathrm{AR}(p)$ segment cost $c_{\mathrm{AR}}(y_{a:b})$. -/
@[expose] noncomputable def costAR (p : ℕ) (y : ℕ → ℝ) (a b : ℕ) : ℝ :=
  costLinReg y (arCovariate p y) a b
/-- Unfolding lemma for `ChangePoint.costAR`. -/
lemma costAR_def (p : ℕ) (y : ℕ → ℝ) (a b : ℕ) :
    costAR p y a b = costLinReg y (arCovariate p y) a b := rfl

/-- Four-lag autoregressive $\mathrm{AR}(4)$ segment cost studied in the paper. -/
@[expose] noncomputable def costAR4 (y : ℕ → ℝ) (a b : ℕ) : ℝ := costAR 4 y a b
/-- Unfolding lemma for `ChangePoint.costAR4`. -/
lemma costAR4_def (y : ℕ → ℝ) (a b : ℕ) : costAR4 y a b = costAR 4 y a b := rfl

private lemma sInf_range_le_of_nonneg {α : Type*} (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (x : α) :
    sInf (Set.range f) ≤ f x :=
  csInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact hf u⟩ ⟨x, rfl⟩

private lemma le_sInf_range_of_le {α : Type*} [Nonempty α] (f : α → ℝ) {c : ℝ}
    (hc : ∀ x, c ≤ f x) : c ≤ sInf (Set.range f) :=
  le_csInf (Set.range_nonempty f) (by rintro _ ⟨x, rfl⟩; exact hc x)

private lemma sInf_range_mono {α : Type*} [Nonempty α] {f g : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) : sInf (Set.range f) ≤ sInf (Set.range g) :=
  le_sInf_range_of_le g fun x ↦ (sInf_range_le_of_nonneg f hf x).trans (hfg x)

/-- Nonnegativity of `ChangePoint.costLinReg`. -/
theorem costLinReg_nonneg {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ) :
    0 ≤ costLinReg y x a b := le_sInf_range_of_le _ fun θ ↦ linearRegObj_nonneg y x a b θ.1 θ.2

/-- Nonnegativity of `ChangePoint.costRidge` for $0 \le \gamma$. -/
theorem costRidge_nonneg {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ costRidge y x a b γ :=
  le_sInf_range_of_le _ fun θ ↦ ridgeObj_nonneg y x a b hγ θ.1 θ.2

/-- Nonnegativity of `ChangePoint.costLasso` for $0 \le \gamma$. -/
theorem costLasso_nonneg {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ costLasso y x a b γ :=
  le_sInf_range_of_le _ fun θ ↦ lassoObj_nonneg y x a b hγ θ.1 θ.2

/-- Nonnegativity of `ChangePoint.costAR`. -/
theorem costAR_nonneg (p : ℕ) (y : ℕ → ℝ) (a b : ℕ) : 0 ≤ costAR p y a b :=
  costLinReg_nonneg y (arCovariate p y) a b

/-- At $\gamma = 0$, `ChangePoint.costRidge` reduces exactly to `ChangePoint.costLinReg`. -/
@[simp] theorem costRidge_zero_gamma {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ) :
    costRidge y x a b 0 = costLinReg y x a b := by
  simp [costRidge_def, costLinReg_def, ridgeObj_def]

/-- At $\gamma = 0$, `ChangePoint.costLasso` reduces exactly to `ChangePoint.costLinReg`. -/
@[simp] theorem costLasso_zero_gamma {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ) :
    costLasso y x a b 0 = costLinReg y x a b := by
  simp [costLasso_def, costLinReg_def, lassoObj_def]

/-- Monotonicity of `ChangePoint.costRidge` in $\gamma$ for $0 \le \gamma_1 \le \gamma_2$. -/
theorem costRidge_mono_gamma {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) : costRidge y x a b γ₁ ≤ costRidge y x a b γ₂ :=
  sInf_range_mono (fun θ ↦ ridgeObj_nonneg y x a b hγ₁ θ.1 θ.2) fun θ ↦ by
    rw [ridgeObj_def, ridgeObj_def]
    nlinarith [Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (θ.2 j)]

/-- For $0 \le \gamma$, `ChangePoint.costLinReg` bounds `ChangePoint.costRidge` from below. -/
theorem costLinReg_le_costRidge {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) : costLinReg y x a b ≤ costRidge y x a b γ := by
  rw [← costRidge_zero_gamma]; exact costRidge_mono_gamma y x a b le_rfl hγ

/-- Monotonicity of `ChangePoint.costLasso` in $\gamma$ for $0 \le \gamma_1 \le \gamma_2$. -/
theorem costLasso_mono_gamma {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) : costLasso y x a b γ₁ ≤ costLasso y x a b γ₂ :=
  sInf_range_mono (fun θ ↦ lassoObj_nonneg y x a b hγ₁ θ.1 θ.2) fun θ ↦ by
    rw [lassoObj_def, lassoObj_def]
    have hpen : 0 ≤ ∑ j, |θ.2 j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith

/-- For $0 \le \gamma$, `ChangePoint.costLinReg` bounds `ChangePoint.costLasso` from below. -/
theorem costLinReg_le_costLasso {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) : costLinReg y x a b ≤ costLasso y x a b γ := by
  rw [← costLasso_zero_gamma]; exact costLasso_mono_gamma y x a b le_rfl hγ

/-- Evaluating at $(\bar{y}_{a:b}, 0)$ shows `ChangePoint.costLinReg` is dominated by
`ChangePoint.costL2`. -/
theorem costLinReg_le_costL2 {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ) :
    costLinReg y x a b ≤ costL2 y a b := by
  simpa [costLinReg_def, linearRegObj_def, costL2_def] using
    sInf_range_le_of_nonneg (fun θ : ℝ × (Fin p → ℝ) ↦ linearRegObj y x a b θ.1 θ.2)
      (fun θ ↦ linearRegObj_nonneg y x a b θ.1 θ.2) (segMean y a b, 0)

/-- Evaluating at $(\bar{y}_{a:b}, 0)$ shows `ChangePoint.costRidge` is dominated by
`ChangePoint.costL2` for $0 \le \gamma$. -/
theorem costRidge_le_costL2 {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) : costRidge y x a b γ ≤ costL2 y a b := by
  simpa [costRidge_def, ridgeObj_def, linearRegObj_def, costL2_def] using
    sInf_range_le_of_nonneg (fun θ : ℝ × (Fin p → ℝ) ↦ ridgeObj y x a b γ θ.1 θ.2)
      (fun θ ↦ ridgeObj_nonneg y x a b hγ θ.1 θ.2) (segMean y a b, 0)

/-- Evaluating at $(\bar{y}_{a:b}, 0)$ shows `ChangePoint.costLasso` is dominated by
`ChangePoint.costL2` for $0 \le \gamma$. -/
theorem costLasso_le_costL2 {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) : costLasso y x a b γ ≤ costL2 y a b := by
  simpa [costLasso_def, lassoObj_def, linearRegObj_def, costL2_def] using
    sInf_range_le_of_nonneg (fun θ : ℝ × (Fin p → ℝ) ↦ lassoObj y x a b γ θ.1 θ.2)
      (fun θ ↦ lassoObj_nonneg y x a b hγ θ.1 θ.2) (segMean y a b, 0)

/-- On an exact affine segment $y_t = \beta_0 + \sum_j \beta_j x_{t, j}$,
`ChangePoint.costLinReg` vanishes. -/
theorem costLinReg_eq_zero_of_affine {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    (β₀ : ℝ) (β : Fin p → ℝ) (haff : ∀ t ∈ segIndices a b, y t = β₀ + ∑ j, β j * x t j) :
    costLinReg y x a b = 0 := by
  refine le_antisymm ?_ (costLinReg_nonneg y x a b)
  have h0 : linearRegObj y x a b β₀ β = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by rw [haff t ht, sub_self, zero_pow two_ne_zero]
  have hle : costLinReg y x a b ≤ linearRegObj y x a b β₀ β :=
    sInf_range_le_of_nonneg (fun θ : ℝ × (Fin p → ℝ) ↦ linearRegObj y x a b θ.1 θ.2)
      (fun θ ↦ linearRegObj_nonneg y x a b θ.1 θ.2) (β₀, β)
  linarith

/-- Superadditivity of `ChangePoint.costLinReg` across $a \le c \le b$. -/
theorem costLinReg_superadditive {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) :
    costLinReg y x a c + costLinReg y x c b ≤ costLinReg y x a b := by
  rw [costLinReg_def y x a b]
  refine le_sInf_range_of_le _ fun θ ↦ ?_
  have h1 : costLinReg y x a c ≤ linearRegObj y x a c θ.1 θ.2 :=
    sInf_range_le_of_nonneg (fun η : ℝ × (Fin p → ℝ) ↦ linearRegObj y x a c η.1 η.2)
      (fun η ↦ linearRegObj_nonneg y x a c η.1 η.2) θ
  have h2 : costLinReg y x c b ≤ linearRegObj y x c b θ.1 θ.2 :=
    sInf_range_le_of_nonneg (fun η : ℝ × (Fin p → ℝ) ↦ linearRegObj y x c b η.1 η.2)
      (fun η ↦ linearRegObj_nonneg y x c b η.1 η.2) θ
  have hsplit : linearRegObj y x a b θ.1 θ.2 =
      linearRegObj y x a c θ.1 θ.2 + linearRegObj y x c b θ.1 θ.2 :=
    sum_segIndices_split _ hac hcb
  linarith

/-- Superadditivity of `ChangePoint.costAR` across $a \le c \le b$. -/
theorem costAR_superadditive (p : ℕ) (y : ℕ → ℝ) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    costAR p y a c + costAR p y c b ≤ costAR p y a b :=
  costLinReg_superadditive y (arCovariate p y) hac hcb

/-- Split-regularization superadditivity of `ChangePoint.costRidge`: across $a \le c \le b$ with
$0 \le \gamma_1, \gamma_2$,
$c_{\mathrm{Ridge}}(y_{a:c}; \gamma_1) + c_{\mathrm{Ridge}}(y_{c:b}; \gamma_2) \le
c_{\mathrm{Ridge}}(y_{a:b}; \gamma_1 + \gamma_2)$. -/
theorem costRidge_superadditive_add_gamma {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    costRidge y x a c γ₁ + costRidge y x c b γ₂ ≤ costRidge y x a b (γ₁ + γ₂) := by
  rw [costRidge_def y x a b]
  refine le_sInf_range_of_le _ fun θ ↦ ?_
  have h1 : costRidge y x a c γ₁ ≤ ridgeObj y x a c γ₁ θ.1 θ.2 :=
    sInf_range_le_of_nonneg (fun η : ℝ × (Fin p → ℝ) ↦ ridgeObj y x a c γ₁ η.1 η.2)
      (fun η ↦ ridgeObj_nonneg y x a c hγ₁ η.1 η.2) θ
  have h2 : costRidge y x c b γ₂ ≤ ridgeObj y x c b γ₂ θ.1 θ.2 :=
    sInf_range_le_of_nonneg (fun η : ℝ × (Fin p → ℝ) ↦ ridgeObj y x c b γ₂ η.1 η.2)
      (fun η ↦ ridgeObj_nonneg y x c b hγ₂ η.1 η.2) θ
  have hsplit : ridgeObj y x a b (γ₁ + γ₂) θ.1 θ.2 =
      ridgeObj y x a c γ₁ θ.1 θ.2 + ridgeObj y x c b γ₂ θ.1 θ.2 := by
    simp only [ridgeObj_def, linearRegObj_def, sum_segIndices_split _ hac hcb]; ring
  linarith

/-- Length-scaled superadditivity of `ChangePoint.costRidge`: when the Ridge penalty scales
linearly with segment length, splitting at $a \le c \le b$ cannot increase total cost. -/
theorem costRidge_lengthScaled_superadditive {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) {γ : ℝ} (hγ : 0 ≤ γ) :
    costRidge y x a c (((c - a : ℕ) : ℝ) * γ) + costRidge y x c b (((b - c : ℕ) : ℝ) * γ) ≤
      costRidge y x a b (((b - a : ℕ) : ℝ) * γ) := by
  have hnat : ((c - a : ℕ) : ℝ) + ((b - c : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) := by
    exact_mod_cast (show (c - a) + (b - c) = b - a by omega)
  rw [show ((b - a : ℕ) : ℝ) * γ = ((c - a : ℕ) : ℝ) * γ + ((b - c : ℕ) : ℝ) * γ by
    rw [← add_mul, hnat]]
  exact costRidge_superadditive_add_gamma y x hac hcb (by positivity) (by positivity)

/-- Split-regularization superadditivity of `ChangePoint.costLasso`: across $a \le c \le b$ with
$0 \le \gamma_1, \gamma_2$,
$c_{\mathrm{Lasso}}(y_{a:c}; \gamma_1) + c_{\mathrm{Lasso}}(y_{c:b}; \gamma_2) \le
c_{\mathrm{Lasso}}(y_{a:b}; \gamma_1 + \gamma_2)$. -/
theorem costLasso_superadditive_add_gamma {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    costLasso y x a c γ₁ + costLasso y x c b γ₂ ≤ costLasso y x a b (γ₁ + γ₂) := by
  rw [costLasso_def y x a b]
  refine le_sInf_range_of_le _ fun θ ↦ ?_
  have h1 : costLasso y x a c γ₁ ≤ lassoObj y x a c γ₁ θ.1 θ.2 :=
    sInf_range_le_of_nonneg (fun η : ℝ × (Fin p → ℝ) ↦ lassoObj y x a c γ₁ η.1 η.2)
      (fun η ↦ lassoObj_nonneg y x a c hγ₁ η.1 η.2) θ
  have h2 : costLasso y x c b γ₂ ≤ lassoObj y x c b γ₂ θ.1 θ.2 :=
    sInf_range_le_of_nonneg (fun η : ℝ × (Fin p → ℝ) ↦ lassoObj y x c b γ₂ η.1 η.2)
      (fun η ↦ lassoObj_nonneg y x c b hγ₂ η.1 η.2) θ
  have hsplit : lassoObj y x a b (γ₁ + γ₂) θ.1 θ.2 =
      lassoObj y x a c γ₁ θ.1 θ.2 + lassoObj y x c b γ₂ θ.1 θ.2 := by
    simp only [lassoObj_def, linearRegObj_def, sum_segIndices_split _ hac hcb]; ring
  linarith

/-- Length-scaled superadditivity of `ChangePoint.costLasso`: when the Lasso penalty scales
linearly with segment length, splitting at $a \le c \le b$ cannot increase total cost. -/
theorem costLasso_lengthScaled_superadditive {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) {γ : ℝ} (hγ : 0 ≤ γ) :
    costLasso y x a c (((c - a : ℕ) : ℝ) * γ) + costLasso y x c b (((b - c : ℕ) : ℝ) * γ) ≤
      costLasso y x a b (((b - a : ℕ) : ℝ) * γ) := by
  have hnat : ((c - a : ℕ) : ℝ) + ((b - c : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) := by
    exact_mod_cast (show (c - a) + (b - c) = b - a by omega)
  rw [show ((b - a : ℕ) : ℝ) * γ = ((c - a : ℕ) : ℝ) * γ + ((b - c : ℕ) : ℝ) * γ by
    rw [← add_mul, hnat]]
  exact costLasso_superadditive_add_gamma y x hac hcb (by positivity) (by positivity)

private lemma ridge_two_point_lower {γ : ℝ} (hγ : 0 < γ)
    {y : ℕ → ℝ} {x : ℕ → Fin 1 → ℝ} {a b t₁ t₂ : ℕ}
    (hseg : segIndices a b = {t₁, t₂}) (hne : t₁ ≠ t₂)
    (hy1 : y t₁ = -1) (hy2 : y t₂ = 1) (hx1 : x t₁ 0 = -1) (hx2 : x t₂ 0 = 1) :
    2 * γ / (2 + γ) ≤ costRidge y x a b γ := by
  rw [costRidge_def]
  refine le_sInf_range_of_le _ fun θ ↦ ?_
  rw [ridgeObj_def, linearRegObj_def, hseg, Finset.sum_pair hne]
  simp only [Fin.sum_univ_one, hy1, hy2, hx1, hx2]
  have hid : (-1 - (θ.1 + θ.2 0 * -1)) ^ 2 + (1 - (θ.1 + θ.2 0 * 1)) ^ 2 + γ * (θ.2 0) ^ 2 -
      2 * γ / (2 + γ) = 2 * θ.1 ^ 2 + (2 + γ) * (θ.2 0 - 2 / (2 + γ)) ^ 2 := by
    field_simp [show (2 : ℝ) + γ ≠ 0 by linarith]; ring
  nlinarith [sq_nonneg θ.1, sq_nonneg (θ.2 0 - 2 / (2 + γ))]

/-- Sharpness witness: with fixed unscaled penalty $\gamma > 0$, `ChangePoint.costRidge` is not
superadditive, since splitting duplicates the penalty $\gamma \|\beta\|_2^2$. -/
theorem exists_costRidge_split_gt {γ : ℝ} (hγ : 0 < γ) :
    ∃ (y : ℕ → ℝ) (x : ℕ → Fin 1 → ℝ),
      costRidge y x 0 4 γ < costRidge y x 0 2 γ + costRidge y x 2 4 γ := by
  let y : ℕ → ℝ := fun t ↦ if t = 1 ∨ t = 3 then (-1 : ℝ) else 1
  let x : ℕ → Fin 1 → ℝ := fun t _ ↦ y t
  refine ⟨y, x, ?_⟩
  have h04 : costRidge y x 0 4 γ ≤ 4 * γ / (4 + γ) := by
    have hle : costRidge y x 0 4 γ ≤ ridgeObj y x 0 4 γ 0 (fun _ ↦ 4 / (4 + γ)) :=
      sInf_range_le_of_nonneg (fun θ : ℝ × (Fin 1 → ℝ) ↦ ridgeObj y x 0 4 γ θ.1 θ.2)
        (fun θ ↦ ridgeObj_nonneg y x 0 4 hγ.le θ.1 θ.2) (0, fun _ ↦ 4 / (4 + γ))
    have heval : ridgeObj y x 0 4 γ 0 (fun _ ↦ 4 / (4 + γ)) = 4 * γ / (4 + γ) := by
      rw [ridgeObj_def, linearRegObj_def, show segIndices 0 4 = {1, 2, 3, 4} by decide]
      simp only [Fin.sum_univ_one, y, x]; norm_num
      field_simp [show (4 : ℝ) + γ ≠ 0 by linarith]; ring
    linarith
  have h02 : 2 * γ / (2 + γ) ≤ costRidge y x 0 2 γ :=
    ridge_two_point_lower hγ (by decide : segIndices 0 2 = {1, 2}) (by decide)
      (by simp [y]) (by simp [y]) (by simp [x, y]) (by simp [x, y])
  have h24 : 2 * γ / (2 + γ) ≤ costRidge y x 2 4 γ :=
    ridge_two_point_lower hγ (by decide : segIndices 2 4 = {3, 4}) (by decide)
      (by simp [y]) (by simp [y]) (by simp [x, y]) (by simp [x, y])
  have hstrict : 4 * γ / (4 + γ) < 2 * γ / (2 + γ) + 2 * γ / (2 + γ) := by
    rw [← add_div, show 2 * γ + 2 * γ = 4 * γ by ring]
    exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
  linarith

private lemma lasso_two_point_lower {y : ℕ → ℝ} {x : ℕ → Fin 1 → ℝ} {a b t₁ t₂ : ℕ}
    (hseg : segIndices a b = {t₁, t₂}) (hne : t₁ ≠ t₂)
    (hy1 : y t₁ = -1) (hy2 : y t₂ = 1) (hx1 : x t₁ 0 = -1) (hx2 : x t₂ 0 = 1) :
    (3 / 2 : ℝ) ≤ costLasso y x a b 2 := by
  rw [costLasso_def]
  refine le_sInf_range_of_le _ fun θ ↦ ?_
  rw [lassoObj_def, linearRegObj_def, hseg, Finset.sum_pair hne]
  simp only [Fin.sum_univ_one, hy1, hy2, hx1, hx2]
  nlinarith [sq_nonneg θ.1, sq_nonneg (θ.2 0 - 1 / 2), le_abs_self (θ.2 0)]

/-- Sharpness witness: with fixed unscaled penalty $\gamma = 2$, `ChangePoint.costLasso` is not
superadditive, since splitting duplicates the $\ell_1$ penalty $\gamma \|\beta\|_1$. -/
theorem exists_costLasso_split_gt :
    ∃ (y : ℕ → ℝ) (x : ℕ → Fin 1 → ℝ),
      costLasso y x 0 4 2 < costLasso y x 0 2 2 + costLasso y x 2 4 2 := by
  let y : ℕ → ℝ := fun t ↦ if t = 1 ∨ t = 3 then (-1 : ℝ) else 1
  let x : ℕ → Fin 1 → ℝ := fun t _ ↦ y t
  refine ⟨y, x, ?_⟩
  have h04 : costLasso y x 0 4 2 ≤ 7 / 4 := by
    have hle : costLasso y x 0 4 2 ≤ lassoObj y x 0 4 2 0 (fun _ ↦ 3 / 4) :=
      sInf_range_le_of_nonneg (fun θ : ℝ × (Fin 1 → ℝ) ↦ lassoObj y x 0 4 2 θ.1 θ.2)
        (fun θ ↦ lassoObj_nonneg y x 0 4 (by norm_num) θ.1 θ.2) (0, fun _ ↦ 3 / 4)
    have heval : lassoObj y x 0 4 2 0 (fun _ ↦ 3 / 4) = 7 / 4 := by
      rw [lassoObj_def, linearRegObj_def, show segIndices 0 4 = {1, 2, 3, 4} by decide]
      simp only [Fin.sum_univ_one, y, x]; norm_num
    linarith
  have h02 : (3 / 2 : ℝ) ≤ costLasso y x 0 2 2 :=
    lasso_two_point_lower (by decide : segIndices 0 2 = {1, 2}) (by decide)
      (by simp [y]) (by simp [y]) (by simp [x, y]) (by simp [x, y])
  have h24 : (3 / 2 : ℝ) ≤ costLasso y x 2 4 2 :=
    lasso_two_point_lower (by decide : segIndices 2 4 = {3, 4}) (by decide)
      (by simp [y]) (by simp [y]) (by simp [x, y]) (by simp [x, y])
  linarith

private lemma costLasso_const_mul {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) :
    costLasso (fun t ↦ c * y t) x a b (c * γ) = c ^ 2 * costLasso y x a b γ := by
  have hobj : ∀ β₀ β, lassoObj (fun t ↦ c * y t) x a b (c * γ) (c * β₀) (fun j ↦ c * β j) =
      c ^ 2 * lassoObj y x a b γ β₀ β := by
    intro β₀ β
    simp only [lassoObj_def, linearRegObj_def, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp_rw [mul_assoc c]; rw [← Finset.mul_sum]; ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, abs_of_pos hc]; ring
  apply le_antisymm
  · rw [← div_le_iff₀' (sq_pos_of_pos hc), costLasso_def]
    refine le_sInf_range_of_le _ fun θ ↦ ?_
    rw [div_le_iff₀' (sq_pos_of_pos hc), ← hobj θ.1 θ.2]
    exact sInf_range_le_of_nonneg
      (fun η : ℝ × (Fin p → ℝ) ↦ lassoObj (fun t ↦ c * y t) x a b (c * γ) η.1 η.2)
      (fun η ↦ lassoObj_nonneg _ x a b (mul_nonneg hc.le hγ) η.1 η.2)
      (c * θ.1, fun j ↦ c * θ.2 j)
  · rw [costLasso_def]
    refine le_sInf_range_of_le _ fun θ ↦ ?_
    have hθ : lassoObj (fun t ↦ c * y t) x a b (c * γ) θ.1 θ.2 =
        c ^ 2 * lassoObj y x a b γ (c⁻¹ * θ.1) (fun j ↦ c⁻¹ * θ.2 j) := by
      have h' := hobj (c⁻¹ * θ.1) (fun j ↦ c⁻¹ * θ.2 j)
      simpa [mul_inv_cancel_left₀ hc.ne'] using h'
    rw [hθ]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
    exact sInf_range_le_of_nonneg (fun η : ℝ × (Fin p → ℝ) ↦ lassoObj y x a b γ η.1 η.2)
      (fun η ↦ lassoObj_nonneg y x a b hγ η.1 η.2) (c⁻¹ * θ.1, fun j ↦ c⁻¹ * θ.2 j)

/-- Sharpness witness for arbitrary $\gamma > 0$: with fixed unscaled penalty $\gamma > 0$,
`ChangePoint.costLasso` fails superadditivity. -/
theorem exists_costLasso_split_gt_of_pos {γ : ℝ} (hγ : 0 < γ) :
    ∃ (y : ℕ → ℝ) (x : ℕ → Fin 1 → ℝ),
      costLasso y x 0 4 γ < costLasso y x 0 2 γ + costLasso y x 2 4 γ := by
  obtain ⟨y₀, x₀, hlt⟩ := exists_costLasso_split_gt
  let c : ℝ := γ / 2
  have hc : 0 < c := by positivity
  have hc2 : c * 2 = γ := by dsimp [c]; ring
  refine ⟨fun t ↦ c * y₀ t, x₀, ?_⟩
  rw [← hc2, costLasso_const_mul y₀ x₀ 0 4 hc (by norm_num),
    costLasso_const_mul y₀ x₀ 0 2 hc (by norm_num),
    costLasso_const_mul y₀ x₀ 2 4 hc (by norm_num), ← mul_add]
  exact mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hc)

private lemma linearRegObj_eq_centered {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    (β₀ : ℝ) (β : Fin p → ℝ) :
    linearRegObj y x a b β₀ β =
      ((b - a : ℕ) : ℝ) *
          (β₀ - (segMean y a b - ∑ j, β j * segMean (fun s ↦ x s j) a b)) ^ 2 +
        ∑ i : Fin (b - a),
          ((y (a + 1 + i.1) - segMean y a b) -
            ∑ j, β j * (x (a + 1 + i.1) j - segMean (fun s ↦ x s j) a b)) ^ 2 := by
  let r : ℕ → ℝ := fun t ↦ y t - ∑ j, β j * x t j
  have hmean_r : segMean r a b = segMean y a b - ∑ j, β j * segMean (fun s ↦ x s j) a b := by
    simp only [segMean_apply, r, Finset.sum_sub_distrib, sub_div]
    congr 1; rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]
  have hlin : linearRegObj y x a b β₀ β = ∑ t ∈ segIndices a b, (r t - β₀) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by dsimp [r]; ring
  rw [hlin, sum_sq_sub_const_eq_costL2_add, costL2_def, sum_segIndices_eq_sum_fin, hmean_r,
    show (segMean y a b - ∑ j, β j * segMean (fun s ↦ x s j) a b - β₀) ^ 2 =
      (β₀ - (segMean y a b - ∑ j, β j * segMean (fun s ↦ x s j) a b)) ^ 2 by ring, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [r]
  rw [show ∑ j : Fin p, β j * (x (a + 1 + i.1) j - segMean (fun s ↦ x s j) a b) =
      ∑ j : Fin p, β j * x (a + 1 + i.1) j - ∑ j : Fin p, β j * segMean (fun s ↦ x s j) a b by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

/-- Existence and uniqueness of the global Ridge regression minimizer on any nonempty segment
$a < b$ with strictly positive regularization parameter $\gamma > 0$, proved via
`ProbabilityTheory.ridge_completion_of_square`. -/
theorem existsUnique_isMinOn_ridgeObj {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) {a b : ℕ}
    (hab : a < b) {γ : ℝ} (hγ : 0 < γ) :
    ∃! θ : ℝ × (Fin p → ℝ),
      IsMinOn (fun η : ℝ × (Fin p → ℝ) ↦ ridgeObj y x a b γ η.1 η.2) Set.univ θ := by
  let Xc : Matrix (Fin (b - a)) (Fin p) ℝ :=
    Matrix.of fun i j ↦ x (a + 1 + i.1) j - segMean (fun s ↦ x s j) a b
  let yc : Fin (b - a) → ℝ := fun i ↦ y (a + 1 + i.1) - segMean y a b
  let ψ : Fin p → ℝ := fun _ ↦ γ
  have hψ : ∀ j : Fin p, 0 < ψ j := fun _ ↦ hγ
  have hA : (ridgePrecision Xc ψ).PosDef := posDef_ridgePrecision Xc hψ
  let βStar : Fin p → ℝ := ridgeMean Xc ψ yc
  let β0Star : ℝ := segMean y a b - ∑ j, βStar j * segMean (fun s ↦ x s j) a b
  have hdecomp : ∀ (β₀ : ℝ) (β : Fin p → ℝ),
      ridgeObj y x a b γ β₀ β =
        ((b - a : ℕ) : ℝ) *
            (β₀ - (segMean y a b - ∑ j, β j * segMean (fun s ↦ x s j) a b)) ^ 2 +
          (β - βStar) ⬝ᵥ (ridgePrecision Xc ψ *ᵥ (β - βStar)) +
          ridgeRss Xc ψ yc := fun β₀ β ↦ by
    rw [ridgeObj_def, linearRegObj_eq_centered y x a b β₀ β]
    have hdot : (yc - Xc *ᵥ β) ⬝ᵥ (yc - Xc *ᵥ β) =
        ∑ i : Fin (b - a),
          ((y (a + 1 + i.1) - segMean y a b) -
            ∑ j, β j * (x (a + 1 + i.1) j - segMean (fun s ↦ x s j) a b)) ^ 2 := by
      simp only [dotProduct, Pi.sub_apply, mulVec, sq, Xc, yc, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_congr rfl fun j _ ↦ mul_comm _ (β j)]
    have hpen : β ⬝ᵥ (diagonal ψ *ᵥ β) = γ * ∑ j, (β j) ^ 2 := by
      simp only [dotProduct, mulVec_diagonal, ψ, Finset.mul_sum, sq]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcomp := ridge_completion_of_square Xc hψ yc β
    rw [hdot, hpen] at hcomp; linarith
  have hstar_val : ridgeObj y x a b γ β0Star βStar = ridgeRss Xc ψ yc := by
    rw [hdecomp β0Star βStar]; simp [β0Star]
  refine ⟨(β0Star, βStar), fun η _ ↦ ?_, fun ⟨β₀, β⟩ hmin ↦ ?_⟩
  · change ridgeObj y x a b γ β0Star βStar ≤ ridgeObj y x a b γ η.1 η.2
    rw [hstar_val, hdecomp η.1 η.2]
    have h1 : 0 ≤ ((b - a : ℕ) : ℝ) *
        (η.1 - (segMean y a b - ∑ j, η.2 j * segMean (fun s ↦ x s j) a b)) ^ 2 := by positivity
    have h2 : 0 ≤ (η.2 - βStar) ⬝ᵥ (ridgePrecision Xc ψ *ᵥ (η.2 - βStar)) :=
      hA.posSemidef.dotProduct_mulVec_nonneg (η.2 - βStar)
    linarith
  · have hle : ridgeObj y x a b γ β₀ β ≤ ridgeObj y x a b γ β0Star βStar :=
      isMinOn_iff.mp hmin (β0Star, βStar) (Set.mem_univ _)
    rw [hdecomp β₀ β, hstar_val] at hle
    have h1 : 0 ≤ ((b - a : ℕ) : ℝ) *
        (β₀ - (segMean y a b - ∑ j, β j * segMean (fun s ↦ x s j) a b)) ^ 2 := by positivity
    have h2 : 0 ≤ (β - βStar) ⬝ᵥ (ridgePrecision Xc ψ *ᵥ (β - βStar)) :=
      hA.posSemidef.dotProduct_mulVec_nonneg (β - βStar)
    have hβ_eq : β = βStar := by
      by_contra hne
      have hpos : 0 < (β - βStar) ⬝ᵥ (ridgePrecision Xc ψ *ᵥ (β - βStar)) := by
        simpa [star_trivial] using hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
      linarith
    have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hβ0_eq : β₀ = β0Star := by
      have hsq0 : ((b - a : ℕ) : ℝ) *
          (β₀ - (segMean y a b - ∑ j, β j * segMean (fun s ↦ x s j) a b)) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp hsq0 with h0 | h0
      · exact absurd h0 hba_pos.ne'
      · rw [hβ_eq] at h0; exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    exact Prod.ext hβ0_eq hβ_eq

/-- Existence of a global Lasso regression minimizer on any segment $(a, b]$ with strictly
positive regularization parameter $\gamma > 0$, via coercivity and compactness. -/
theorem exists_isMinOn_lassoObj {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) (a b : ℕ)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ θ : ℝ × (Fin p → ℝ),
      IsMinOn (fun η : ℝ × (Fin p → ℝ) ↦ lassoObj y x a b γ η.1 η.2) Set.univ θ := by
  let g : (Fin p → ℝ) → ℝ := fun β ↦
    (∑ i : Fin (b - a),
      ((y (a + 1 + i.1) - segMean y a b) -
        ∑ j, β j * (x (a + 1 + i.1) j - segMean (fun s ↦ x s j) a b)) ^ 2) +
      γ * ∑ j, |β j|
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  let M : ℝ := g 0
  have hM_nn : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg hγ.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  let R : ℝ := M / γ
  have hR_nn : 0 ≤ R := div_nonneg hM_nn hγ.le
  let K : Set (Fin p → ℝ) := Set.univ.pi fun _ : Fin p ↦ Set.Icc (-R) R
  have h0K : (0 : Fin p → ℝ) ∈ K := fun _ _ ↦ ⟨neg_nonpos.mpr hR_nn, hR_nn⟩
  obtain ⟨βStar, _, hβStarMin⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn ⟨0, h0K⟩ hg_cont.continuousOn
  have hβStar_global : ∀ β : Fin p → ℝ, g βStar ≤ g β := fun β ↦ by
    by_cases hβK : β ∈ K
    · exact hβStarMin hβK
    · have ⟨j, hj⟩ : ∃ j : Fin p, R < |β j| := by
        by_contra hall; push Not at hall
        exact hβK fun j _ ↦ abs_le.mp (hall j)
      have hss_nn : 0 ≤ ∑ i : Fin (b - a),
          ((y (a + 1 + i.1) - segMean y a b) -
            ∑ k, β k * (x (a + 1 + i.1) k - segMean (fun s ↦ x s k) a b)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h1 : M < γ * |β j| := by
        have := mul_lt_mul_of_pos_left hj hγ
        rwa [show γ * R = M from mul_div_cancel₀ M hγ.ne'] at this
      have h2 : γ * |β j| ≤ γ * ∑ k : Fin p, |β k| := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun k _ ↦ abs_nonneg (β k)) (Finset.mem_univ j)) hγ.le
      have hmin0 : g βStar ≤ M := hβStarMin h0K
      have hgβ : M < g β := by dsimp [g]; linarith
      linarith
  let β0Star : ℝ := segMean y a b - ∑ j, βStar j * segMean (fun s ↦ x s j) a b
  refine ⟨(β0Star, βStar), fun η _ ↦ ?_⟩
  change lassoObj y x a b γ β0Star βStar ≤ lassoObj y x a b γ η.1 η.2
  rw [lassoObj_def, lassoObj_def, linearRegObj_eq_centered y x a b β0Star βStar,
    linearRegObj_eq_centered y x a b η.1 η.2]
  have h1 : 0 ≤ ((b - a : ℕ) : ℝ) *
      (η.1 - (segMean y a b - ∑ j, η.2 j * segMean (fun s ↦ x s j) a b)) ^ 2 := by positivity
  have hstar0 : ((b - a : ℕ) : ℝ) *
      (β0Star - (segMean y a b - ∑ j, βStar j * segMean (fun s ↦ x s j) a b)) ^ 2 = 0 := by
    simp [β0Star]
  have hglob := hβStar_global η.2
  dsimp [g] at hglob
  linarith

end RegressionCosts

end ChangePoint

end Papers.arxiv_2106_09691
