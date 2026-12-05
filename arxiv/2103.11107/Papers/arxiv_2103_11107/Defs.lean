module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Deshpande, Rameshwar Pratap, "On
   Subspace Approximation and Subset Selection in Fewer Passes by MCMC Sampling",
   arXiv:2103.11107 (v1), https://arxiv.org/abs/2103.11107. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Geometric Error Functionals and Volume Sampling for Subspace Approximation

This module formalizes the geometric error functionals, outlier-trimmed subspace approximation
objectives, simplex volumes, and $\alpha$-approximate volume sampling distributions from *On
Subspace Approximation and Subset Selection in Fewer Passes by MCMC Sampling* by Amit Deshpande
and Rameshwar Pratap (`arXiv:2103.11107v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_11107.pointSubspaceDist`: Euclidean distance $d(x, V)$ from a point
  $x \in \mathbb{R}^d$ to a linear subspace $V \subseteq \mathbb{R}^d$.
* `Papers.arxiv_2103_11107.errP`: $\ell_p$ subspace approximation error
  $\mathrm{err}_p(\mathcal{X}, V) = \sum_{i=1}^n d(x_i, V)^p$.
* `Papers.arxiv_2103_11107.subsetSpan` and `Papers.arxiv_2103_11107.subsetErrP`: linear span
  $\mathrm{span}(S)$ of a subset of data points and its $\ell_p$ approximation error
  $\mathrm{err}_p(\mathcal{X}, S)$.
* `Papers.arxiv_2103_11107.optSubspaceErrP` and
  `Papers.arxiv_2103_11107.optSubspaceErrP_eq_sInf_finrank_eq`: optimal $k$-dimensional $\ell_p$
  subspace approximation error $\inf_{\dim V \le k} \mathrm{err}_p(\mathcal{X}, V)$ and its
  characterization over subspaces of exact dimension $k$ when $k \le d$.
* `Papers.arxiv_2103_11107.inlierErrP`, `Papers.arxiv_2103_11107.inlierSubsetErrP`,
  `Papers.arxiv_2103_11107.nearestInlierSet`, and
  `Papers.arxiv_2103_11107.outlierTrimmedSubsetErrP`: $\ell_p$ subspace approximation error
  restricted to an inlier subset, nearest-$m_{\mathrm{in}}$ inlier index set $N_\beta(V)$, and
  trimmed subset error $\sum_{j \in N_\beta(\mathrm{span}(S))} d(x_j, \mathrm{span}(S))^p$.
* `Papers.arxiv_2103_11107.parallelotopeVol`, `Papers.arxiv_2103_11107.simplexVol`,
  `Papers.arxiv_2103_11107.volumeSamplingDenom`,
  `Papers.arxiv_2103_11107.exactVolumeSamplingProb`,
  `Papers.arxiv_2103_11107.IsKSubsetProbDist`, and
  `Papers.arxiv_2103_11107.IsAlphaApproxVolumeSampling`: parallelotope and simplex
  volume $\mathrm{vol}(\Delta_S)$ via `Matrix.gram`, $k$-subset probability distributions built on
  `ProbabilityTheory.IsProbDist`, and $\alpha$-approximate volume sampling distributions.

## Source correspondence

* Section 1 (`intro.tex`, lines 30–36): `pointSubspaceDist`, `errP`, `optSubspaceErrP`,
  `optSubspaceErrP_eq_sInf_finrank_eq`.
* Section 2 (`l_p_subspace.tex`, lines 1–5): `inlierErrP`, `nearestInlierSet`.
* Section 3 (`l_p_subspace.tex`, Algorithm 1, lines 21–25 and Section 3.1, line 137):
  `subsetSpan`, `subsetErrP`, `simplexVol`, `volumeSamplingDenom`, `exactVolumeSamplingProb`,
  `IsKSubsetProbDist`, `IsAlphaApproxVolumeSampling`.
* Section 4 (`l_p_subspace_outliers.tex`, lines 4–23): `inlierSubsetErrP`,
  `outlierTrimmedSubsetErrP`.
-/

public section

namespace Papers.arxiv_2103_11107

open scoped BigOperators RealInnerProductSpace Matrix

/-! ### Point-to-Subspace Distance -/

/-- The Euclidean distance $d(x, V) = \inf_{v \in V} \|x - v\|$ from a point
$x \in \mathbb{R}^d$ to a linear subspace $V \subseteq \mathbb{R}^d$. -/
noncomputable def pointSubspaceDist {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Metric.infDist x (V : Set (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `pointSubspaceDist`. -/
theorem pointSubspaceDist_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    pointSubspaceDist x V = Metric.infDist x (V : Set (EuclideanSpace ℝ (Fin d))) := by rfl

/-- The Euclidean distance from a point to a linear subspace is non-negative. -/
@[simp]
theorem pointSubspaceDist_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : 0 ≤ pointSubspaceDist x V := by
  exact Metric.infDist_nonneg

/-- The distance from a point $x$ to a linear subspace $V$ is at most $\|x - v\|$ for any
vector $v \in V$. -/
theorem pointSubspaceDist_le_norm_sub {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ V) :
    pointSubspaceDist x V ≤ ‖x - v‖ := by
  rw [pointSubspaceDist_def, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hv

/-- The distance from a point $x \in \mathbb{R}^d$ to a linear subspace $V$ equals the norm
$\|x - \pi_V(x)\|$ of the residual after orthogonal projection onto $V$. -/
theorem pointSubspaceDist_eq_norm_sub_starProjection {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    pointSubspaceDist x V = ‖x - (V.starProjection x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [pointSubspaceDist_def, ← V.dist_starProjection_eq_infDist x, dist_eq_norm]

/-- The distance from a point $x \in \mathbb{R}^d$ to a linear subspace $V$ equals the norm
$\|\pi_{V^\perp}(x)\|$ of the orthogonal projection of $x$ onto the orthogonal complement
$V^\perp$. -/
theorem pointSubspaceDist_eq_norm_starProjection_orthogonal {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    pointSubspaceDist x V = ‖(Vᗮ.starProjection x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [pointSubspaceDist_eq_norm_sub_starProjection, Submodule.starProjection_orthogonal_val]

/-- The distance from a point $x \in V$ to the subspace $V$ is zero. -/
@[simp, grind =]
theorem pointSubspaceDist_of_mem {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hx : x ∈ V) :
    pointSubspaceDist x V = 0 := by
  refine le_antisymm ?_ (pointSubspaceDist_nonneg x V)
  simpa using pointSubspaceDist_le_norm_sub x hx

/-- The distance from the origin to any linear subspace $V$ is zero. -/
@[grind =]
theorem pointSubspaceDist_zero_left {d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : pointSubspaceDist 0 V = 0 :=
  pointSubspaceDist_of_mem V.zero_mem

/-- The distance from a point $x$ to the zero subspace $\bot$ equals the Euclidean norm $\|x\|$. -/
@[simp, grind =]
theorem pointSubspaceDist_bot {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    pointSubspaceDist x ⊥ = ‖x‖ := by
  rw [pointSubspaceDist_eq_norm_sub_starProjection, Submodule.starProjection_bot,
    zero_apply, sub_zero]

/-- The distance from any point $x$ to the full space $\top$ is zero. -/
@[grind =]
theorem pointSubspaceDist_top {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    pointSubspaceDist x ⊤ = 0 :=
  pointSubspaceDist_of_mem Submodule.mem_top

/-- Point-to-subspace distance is antitone with respect to subspace inclusion: if $V_1 \le V_2$,
then $d(x, V_2) \le d(x, V_1)$. -/
theorem pointSubspaceDist_anti {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {V₁ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (h : V₁ ≤ V₂) :
    pointSubspaceDist x V₂ ≤ pointSubspaceDist x V₁ := by
  exact Metric.infDist_le_infDist_of_subset h ⟨0, V₁.zero_mem⟩

/-- Pythagorean identity decomposing $\|x\|^2$ into the squared distance $d(x, V)^2$ and the
squared norm $\|\pi_V(x)\|^2$ of the orthogonal projection onto $V$. -/
theorem pointSubspaceDist_sq_add_norm_starProjection_sq {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    pointSubspaceDist x V ^ 2 + ‖(V.starProjection x : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
      ‖x‖ ^ 2 := by
  rw [pointSubspaceDist_eq_norm_sub_starProjection, sq, sq, sq]
  have horth : ⟪x - V.starProjection x, V.starProjection x⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero x (V.starProjection x)
      (Submodule.starProjection_apply_mem V x)
  have hadd : x - V.starProjection x + V.starProjection x = x := sub_add_cancel x _
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x - V.starProjection x)
    (V.starProjection x) horth
  simpa [hadd] using hpyth.symm

/-! ### $\ell_p$ Subspace Approximation Error and Subset Span -/

/-- The $\ell_p$ subspace approximation error
$\mathrm{err}_p(\mathcal{X}, V) = \sum_{i=1}^n d(x_i, V)^p$ of a dataset
$\mathcal{X} = (x_1, \dots, x_n) \in (\mathbb{R}^d)^n$ with respect to a linear subspace
$V \subseteq \mathbb{R}^d$. -/
noncomputable def errP {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ i : Fin n, pointSubspaceDist (X i) V ^ p

/-- Definitional unfolding of `errP`. -/
theorem errP_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    errP p X V = ∑ i : Fin n, pointSubspaceDist (X i) V ^ p := by rfl

/-- The $\ell_p$ subspace approximation error is non-negative. -/
@[simp]
theorem errP_nonneg {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : 0 ≤ errP p X V := by
  exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (pointSubspaceDist_nonneg (X i) V) p

/-- For $p \ge 0$, the $\ell_p$ subspace approximation error is antitone with respect to subspace
inclusion: if $V_1 \le V_2$, then $\mathrm{err}_p(\mathcal{X}, V_2) \le
\mathrm{err}_p(\mathcal{X}, V_1)$. -/
theorem errP_anti {n d : ℕ} {p : ℝ} (hp : 0 ≤ p) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {V₁ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (h : V₁ ≤ V₂) :
    errP p X V₂ ≤ errP p X V₁ := by
  exact Finset.sum_le_sum fun i _ ↦
    Real.rpow_le_rpow (pointSubspaceDist_nonneg (X i) V₂) (pointSubspaceDist_anti (X i) h) hp

/-- For $p > 0$, the $\ell_p$ subspace approximation error with respect to the full space $\top$
is zero. -/
@[simp, grind =]
theorem errP_top {n d : ℕ} {p : ℝ} (hp : 0 < p) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    errP p X ⊤ = 0 := by
  simp [errP_def, Real.zero_rpow hp.ne']

/-- The linear subspace $\mathrm{span}(S) \subseteq \mathbb{R}^d$ spanned by the data points
$\{x_i : i \in S\}$ indexed by a subset $S \subseteq \{0, \dots, n-1\}$. -/
noncomputable def subsetSpan {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (X '' (S : Set (Fin n)))

/-- Definitional unfolding of `subsetSpan`. -/
theorem subsetSpan_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) :
    subsetSpan X S = Submodule.span ℝ (X '' (S : Set (Fin n))) := by rfl

/-- The linear span of the empty index subset is the zero subspace $\bot$. -/
@[simp, grind =]
theorem subsetSpan_empty {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    subsetSpan X ∅ = ⊥ := by
  simp [subsetSpan_def]

/-- The linear span of a subset of data points is monotone with respect to subset inclusion. -/
theorem subsetSpan_mono {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂) : subsetSpan X S₁ ≤ subsetSpan X S₂ := by
  exact Submodule.span_mono (Set.image_mono h)

/-- Every data point $x_i$ with $i \in S$ belongs to the linear span $\mathrm{span}(S)$. -/
theorem mem_subsetSpan_of_mem {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) : X i ∈ subsetSpan X S := by
  exact Submodule.subset_span ⟨i, hi, rfl⟩

/-- The dimension of the linear span $\mathrm{span}(S)$ is at most the cardinality $|S|$. -/
theorem finrank_subsetSpan_le_card {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) : Module.finrank ℝ (subsetSpan X S) ≤ S.card := by
  rw [subsetSpan_def, ← Finset.coe_image]
  exact (finrank_span_finset_le_card (S.image X)).trans Finset.card_image_le

/-- The $\ell_p$ subset approximation error
$\mathrm{err}_p(\mathcal{X}, S) = \sum_{i=1}^n d(x_i, \mathrm{span}(S))^p$ of a dataset
$\mathcal{X}$ with respect to the linear span of the subset $S$. -/
noncomputable def subsetErrP {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) : ℝ :=
  errP p X (subsetSpan X S)

/-- Definitional unfolding of `subsetErrP`. -/
theorem subsetErrP_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) : subsetErrP p X S = errP p X (subsetSpan X S) := by rfl

/-- The $\ell_p$ subset approximation error is non-negative. -/
@[simp]
theorem subsetErrP_nonneg {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) : 0 ≤ subsetErrP p X S := by
  exact errP_nonneg p X (subsetSpan X S)

/-- For $p \ge 0$, the $\ell_p$ subset approximation error is antitone with respect to subset
inclusion: if $S_1 \subseteq S_2$, then $\mathrm{err}_p(\mathcal{X}, S_2) \le
\mathrm{err}_p(\mathcal{X}, S_1)$. -/
theorem subsetErrP_anti {n d : ℕ} {p : ℝ} (hp : 0 ≤ p) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂) : subsetErrP p X S₂ ≤ subsetErrP p X S₁ := by
  exact errP_anti hp X (subsetSpan_mono X h)

/-- The distance from any selected point $x_i$ ($i \in S$) to $\mathrm{span}(S)$ is zero. -/
@[simp]
theorem pointSubspaceDist_eq_zero_of_mem_subset {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    pointSubspaceDist (X i) (subsetSpan X S) = 0 :=
  pointSubspaceDist_of_mem (mem_subsetSpan_of_mem X hi)

/-- For every data point $x_i$, its $p$-th power distance $d(x_i, \mathrm{span}(S))^p$ is at most
the total subset error $\mathrm{err}_p(\mathcal{X}, S)$. -/
theorem pointSubspaceDist_rpow_le_subsetErrP {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n)) (i : Fin n) :
    pointSubspaceDist (X i) (subsetSpan X S) ^ p ≤ subsetErrP p X S := by
  exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (pointSubspaceDist_nonneg (X j) _) p)
    (Finset.mem_univ i)

/-! ### Optimal $k$-Dimensional Subspace Error -/

/-- The optimal $k$-dimensional $\ell_p$ subspace approximation error
$\inf_{\dim V \le k} \mathrm{err}_p(\mathcal{X}, V)$ over all linear subspaces
$V \subseteq \mathbb{R}^d$ of dimension at most $k$. -/
noncomputable def optSubspaceErrP {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) : ℝ :=
  sInf {errP p X V | (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (_ : Module.finrank ℝ V ≤ k)}

/-- Definitional unfolding of `optSubspaceErrP`. -/
theorem optSubspaceErrP_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    optSubspaceErrP p X k =
      sInf {errP p X V | (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (_ : Module.finrank ℝ V ≤ k)} := by rfl

/-- The optimal $k$-dimensional $\ell_p$ subspace approximation error is non-negative. -/
@[simp]
theorem optSubspaceErrP_nonneg {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) : 0 ≤ optSubspaceErrP p X k := by
  rw [optSubspaceErrP_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨V, _, rfl⟩
  exact errP_nonneg p X V

/-- The optimal $k$-dimensional $\ell_p$ subspace approximation error is at most the error of any
linear subspace $V$ of dimension at most $k$. -/
theorem optSubspaceErrP_le_of_finrank_le {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hV : Module.finrank ℝ V ≤ k) :
    optSubspaceErrP p X k ≤ errP p X V := by
  rw [optSubspaceErrP_def]
  refine csInf_le ⟨0, ?_⟩ ⟨V, hV, rfl⟩
  rintro _ ⟨W, _, rfl⟩
  exact errP_nonneg p X W

/-- The optimal $k$-dimensional $\ell_p$ subspace approximation error is at most the subset error
$\mathrm{err}_p(\mathcal{X}, S)$ of any subset $S$ of cardinality at most $k$. -/
theorem optSubspaceErrP_le_subsetErrP {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {k : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ k) :
    optSubspaceErrP p X k ≤ subsetErrP p X S := by
  exact optSubspaceErrP_le_of_finrank_le p X ((finrank_subsetSpan_le_card X S).trans hS)

private theorem exists_subspace_finrank_add_eq {d : ℕ} :
    ∀ (m : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      Module.finrank ℝ V + m ≤ d →
      ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
        V ≤ W ∧ Module.finrank ℝ W = Module.finrank ℝ V + m
  | 0, V, _ => ⟨V, le_rfl, rfl⟩
  | m + 1, V, hVm => by
    have hlt : Module.finrank ℝ V < d := by omega
    have hne_top : V ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hlt
      exact lt_irrefl d hlt
    have hex : ∃ x : EuclideanSpace ℝ (Fin d), x ∉ V := by
      by_contra h_all
      push Not at h_all
      exact hne_top (Submodule.eq_top_iff'.mpr h_all)
    rcases hex with ⟨x, hx⟩
    have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ V.zero_mem)
    have hinf : V ⊓ (ℝ ∙ x) = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hy
      rcases hy with ⟨hyV, c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exact False.elim (hx (by simpa [hc] using V.smul_mem c⁻¹ hyV))
    have hsup_rank : Module.finrank ℝ ↥(V ⊔ (ℝ ∙ x)) = Module.finrank ℝ V + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq V (ℝ ∙ x)
      rw [hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at h
      exact h
    have hVm' : Module.finrank ℝ ↥(V ⊔ (ℝ ∙ x)) + m ≤ d := by omega
    rcases exists_subspace_finrank_add_eq m (V ⊔ (ℝ ∙ x)) hVm' with ⟨W, hVW, hW⟩
    exact ⟨W, le_sup_left.trans hVW, by omega⟩

/-- Every linear subspace $V \subseteq \mathbb{R}^d$ of dimension at most $k \le d$ is contained
in a $k$-dimensional linear subspace $W \subseteq \mathbb{R}^d$. -/
theorem exists_subspace_finrank_eq_of_le {d k : ℕ} (hk : k ≤ d)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin d)), V ≤ W ∧ Module.finrank ℝ W = k := by
  have hm : Module.finrank ℝ V + (k - Module.finrank ℝ V) ≤ d := by omega
  rcases exists_subspace_finrank_add_eq (k - Module.finrank ℝ V) V hm with ⟨W, hVW, hW⟩
  exact ⟨W, hVW, by omega⟩

/-- For $p \ge 0$ and $k \le d$, the optimal $\ell_p$ subspace approximation error over subspaces
of dimension at most $k$ equals the infimum over subspaces of exact dimension $k$. -/
theorem optSubspaceErrP_eq_sInf_finrank_eq {n d k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : k ≤ d)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    optSubspaceErrP p X k =
      sInf {errP p X V | (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (_ : Module.finrank ℝ V = k)} := by
  rw [optSubspaceErrP_def]
  rcases exists_subspace_finrank_eq_of_le hk ⊥ (by simp) with ⟨W₀, -, hW₀⟩
  have hne_eq :
      {errP p X V | (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (_ : Module.finrank ℝ V = k)}.Nonempty := ⟨errP p X W₀, W₀, hW₀, rfl⟩
  have hbdd_le :
      BddBelow {errP p X V | (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (_ : Module.finrank ℝ V ≤ k)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨V, _, rfl⟩
    exact errP_nonneg p X V
  have hbdd_eq :
      BddBelow {errP p X V | (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (_ : Module.finrank ℝ V = k)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨V, _, rfl⟩
    exact errP_nonneg p X V
  refine le_antisymm ?_ ?_
  · refine csInf_le_csInf hbdd_le hne_eq ?_
    rintro _ ⟨V, rfl, rfl⟩
    exact ⟨V, le_rfl, rfl⟩
  · refine le_csInf ⟨errP p X ⊥, ⊥, by simp, rfl⟩ ?_
    rintro _ ⟨V, hV, rfl⟩
    rcases exists_subspace_finrank_eq_of_le hk V hV with ⟨W, hVW, hW⟩
    exact (csInf_le hbdd_eq ⟨W, hW, rfl⟩).trans (errP_anti hp X hVW)

/-! ### $\ell_p$ Subspace Approximation with Outliers -/

/-- The $\ell_p$ subspace approximation error restricted to an inlier index set $I \subseteq [n]$,
given by $\sum_{i \in I} d(x_i, V)^p$. -/
noncomputable def inlierErrP {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin n)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ i ∈ I, pointSubspaceDist (X i) V ^ p

/-- Definitional unfolding of `inlierErrP`. -/
theorem inlierErrP_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin n)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    inlierErrP p X I V = ∑ i ∈ I, pointSubspaceDist (X i) V ^ p := by rfl

/-- The inlier $\ell_p$ error over the full index set `Finset.univ` equals the total error
`errP p X V`. -/
@[simp, grind =]
theorem inlierErrP_univ {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    inlierErrP p X Finset.univ V = errP p X V := by rfl

/-- The inlier $\ell_p$ error over the empty index set is zero. -/
@[simp, grind =]
theorem inlierErrP_empty {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : inlierErrP p X ∅ V = 0 := by
  exact Finset.sum_empty

/-- The inlier $\ell_p$ subspace approximation error is non-negative. -/
@[simp]
theorem inlierErrP_nonneg {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin n)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    0 ≤ inlierErrP p X I V := by
  exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (pointSubspaceDist_nonneg (X i) V) p

/-- The inlier $\ell_p$ error is monotone with respect to the inlier index set $I$. -/
theorem inlierErrP_mono_set {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {I₁ I₂ : Finset (Fin n)} (h : I₁ ⊆ I₂) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    inlierErrP p X I₁ V ≤ inlierErrP p X I₂ V := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ ↦
    Real.rpow_nonneg (pointSubspaceDist_nonneg (X i) V) p

/-- The inlier $\ell_p$ error over any subset $I \subseteq [n]$ is at most the total $\ell_p$
error $\mathrm{err}_p(\mathcal{X}, V)$. -/
theorem inlierErrP_le_errP {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin n)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    inlierErrP p X I V ≤ errP p X V := by
  exact inlierErrP_mono_set p X (Finset.subset_univ I) V

/-- For $p \ge 0$, the inlier $\ell_p$ error is antitone with respect to subspace inclusion. -/
theorem inlierErrP_anti {n d : ℕ} {p : ℝ} (hp : 0 ≤ p) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin n)) {V₁ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (h : V₁ ≤ V₂) :
    inlierErrP p X I V₂ ≤ inlierErrP p X I V₁ := by
  exact Finset.sum_le_sum fun i _ ↦
    Real.rpow_le_rpow (pointSubspaceDist_nonneg (X i) V₂) (pointSubspaceDist_anti (X i) h) hp

/-- The inlier $\ell_p$ subset approximation error
$\sum_{i \in I} d(x_i, \mathrm{span}(S))^p$ restricted to inlier indices $I$ with respect to the
linear span of $S$. -/
noncomputable def inlierSubsetErrP {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (I S : Finset (Fin n)) : ℝ :=
  inlierErrP p X I (subsetSpan X S)

/-- Definitional unfolding of `inlierSubsetErrP`. -/
theorem inlierSubsetErrP_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (I S : Finset (Fin n)) : inlierSubsetErrP p X I S = inlierErrP p X I (subsetSpan X S) := by rfl

/-- The inlier $\ell_p$ subset error over `Finset.univ` equals the total subset error
`subsetErrP p X S`. -/
@[simp, grind =]
theorem inlierSubsetErrP_univ {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) : inlierSubsetErrP p X Finset.univ S = subsetErrP p X S := by rfl

/-- The inlier $\ell_p$ subset error is non-negative. -/
@[simp]
theorem inlierSubsetErrP_nonneg {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (I S : Finset (Fin n)) : 0 ≤ inlierSubsetErrP p X I S := by
  exact inlierErrP_nonneg p X I (subsetSpan X S)

/-- The inlier $\ell_p$ subset error over any inlier set $I$ is at most the total subset error
`subsetErrP p X S`. -/
theorem inlierSubsetErrP_le_subsetErrP {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I S : Finset (Fin n)) :
    inlierSubsetErrP p X I S ≤ subsetErrP p X S := by
  exact inlierErrP_le_errP p X I (subsetSpan X S)

/-- For $p \ge 0$, the inlier $\ell_p$ subset error is antitone with respect to the spanning
subset $S$. -/
theorem inlierSubsetErrP_anti {n d : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂) :
    inlierSubsetErrP p X I S₂ ≤ inlierSubsetErrP p X I S₁ := by
  exact inlierErrP_anti hp X I (subsetSpan_mono X h)

/-- The index set $N_\beta(V) \subseteq [n]$ of the $m_{\mathrm{in}} = (1 - \beta)n$ data points
nearest to a linear subspace $V$, chosen as a subset $J \subseteq [n]$ of cardinality
$m_{\mathrm{in}}$ minimizing $\sum_{j \in J} d(x_j, V)^p$ when $m_{\mathrm{in}} \le n$ (and
`Finset.univ` if $n < m_{\mathrm{in}}$). -/
noncomputable def nearestInlierSet {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (m_in : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Finset (Fin n) :=
  if h : m_in ≤ n then
    (Finset.exists_min_image (Finset.univ.powersetCard m_in) (fun J ↦ inlierErrP p X J V)
      (Finset.powersetCard_nonempty.mpr (by simpa using h))).choose
  else
    Finset.univ

/-- Definitional unfolding of `nearestInlierSet`. -/
theorem nearestInlierSet_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (m_in : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    nearestInlierSet p X m_in V =
      if h : m_in ≤ n then
        (Finset.exists_min_image (Finset.univ.powersetCard m_in) (fun J ↦ inlierErrP p X J V)
          (Finset.powersetCard_nonempty.mpr (by simpa using h))).choose
      else
        Finset.univ := by rfl

/-- When $m_{\mathrm{in}} \le n$, the nearest inlier index set $N_\beta(V)$ has cardinality
$m_{\mathrm{in}}$. -/
@[simp, grind =]
theorem card_nearestInlierSet {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {m_in : ℕ} (hm : m_in ≤ n) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (nearestInlierSet p X m_in V).card = m_in := by
  rw [nearestInlierSet_def, dite_eq_left_of_eq_true (eq_true hm)]
  have hmem := (Finset.exists_min_image (Finset.univ.powersetCard m_in)
    (fun J ↦ inlierErrP p X J V)
    (Finset.powersetCard_nonempty.mpr (by simpa using hm))).choose_spec.1
  exact (Finset.mem_powersetCard.mp hmem).2

/-- The $\ell_p$ error over `nearestInlierSet p X m_in V` is at most the $\ell_p$ error over any
other subset $I \subseteq [n]$ of cardinality $m_{\mathrm{in}}$. -/
theorem inlierErrP_nearestInlierSet_le {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {m_in : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {I : Finset (Fin n)} (hI : I.card = m_in) :
    inlierErrP p X (nearestInlierSet p X m_in V) V ≤ inlierErrP p X I V := by
  have hm : m_in ≤ n := by
    rw [← hI]
    exact (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
  rw [nearestInlierSet_def, dite_eq_left_of_eq_true (eq_true hm)]
  have hspec := (Finset.exists_min_image (Finset.univ.powersetCard m_in)
    (fun J ↦ inlierErrP p X J V)
    (Finset.powersetCard_nonempty.mpr (by simpa using hm))).choose_spec.2
  exact hspec I (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩)

/-- The outlier-trimmed $\ell_p$ subset approximation error
$\sum_{j \in N_\beta(\mathrm{span}(S))} d(x_j, \mathrm{span}(S))^p$ over the $m_{\mathrm{in}}$
data points nearest to $\mathrm{span}(S)$. -/
noncomputable def outlierTrimmedSubsetErrP {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (m_in : ℕ) (S : Finset (Fin n)) : ℝ :=
  inlierSubsetErrP p X (nearestInlierSet p X m_in (subsetSpan X S)) S

/-- Definitional unfolding of `outlierTrimmedSubsetErrP`. -/
theorem outlierTrimmedSubsetErrP_def {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (m_in : ℕ) (S : Finset (Fin n)) :
    outlierTrimmedSubsetErrP p X m_in S =
      inlierSubsetErrP p X (nearestInlierSet p X m_in (subsetSpan X S)) S := by rfl

/-- The outlier-trimmed $\ell_p$ subset approximation error is non-negative. -/
@[simp]
theorem outlierTrimmedSubsetErrP_nonneg {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (m_in : ℕ) (S : Finset (Fin n)) :
    0 ≤ outlierTrimmedSubsetErrP p X m_in S := by
  exact inlierSubsetErrP_nonneg p X _ S

/-- The outlier-trimmed $\ell_p$ subset error is at most the inlier subset error over any subset
$I \subseteq [n]$ of cardinality $m_{\mathrm{in}}$. -/
theorem outlierTrimmedSubsetErrP_le_inlierSubsetErrP {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {m_in : ℕ} (S : Finset (Fin n))
    {I : Finset (Fin n)} (hI : I.card = m_in) :
    outlierTrimmedSubsetErrP p X m_in S ≤ inlierSubsetErrP p X I S := by
  exact inlierErrP_nearestInlierSet_le p X (subsetSpan X S) hI

/-- The outlier-trimmed $\ell_p$ subset error is at most the total subset error
`subsetErrP p X S`. -/
theorem outlierTrimmedSubsetErrP_le_subsetErrP {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (m_in : ℕ) (S : Finset (Fin n)) :
    outlierTrimmedSubsetErrP p X m_in S ≤ subsetErrP p X S := by
  exact inlierSubsetErrP_le_subsetErrP p X _ S

/-! ### Simplex Volume and $\alpha$-Approximate Volume Sampling -/

/-- The $|S|$-dimensional parallelotope volume $\sqrt{\det G(S)}$ spanned by the data points
indexed by $S$, using the canonical Gram matrix `Matrix.gram ℝ (fun i : S ↦ X i.1)`. -/
noncomputable def parallelotopeVol {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) : ℝ :=
  Real.sqrt (Matrix.gram ℝ (fun i : S ↦ X i.1)).det

/-- Definitional unfolding of `parallelotopeVol`. -/
theorem parallelotopeVol_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) :
    parallelotopeVol X S = Real.sqrt (Matrix.gram ℝ (fun i : S ↦ X i.1)).det := by rfl

/-- The parallelotope volume is non-negative. -/
@[simp]
theorem parallelotopeVol_nonneg {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) : 0 ≤ parallelotopeVol X S := by
  exact Real.sqrt_nonneg _

/-- The parallelotope volume of the empty point subset is $1$. -/
@[simp, grind =]
theorem parallelotopeVol_empty {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    parallelotopeVol X ∅ = 1 := by
  simp [parallelotopeVol_def]

/-- The volume $\mathrm{vol}(\Delta_S) = \frac{1}{|S|!} \sqrt{\det G(S)}$ of the simplex
$\Delta_S$ formed by the origin and the data points indexed by $S$. -/
noncomputable def simplexVol {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) : ℝ :=
  parallelotopeVol X S / (S.card.factorial : ℝ)

/-- Definitional unfolding of `simplexVol`. -/
theorem simplexVol_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) : simplexVol X S = parallelotopeVol X S / (S.card.factorial : ℝ) := by
  rfl

/-- The simplex volume $\mathrm{vol}(\Delta_S)$ is non-negative. -/
@[simp]
theorem simplexVol_nonneg {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) : 0 ≤ simplexVol X S := by
  exact div_nonneg (parallelotopeVol_nonneg X S) (Nat.cast_nonneg _)

/-- The simplex volume of the empty point subset is $1$. -/
@[simp, grind =]
theorem simplexVol_empty {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    simplexVol X ∅ = 1 := by
  simp [simplexVol_def]

/-- The parallelotope volume equals $|S|!$ times the simplex volume $\mathrm{vol}(\Delta_S)$. -/
theorem parallelotopeVol_eq_factorial_mul_simplexVol {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n)) :
    parallelotopeVol X S = (S.card.factorial : ℝ) * simplexVol X S := by
  rw [simplexVol_def, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero S.card)

/-- The normalization denominator $\sum_{|T| = k} \mathrm{vol}(\Delta_T)^p$ for $k$-subset
$\ell_p$ volume sampling. -/
noncomputable def volumeSamplingDenom {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  ∑ T ∈ Finset.univ.powersetCard k, simplexVol X T ^ p

/-- Definitional unfolding of `volumeSamplingDenom`. -/
theorem volumeSamplingDenom_def {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    volumeSamplingDenom p X k = ∑ T ∈ Finset.univ.powersetCard k, simplexVol X T ^ p := by rfl

/-- The volume sampling denominator $\sum_{|T| = k} \mathrm{vol}(\Delta_T)^p$ is non-negative. -/
@[simp]
theorem volumeSamplingDenom_nonneg {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) : 0 ≤ volumeSamplingDenom p X k := by
  exact Finset.sum_nonneg fun T _ ↦ Real.rpow_nonneg (simplexVol_nonneg X T) p

/-- The exact $k$-subset $\ell_p$ volume sampling probability distribution
$\mathrm{Pr}(S) = \mathrm{vol}(\Delta_S)^p / \sum_{|T| = k} \mathrm{vol}(\Delta_T)^p$
for $|S| = k$, and $0$ otherwise. -/
noncomputable def exactVolumeSamplingProb {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) (S : Finset (Fin n)) : ℝ :=
  if S ∈ Finset.univ.powersetCard k then
    simplexVol X S ^ p / volumeSamplingDenom p X k
  else
    0

/-- Definitional unfolding of `exactVolumeSamplingProb`. -/
theorem exactVolumeSamplingProb_def {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) (S : Finset (Fin n)) :
    exactVolumeSamplingProb p X k S =
      if S ∈ Finset.univ.powersetCard k then
        simplexVol X S ^ p / volumeSamplingDenom p X k
      else
        0 := by rfl

/-- The exact volume sampling probability is non-negative. -/
@[simp]
theorem exactVolumeSamplingProb_nonneg {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) (S : Finset (Fin n)) :
    0 ≤ exactVolumeSamplingProb p X k S := by
  rw [exactVolumeSamplingProb_def]
  split_ifs
  · exact div_nonneg (Real.rpow_nonneg (simplexVol_nonneg X S) p)
      (volumeSamplingDenom_nonneg p X k)
  · exact le_rfl

/-- Exact volume sampling assigns probability zero to subsets not of cardinality $k$. -/
@[simp]
theorem exactVolumeSamplingProb_of_notMem {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) {S : Finset (Fin n)}
    (hS : S ∉ Finset.univ.powersetCard k) :
    exactVolumeSamplingProb p X k S = 0 := by
  simp [exactVolumeSamplingProb_def, hS]

/-- When the volume sampling denominator is strictly positive, the exact volume sampling
probabilities over $k$-subsets sum to $1$. -/
theorem sum_exactVolumeSamplingProb {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hdenom : 0 < volumeSamplingDenom p X k) :
    ∑ S ∈ Finset.univ.powersetCard k, exactVolumeSamplingProb p X k S = 1 := by
  calc
    ∑ S ∈ Finset.univ.powersetCard k, exactVolumeSamplingProb p X k S
      = ∑ S ∈ Finset.univ.powersetCard k, (simplexVol X S ^ p / volumeSamplingDenom p X k) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        simp [exactVolumeSamplingProb_def, hS]
    _ = (∑ S ∈ Finset.univ.powersetCard k, simplexVol X S ^ p) / volumeSamplingDenom p X k := by
        rw [← Finset.sum_div]
    _ = 1 := div_self hdenom.ne'

/-- Predicate stating that $\mu$ is a probability distribution on subsets of $[n]$ supported on
$k$-element subsets. -/
def IsKSubsetProbDist (n k : ℕ) (μ : Finset (Fin n) → ℝ) : Prop :=
  ProbabilityTheory.IsProbDist μ ∧ ∀ S, S ∉ Finset.univ.powersetCard k → μ S = 0

/-- Definitional unfolding of `IsKSubsetProbDist`. -/
theorem isKSubsetProbDist_def (n k : ℕ) (μ : Finset (Fin n) → ℝ) :
    IsKSubsetProbDist n k μ =
      (ProbabilityTheory.IsProbDist μ ∧
        ∀ S, S ∉ Finset.univ.powersetCard k → μ S = 0) := by rfl

/-- Logical equivalence characterizing `IsKSubsetProbDist`. -/
@[simp, grind =]
theorem isKSubsetProbDist_iff (n k : ℕ) (μ : Finset (Fin n) → ℝ) :
    IsKSubsetProbDist n k μ ↔
      (∀ S, 0 ≤ μ S) ∧
        (∀ S, S ∉ Finset.univ.powersetCard k → μ S = 0) ∧
        ∑ S ∈ Finset.univ.powersetCard k, μ S = 1 := by
  rw [isKSubsetProbDist_def, ProbabilityTheory.isProbDist_iff]
  constructor
  · rintro ⟨⟨h0, hsum⟩, hsupp⟩
    refine ⟨h0, hsupp, ?_⟩
    rw [Finset.sum_subset (Finset.subset_univ (Finset.univ.powersetCard k))]
    exacts [hsum, fun _ _ hS ↦ hsupp _ hS]
  · rintro ⟨h0, hsupp, hsum⟩
    refine ⟨⟨h0, ?_⟩, hsupp⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.powersetCard k))]
    exacts [hsum, fun _ _ hS ↦ hsupp _ hS]

/-- Canonical `ProbabilityTheory.IsProbDist` witness extracted from `IsKSubsetProbDist`. -/
theorem IsKSubsetProbDist.isProbDist {n k : ℕ} {μ : Finset (Fin n) → ℝ}
    (hμ : IsKSubsetProbDist n k μ) : ProbabilityTheory.IsProbDist μ := hμ.1

/-- Non-negativity of a $k$-subset probability distribution. -/
theorem IsKSubsetProbDist.nonneg {n k : ℕ} {μ : Finset (Fin n) → ℝ}
    (hμ : IsKSubsetProbDist n k μ) (S : Finset (Fin n)) : 0 ≤ μ S := hμ.1.nonneg S

/-- Support condition of a $k$-subset probability distribution outside `powersetCard k`. -/
theorem IsKSubsetProbDist.eq_zero_of_notMem {n k : ℕ} {μ : Finset (Fin n) → ℝ}
    (hμ : IsKSubsetProbDist n k μ) {S : Finset (Fin n)}
    (hS : S ∉ Finset.univ.powersetCard k) : μ S = 0 := hμ.2 S hS

/-- Normalization of a $k$-subset probability distribution over `powersetCard k`. -/
theorem IsKSubsetProbDist.sum_powersetCard {n k : ℕ} {μ : Finset (Fin n) → ℝ}
    (hμ : IsKSubsetProbDist n k μ) : ∑ S ∈ Finset.univ.powersetCard k, μ S = 1 :=
  (isKSubsetProbDist_iff n k μ).mp hμ |>.2.2

/-- A $k$-subset probability distribution sums to $1$ over all subsets of $[n]$. -/
theorem IsKSubsetProbDist.sum_univ {n k : ℕ} {μ : Finset (Fin n) → ℝ}
    (hμ : IsKSubsetProbDist n k μ) : ∑ S : Finset (Fin n), μ S = 1 := hμ.1.sum_eq_one

/-- A probability distribution $\mu$ on subsets of $[n]$ is an $\alpha$-approximate $k$-subset
$\ell_p$ volume sampling distribution if $\mu$ is a probability distribution supported on
$k$-element subsets of $[n]$ and satisfies
$\mu(S) \le \frac{\alpha \cdot \mathrm{vol}(\Delta_S)^p}{\sum_{|T| = k} \mathrm{vol}(\Delta_T)^p}$
for every $k$-element subset $S$. -/
def IsAlphaApproxVolumeSampling {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (α : ℝ) (μ : Finset (Fin n) → ℝ) : Prop :=
  IsKSubsetProbDist n k μ ∧
    ∀ S ∈ Finset.univ.powersetCard k,
      μ S ≤ (α * simplexVol X S ^ p) / volumeSamplingDenom p X k

/-- Definitional unfolding of `IsAlphaApproxVolumeSampling`. -/
theorem isAlphaApproxVolumeSampling_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (α : ℝ) (μ : Finset (Fin n) → ℝ) :
    IsAlphaApproxVolumeSampling p X k α μ =
      (IsKSubsetProbDist n k μ ∧
        ∀ S ∈ Finset.univ.powersetCard k,
          μ S ≤ (α * simplexVol X S ^ p) / volumeSamplingDenom p X k) := by rfl

/-- Logical equivalence characterizing `IsAlphaApproxVolumeSampling`. -/
@[simp, grind =]
theorem isAlphaApproxVolumeSampling_iff {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (α : ℝ) (μ : Finset (Fin n) → ℝ) :
    IsAlphaApproxVolumeSampling p X k α μ ↔
      (∀ S, 0 ≤ μ S) ∧ (∀ S, S ∉ Finset.univ.powersetCard k → μ S = 0) ∧
        (∑ S ∈ Finset.univ.powersetCard k, μ S = 1) ∧
        ∀ S ∈ Finset.univ.powersetCard k,
          μ S ≤ (α * simplexVol X S ^ p) / volumeSamplingDenom p X k := by
  rw [isAlphaApproxVolumeSampling_def, isKSubsetProbDist_iff]; tauto

/-- Every $\alpha$-approximate volume sampling distribution is a $k$-subset probability
distribution. -/
theorem IsAlphaApproxVolumeSampling.isKSubsetProbDist {n d : ℕ} {p : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {k : ℕ} {α : ℝ} {μ : Finset (Fin n) → ℝ}
    (h : IsAlphaApproxVolumeSampling p X k α μ) : IsKSubsetProbDist n k μ := h.1

/-- Every $\alpha$-approximate volume sampling distribution satisfies
`ProbabilityTheory.IsProbDist`. -/
theorem IsAlphaApproxVolumeSampling.isProbDist {n d : ℕ} {p : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {k : ℕ} {α : ℝ} {μ : Finset (Fin n) → ℝ}
    (h : IsAlphaApproxVolumeSampling p X k α μ) : ProbabilityTheory.IsProbDist μ :=
  h.isKSubsetProbDist.isProbDist

/-- Non-negativity of an $\alpha$-approximate volume sampling distribution. -/
theorem IsAlphaApproxVolumeSampling.nonneg {n d : ℕ} {p : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {k : ℕ} {α : ℝ} {μ : Finset (Fin n) → ℝ}
    (h : IsAlphaApproxVolumeSampling p X k α μ) (S : Finset (Fin n)) : 0 ≤ μ S :=
  h.isKSubsetProbDist.nonneg S

/-- Support condition of an $\alpha$-approximate volume sampling distribution outside
`powersetCard k`. -/
theorem IsAlphaApproxVolumeSampling.eq_zero_of_notMem {n d : ℕ} {p : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {k : ℕ} {α : ℝ} {μ : Finset (Fin n) → ℝ}
    (h : IsAlphaApproxVolumeSampling p X k α μ) {S : Finset (Fin n)}
    (hS : S ∉ Finset.univ.powersetCard k) : μ S = 0 :=
  h.isKSubsetProbDist.eq_zero_of_notMem hS

/-- Normalization of an $\alpha$-approximate volume sampling distribution over `powersetCard k`. -/
theorem IsAlphaApproxVolumeSampling.sum_powersetCard {n d : ℕ} {p : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {k : ℕ} {α : ℝ} {μ : Finset (Fin n) → ℝ}
    (h : IsAlphaApproxVolumeSampling p X k α μ) :
    ∑ S ∈ Finset.univ.powersetCard k, μ S = 1 :=
  h.isKSubsetProbDist.sum_powersetCard

/-- Upper bound $\mu(S) \le (\alpha \cdot \mathrm{vol}(\Delta_S)^p) / \sum_{|T| = k}
\mathrm{vol}(\Delta_T)^p$ for an $\alpha$-approximate volume sampling distribution. -/
theorem IsAlphaApproxVolumeSampling.le_div {n d : ℕ} {p : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {k : ℕ} {α : ℝ} {μ : Finset (Fin n) → ℝ}
    (h : IsAlphaApproxVolumeSampling p X k α μ) {S : Finset (Fin n)}
    (hS : S ∈ Finset.univ.powersetCard k) :
    μ S ≤ (α * simplexVol X S ^ p) / volumeSamplingDenom p X k := h.2 S hS

/-- Every $\alpha$-approximate volume sampling distribution sums to $1$ over all subsets of
$[n]$. -/
theorem IsAlphaApproxVolumeSampling.sum_univ {n d : ℕ} {p : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {k : ℕ} {α : ℝ} {μ : Finset (Fin n) → ℝ}
    (h : IsAlphaApproxVolumeSampling p X k α μ) : ∑ S : Finset (Fin n), μ S = 1 :=
  h.isKSubsetProbDist.sum_univ

/-- The existence of an $\alpha$-approximate volume sampling distribution forces the volume
sampling denominator $\sum_{|T| = k} \mathrm{vol}(\Delta_T)^p$ to be strictly positive. -/
theorem IsAlphaApproxVolumeSampling.volumeSamplingDenom_pos {n d : ℕ} {p : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {k : ℕ} {α : ℝ} {μ : Finset (Fin n) → ℝ}
    (h : IsAlphaApproxVolumeSampling p X k α μ) : 0 < volumeSamplingDenom p X k := by
  refine lt_of_le_of_ne (volumeSamplingDenom_nonneg p X k) fun hzero ↦ ?_
  have hsum : ∑ S ∈ Finset.univ.powersetCard k, μ S = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ le_antisymm ?_ (h.nonneg S)
    have hle := h.le_div hS
    rwa [← hzero, div_zero] at hle
  linarith [h.sum_powersetCard]

/-- Cleared-denominator bound $\mu(S) \sum_{|T| = k} \mathrm{vol}(\Delta_T)^p \le
\alpha \cdot \mathrm{vol}(\Delta_S)^p$ for an $\alpha$-approximate volume sampling distribution. -/
theorem IsAlphaApproxVolumeSampling.mul_volumeSamplingDenom_le {n d : ℕ} {p : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {k : ℕ} {α : ℝ} {μ : Finset (Fin n) → ℝ}
    (h : IsAlphaApproxVolumeSampling p X k α μ) :
    ∀ S ∈ Finset.univ.powersetCard k,
      μ S * volumeSamplingDenom p X k ≤ α * simplexVol X S ^ p :=
  fun _ hS ↦ (le_div_iff₀ h.volumeSamplingDenom_pos).mp (h.le_div hS)

/-- Any $\alpha$-approximate volume sampling distribution satisfies $1 \le \alpha$. -/
theorem IsAlphaApproxVolumeSampling.one_le_alpha {n d : ℕ} {p : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {k : ℕ} {α : ℝ} {μ : Finset (Fin n) → ℝ}
    (h : IsAlphaApproxVolumeSampling p X k α μ) : 1 ≤ α := by
  have hd : 0 < volumeSamplingDenom p X k := h.volumeSamplingDenom_pos
  have hsum :
      (∑ S ∈ Finset.univ.powersetCard k, μ S) * volumeSamplingDenom p X k ≤
        α * ∑ S ∈ Finset.univ.powersetCard k, simplexVol X S ^ p := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun S hS ↦ h.mul_volumeSamplingDenom_le S hS
  rw [h.sum_powersetCard, one_mul, ← volumeSamplingDenom_def] at hsum
  exact le_of_mul_le_mul_right (by simpa using hsum) hd

/-- Monotonicity of $\alpha$-approximate volume sampling in the approximation factor $\alpha$. -/
theorem IsAlphaApproxVolumeSampling.mono_alpha {n d : ℕ} {p : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {k : ℕ} {α α' : ℝ} {μ : Finset (Fin n) → ℝ}
    (h : IsAlphaApproxVolumeSampling p X k α μ) (hα : α ≤ α') :
    IsAlphaApproxVolumeSampling p X k α' μ := by
  refine ⟨h.1, fun S hS ↦ (h.2 S hS).trans ?_⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hα (Real.rpow_nonneg (simplexVol_nonneg X S) p))
    (volumeSamplingDenom_nonneg p X k)

/-- When the volume sampling denominator is strictly positive, exact volume sampling is a
$1$-approximate volume sampling distribution. -/
theorem isAlphaApproxVolumeSampling_exactVolumeSamplingProb {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hdenom : 0 < volumeSamplingDenom p X k) :
    IsAlphaApproxVolumeSampling p X k 1 (exactVolumeSamplingProb p X k) := by
  rw [isAlphaApproxVolumeSampling_iff]
  refine ⟨exactVolumeSamplingProb_nonneg p X k,
    fun S hS ↦ exactVolumeSamplingProb_of_notMem p X k hS,
    sum_exactVolumeSamplingProb p X k hdenom, fun S hS ↦ ?_⟩
  simp [exactVolumeSamplingProb_def, hS]

end Papers.arxiv_2103_11107
