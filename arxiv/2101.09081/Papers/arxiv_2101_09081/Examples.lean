module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekini Shehu, Olaniyi S. Iyiola, Xiao-Huan
   Li, Qiao-Li Dong, "Convergence Analysis of Projection Method for Variational Inequalities",
   arXiv:2101.09081 (v1), https://arxiv.org/abs/2101.09081, DOI:
   https://doi.org/10.1007/s40314-019-0955-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2101_09081.Convergence
public import Papers.arxiv_2101_09081.Rate

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Numerical Benchmark Operators and Infinite-Dimensional Hilbert Examples

This module formalizes Section 6 (`\label{Sec:Numerics}`) of Yekini Shehu, Olaniyi S. Iyiola,
Xiao-Huan Li, and Qiao-Li Dong, *Convergence Analysis of Projection Method for Variational
Inequalities* (`arXiv:2101.09081v1`), together with concrete infinite-dimensional Hilbert space
realizations on $\ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`) instantiating the weak
convergence and $O(1/n)$ convergence-rate theorems over a proper closed affine hyperplane.

## Main declarations

- **Anti-diagonal skew-symmetric linear operator on `EuclideanSpace ℝ (Fin m)`**:
  `Papers.«arxiv-2101.09081».antiDiagSkewEntry`, `Papers.«arxiv-2101.09081».antiDiagSkewEntry_def`,
  `Papers.«arxiv-2101.09081».antiDiagSkewEntry_apply`,
  `Papers.«arxiv-2101.09081».antiDiagSkewEntry_swap`, `Papers.«arxiv-2101.09081».antiDiagSkewOp`,
  `Papers.«arxiv-2101.09081».antiDiagSkewOp_def`, `Papers.«arxiv-2101.09081».antiDiagSkewOp_apply`,
  `Papers.«arxiv-2101.09081».inner_antiDiagSkewOp_self_eq_zero`,
  `Papers.«arxiv-2101.09081».isMonotoneOperatorOn_antiDiagSkewOp`,
  `Papers.«arxiv-2101.09081».norm_antiDiagSkewOp_le`,
  `Papers.«arxiv-2101.09081».norm_antiDiagSkewOp_eq_of_even`,
  `Papers.«arxiv-2101.09081».isLipschitzOperatorOn_one_antiDiagSkewOp`,
  `Papers.«arxiv-2101.09081».isUniformContinuousOnBounded_antiDiagSkewOp`,
  `Papers.«arxiv-2101.09081».zero_mem_viSolSet_antiDiagSkewOp`,
  `Papers.«arxiv-2101.09081».viSolSet_antiDiagSkewOp_eq_singleton_zero`,
  `Papers.«arxiv-2101.09081».tendsto_rawAlgSeq_antiDiagSkewOp_zero`,
  `Papers.«arxiv-2101.09081».inf_norm_rawAlgSeq_antiDiagSkewOp_le`.
- **Harker–Pang positive-definite plus skew-symmetric operator and polyhedral constraints**:
  `Papers.«arxiv-2101.09081».harkerPangMatrix`, `Papers.«arxiv-2101.09081».harkerPangMatrix_def`,
  `Papers.«arxiv-2101.09081».harkerPangMatrix_apply`, `Papers.«arxiv-2101.09081».harkerPangOp`,
  `Papers.«arxiv-2101.09081».harkerPangOp_def`, `Papers.«arxiv-2101.09081».harkerPangOp_apply`,
  `Papers.«arxiv-2101.09081».linearIneqSet`, `Papers.«arxiv-2101.09081».linearIneqSet_def`,
  `Papers.«arxiv-2101.09081».mem_linearIneqSet_iff`,
  `Papers.«arxiv-2101.09081».zero_mem_linearIneqSet`,
  `Papers.«arxiv-2101.09081».isClosed_linearIneqSet`,
  `Papers.«arxiv-2101.09081».convex_linearIneqSet`,
  `Papers.«arxiv-2101.09081».sum_mul_sq_le_inner_harkerPangOp`,
  `Papers.«arxiv-2101.09081».isMonotoneOperatorOn_harkerPangOp`,
  `Papers.«arxiv-2101.09081».continuous_harkerPangOp`,
  `Papers.«arxiv-2101.09081».isUniformContinuousOnBounded_harkerPangOp`,
  `Papers.«arxiv-2101.09081».viSolSet_harkerPangOp_eq_singleton_zero`,
  `Papers.«arxiv-2101.09081».tendsto_rawAlgSeq_harkerPangOp_zero`.
- **Infinite-dimensional Hilbert space realizations on `lp (fun _ : ℕ ↦ ℝ) 2`**:
  `Papers.«arxiv-2101.09081».not_finiteDimensional_lp_two`,
  `Papers.«arxiv-2101.09081».coordZeroOneAffine`,
  `Papers.«arxiv-2101.09081».coordZeroOneAffine_def`,
  `Papers.«arxiv-2101.09081».mem_coordZeroOneAffine_iff`,
  `Papers.«arxiv-2101.09081».isClosed_coordZeroOneAffine`,
  `Papers.«arxiv-2101.09081».coordZeroOneAffine_ne_top`, `Papers.«arxiv-2101.09081».cubicRegOp`,
  `Papers.«arxiv-2101.09081».cubicRegOp_def`, `Papers.«arxiv-2101.09081».cubicRegOp_apply`,
  `Papers.«arxiv-2101.09081».isMonotoneOperatorOn_cubicRegOp`,
  `Papers.«arxiv-2101.09081».isUniformContinuousOnBounded_cubicRegOp`,
  `Papers.«arxiv-2101.09081».not_isLipschitzOperatorOn_coordZeroOneAffine_cubicRegOp`,
  `Papers.«arxiv-2101.09081».viSolSet_coordZeroOneAffine_cubicRegOp`,
  `Papers.«arxiv-2101.09081».tendsto_toWeakSpace_algSeq_coordZeroOneAffine_cubicRegOp`,
  `Papers.«arxiv-2101.09081».rationalCoordPseudoOp`,
  `Papers.«arxiv-2101.09081».rationalCoordPseudoOp_def`,
  `Papers.«arxiv-2101.09081».rationalCoordPseudoOp_apply`,
  `Papers.«arxiv-2101.09081».isPseudoMonotoneOperatorOn_rationalCoordPseudoOp`,
  `Papers.«arxiv-2101.09081».not_isMonotoneOperatorOn_coordZeroOneAffine_rationalCoordPseudoOp`,
  `Papers.«arxiv-2101.09081».uniformContinuous_rationalCoordPseudoOp`,
  `Papers.«arxiv-2101.09081».isSeqWeaklyContinuous_rationalCoordPseudoOp`,
  `Papers.«arxiv-2101.09081».single_zero_mem_viSolSet_coordZeroOneAffine_rationalCoordPseudoOp`,
  `Papers.«arxiv-2101.09081».tendsto_toWeakSpace_algSeq_coordZeroOneAffine_rationalCoordPseudoOp`.

## Source correspondence

Anchored to `YN_Weak-PseudoVI_012018__1_.tex` (`arXiv:2101.09081v1`,
Section 6 `\label{Sec:Numerics}`):

- Example 6.1 (lines 849–865, anti-diagonal skew-symmetric matrix operator on $\mathbb{R}^m$):
  `Papers.«arxiv-2101.09081».antiDiagSkewEntry`, `Papers.«arxiv-2101.09081».antiDiagSkewOp`,
  `Papers.«arxiv-2101.09081».isMonotoneOperatorOn_antiDiagSkewOp`,
  `Papers.«arxiv-2101.09081».norm_antiDiagSkewOp_eq_of_even`,
  `Papers.«arxiv-2101.09081».viSolSet_antiDiagSkewOp_eq_singleton_zero`,
  `Papers.«arxiv-2101.09081».tendsto_rawAlgSeq_antiDiagSkewOp_zero`,
  `Papers.«arxiv-2101.09081».inf_norm_rawAlgSeq_antiDiagSkewOp_le`.
- Example 6.2 (`\label{her2}`, lines 880–900, Harker–Pang operator $M = B B^T + S + D$ and linear
  inequality constraints $G x \le b$): `Papers.«arxiv-2101.09081».harkerPangMatrix`,
  `Papers.«arxiv-2101.09081».harkerPangOp`, `Papers.«arxiv-2101.09081».linearIneqSet`,
  `Papers.«arxiv-2101.09081».isMonotoneOperatorOn_harkerPangOp`,
  `Papers.«arxiv-2101.09081».viSolSet_harkerPangOp_eq_singleton_zero`,
  `Papers.«arxiv-2101.09081».tendsto_rawAlgSeq_harkerPangOp_zero`.
- Infinite-dimensional realizations of Sections 4, 5, and 8 on $\ell^2(\mathbb{N}, \mathbb{R})$:
  `Papers.«arxiv-2101.09081».not_finiteDimensional_lp_two`,
  `Papers.«arxiv-2101.09081».coordZeroOneAffine`, `Papers.«arxiv-2101.09081».cubicRegOp`,
  `Papers.«arxiv-2101.09081».tendsto_toWeakSpace_algSeq_coordZeroOneAffine_cubicRegOp`,
  `Papers.«arxiv-2101.09081».rationalCoordPseudoOp`,
  `Papers.«arxiv-2101.09081».tendsto_toWeakSpace_algSeq_coordZeroOneAffine_rationalCoordPseudoOp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_09081

open Filter Finset Set Topology
open scoped ENNReal InnerProductSpace Matrix

/-! ### Anti-Diagonal Skew-Symmetric Operator on `EuclideanSpace ℝ (Fin m)` -/

section AntiDiagSkew

/-- Entry `(i, j)` of the `m × m` anti-diagonal skew-symmetric matrix with `-1` above the main
diagonal on the anti-diagonal `(i : ℕ) + (j : ℕ) + 1 = m`, `1` below the main diagonal on the
anti-diagonal, and `0` elsewhere. -/
noncomputable def antiDiagSkewEntry (m : ℕ) (i j : Fin m) : ℝ :=
  if (i : ℕ) + (j : ℕ) + 1 = m then
    if i < j then -1 else if j < i then 1 else 0
  else 0

/-- Definitional unfolding of `Papers.«arxiv-2101.09081».antiDiagSkewEntry`. -/
theorem antiDiagSkewEntry_def (m : ℕ) (i j : Fin m) :
    antiDiagSkewEntry m i j =
      if (i : ℕ) + (j : ℕ) + 1 = m then if i < j then -1 else if j < i then 1 else 0 else 0 := by
  rfl

@[simp, grind =]
theorem antiDiagSkewEntry_apply (m : ℕ) (i j : Fin m) :
    antiDiagSkewEntry m i j =
      if (i : ℕ) + (j : ℕ) + 1 = m then if i < j then -1 else if j < i then 1 else 0 else 0 := by
  rfl

/-- Skew-symmetry `antiDiagSkewEntry m j i = -antiDiagSkewEntry m i j` for all `i, j : Fin m`. -/
theorem antiDiagSkewEntry_swap (m : ℕ) (i j : Fin m) :
    antiDiagSkewEntry m j i = -antiDiagSkewEntry m i j := by
  rw [antiDiagSkewEntry_def, antiDiagSkewEntry_def]
  have hcomm : (j : ℕ) + (i : ℕ) + 1 = (i : ℕ) + (j : ℕ) + 1 := by omega
  rw [hcomm]
  by_cases h : (i : ℕ) + (j : ℕ) + 1 = m
  · rcases lt_trichotomy i j with hij | rfl | hji
    · simp [h, hij, asymm hij]
    · simp [h]
    · simp [h, hji, asymm hji]
  · simp [h]

/-- Linear operator on `EuclideanSpace ℝ (Fin m)` induced by `antiDiagSkewEntry m`. -/
noncomputable def antiDiagSkewOp (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin m, antiDiagSkewEntry m i j * x j

/-- Definitional unfolding of `Papers.«arxiv-2101.09081».antiDiagSkewOp`. -/
theorem antiDiagSkewOp_def (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    antiDiagSkewOp m x = WithLp.toLp 2 fun i ↦ ∑ j : Fin m, antiDiagSkewEntry m i j * x j := by
  rfl

@[simp, grind =]
theorem antiDiagSkewOp_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    antiDiagSkewOp m x i = ∑ j : Fin m, antiDiagSkewEntry m i j * x j := by rfl

private lemma antiDiagSkewOp_sub (m : ℕ) (x y : EuclideanSpace ℝ (Fin m)) :
    antiDiagSkewOp m (x - y) = antiDiagSkewOp m x - antiDiagSkewOp m y := by
  ext i; simp only [antiDiagSkewOp_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma antiDiagSkewOp_zero (m : ℕ) : antiDiagSkewOp m 0 = 0 := by ext i; simp

private lemma antiDiagSkewOp_coord_eq_rev (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    antiDiagSkewOp m x i = antiDiagSkewEntry m i i.rev * x i.rev := by
  rw [antiDiagSkewOp_apply]
  refine Finset.sum_eq_single i.rev (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  have hne : (i : ℕ) + (j : ℕ) + 1 ≠ m := fun heq ↦ hj (by ext; rw [Fin.val_rev]; omega)
  simp [hne]

private lemma sum_skew_quad_eq_zero {m : ℕ} {A : Fin m → Fin m → ℝ}
    (hA : ∀ i j, A j i = -A i j) (x : Fin m → ℝ) :
    ∑ i : Fin m, x i * ∑ j : Fin m, A i j * x j = 0 := by
  simp only [Finset.mul_sum]
  have hneg : (∑ i : Fin m, ∑ j : Fin m, x i * (A i j * x j)) =
      -(∑ i : Fin m, ∑ j : Fin m, x i * (A i j * x j)) := by
    calc ∑ i : Fin m, ∑ j : Fin m, x i * (A i j * x j)
        = ∑ j : Fin m, ∑ i : Fin m, x i * (A i j * x j) := Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin m, x j * (A j i * x i) := rfl
      _ = ∑ i : Fin m, ∑ j : Fin m, -(x i * (A i j * x j)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA]; ring
      _ = -(∑ i : Fin m, ∑ j : Fin m, x i * (A i j * x j)) := by simp only [Finset.sum_neg_distrib]
  linarith

/-- Skew-symmetric orthogonality `⟪antiDiagSkewOp m x, x⟫_ℝ = 0` for every
`x : EuclideanSpace ℝ (Fin m)`. -/
theorem inner_antiDiagSkewOp_self_eq_zero (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ⟪antiDiagSkewOp m x, x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, antiDiagSkewOp_apply]
  exact sum_skew_quad_eq_zero (antiDiagSkewEntry_swap m) x.ofLp

/-- Global monotonicity of `antiDiagSkewOp m` on `EuclideanSpace ℝ (Fin m)`. -/
theorem isMonotoneOperatorOn_antiDiagSkewOp (m : ℕ) :
    GameTheory.IsMonotoneOperatorOn univ (antiDiagSkewOp m) := by
  refine GameTheory.isMonotoneOperatorOn_iff.mpr fun x _ y _ ↦ ?_
  rw [← antiDiagSkewOp_sub, inner_antiDiagSkewOp_self_eq_zero]

/-- Nonexpansive norm bound `‖antiDiagSkewOp m x‖ ≤ ‖x‖` for every `m : ℕ` and
`x : EuclideanSpace ℝ (Fin m)`. -/
theorem norm_antiDiagSkewOp_le (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖antiDiagSkewOp m x‖ ≤ ‖x‖ := by
  have hsq : ‖antiDiagSkewOp m x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp Fin.revPerm fun i ↦ ‖x i‖ ^ 2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [antiDiagSkewOp_coord_eq_rev, Real.norm_eq_abs, Fin.revPerm_apply, Real.norm_eq_abs,
      sq_abs, sq_abs, mul_pow]
    have hentry : antiDiagSkewEntry m i i.rev ^ 2 ≤ 1 := by
      rw [antiDiagSkewEntry_def]; split_ifs <;> norm_num
    nlinarith [sq_nonneg (x i.rev)]
  nlinarith [norm_nonneg (antiDiagSkewOp m x), norm_nonneg x]

/-- When `m` is even, `antiDiagSkewOp m` is an Euclidean norm isometry:
`‖antiDiagSkewOp m x‖ = ‖x‖`. -/
theorem norm_antiDiagSkewOp_eq_of_even {m : ℕ} (hm : Even m) (x : EuclideanSpace ℝ (Fin m)) :
    ‖antiDiagSkewOp m x‖ = ‖x‖ := by
  obtain ⟨r, hr⟩ := hm
  have hsq : ‖antiDiagSkewOp m x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp Fin.revPerm fun i ↦ ‖x i‖ ^ 2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [antiDiagSkewOp_coord_eq_rev, Real.norm_eq_abs, Fin.revPerm_apply, Real.norm_eq_abs,
      sq_abs, sq_abs, mul_pow]
    have hi := i.isLt
    have hne : i ≠ i.rev := fun heq ↦ by
      have hval := congrArg Fin.val heq; rw [Fin.val_rev] at hval; omega
    have hentry : antiDiagSkewEntry m i i.rev ^ 2 = 1 := by
      rw [antiDiagSkewEntry_def]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt]; omega
      · simp [asymm hgt, hgt]; omega
    rw [hentry, one_mul]
  nlinarith [norm_nonneg (antiDiagSkewOp m x), norm_nonneg x]

/-- Global `1`-Lipschitz continuity of `antiDiagSkewOp m` on `EuclideanSpace ℝ (Fin m)`. -/
theorem isLipschitzOperatorOn_one_antiDiagSkewOp (m : ℕ) :
    IsLipschitzOperatorOn univ 1 (antiDiagSkewOp m) := by
  refine isLipschitzOperatorOn_iff.mpr fun x _ y _ ↦ ?_
  rw [← antiDiagSkewOp_sub, one_mul]
  exact norm_antiDiagSkewOp_le m (x - y)

/-- Uniform continuity of `antiDiagSkewOp m` on bounded subsets of `EuclideanSpace ℝ (Fin m)`. -/
theorem isUniformContinuousOnBounded_antiDiagSkewOp (m : ℕ) :
    IsUniformContinuousOnBounded univ (antiDiagSkewOp m) :=
  (isLipschitzOperatorOn_one_antiDiagSkewOp m).isUniformContinuousOnBounded

/-- The origin `0` solves the unconstrained variational inequality for `antiDiagSkewOp m`. -/
theorem zero_mem_viSolSet_antiDiagSkewOp (m : ℕ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ GameTheory.viSolSet univ (antiDiagSkewOp m) := by
  refine mem_viSolSet_iff.mpr ⟨mem_univ _, fun y _ ↦ ?_⟩
  rw [antiDiagSkewOp_zero, inner_zero_left]

/-- When `m` is even, `0` is the unique unconstrained variational inequality solution for
`antiDiagSkewOp m`. -/
theorem viSolSet_antiDiagSkewOp_eq_singleton_zero {m : ℕ} (hm : Even m) :
    GameTheory.viSolSet univ (antiDiagSkewOp m) = {0} := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (singleton_subset_iff.mpr (zero_mem_viSolSet_antiDiagSkewOp m))
  have hineq := inner_nonneg_of_mem_viSolSet hx (mem_univ (x - antiDiagSkewOp m x))
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq,
    norm_antiDiagSkewOp_eq_of_even hm x] at hineq
  exact mem_singleton_iff.mpr (norm_eq_zero.mp (by nlinarith [norm_nonneg x, sq_nonneg ‖x‖]))

/-- Norm convergence of `rawAlgSeq` to `0` for `antiDiagSkewOp m` when `m` is even, under any
admissible inertial parameter schedule with `σ < 2` and `0 < γ < 1`. -/
theorem tendsto_rawAlgSeq_antiDiagSkewOp_zero {m : ℕ} (hm : Even m)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (x₀ : EuclideanSpace ℝ (Fin m)) :
    Tendsto (rawAlgSeq univ (antiDiagSkewOp m) αSeq σ γ x₀) atTop (𝓝 0) := by
  rw [← algSeq_univ_eq_rawAlgSeq]
  obtain ⟨p, hp, hlim⟩ := tendsto_algSeq_of_finiteDimensional
    (C := (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))) (by simp)
    (by simpa using isMonotoneOperatorOn_antiDiagSkewOp m)
    (by simpa using (isUniformContinuousOnBounded_antiDiagSkewOp m).continuousOn)
    ⟨0, by simpa using zero_mem_viSolSet_antiDiagSkewOp m⟩
    hparam hσ₂ hγ₀ hγ₁ (AffineSubspace.mem_top ℝ _ x₀)
  have hp' : p ∈ GameTheory.viSolSet univ (antiDiagSkewOp m) := by simpa using hp
  rw [viSolSet_antiDiagSkewOp_eq_singleton_zero hm, mem_singleton_iff] at hp'
  simpa [hp'] using hlim

/-- Explicit nonasymptotic $O(1/n)$ convergence-rate bound on squared step residuals of `rawAlgSeq`
for `antiDiagSkewOp m` anchored at `0`. -/
theorem inf_norm_rawAlgSeq_antiDiagSkewOp_le (m : ℕ)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (x₀ : EuclideanSpace ℝ (Fin m)) {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) fun i ↦
      ‖rawAlgSeq univ (antiDiagSkewOp m) αSeq σ γ x₀ (i + 1) -
        rawAlgW univ (antiDiagSkewOp m) αSeq σ γ x₀ i‖ ^ 2) ≤
      (1 + (α / (1 - α) + α * (1 - α) / β) * (1 + (1 - αSeq 0) / (1 - α))) *
        ‖x₀‖ ^ 2 / (n : ℝ) := by
  simpa only [sub_zero] using inf_norm_rawAlgSeq_succ_sub_rawAlgW_sq_le
    (isMonotoneOperatorOn_antiDiagSkewOp m) hparam hγ₀ hγ₁ x₀
    (zero_mem_viSolSet_antiDiagSkewOp m) hn

end AntiDiagSkew

/-! ### Harker–Pang Positive-Definite Plus Skew-Symmetric Operator -/

section HarkerPang

/-- Harker–Pang matrix `B * Bᵀ + S + Matrix.diagonal d` combining a symmetric positive-semidefinite
factor `B * B.transpose`, a matrix `S`, and a diagonal matrix `Matrix.diagonal d`. -/
def harkerPangMatrix {m : ℕ} (B S : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  B * B.transpose + S + Matrix.diagonal d

/-- Definitional unfolding of `Papers.«arxiv-2101.09081».harkerPangMatrix`. -/
theorem harkerPangMatrix_def {m : ℕ} (B S : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) :
    harkerPangMatrix B S d = B * B.transpose + S + Matrix.diagonal d := by rfl

@[simp, grind =]
theorem harkerPangMatrix_apply {m : ℕ} (B S : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ)
    (i j : Fin m) :
    harkerPangMatrix B S d i j = (B * B.transpose) i j + S i j + Matrix.diagonal d i j := by rfl

/-- Linear operator `x ↦ WithLp.toLp 2 (harkerPangMatrix B S d *ᵥ x.ofLp)` on
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def harkerPangOp {m : ℕ} (B S : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (harkerPangMatrix B S d *ᵥ x.ofLp)

/-- Definitional unfolding of `Papers.«arxiv-2101.09081».harkerPangOp`. -/
theorem harkerPangOp_def {m : ℕ} (B S : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    harkerPangOp B S d x = WithLp.toLp 2 (harkerPangMatrix B S d *ᵥ x.ofLp) := by rfl

@[simp, grind =]
theorem harkerPangOp_apply {m : ℕ} (B S : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    harkerPangOp B S d x i = (harkerPangMatrix B S d *ᵥ x.ofLp) i := by rfl

/-- Polyhedral linear-inequality feasible set `{x | ∀ r, (G *ᵥ x.ofLp) r ≤ b r}` in
`EuclideanSpace ℝ (Fin m)`. -/
def linearIneqSet {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ r : Fin k, (G *ᵥ x.ofLp) r ≤ b r}

/-- Definitional unfolding of `Papers.«arxiv-2101.09081».linearIneqSet`. -/
theorem linearIneqSet_def {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ) :
    linearIneqSet G b = {x | ∀ r : Fin k, (G *ᵥ x.ofLp) r ≤ b r} := by rfl

@[simp, grind =]
theorem mem_linearIneqSet_iff {k m : ℕ} {G : Matrix (Fin k) (Fin m) ℝ} {b : Fin k → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ linearIneqSet G b ↔ ∀ r : Fin k, (G *ᵥ x.ofLp) r ≤ b r := by rfl

/-- When `b` has nonnegative entries (`∀ r, 0 ≤ b r`), the origin belongs to `linearIneqSet G b`. -/
theorem zero_mem_linearIneqSet {k m : ℕ} {G : Matrix (Fin k) (Fin m) ℝ} {b : Fin k → ℝ}
    (hb : ∀ r, 0 ≤ b r) : (0 : EuclideanSpace ℝ (Fin m)) ∈ linearIneqSet G b :=
  mem_linearIneqSet_iff.mpr fun r ↦ by simpa using hb r

private lemma continuous_sum_mul_coord {m : ℕ} (c : Fin m → ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, c j * x j := by
  have hfin : ∀ s : Finset (Fin m),
      Continuous fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ j ∈ s, c j * x j := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j s hjs ih =>
      simp_rw [Finset.sum_insert hjs]
      exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j)).add ih
  exact hfin Finset.univ

/-- Every polyhedral feasible set `linearIneqSet G b` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_linearIneqSet {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ) :
    IsClosed (linearIneqSet G b) := by
  have heq : linearIneqSet G b =
      ⋂ r : Fin k, {x : EuclideanSpace ℝ (Fin m) | ∑ j : Fin m, G r j * x j ≤ b r} := by
    ext x; simp [mem_linearIneqSet_iff, Matrix.mulVec, dotProduct]
  rw [heq]
  exact isClosed_iInter fun r ↦ isClosed_le (continuous_sum_mul_coord (G r)) continuous_const

/-- Every polyhedral feasible set `linearIneqSet G b` is convex over `ℝ`. -/
theorem convex_linearIneqSet {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ) :
    Convex ℝ (linearIneqSet G b) := by
  intro x hx y hy a₁ a₂ ha₁ ha₂ hsum
  rw [mem_linearIneqSet_iff] at hx hy ⊢; intro r
  have hmv : (G *ᵥ (a₁ • x + a₂ • y).ofLp) r = a₁ * (G *ᵥ x.ofLp) r + a₂ * (G *ᵥ y.ofLp) r := by
    change (G *ᵥ (a₁ • x.ofLp + a₂ • y.ofLp)) r = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; simp
  rw [hmv]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx r) ha₁)
    (mul_le_mul_of_nonneg_left (hy r) ha₂)).trans_eq (by rw [← add_mul, hsum, one_mul])

private lemma harkerPangOp_sub {m : ℕ} (B S : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    harkerPangOp B S d (x - y) = harkerPangOp B S d x - harkerPangOp B S d y := by
  ext i; exact congr_fun (Matrix.mulVec_sub (harkerPangMatrix B S d) x.ofLp y.ofLp) i

private lemma harkerPangOp_zero {m : ℕ} (B S : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) :
    harkerPangOp B S d 0 = 0 := by
  ext i; change (harkerPangMatrix B S d *ᵥ 0) i = 0; simp

/-- Coercivity lower bound `∑ i, d i * (x i) ^ 2 ≤ ⟪harkerPangOp B S d x, x⟫_ℝ` whenever `S` is
skew-symmetric (`S.transpose = -S`). -/
theorem sum_mul_sq_le_inner_harkerPangOp {m : ℕ} {B S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.transpose = -S) (d : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin m, d i * (x i) ^ 2 ≤ ⟪harkerPangOp B S d x, x⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, harkerPangOp_apply, harkerPangMatrix_def,
    Matrix.add_mulVec, Pi.add_apply]
  have hsplit : ∑ i : Fin m, x i *
        (((B * B.transpose) *ᵥ x.ofLp) i + (S *ᵥ x.ofLp) i + (Matrix.diagonal d *ᵥ x.ofLp) i) =
      (∑ i : Fin m, x i * ((B * B.transpose) *ᵥ x.ofLp) i) +
        (∑ i : Fin m, x i * (S *ᵥ x.ofLp) i) +
        (∑ i : Fin m, x i * (Matrix.diagonal d *ᵥ x.ofLp) i) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  have hBB : 0 ≤ ∑ i : Fin m, x i * ((B * B.transpose) *ᵥ x.ofLp) i := by
    have heq : ∑ i : Fin m, x i * ((B * B.transpose) *ᵥ x.ofLp) i =
        ∑ l : Fin m, (∑ i : Fin m, B i l * x i) ^ 2 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      calc ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, x i * (B i l * B j l * x j)
          = ∑ i : Fin m, ∑ l : Fin m, ∑ j : Fin m, (B i l * x i) * (B j l * x j) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m, (B i l * x i) * (B j l * x j) := Finset.sum_comm
        _ = ∑ l : Fin m, (∑ i : Fin m, B i l * x i) ^ 2 := Finset.sum_congr rfl fun l _ ↦ by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [heq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSkew : ∑ i : Fin m, x i * (S *ᵥ x.ofLp) i = 0 :=
    sum_skew_quad_eq_zero (fun i j ↦ by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hS i) j) x.ofLp
  have hDiag : ∑ i : Fin m, x i * (Matrix.diagonal d *ᵥ x.ofLp) i =
      ∑ i : Fin m, d i * (x i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.mulVec_diagonal]; change x i * (d i * x i) = d i * (x i) ^ 2; ring
  linarith

/-- Global monotonicity of `harkerPangOp B S d` when `S.transpose = -S` and `∀ i, 0 ≤ d i`. -/
theorem isMonotoneOperatorOn_harkerPangOp {m : ℕ} {B S : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} (hS : S.transpose = -S) (hd : ∀ i, 0 ≤ d i) :
    GameTheory.IsMonotoneOperatorOn univ (harkerPangOp B S d) := by
  refine GameTheory.isMonotoneOperatorOn_iff.mpr fun x _ y _ ↦ ?_
  rw [← harkerPangOp_sub]
  exact (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)).trans
    (sum_mul_sq_le_inner_harkerPangOp hS d (x - y))

/-- Continuity of `harkerPangOp B S d` on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_harkerPangOp {m : ℕ} (B S : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) :
    Continuous (harkerPangOp B S d) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦ (harkerPangMatrix B S d *ᵥ x.ofLp) i) =
      fun x ↦ ∑ j : Fin m, harkerPangMatrix B S d i j * x j := by
    ext x; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact continuous_sum_mul_coord (harkerPangMatrix B S d i)

/-- Uniform continuity of `harkerPangOp B S d` on bounded subsets of `EuclideanSpace ℝ (Fin m)`. -/
theorem isUniformContinuousOnBounded_harkerPangOp {m : ℕ} (B S : Matrix (Fin m) (Fin m) ℝ)
    (d : Fin m → ℝ) :
    IsUniformContinuousOnBounded univ (harkerPangOp B S d) :=
  isUniformContinuousOnBounded_of_continuousOn_of_properSpace isClosed_univ
    (continuous_harkerPangOp B S d).continuousOn

/-- When `S` is skew-symmetric (`S.transpose = -S`), `d` has strictly positive diagonal entries
(`∀ i, 0 < d i`), and `b` has nonnegative entries (`∀ r, 0 ≤ b r`), the origin `0` is the unique
variational inequality solution of `harkerPangOp B S d` on `linearIneqSet G b`. -/
theorem viSolSet_harkerPangOp_eq_singleton_zero {k m : ℕ} {B S : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} {G : Matrix (Fin k) (Fin m) ℝ} {b : Fin k → ℝ}
    (hS : S.transpose = -S) (hd : ∀ i, 0 < d i) (hb : ∀ r, 0 ≤ b r) :
    GameTheory.viSolSet (linearIneqSet G b) (harkerPangOp B S d) = {0} := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin m)) ∈ linearIneqSet G b := zero_mem_linearIneqSet hb
  have h0_sol : (0 : EuclideanSpace ℝ (Fin m)) ∈
      GameTheory.viSolSet (linearIneqSet G b) (harkerPangOp B S d) := by
    refine mem_viSolSet_iff.mpr ⟨h0_mem, fun y _ ↦ ?_⟩
    rw [harkerPangOp_zero, inner_zero_left]
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr h0_sol)
  have hineq := inner_nonneg_of_mem_viSolSet hx h0_mem
  rw [zero_sub, inner_neg_right] at hineq
  have hsum_eq : ∑ i : Fin m, d i * (x i) ^ 2 = 0 :=
    le_antisymm ((sum_mul_sq_le_inner_harkerPangOp hS d x).trans (by linarith))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
  have hzero_all := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg (x i)))).mp hsum_eq
  refine mem_singleton_iff.mpr ?_
  ext i
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero_all i (Finset.mem_univ i))).resolve_left
    (hd i).ne')

/-- Norm convergence of `rawAlgSeq` to `0` for `harkerPangOp B S d` when `S.transpose = -S` and
`∀ i, 0 < d i`, under any admissible inertial parameter schedule with `σ < 2` and `0 < γ < 1`. -/
theorem tendsto_rawAlgSeq_harkerPangOp_zero {m : ℕ} {B S : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} (hS : S.transpose = -S) (hd : ∀ i, 0 < d i)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (x₀ : EuclideanSpace ℝ (Fin m)) :
    Tendsto (rawAlgSeq univ (harkerPangOp B S d) αSeq σ γ x₀) atTop (𝓝 0) := by
  have huniv_eq : (univ : Set (EuclideanSpace ℝ (Fin m))) =
      linearIneqSet (0 : Matrix (Fin 0) (Fin m) ℝ) (0 : Fin 0 → ℝ) := by
    ext x; simp [mem_linearIneqSet_iff]
  have hsol_eq : GameTheory.viSolSet univ (harkerPangOp B S d) = {0} := by
    rw [huniv_eq]; exact viSolSet_harkerPangOp_eq_singleton_zero hS hd fun r ↦ Fin.elim0 r
  have h0_sol : (0 : EuclideanSpace ℝ (Fin m)) ∈ GameTheory.viSolSet univ (harkerPangOp B S d) := by
    rw [hsol_eq]; exact mem_singleton 0
  rw [← algSeq_univ_eq_rawAlgSeq]
  obtain ⟨p, hp, hlim⟩ := tendsto_algSeq_of_finiteDimensional
    (C := (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))) (F := harkerPangOp B S d) (by simp)
    (by simpa using isMonotoneOperatorOn_harkerPangOp (B := B) hS fun i ↦ (hd i).le)
    (continuous_harkerPangOp B S d).continuousOn
    ⟨0, by simpa using h0_sol⟩ hparam hσ₂ hγ₀ hγ₁ (AffineSubspace.mem_top ℝ _ x₀)
  have hp' : p ∈ GameTheory.viSolSet univ (harkerPangOp B S d) := by simpa using hp
  rw [hsol_eq, mem_singleton_iff] at hp'
  simpa [hp'] using hlim

end HarkerPang

/-! ### Infinite-Dimensional Hilbert Space Realizations on `lp (fun _ : ℕ ↦ ℝ) 2` -/

section InfiniteDimHyperplane

/-- The real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` is not finite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfd
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1) := by
    refine linearIndependent_iff'.mpr fun s g hsum i hi ↦ ?_
    have heval : (∑ n ∈ s, g n • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) i = 0 := by
      rw [hsum]; rfl
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single,
      smul_eq_mul] at heval
    rwa [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne (Ne.symm hji)])
      (fun h ↦ absurd hi h), Pi.single_eq_same, mul_one] at heval
  have hfin : Finite ℕ := hli.finite
  exact not_finite ℕ

/-- Proper closed affine hyperplane `{u : lp (fun _ : ℕ ↦ ℝ) 2 | u 0 = 1}` in
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def coordZeroOneAffine : AffineSubspace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  AffineSubspace.mk' (lp.single 2 0 1) (LinearMap.ker (lp.evalₗ (fun _ : ℕ ↦ ℝ) 2 0))

/-- Definitional unfolding of `Papers.«arxiv-2101.09081».coordZeroOneAffine`. -/
theorem coordZeroOneAffine_def :
    coordZeroOneAffine =
      AffineSubspace.mk' (lp.single 2 0 1) (LinearMap.ker (lp.evalₗ (fun _ : ℕ ↦ ℝ) 2 0)) := by
  rfl

@[simp, grind =]
theorem mem_coordZeroOneAffine_iff {u : lp (fun _ : ℕ ↦ ℝ) 2} :
    u ∈ coordZeroOneAffine ↔ u 0 = 1 := by
  rw [coordZeroOneAffine_def, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
    lp.evalₗ_apply, lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self, sub_eq_zero]

private lemma inner_single_one_left (i : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1, u⟫_ℝ = u i := by
  rw [lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_one]

private lemma l2_single_apply (i j : ℕ) (c : ℝ) :
    (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i c) j = if j = i then c else 0 := by
  rw [lp.single_apply, Pi.single_apply]

private lemma single_zero_mem_coordZeroOneAffine :
    (lp.single 2 0 1 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ coordZeroOneAffine := by
  rw [mem_coordZeroOneAffine_iff]; exact lp.single_apply_self 2 0 1

private lemma add_single_one_mem_coordZeroOneAffine (c : ℝ) :
    (lp.single 2 0 1 + lp.single 2 1 c : lp (fun _ : ℕ ↦ ℝ) 2) ∈ coordZeroOneAffine := by
  rw [mem_coordZeroOneAffine_iff, lp.coeFn_add, Pi.add_apply, l2_single_apply, l2_single_apply]
  norm_num

private lemma add_single_one_apply_one (c : ℝ) :
    ((lp.single 2 0 1 + lp.single 2 1 c : lp (fun _ : ℕ ↦ ℝ) 2)) 1 = c := by
  rw [lp.coeFn_add, Pi.add_apply, l2_single_apply, l2_single_apply]; norm_num

/-- The affine hyperplane `coordZeroOneAffine` is closed in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isClosed_coordZeroOneAffine :
    IsClosed (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have heq : (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) =
      {u | innerSL ℝ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1) u = 1} := by
    ext u
    simp [SetLike.mem_coe, mem_coordZeroOneAffine_iff, innerSL_apply_apply, inner_single_one_left]
  rw [heq]
  exact isClosed_eq (innerSL ℝ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1)).continuous continuous_const

/-- The affine hyperplane `coordZeroOneAffine` is a proper affine subspace
(`coordZeroOneAffine ≠ ⊤`) of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem coordZeroOneAffine_ne_top :
    coordZeroOneAffine ≠ ⊤ := by
  intro htop
  have h0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ coordZeroOneAffine := htop ▸ AffineSubspace.mem_top ℝ _ 0
  rw [mem_coordZeroOneAffine_iff] at h0
  norm_num at h0

end InfiniteDimHyperplane

/-! ### Non-Lipschitz Monotone Cubic-Regularized Operator in Infinite Dimension -/

section CubicRegBenchmark

/-- Cubic-regularized nonlinear operator `u ↦ (1 + ‖u‖ ^ 2) • u` on a real normed module `H`. -/
noncomputable def cubicRegOp {H : Type*} [NormedAddCommGroup H] [Module ℝ H] (u : H) : H :=
  (1 + ‖u‖ ^ 2) • u

/-- Definitional unfolding of `Papers.«arxiv-2101.09081».cubicRegOp`. -/
theorem cubicRegOp_def {H : Type*} [NormedAddCommGroup H] [Module ℝ H] (u : H) :
    cubicRegOp u = (1 + ‖u‖ ^ 2) • u := by rfl

@[simp, grind =]
theorem cubicRegOp_apply {H : Type*} [NormedAddCommGroup H] [Module ℝ H] (u : H) :
    cubicRegOp u = (1 + ‖u‖ ^ 2) • u := by rfl

/-- Global monotonicity of `cubicRegOp` on every real inner product space `H`. -/
theorem isMonotoneOperatorOn_cubicRegOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    GameTheory.IsMonotoneOperatorOn (univ : Set H) cubicRegOp := by
  refine GameTheory.isMonotoneOperatorOn_iff.mpr fun u _ v _ ↦ ?_
  have hsplit : cubicRegOp u - cubicRegOp v = (u - v) + (‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v) := by
    simp only [cubicRegOp_apply, add_smul, one_smul]; abel
  rw [hsplit, inner_add_left, real_inner_self_eq_norm_sq]
  have hexp : ⟪‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v, u - v⟫_ℝ =
      ‖u‖ ^ 4 - (‖u‖ ^ 2 + ‖v‖ ^ 2) * ⟪u, v⟫_ℝ + ‖v‖ ^ 4 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
    ring
  have hcs : (‖u‖ ^ 2 + ‖v‖ ^ 2) * ⟪u, v⟫_ℝ ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) * (‖u‖ * ‖v‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm u v) (by positivity)
  have hquartic : 0 ≤ ‖u‖ ^ 4 - (‖u‖ ^ 2 + ‖v‖ ^ 2) * (‖u‖ * ‖v‖) + ‖v‖ ^ 4 := by
    have hid : ‖u‖ ^ 4 - (‖u‖ ^ 2 + ‖v‖ ^ 2) * (‖u‖ * ‖v‖) + ‖v‖ ^ 4 =
        (‖u‖ - ‖v‖) ^ 2 * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) := by ring
    rw [hid]
    have hu := norm_nonneg u; have hv := norm_nonneg v; positivity
  linarith [sq_nonneg ‖u - v‖]

/-- Uniform continuity of `cubicRegOp` on bounded subsets of any real normed space `H`. -/
theorem isUniformContinuousOnBounded_cubicRegOp {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] : IsUniformContinuousOnBounded (univ : Set H) cubicRegOp := by
  intro B _ hB
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hB
  set M : ℝ := max R 0
  have hM : 0 ≤ M := le_max_right R 0
  have hnorm : ∀ w ∈ B, ‖w‖ ≤ M := fun w hw ↦ (hR w hw).trans (le_max_left R 0)
  refine uniformContinuousOn_of_isLipschitzOperatorOn (L := 1 + 3 * M ^ 2) fun u hu v hv ↦ ?_
  have huM := hnorm u hu; have hvM := hnorm v hv
  have hrew : cubicRegOp u - cubicRegOp v = (1 + ‖u‖ ^ 2) • (u - v) + (‖u‖ ^ 2 - ‖v‖ ^ 2) • v := by
    simp only [cubicRegOp_apply, smul_sub, sub_smul, add_smul, one_smul]; abel
  have h1 : ‖(1 + ‖u‖ ^ 2) • (u - v)‖ ≤ (1 + M ^ 2) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg u) huM 2) 1) (norm_nonneg _)
  have h2 : ‖(‖u‖ ^ 2 - ‖v‖ ^ 2) • v‖ ≤ 2 * M ^ 2 * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
    exact (mul_le_mul (mul_le_mul (abs_norm_sub_norm_le u v) (add_le_add huM hvM)
      (add_nonneg (norm_nonneg u) (norm_nonneg v)) (norm_nonneg _))
      hvM (norm_nonneg v) (mul_nonneg (norm_nonneg _) (by positivity))).trans_eq (by ring)
  rw [hrew]; exact (norm_add_le _ _).trans (by linarith)

private lemma isMonotoneOperatorOn_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C₁ C₂ : Set H} {F : H → H} (h : GameTheory.IsMonotoneOperatorOn C₂ F) (hC : C₁ ⊆ C₂) :
    GameTheory.IsMonotoneOperatorOn C₁ F :=
  GameTheory.isMonotoneOperatorOn_iff.mpr fun x hx y hy ↦
    (GameTheory.isMonotoneOperatorOn_iff.mp h) x (hC hx) y (hC hy)

/-- On the proper closed affine hyperplane `coordZeroOneAffine` in `lp (fun _ : ℕ ↦ ℝ) 2`,
`cubicRegOp` fails `L`-Lipschitz continuity for every real constant `L`. -/
theorem not_isLipschitzOperatorOn_coordZeroOneAffine_cubicRegOp :
    ∀ L : ℝ, ¬ IsLipschitzOperatorOn (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) L
      cubicRegOp := by
  intro L hlip
  set t : ℝ := max L 0 + 1
  have ht_pos : 0 < t := by positivity
  let p : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  let q : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1 + lp.single 2 1 t
  have hqp_norm : ‖q - p‖ = t := by
    rw [show q - p = lp.single 2 1 t from add_sub_cancel_left _ _, lp.norm_single (by norm_num),
      Real.norm_of_nonneg ht_pos.le]
  have hq1 : q 1 = t := add_single_one_apply_one t
  have ht_le_q : t ≤ ‖q‖ := by
    have h := lp.norm_apply_le_norm (by norm_num) q 1
    rwa [hq1, Real.norm_of_nonneg ht_pos.le] at h
  have hcoord1 : (cubicRegOp q - cubicRegOp p) 1 = (1 + ‖q‖ ^ 2) * t := by
    have hp1 : p 1 = 0 := by dsimp only [p]; rw [l2_single_apply]; norm_num
    simp only [cubicRegOp_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, hq1, hp1, mul_zero, sub_zero]
  have hlb : (1 + t ^ 2) * t ≤ ‖cubicRegOp q - cubicRegOp p‖ := by
    have h1 := lp.norm_apply_le_norm (by norm_num) (cubicRegOp q - cubicRegOp p) 1
    rw [hcoord1, Real.norm_of_nonneg (by positivity)] at h1
    exact (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_left₀ ht_pos.le ht_le_q 2) 1)
      ht_pos.le).trans h1
  have hub : ‖cubicRegOp q - cubicRegOp p‖ ≤ L * t := by
    simpa [hqp_norm] using
      hlip q (add_single_one_mem_coordZeroOneAffine t) p single_zero_mem_coordZeroOneAffine
  have hLt : L < t := by dsimp only [t]; linarith [le_max_left L 0]
  nlinarith [sq_nonneg t]

/-- On `coordZeroOneAffine`, the variational inequality for `cubicRegOp` has unique solution
`lp.single 2 0 1`. -/
theorem viSolSet_coordZeroOneAffine_cubicRegOp :
    GameTheory.viSolSet (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) cubicRegOp =
      {lp.single 2 0 1} := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  have he₀_sol :
      e₀ ∈ GameTheory.viSolSet (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) cubicRegOp := by
    refine mem_viSolSet_iff.mpr ⟨single_zero_mem_coordZeroOneAffine, fun y hy ↦ ?_⟩
    rw [SetLike.mem_coe, mem_coordZeroOneAffine_iff] at hy
    rw [cubicRegOp_apply, real_inner_smul_left, inner_single_one_left, lp.coeFn_sub,
      Pi.sub_apply, hy, lp.single_apply_self, sub_self, mul_zero]
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr he₀_sol)
  have hx_mem : x 0 = 1 := mem_coordZeroOneAffine_iff.mp (mem_of_mem_viSolSet hx)
  have hineq := inner_nonneg_of_mem_viSolSet hx single_zero_mem_coordZeroOneAffine
  rw [cubicRegOp_apply, real_inner_smul_left] at hineq
  have hinner_ge : 0 ≤ ⟪x, e₀ - x⟫_ℝ :=
    nonneg_of_mul_nonneg_right hineq (by positivity : 0 < 1 + ‖x‖ ^ 2)
  have hxe₀ : ⟪x, e₀⟫_ℝ = 1 := by rw [real_inner_comm, inner_single_one_left, hx_mem]
  rw [inner_sub_right, hxe₀, real_inner_self_eq_norm_sq] at hinner_ge
  have hdist_sq : ‖x - e₀‖ ^ 2 ≤ 0 := by
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    rw [norm_sub_sq_real, hxe₀, he₀_norm]; linarith
  exact mem_singleton_iff.mpr (sub_eq_zero.mp
    (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - e₀), sq_nonneg ‖x - e₀‖])))

/-- Infinite-dimensional realization of weak convergence and explicit $O(1/n)$ convergence rate for
the non-Lipschitz monotone operator `cubicRegOp` on the proper closed affine hyperplane
`coordZeroOneAffine` in `lp (fun _ : ℕ ↦ ℝ) 2`, initialized at
`lp.single 2 0 1 + lp.single 2 1 1` with constant inertial schedule `1 / 5`. -/
theorem tendsto_toWeakSpace_algSeq_coordZeroOneAffine_cubicRegOp :
    let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1 + lp.single 2 1 1
    x₀ ∈ coordZeroOneAffine ∧
      x₀ ∉ GameTheory.viSolSet (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) cubicRegOp ∧
      Tendsto
        (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
          (algSeq (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) cubicRegOp
            (fun _ ↦ 1 / 5) (1 / 2) (1 / 2) x₀ n))
        atTop
        (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 0 1))) ∧
      ∀ n : ℕ, (hn : 1 ≤ n) →
        ((Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) fun i ↦
          ‖algSeq (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) cubicRegOp
              (fun _ ↦ 1 / 5) (1 / 2) (1 / 2) x₀ (i + 1) -
            algW (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) cubicRegOp
              (fun _ ↦ 1 / 5) (1 / 2) (1 / 2) x₀ i‖ ^ 2) ≤
          (31 / 10 : ℝ) / (n : ℝ) := by
  dsimp only
  let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1 + lp.single 2 1 1
  let xStar : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  have hx₀ : x₀ ∈ coordZeroOneAffine := add_single_one_mem_coordZeroOneAffine 1
  have hxStar :
      xStar ∈ GameTheory.viSolSet (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) cubicRegOp := by
    rw [viSolSet_coordZeroOneAffine_cubicRegOp]; exact mem_singleton xStar
  have hx₀_not :
      x₀ ∉ GameTheory.viSolSet (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) cubicRegOp := by
    rw [viSolSet_coordZeroOneAffine_cubicRegOp, mem_singleton_iff]
    intro heq; have h1 := congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ u 1) heq
    dsimp only [x₀, xStar] at h1; rw [add_single_one_apply_one, l2_single_apply] at h1
    norm_num at h1
  have hparam := isAdmissibleParamSchedule_one_fifth.2.2
  have hmon := isMonotoneOperatorOn_mono isMonotoneOperatorOn_cubicRegOp
    (subset_univ (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)))
  have huc := isUniformContinuousOnBounded_cubicRegOp.mono
    (subset_univ (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)))
  obtain ⟨p, hp, hweak⟩ := tendsto_toWeakSpace_algSeq (γ := 1 / 2) isClosed_coordZeroOneAffine
    hmon huc ⟨xStar, hxStar⟩ hparam (by norm_num) (by norm_num) (by norm_num) hx₀
  have hp_eq : p = xStar := by rwa [viSolSet_coordZeroOneAffine_cubicRegOp, mem_singleton_iff] at hp
  refine ⟨hx₀, hx₀_not, by simpa only [hp_eq] using hweak, fun n hn ↦ ?_⟩
  have hrate := inf_norm_algSeq_succ_sub_algW_sq_le (γ := 1 / 2) isClosed_coordZeroOneAffine
    hmon hparam (by norm_num) (by norm_num) hx₀ hxStar hn
  have hdist : ‖x₀ - xStar‖ = 1 := by
    rw [show x₀ - xStar = lp.single 2 1 1 from add_sub_cancel_left _ _,
      lp.norm_single (by norm_num), norm_one]
  rw [hdist] at hrate; exact hrate.trans_eq (by norm_num)
end CubicRegBenchmark

/-! ### Non-Monotone Pseudo-Monotone Operator in Infinite Dimension -/

section RationalCoordPseudoBenchmark

/-- Bounded rational coordinate operator `u ↦ (u 1 / (1 + (u 1) ^ 2)) • lp.single 2 1 1` on
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def rationalCoordPseudoOp (u : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (u 1 / (1 + (u 1) ^ 2)) • lp.single 2 1 1

/-- Definitional unfolding of `Papers.«arxiv-2101.09081».rationalCoordPseudoOp`. -/
theorem rationalCoordPseudoOp_def (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    rationalCoordPseudoOp u = (u 1 / (1 + (u 1) ^ 2)) • lp.single 2 1 1 := by rfl

@[simp, grind =]
theorem rationalCoordPseudoOp_apply (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    rationalCoordPseudoOp u = (u 1 / (1 + (u 1) ^ 2)) • lp.single 2 1 1 := by rfl

private lemma inner_rationalCoordPseudoOp_left (u w : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪rationalCoordPseudoOp u, w⟫_ℝ = (u 1 / (1 + (u 1) ^ 2)) * w 1 := by
  rw [rationalCoordPseudoOp_apply, real_inner_smul_left, inner_single_one_left]

/-- Global pseudo-monotonicity of `rationalCoordPseudoOp` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isPseudoMonotoneOperatorOn_rationalCoordPseudoOp :
    GameTheory.IsPseudoMonotoneOperatorOn univ rationalCoordPseudoOp := by
  refine GameTheory.isPseudoMonotoneOperatorOn_iff.mpr fun u _ v _ huv ↦ ?_
  rw [inner_rationalCoordPseudoOp_left, lp.coeFn_sub, Pi.sub_apply] at huv ⊢
  have hden_u : 0 < 1 + (u 1) ^ 2 := by positivity
  have hden_v : 0 < 1 + (v 1) ^ 2 := by positivity
  have hmul_u : 0 ≤ u 1 * (v 1 - u 1) := by
    have h := mul_nonneg huv hden_u.le
    have hrew : u 1 / (1 + (u 1) ^ 2) * (v 1 - u 1) * (1 + (u 1) ^ 2) =
        u 1 * (v 1 - u 1) := by field_simp
    rwa [hrew] at h
  have hmul_v : 0 ≤ v 1 * (v 1 - u 1) := by
    have hid : v 1 * (v 1 - u 1) = u 1 * (v 1 - u 1) + (v 1 - u 1) ^ 2 := by ring
    nlinarith [sq_nonneg (v 1 - u 1)]
  have hrew_v : v 1 / (1 + (v 1) ^ 2) * (v 1 - u 1) =
      (v 1 * (v 1 - u 1)) / (1 + (v 1) ^ 2) := by ring
  rw [hrew_v]
  exact div_nonneg hmul_v hden_v.le

/-- On `coordZeroOneAffine`, `rationalCoordPseudoOp` is not monotone. -/
theorem not_isMonotoneOperatorOn_coordZeroOneAffine_rationalCoordPseudoOp :
    ¬ GameTheory.IsMonotoneOperatorOn (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2))
      rationalCoordPseudoOp := by
  intro hmon
  let u : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1 + lp.single 2 1 1
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1 + lp.single 2 1 2
  have hineq := (GameTheory.isMonotoneOperatorOn_iff.mp hmon) v
    (add_single_one_mem_coordZeroOneAffine 2) u (add_single_one_mem_coordZeroOneAffine 1)
  rw [inner_sub_left, inner_rationalCoordPseudoOp_left, inner_rationalCoordPseudoOp_left] at hineq
  have hu1 : u 1 = 1 := add_single_one_apply_one 1
  have hv1 : v 1 = 2 := add_single_one_apply_one 2
  have hsub1 : (v - u) 1 = 1 := by rw [lp.coeFn_sub, Pi.sub_apply, hv1, hu1]; norm_num
  rw [hu1, hv1, hsub1] at hineq
  norm_num at hineq

/-- Global uniform continuity of `rationalCoordPseudoOp` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem uniformContinuous_rationalCoordPseudoOp : UniformContinuous rationalCoordPseudoOp := by
  refine uniformContinuousOn_univ.mp (uniformContinuousOn_of_isLipschitzOperatorOn (L := 1)
    (isLipschitzOperatorOn_iff.mpr fun u _ v _ ↦ ?_))
  rw [rationalCoordPseudoOp_apply, rationalCoordPseudoOp_apply, ← sub_smul, norm_smul,
    lp.norm_single (by norm_num), norm_one, mul_one, one_mul, Real.norm_eq_abs]
  set a := u 1; set b := v 1
  have hden : 0 < (1 + a ^ 2) * (1 + b ^ 2) := by positivity
  have hfrac : a / (1 + a ^ 2) - b / (1 + b ^ 2) =
      (a - b) * (1 - a * b) / ((1 + a ^ 2) * (1 + b ^ 2)) := by field_simp; ring
  have hab : |1 - a * b| ≤ (1 + a ^ 2) * (1 + b ^ 2) := abs_le.mpr
    ⟨by
      have h : (1 + a ^ 2) * (1 + b ^ 2) + (1 - a * b) =
          2 + (a - b) ^ 2 / 2 + (a ^ 2 + b ^ 2) / 2 + a ^ 2 * b ^ 2 := by ring
      nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b,
        mul_nonneg (sq_nonneg a) (sq_nonneg b)],
     by
      have h : (1 + a ^ 2) * (1 + b ^ 2) - (1 - a * b) =
          (a + b) ^ 2 / 2 + (a ^ 2 + b ^ 2) / 2 + a ^ 2 * b ^ 2 := by ring
      nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b,
        mul_nonneg (sq_nonneg a) (sq_nonneg b)]⟩
  rw [hfrac, abs_div, abs_mul, abs_of_pos hden, div_le_iff₀ hden]
  have hcoord : |a - b| ≤ ‖u - v‖ := by
    simpa [a, b, Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) (u - v) 1
  exact (mul_le_mul_of_nonneg_left hab (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hcoord hden.le)

/-- Global sequential weak continuity of `rationalCoordPseudoOp` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isSeqWeaklyContinuous_rationalCoordPseudoOp :
    IsSeqWeaklyContinuous rationalCoordPseudoOp := by
  refine isSeqWeaklyContinuous_iff.mpr fun u x hlim ↦ ?_
  have hcoord : Tendsto (fun n ↦ u n 1) atTop (𝓝 (x 1)) := by
    simpa only [innerSL_apply_apply, inner_single_one_left] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim)
        (innerSL ℝ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 1))
  have hscalar : Tendsto (fun n ↦ u n 1 / (1 + (u n 1) ^ 2)) atTop (𝓝 (x 1 / (1 + (x 1) ^ 2))) :=
    hcoord.div (tendsto_const_nhds.add (hcoord.pow 2)) (by positivity)
  have hnorm : Tendsto (fun n ↦ rationalCoordPseudoOp (u n)) atTop (𝓝 (rationalCoordPseudoOp x)) :=
    by simpa only [rationalCoordPseudoOp_apply] using
      hscalar.smul_const (lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 1)
  exact ((toWeakSpaceCLM ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).continuous.tendsto _).comp hnorm

/-- The point `lp.single 2 0 1` belongs to the variational inequality solution set of
`rationalCoordPseudoOp` on `coordZeroOneAffine`. -/
theorem single_zero_mem_viSolSet_coordZeroOneAffine_rationalCoordPseudoOp :
    lp.single 2 0 1 ∈
      GameTheory.viSolSet
        (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) rationalCoordPseudoOp := by
  refine mem_viSolSet_iff.mpr ⟨single_zero_mem_coordZeroOneAffine, fun y _ ↦ ?_⟩
  rw [inner_rationalCoordPseudoOp_left, l2_single_apply]; norm_num

/-- Infinite-dimensional realization of weak convergence for the non-monotone pseudo-monotone
sequentially weakly continuous operator `rationalCoordPseudoOp` on `coordZeroOneAffine` in
`lp (fun _ : ℕ ↦ ℝ) 2`, initialized at `lp.single 2 0 1 + lp.single 2 1 1` with constant inertial
schedule `1 / 5`. -/
theorem tendsto_toWeakSpace_algSeq_coordZeroOneAffine_rationalCoordPseudoOp :
    let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1 + lp.single 2 1 1
    x₀ ∈ coordZeroOneAffine ∧
      x₀ ∉ GameTheory.viSolSet
        (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) rationalCoordPseudoOp ∧
      ∃ p ∈ GameTheory.viSolSet
        (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) rationalCoordPseudoOp,
        Tendsto
          (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
            (algSeq (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) rationalCoordPseudoOp
              (fun _ ↦ 1 / 5) (1 / 2) (1 / 2) x₀ n))
          atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) p)) := by
  dsimp only
  let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1 + lp.single 2 1 1
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  have hx₀ : x₀ ∈ coordZeroOneAffine := add_single_one_mem_coordZeroOneAffine 1
  have hx₀_not :
      x₀ ∉ GameTheory.viSolSet
        (coordZeroOneAffine : Set (lp (fun _ : ℕ ↦ ℝ) 2)) rationalCoordPseudoOp := by
    intro hsol
    have hineq := inner_nonneg_of_mem_viSolSet hsol single_zero_mem_coordZeroOneAffine
    have hx₀1 : x₀ 1 = 1 := add_single_one_apply_one 1
    have hdiff1 : (e₀ - x₀) 1 = -1 := by
      rw [lp.coeFn_sub, Pi.sub_apply, l2_single_apply, hx₀1]; norm_num
    rw [inner_rationalCoordPseudoOp_left, hx₀1, hdiff1] at hineq; norm_num at hineq
  exact ⟨hx₀, hx₀_not, tendsto_toWeakSpace_algSeq_of_pseudoMonotone (γ := 1 / 2)
    isClosed_coordZeroOneAffine isPseudoMonotoneOperatorOn_rationalCoordPseudoOp
    uniformContinuous_rationalCoordPseudoOp isSeqWeaklyContinuous_rationalCoordPseudoOp
    ⟨e₀, single_zero_mem_viSolSet_coordZeroOneAffine_rationalCoordPseudoOp⟩
    isAdmissibleParamSchedule_one_fifth.2.2 (by norm_num) (by norm_num) (by norm_num) hx₀⟩

end RationalCoordPseudoBenchmark

end Papers.arxiv_2101_09081
