module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingcai Ding, Xiaoliang Song, Bo Yu, "An
   inexact proximal DC algorithm with sieving strategy for rank constrained least squares
   semidefinite programming", arXiv:2105.12389 (v1), https://arxiv.org/abs/2105.12389. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Papers.arxiv_2105_12389.ExactPenalty
public import Papers.arxiv_2105_12389.KyFanConjugate

import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Difference-of-Convex Primal Subproblem, PSD Normal Cone, and Inexact KKT Equivalences

This module develops the primal difference-of-convex (DC) subproblem theory on
`Matrix.SymmFrobenius (Fin d)` underlying the classical proximal DC algorithm (PDCA) and the
inexact proximal DC algorithm with sieving strategy (s-iPDCA):

1. **DC decomposition and smooth gradient (`dcFirstGrad`)**: exact decomposition
   `dclssdpObj = dcFirst - dcSecond`, exact quadratic Taylor expansion of `dcFirst`, Fréchet
   differentiability `hasFDerivAt_dcFirst`, and global Lipschitz continuity of `dcFirstGrad`.
2. **PSD normal cone (`psdNormalCone`)**: Hilbert-space normal cone to `ProperCone.psdCone (Fin d)`,
   complementarity characterization via `(ProperCone.psdCone (Fin d)).polar`, sequential graph
   closedness on bounded sequences, and bridges to `VariationalAnalysis.frechetNormalCone`,
   `VariationalAnalysis.limitingNormalCone`, and `TauCeti.subdifferential` of
   `VariationalAnalysis.charIndicator`.
3. **Exact and inexact proximal subproblems (`exactSubprobObj`, `inexactSubprobObj`)**: exact
   quadratic strong-convexity expansion, equivalence of constrained global optimality on
   `ProperCone.psdCone (Fin d)`, the inexact KKT normal-cone inclusion, and the PSD metric
   projection fixed-point equation, together with existence and uniqueness of the subproblem
   minimizer for `0 < α`.

## Main declarations

- `Papers.arxiv_2105_12389.dclssdpObj_eq_dcFirst_sub_dcSecond`,
  `Papers.arxiv_2105_12389.dcFirstGrad`, `Papers.arxiv_2105_12389.dcFirst_add`,
  `Papers.arxiv_2105_12389.hasFDerivAt_dcFirst`,
  `Papers.arxiv_2105_12389.continuous_dcFirstGrad`.
- `Papers.arxiv_2105_12389.psdNormalCone`,
  `Papers.arxiv_2105_12389.mem_psdNormalCone_iff_polar`,
  `Papers.arxiv_2105_12389.toDual_mem_frechetNormalCone_psdCone_iff`,
  `Papers.arxiv_2105_12389.toDual_mem_limitingNormalCone_psdCone_iff`,
  `Papers.arxiv_2105_12389.mem_subdifferential_charIndicator_psdCone_iff`,
  `Papers.arxiv_2105_12389.mem_psdNormalCone_of_tendsto`.
- `Papers.arxiv_2105_12389.dualShiftPhi`, `Papers.arxiv_2105_12389.inexactSubprobObj`,
  `Papers.arxiv_2105_12389.exactSubprobObj`, `Papers.arxiv_2105_12389.inexactSubprobObj_add`,
  `Papers.arxiv_2105_12389.isMinOn_inexactSubprobObj_psdCone_iff`,
  `Papers.arxiv_2105_12389.isMinOn_inexactSubprobObj_iff_eq_psdCone_proj`,
  `Papers.arxiv_2105_12389.existsUnique_isMinOn_inexactSubprobObj_psdCone`.

## Source correspondence

Anchored to `manuscript.tex`:

- `` (DC decomposition $J_c(U) = f_1(U) - f_2(U)$):
  `dclssdpObj_eq_dcFirst_sub_dcSecond`, `dcFirstGrad`, `dcFirst_add`, `hasFDerivAt_dcFirst`.
- ``, `` (exact PDCA subproblem):
  `exactSubprobObj`, `inexactSubprobObj_zero_perturbation`.
- ``, ``, ``, ``–``
  (inexact subproblem KKT inclusion and PSD cone projection fixed-point equivalence):
  `psdNormalCone`, `dualShiftPhi`, `inexactSubprobObj`,
  `isMinOn_inexactSubprobObj_psdCone_iff`, `isMinOn_inexactSubprobObj_iff_eq_psdCone_proj`,
  `existsUnique_isMinOn_inexactSubprobObj_psdCone`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_12389

open Filter Set
open scoped Topology InnerProductSpace

/-! ### 1. Smooth First DC Component `dcFirst` and Gradient `dcFirstGrad` -/

section DCFirst

/-- Exact difference-of-convex identity
`dclssdpObj n r c A b U = dcFirst n c A b U - dcSecond r c U`. -/
theorem dclssdpObj_eq_dcFirst_sub_dcSecond {d p : ℕ} (n r : ℕ) (c : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) :
    dclssdpObj n r c A b U = dcFirst n c A b U - dcSecond r c U := by
  rw [dclssdpObj_eq_dcFirst_sub, dcSecond_def]

/-- Hilbert-space gradient $\nabla f_1(U) = \frac{2}{n}\mathcal{A}^*(\mathcal{A}(U) - b) + c I$ of
`dcFirst n c A b` on `Matrix.SymmFrobenius (Fin d)`. -/
noncomputable def dcFirstGrad {d p : ℕ} (n : ℕ) (c : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) :
    Matrix.SymmFrobenius (Fin d) :=
  (2 / (n : ℝ)) • A.adjoint (A U - b) + c • symmOne d

/-- Definitional formula for `Papers.arxiv_2105_12389.dcFirstGrad`. -/
theorem dcFirstGrad_def {d p : ℕ} (n : ℕ) (c : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) :
    dcFirstGrad n c A b U = (2 / (n : ℝ)) • A.adjoint (A U - b) + c • symmOne d := by rfl

/-- Exact second-order quadratic expansion of `dcFirst n c A b` around `U` in direction `H`. -/
theorem dcFirst_add {d p : ℕ} (n : ℕ) (c : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U H : Matrix.SymmFrobenius (Fin d)) :
    dcFirst n c A b (U + H) =
      dcFirst n c A b U + inner ℝ (dcFirstGrad n c A b U) H + (1 / (n : ℝ)) * ‖A H‖ ^ 2 := by
  rw [dcFirst_def, dcFirst_def, lssdpObj_def, lssdpObj_def, dcFirstGrad_def]
  have hsub : A (U + H) - b = (A U - b) + A H := by rw [map_add]; abel
  have hnorm : ‖(A U - b) + A H‖ ^ 2 =
      ‖A U - b‖ ^ 2 + 2 * inner ℝ (A U - b) (A H) + ‖A H‖ ^ 2 :=
    norm_add_sq_real (A U - b) (A H)
  have hadj : inner ℝ (A.adjoint (A U - b)) H = inner ℝ (A U - b) (A H) :=
    ContinuousLinearMap.adjoint_inner_left A H (A U - b)
  rw [hsub, hnorm]
  simp only [inner_add_left, inner_smul_left, conj_trivial, hadj, real_inner_comm (symmOne d) H]
  ring

/-- `dcFirst n c A b` has Fréchet derivative `toDual ℝ _ (dcFirstGrad n c A b U)` at every `U`. -/
theorem hasFDerivAt_dcFirst {d p : ℕ} (n : ℕ) (c : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) :
    HasFDerivAt (dcFirst n c A b)
      (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin d)) (dcFirstGrad n c A b U)) U := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun H : Matrix.SymmFrobenius (Fin d) ↦ ‖H‖ ^ 2) ?_
    (Asymptotics.IsLittleO.of_norm_right
      ((Asymptotics.isLittleO_pow_id one_lt_two).comp_tendsto tendsto_norm_zero))
  refine Asymptotics.IsBigO.of_bound ((1 / (n : ℝ)) * ‖A‖ ^ 2)
    (Filter.Eventually.of_forall fun H ↦ ?_)
  have hrem : dcFirst n c A b (U + H) - dcFirst n c A b U -
      (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin d)) (dcFirstGrad n c A b U)) H =
      (1 / (n : ℝ)) * ‖A H‖ ^ 2 := by
    rw [dcFirst_add, InnerProductSpace.toDual_apply_apply]
    ring
  rw [hrem, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg ‖H‖), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm H) 2

/-- Global Lipschitz bound for `dcFirstGrad n c A b`. -/
theorem norm_dcFirstGrad_sub_le {d p : ℕ} (n : ℕ) (c : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U V : Matrix.SymmFrobenius (Fin d)) :
    ‖dcFirstGrad n c A b U - dcFirstGrad n c A b V‖ ≤
      (2 / (n : ℝ)) * ‖A.adjoint‖ * ‖A‖ * ‖U - V‖ := by
  have hdiff : dcFirstGrad n c A b U - dcFirstGrad n c A b V =
      (2 / (n : ℝ)) • A.adjoint (A (U - V)) := by
    simp only [dcFirstGrad_def, map_sub]
    module
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (2 / (n : ℝ)) * ‖A.adjoint (A (U - V))‖
      ≤ (2 / (n : ℝ)) * (‖A.adjoint‖ * ‖A (U - V)‖) :=
        mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm _) (by positivity)
    _ ≤ (2 / (n : ℝ)) * (‖A.adjoint‖ * (‖A‖ * ‖U - V‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)) (by positivity)
    _ = (2 / (n : ℝ)) * ‖A.adjoint‖ * ‖A‖ * ‖U - V‖ := by ring

/-- Continuity of `dcFirstGrad n c A b`. -/
theorem continuous_dcFirstGrad {d p : ℕ} (n : ℕ) (c : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) :
    Continuous (dcFirstGrad n c A b) := by
  rw [funext (dcFirstGrad_def n c A b)]
  fun_prop

end DCFirst

/-! ### 2. PSD Normal Cone `psdNormalCone` and Variational-Analysis Bridges -/

section PSDNormalCone

/-- The Hilbert-space convex normal cone $\mathcal{N}_{\mathcal{S}_+^d}(U)$ to
`ProperCone.psdCone (Fin d)` at `U : Matrix.SymmFrobenius (Fin d)`, empty when
`U ∉ ProperCone.psdCone (Fin d)`. -/
def psdNormalCone {d : ℕ} (U : Matrix.SymmFrobenius (Fin d)) :
    Set (Matrix.SymmFrobenius (Fin d)) :=
  {ζ | U ∈ ProperCone.psdCone (Fin d) ∧
    ∀ Z ∈ ProperCone.psdCone (Fin d), inner ℝ ζ (Z - U) ≤ 0}

/-- Definitional unfolding of `Papers.arxiv_2105_12389.psdNormalCone`. -/
theorem psdNormalCone_def {d : ℕ} (U : Matrix.SymmFrobenius (Fin d)) :
    psdNormalCone U =
      {ζ | U ∈ ProperCone.psdCone (Fin d) ∧
        ∀ Z ∈ ProperCone.psdCone (Fin d), inner ℝ ζ (Z - U) ≤ 0} := by rfl

@[simp, grind =]
theorem mem_psdNormalCone_iff {d : ℕ} {U ζ : Matrix.SymmFrobenius (Fin d)} :
    ζ ∈ psdNormalCone U ↔
      U ∈ ProperCone.psdCone (Fin d) ∧
        ∀ Z ∈ ProperCone.psdCone (Fin d), inner ℝ ζ (Z - U) ≤ 0 := by rfl

/-- Zero belongs to `psdNormalCone U` iff `U ∈ ProperCone.psdCone (Fin d)`. -/
theorem zero_mem_psdNormalCone_iff {d : ℕ} {U : Matrix.SymmFrobenius (Fin d)} :
    (0 : Matrix.SymmFrobenius (Fin d)) ∈ psdNormalCone U ↔ U ∈ ProperCone.psdCone (Fin d) := by
  simp [psdNormalCone_def]

/-- Polar complementarity characterization of `psdNormalCone U`: `ζ ∈ psdNormalCone U` iff
`U ∈ ProperCone.psdCone (Fin d)`, `ζ ∈ (ProperCone.psdCone (Fin d)).polar`, and
`inner ℝ ζ U = 0`. -/
theorem mem_psdNormalCone_iff_polar {d : ℕ} {U ζ : Matrix.SymmFrobenius (Fin d)} :
    ζ ∈ psdNormalCone U ↔
      U ∈ ProperCone.psdCone (Fin d) ∧
        ζ ∈ (ProperCone.psdCone (Fin d)).polar ∧ inner ℝ ζ U = 0 := by
  have hproj := @ProperCone.eq_proj_iff_inner_le_zero (Matrix.SymmFrobenius (Fin d)) _ _ _
    (ProperCone.psdCone (Fin d)) (U + ζ) U
  have hcomp := @ProperCone.eq_proj_iff (Matrix.SymmFrobenius (Fin d)) _ _ _
    (ProperCone.psdCone (Fin d)) (U + ζ) U
  have hsub : (U + ζ) - U = ζ := add_sub_cancel_left U ζ
  rw [hsub] at hproj hcomp
  rw [mem_psdNormalCone_iff, ← hproj, hcomp]
  tauto

/-- Sequential graph closedness of `psdNormalCone`: if `Uk → Ubar`, `ζk → ζbar`, and
`ζk k ∈ psdNormalCone (Uk k)` for all `k`, then `ζbar ∈ psdNormalCone Ubar`. -/
theorem mem_psdNormalCone_of_tendsto {d : ℕ}
    {Uk ζk : ℕ → Matrix.SymmFrobenius (Fin d)} {Ubar ζbar : Matrix.SymmFrobenius (Fin d)}
    (hU : Tendsto Uk atTop (𝓝 Ubar)) (hζ : Tendsto ζk atTop (𝓝 ζbar))
    (hmem : ∀ k, ζk k ∈ psdNormalCone (Uk k)) :
    ζbar ∈ psdNormalCone Ubar := by
  refine ⟨(ProperCone.psdCone (Fin d)).isClosed.mem_of_tendsto hU
    (Eventually.of_forall fun k ↦ (hmem k).1), fun Z hZ ↦ ?_⟩
  exact le_of_tendsto_of_tendsto
    (Filter.Tendsto.inner hζ (tendsto_const_nhds.sub hU)) tendsto_const_nhds
    (Eventually.of_forall fun k ↦ (hmem k).2 Z hZ)

/-- Bridge between `psdNormalCone U` and `VariationalAnalysis.frechetNormalCone` under Riesz
duality `InnerProductSpace.toDual`. -/
theorem toDual_mem_frechetNormalCone_psdCone_iff {d : ℕ}
    {U ζ : Matrix.SymmFrobenius (Fin d)} :
    InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin d)) ζ ∈
        VariationalAnalysis.frechetNormalCone
          (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) U ↔
      ζ ∈ psdNormalCone U := by
  by_cases hU : U ∈ ProperCone.psdCone (Fin d)
  · rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (ProperCone.psdCone (Fin d)).convex
      hU, mem_psdNormalCone_iff]
    simp only [hU, true_and, InnerProductSpace.toDual_apply_apply, SetLike.mem_coe]
  · refine ⟨fun h ↦ absurd (VariationalAnalysis.mem_frechetNormalCone_iff.mp h).1 hU,
      fun h ↦ absurd h.1 hU⟩

/-- Bridge between `psdNormalCone U` and `VariationalAnalysis.limitingNormalCone` under Riesz
duality `InnerProductSpace.toDual`. -/
theorem toDual_mem_limitingNormalCone_psdCone_iff {d : ℕ}
    {U ζ : Matrix.SymmFrobenius (Fin d)} :
    InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin d)) ζ ∈
        VariationalAnalysis.limitingNormalCone
          (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) U ↔
      ζ ∈ psdNormalCone U := by
  by_cases hU : U ∈ ProperCone.psdCone (Fin d)
  · rw [VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex
      (ProperCone.psdCone (Fin d)).convex hU, toDual_mem_frechetNormalCone_psdCone_iff]
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h.1 hU⟩
    have hmem := VariationalAnalysis.mem_of_isClosed_of_nonempty_limitingNormalCone
      (ProperCone.psdCone (Fin d)).isClosed ⟨_, h⟩
    exact absurd hmem hU

/-- Bridge between `psdNormalCone U` and the convex subdifferential of the PSD characteristic
indicator `VariationalAnalysis.charIndicator (ProperCone.psdCone (Fin d))`. -/
theorem mem_subdifferential_charIndicator_psdCone_iff {d : ℕ}
    {U ζ : Matrix.SymmFrobenius (Fin d)} :
    ζ ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin d)))
        (VariationalAnalysis.charIndicator
          (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d)))) U ↔
      ζ ∈ psdNormalCone U := by
  by_cases hU : U ∈ (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d)))
  · rw [TauCeti.mem_subdifferential_iff, VariationalAnalysis.charIndicator_of_mem hU,
      mem_psdNormalCone_iff]
    simp only [ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add,
      innerₗ_apply_apply, true_and, show U ∈ ProperCone.psdCone (Fin d) from hU]
    refine ⟨fun h Z hZ ↦ ?_, fun h Z ↦ ?_⟩
    · have hZ' := h Z
      rw [VariationalAnalysis.charIndicator_of_mem hZ, ← EReal.coe_zero, EReal.coe_le_coe_iff,
        real_inner_comm] at hZ'
      exact hZ'
    · by_cases hZ : Z ∈ (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d)))
      · rw [VariationalAnalysis.charIndicator_of_mem hZ, ← EReal.coe_zero, EReal.coe_le_coe_iff,
          real_inner_comm]
        exact h Z hZ
      · rw [VariationalAnalysis.charIndicator_of_notMem hZ]; exact le_top
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h.1 hU⟩
    exact absurd (VariationalAnalysis.charIndicator_of_notMem hU)
      (TauCeti.ne_top_of_mem_subdifferential _ h)

end PSDNormalCone

/-! ### 3. Exact and Inexact Proximal Subproblems and KKT/Projection Equivalences -/

section Subproblem

/-- Dual shift matrix $\mathbf{\Phi}^k = \mathbf{W}^k - c\mathbf{I} + \alpha \mathbf{U}^k$ coupling
the primal proximal subproblem and its dual formulation. -/
noncomputable def dualShiftPhi {d : ℕ} (c α : ℝ)
    (W U0 : Matrix.SymmFrobenius (Fin d)) : Matrix.SymmFrobenius (Fin d) :=
  W - c • symmOne d + α • U0

/-- Definitional formula for `Papers.arxiv_2105_12389.dualShiftPhi`. -/
theorem dualShiftPhi_def {d : ℕ} (c α : ℝ)
    (W U0 : Matrix.SymmFrobenius (Fin d)) :
    dualShiftPhi c α W U0 = W - c • symmOne d + α • U0 := by rfl

/-- Real-valued objective $f_1(U) - \langle U, W \rangle + \frac{\alpha}{2}\lVert U - U_0 \rVert_F^2
- \langle \Delta, U \rangle$ of the $\Delta$-perturbed proximal DC subproblem on
`ProperCone.psdCone (Fin d)`. -/
noncomputable def inexactSubprobObj {d p : ℕ} (n : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p))
    (W U0 Δ U : Matrix.SymmFrobenius (Fin d)) : ℝ :=
  dcFirst n c A b U - inner ℝ U W + (α / 2) * ‖U - U0‖ ^ 2 - inner ℝ Δ U

/-- Definitional formula for `Papers.arxiv_2105_12389.inexactSubprobObj`. -/
theorem inexactSubprobObj_def {d p : ℕ} (n : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p))
    (W U0 Δ U : Matrix.SymmFrobenius (Fin d)) :
    inexactSubprobObj n c α A b W U0 Δ U =
      dcFirst n c A b U - inner ℝ U W + (α / 2) * ‖U - U0‖ ^ 2 - inner ℝ Δ U := by rfl

/-- Exact proximal DC subproblem objective ($\Delta = 0$) in classical PDCA. -/
noncomputable def exactSubprobObj {d p : ℕ} (n : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p))
    (W U0 U : Matrix.SymmFrobenius (Fin d)) : ℝ :=
  dcFirst n c A b U - inner ℝ U W + (α / 2) * ‖U - U0‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2105_12389.exactSubprobObj`. -/
theorem exactSubprobObj_def {d p : ℕ} (n : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p))
    (W U0 U : Matrix.SymmFrobenius (Fin d)) :
    exactSubprobObj n c α A b W U0 U =
      dcFirst n c A b U - inner ℝ U W + (α / 2) * ‖U - U0‖ ^ 2 := by rfl

/-- `exactSubprobObj` coincides with `inexactSubprobObj` at zero perturbation `Δ = 0`. -/
@[simp]
theorem inexactSubprobObj_zero_perturbation {d p : ℕ} (n : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p))
    (W U0 U : Matrix.SymmFrobenius (Fin d)) :
    inexactSubprobObj n c α A b W U0 0 U = exactSubprobObj n c α A b W U0 U := by
  simp [inexactSubprobObj_def, exactSubprobObj_def]

/-- Exact quadratic expansion of `inexactSubprobObj` around `V` in direction `H`. -/
theorem inexactSubprobObj_add {d p : ℕ} (n : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p))
    (W U0 Δ V H : Matrix.SymmFrobenius (Fin d)) :
    inexactSubprobObj n c α A b W U0 Δ (V + H) =
      inexactSubprobObj n c α A b W U0 Δ V +
        inner ℝ (dcFirstGrad n c A b V - W + α • (V - U0) - Δ) H +
        (1 / (n : ℝ)) * ‖A H‖ ^ 2 + (α / 2) * ‖H‖ ^ 2 := by
  rw [inexactSubprobObj_def, inexactSubprobObj_def, dcFirst_add]
  have hsub : (V + H) - U0 = (V - U0) + H := by abel
  have hnorm : ‖(V - U0) + H‖ ^ 2 = ‖V - U0‖ ^ 2 + 2 * inner ℝ (V - U0) H + ‖H‖ ^ 2 :=
    norm_add_sq_real (V - U0) H
  rw [hsub, hnorm, inner_add_left, inner_add_right, real_inner_comm W H]
  simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial]
  ring

/-- Equivalence between constrained global optimality of `V ∈ ProperCone.psdCone (Fin d)` for
`inexactSubprobObj` and the inexact KKT normal-cone inclusion
`∃ ζ ∈ psdNormalCone V, dcFirstGrad n c A b V - W + ζ + α • (V - U0) - Δ = 0` (`0 ≤ α`). -/
theorem isMinOn_inexactSubprobObj_psdCone_iff {d p : ℕ} {n : ℕ} {c α : ℝ} (hα : 0 ≤ α)
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {b : EuclideanSpace ℝ (Fin p)}
    {W U0 Δ V : Matrix.SymmFrobenius (Fin d)} (hV : V ∈ ProperCone.psdCone (Fin d)) :
    IsMinOn (inexactSubprobObj n c α A b W U0 Δ) (ProperCone.psdCone (Fin d)) V ↔
      ∃ ζ ∈ psdNormalCone V, dcFirstGrad n c A b V - W + ζ + α • (V - U0) - Δ = 0 := by
  set G := dcFirstGrad n c A b V - W + α • (V - U0) - Δ
  refine ⟨fun hmin ↦ ⟨-G, ⟨hV, fun Z hZ ↦ ?_⟩, by dsimp [G]; module⟩,
    fun ⟨ζ, hζ, heq⟩ Z hZ ↦ ?_⟩
  · rw [inner_neg_left, neg_nonpos]
    by_contra! hlt
    let C : ℝ := (1 / (n : ℝ)) * ‖A (Z - V)‖ ^ 2 + (α / 2) * ‖Z - V‖ ^ 2
    let t : ℝ := min 1 (-inner ℝ G (Z - V) / (2 * (C + 1)))
    have hC : 0 ≤ C := by positivity
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by positivity))
    have ht_le : t ≤ 1 := min_le_left _ _
    have hVt_mem : V + t • (Z - V) ∈ ProperCone.psdCone (Fin d) := by
      have hconv : (1 - t) • V + t • Z ∈ ProperCone.psdCone (Fin d) :=
        (ProperCone.psdCone (Fin d)).convex hV hZ (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
      convert hconv using 1; module
    have hle := isMinOn_iff.mp hmin (V + t • (Z - V)) hVt_mem
    have hexp := inexactSubprobObj_add n c α A b W U0 Δ V (t • (Z - V))
    rw [inner_smul_right, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hexp
    have hexp' : inexactSubprobObj n c α A b W U0 Δ (V + t • (Z - V)) =
        inexactSubprobObj n c α A b W U0 Δ V + t * inner ℝ G (Z - V) + t ^ 2 * C := by
      dsimp only [G, C]
      linear_combination hexp
    have ht_bound : t * (C + 1) ≤ -inner ℝ G (Z - V) / 2 := by
      have h1 : t ≤ -inner ℝ G (Z - V) / (2 * (C + 1)) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C + 1)
      calc t * (C + 1) ≤ (-inner ℝ G (Z - V) / (2 * (C + 1))) * (C + 1) := h2
        _ = -inner ℝ G (Z - V) / 2 := by field_simp [show C + 1 ≠ 0 by positivity]
    have hstrict : t * inner ℝ G (Z - V) + t ^ 2 * C < 0 := by
      have h3 : t * C ≤ t * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      nlinarith
    linarith
  · have hZ_eq : Z = V + (Z - V) := (add_sub_cancel V Z).symm
    have hexp := inexactSubprobObj_add n c α A b W U0 Δ V (Z - V)
    rw [← hZ_eq] at hexp
    have hG : G = -ζ := by
      calc G = (dcFirstGrad n c A b V - W + ζ + α • (V - U0) - Δ) - ζ := by dsimp [G]; module
        _ = -ζ := by rw [heq, zero_sub]
    have hinner : 0 ≤ inner ℝ G (Z - V) := by
      rw [hG, inner_neg_left, neg_nonneg]; exact hζ.2 Z hZ
    dsimp only [G] at hinner
    have hquad : 0 ≤ (1 / (n : ℝ)) * ‖A (Z - V)‖ ^ 2 + (α / 2) * ‖Z - V‖ ^ 2 := by positivity
    change inexactSubprobObj n c α A b W U0 Δ V ≤ inexactSubprobObj n c α A b W U0 Δ Z
    linarith

/-- Equivalence between constrained global optimality of `V` on `ProperCone.psdCone (Fin d)` for
`inexactSubprobObj` (together with `V ∈ ProperCone.psdCone (Fin d)`) and the PSD cone projection
fixed-point equation `V = (ProperCone.psdCone (Fin d)).proj ((1 - α) • V - (2 / n) • A^* (A V - b)
+ dualShiftPhi c α W U0 + Δ)` (`0 ≤ α`). -/
theorem isMinOn_inexactSubprobObj_iff_eq_psdCone_proj {d p : ℕ} {n : ℕ} {c α : ℝ} (hα : 0 ≤ α)
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {b : EuclideanSpace ℝ (Fin p)}
    {W U0 Δ V : Matrix.SymmFrobenius (Fin d)} :
    (V ∈ ProperCone.psdCone (Fin d) ∧
        IsMinOn (inexactSubprobObj n c α A b W U0 Δ) (ProperCone.psdCone (Fin d)) V) ↔
      V = (ProperCone.psdCone (Fin d)).proj
        ((1 - α) • V - (2 / (n : ℝ)) • A.adjoint (A V - b) + dualShiftPhi c α W U0 + Δ) := by
  set X := (1 - α) • V - (2 / (n : ℝ)) • A.adjoint (A V - b) + dualShiftPhi c α W U0 + Δ
  have hXV : X - V = -(dcFirstGrad n c A b V - W + α • (V - U0) - Δ) := by
    dsimp only [X]
    rw [dualShiftPhi_def, dcFirstGrad_def]
    module
  rw [ProperCone.eq_proj_iff_inner_le_zero, hXV]
  refine ⟨fun ⟨hV, hmin⟩ ↦ ⟨hV, ?_⟩, fun ⟨hV, hle⟩ ↦ ⟨hV, ?_⟩⟩
  · obtain ⟨ζ, hζ, heq⟩ := (isMinOn_inexactSubprobObj_psdCone_iff hα hV).mp hmin
    have hneg : -(dcFirstGrad n c A b V - W + α • (V - U0) - Δ) = ζ := by
      calc -(dcFirstGrad n c A b V - W + α • (V - U0) - Δ) =
            ζ - (dcFirstGrad n c A b V - W + ζ + α • (V - U0) - Δ) := by module
        _ = ζ := by rw [heq, sub_zero]
    rw [hneg]
    exact hζ.2
  · refine (isMinOn_inexactSubprobObj_psdCone_iff hα hV).mpr
      ⟨-(dcFirstGrad n c A b V - W + α • (V - U0) - Δ), ⟨hV, hle⟩, by module⟩

/-- Strong-convexity quadratic growth bound at the minimizer of `inexactSubprobObj` on
`ProperCone.psdCone (Fin d)`. -/
theorem inexactSubprobObj_ge_add_quad_of_isMinOn {d p : ℕ} {n : ℕ} {c α : ℝ} (hα : 0 ≤ α)
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {b : EuclideanSpace ℝ (Fin p)}
    {W U0 Δ V Z : Matrix.SymmFrobenius (Fin d)}
    (hV : V ∈ ProperCone.psdCone (Fin d))
    (hmin : IsMinOn (inexactSubprobObj n c α A b W U0 Δ) (ProperCone.psdCone (Fin d)) V)
    (hZ : Z ∈ ProperCone.psdCone (Fin d)) :
    inexactSubprobObj n c α A b W U0 Δ V + (α / 2) * ‖Z - V‖ ^ 2 ≤
      inexactSubprobObj n c α A b W U0 Δ Z := by
  obtain ⟨ζ, hζ, heq⟩ := (isMinOn_inexactSubprobObj_psdCone_iff hα hV).mp hmin
  have hexp := inexactSubprobObj_add n c α A b W U0 Δ V (Z - V)
  rw [add_sub_cancel] at hexp
  have hG : dcFirstGrad n c A b V - W + α • (V - U0) - Δ = -ζ := by
    calc dcFirstGrad n c A b V - W + α • (V - U0) - Δ =
          (dcFirstGrad n c A b V - W + ζ + α • (V - U0) - Δ) - ζ := by module
      _ = -ζ := by rw [heq, zero_sub]
  have hinner : 0 ≤ inner ℝ (dcFirstGrad n c A b V - W + α • (V - U0) - Δ) (Z - V) := by
    rw [hG, inner_neg_left, neg_nonneg]; exact hζ.2 Z hZ
  have hA : 0 ≤ (1 / (n : ℝ)) * ‖A (Z - V)‖ ^ 2 := by positivity
  linarith

/-- For every `0 < α`, `inexactSubprobObj n c α A b W U0 Δ` admits a unique global minimizer on
`ProperCone.psdCone (Fin d)`. -/
theorem existsUnique_isMinOn_inexactSubprobObj_psdCone {d p : ℕ} (n : ℕ) (c : ℝ) {α : ℝ}
    (hα : 0 < α)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p))
    (W U0 Δ : Matrix.SymmFrobenius (Fin d)) :
    ∃! V : Matrix.SymmFrobenius (Fin d),
      V ∈ ProperCone.psdCone (Fin d) ∧
        IsMinOn (inexactSubprobObj n c α A b W U0 Δ) (ProperCone.psdCone (Fin d)) V := by
  let f := inexactSubprobObj n c α A b W U0 Δ
  let K : Set (Matrix.SymmFrobenius (Fin d)) := ProperCone.psdCone (Fin d)
  have hf_cont : Continuous f := by
    dsimp only [f]
    rw [funext (inexactSubprobObj_def n c α A b W U0 Δ)]
    have hdc : Continuous (dcFirst n c A b) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasFDerivAt_dcFirst n c A b x).continuousAt
    fun_prop
  let G0 : Matrix.SymmFrobenius (Fin d) := dcFirstGrad n c A b U0 - W - Δ
  let M : ℝ := |f 0 - f U0| + 1
  let R0 : ℝ := (2 / α) * ‖G0‖ + Real.sqrt ((2 / α) * M) + 1
  let R : ℝ := ‖U0‖ + R0
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hR_pos : 0 ≤ R := by dsimp [R, R0]; positivity
  have hcompact : IsCompact (K ∩ Metric.closedBall 0 R) :=
    (isCompact_closedBall (0 : Matrix.SymmFrobenius (Fin d)) R).inter_left
      (ProperCone.psdCone (Fin d)).isClosed
  have h0_mem : (0 : Matrix.SymmFrobenius (Fin d)) ∈ K ∩ Metric.closedBall 0 R :=
    ⟨(ProperCone.psdCone (Fin d)).zero_mem, Metric.mem_closedBall_self hR_pos⟩
  obtain ⟨V, hV_inter, hV_min_ball⟩ := hcompact.exists_isMinOn ⟨0, h0_mem⟩ hf_cont.continuousOn
  have hV_min : IsMinOn f K V := by
    rw [isMinOn_iff]
    intro Z hZ
    by_cases hZR : Z ∈ Metric.closedBall 0 R
    · exact isMinOn_iff.mp hV_min_ball Z ⟨hZ, hZR⟩
    · have hV0 : f V ≤ f 0 := isMinOn_iff.mp hV_min_ball 0 h0_mem
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hZR
      set s : ℝ := ‖Z - U0‖
      have hs_gt : R0 < s := by
        have htri : ‖Z‖ ≤ ‖U0‖ + s := by
          simpa only [s, add_comm ‖U0‖] using norm_le_norm_sub_add Z U0
        dsimp only [R] at hZR
        linarith
      have hexp : f Z = f U0 + inner ℝ G0 (Z - U0) +
          (1 / (n : ℝ)) * ‖A (Z - U0)‖ ^ 2 + (α / 2) * s ^ 2 := by
        have h := inexactSubprobObj_add n c α A b W U0 Δ U0 (Z - U0)
        simpa only [f, G0, s, add_sub_cancel, sub_self, smul_zero, add_zero] using h
      have hcs : -‖G0‖ * s ≤ inner ℝ G0 (Z - U0) := by
        have := abs_real_inner_le_norm G0 (Z - U0)
        linarith [neg_abs_le (inner ℝ G0 (Z - U0))]
      have h1 : (2 / α) * ‖G0‖ < s := by
        dsimp only [R0] at hs_gt
        linarith [Real.sqrt_nonneg ((2 / α) * M)]
      have h2 : Real.sqrt ((2 / α) * M) < s - (2 / α) * ‖G0‖ := by
        dsimp only [R0] at hs_gt; linarith
      have hsq : (2 / α) * M < (s - (2 / α) * ‖G0‖) ^ 2 := by
        have hlt := pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at hlt
      have hmul : M < (α / 2) * (s - (2 / α) * ‖G0‖) ^ 2 := by
        have hm := mul_lt_mul_of_pos_left hsq (half_pos hα)
        have hc : (α / 2) * ((2 / α) * M) = M := by field_simp [hα.ne']
        rwa [hc] at hm
      have hquad : (α / 2) * (s - (2 / α) * ‖G0‖) ^ 2 ≤ (α / 2) * s ^ 2 - ‖G0‖ * s := by
        have hdiff : ((α / 2) * s ^ 2 - ‖G0‖ * s) - (α / 2) * (s - (2 / α) * ‖G0‖) ^ 2 =
            ‖G0‖ * (s - (2 / α) * ‖G0‖) := by field_simp [hα.ne']; ring
        have hnn : 0 ≤ ‖G0‖ * (s - (2 / α) * ‖G0‖) :=
          mul_nonneg (norm_nonneg G0) (sub_nonneg.mpr h1.le)
        linarith
      have hA_nn : 0 ≤ (1 / (n : ℝ)) * ‖A (Z - U0)‖ ^ 2 := by positivity
      have hf0_le : f 0 - f U0 < M := by dsimp [M]; linarith [le_abs_self (f 0 - f U0)]
      linarith
  refine ⟨V, ⟨hV_inter.1, hV_min⟩, fun V' ⟨hV'_mem, hV'_min⟩ ↦ ?_⟩
  have hgrow := inexactSubprobObj_ge_add_quad_of_isMinOn hα.le hV_inter.1 hV_min hV'_mem
  have hle' : f V' ≤ f V := isMinOn_iff.mp hV'_min V hV_inter.1
  have hsq0 : ‖V' - V‖ ^ 2 ≤ 0 := by
    have : (α / 2) * ‖V' - V‖ ^ 2 ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right this (half_pos hα)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (V' - V)]))

end Subproblem

end Papers.arxiv_2105_12389
