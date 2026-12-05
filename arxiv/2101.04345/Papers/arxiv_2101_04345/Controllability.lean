module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deyuan Meng, Yuxin Wu, "From Control to
   Mathematics-Part I: Controllability-Based Design for Iterative Methods in Solving Linear
   Equations", arXiv:2101.04345 (v1), https://arxiv.org/abs/2101.04345, DOI:
   https://doi.org/10.1109/TAC.2021.3115455. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04345.Basic

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Controllability, Stabilizability, and Decomposition in ILC (`arXiv:2101.04345v1`)

This module formalizes Section IV of Deyuan Meng and Yuxin Wu, *"From Control to
Mathematics--Part I: Controllability-Based Design for Iterative Methods in Solving Linear
Equations"* (`arXiv:2101.04345v1`, `tilc_s.tex`), together with the
spectral-radius invertibility and nilpotency lemmas needed for iteration-axis analysis:

1. **Controllable $k$-states and Kalman controllability subspaces**:
   `IsControllableState`, `controllabilitySubspace`,
   `uncontrollabilitySubspace`, direct-sum complement
   `isCompl_controllabilitySubspace_uncontrollabilitySubspace`, and exact
   characterizations of both subspaces (`uncontrollabilitySubspace_eq_ker_transpose`,
   `controllabilitySubspace_eq_range`).
2. **Controllability classification and $k$-stabilizability criteria**:
   `IsCompletelyControllable`, `IsIncompletelyControllable`,
   `IsCompletelyUncontrollable`, `controllability_trichotomy`,
   `IsKStabilizable`, closed-loop pole assignment
   `exists_closedLoop_eq_of_rank_eq`, and five-way controllability equivalence
   (`isCompletelyControllable_tfae`).
3. **Iteration-axis controllability decomposition**:
   `decompLinearEquiv`, controllable subsystem evolution
   `F₁_transpose_mulVec_errorState_succ`, invariant uncontrollable mode
   `F₂_transpose_mulVec_errorState_eq`, subsystem controllability
   `isCompletelyControllable_F₁_transpose_mul_G`, and decomposition of incompletely
   controllable error systems
   (`controllability_decomposition_of_incompletelyControllable`).
4. **Spectral-radius unit/nilpotency criteria and P-type ILC update law**:
   `isUnit_one_sub_of_spectralRadius_lt_one`,
   `pow_card_eq_zero_of_spectralRadius_eq_zero`,
   `isNilpotent_iff_spectralRadius_eq_zero`, `ilcInput`,
   `HasReducedGainCondition`, and `HasSubsystemGainCondition`.

## Main declarations

- `IsControllableState`, `controllabilitySubspace`,
  `uncontrollabilitySubspace`,
  `isCompl_controllabilitySubspace_uncontrollabilitySubspace`.
- `uncontrollabilitySubspace_eq_ker_transpose`,
  `controllabilitySubspace_eq_range` (``).
- `IsCompletelyControllable`, `IsIncompletelyControllable`,
  `IsCompletelyUncontrollable`, `controllability_trichotomy`,
  `IsKStabilizable`, `exists_closedLoop_eq_of_rank_eq`,
  `isCompletelyControllable_tfae`,
  `isCompletelyControllable_iff_isKStabilizable`,
  `isKStabilizable_iff_rank_eq` (``).
- `decompLinearEquiv`, `F₁_transpose_mulVec_errorState_succ`,
  `F₁_transpose_mulVec_errorState_eq`,
  `F₂_transpose_mulVec_errorState_eq`,
  `isCompletelyControllable_F₁_transpose_mul_G`,
  `isKStabilizable_F₁_transpose_mul_G`,
  `controllability_decomposition_of_incompletelyControllable` (``).
- `isUnit_one_sub_of_spectralRadius_lt_one`,
  `pow_card_eq_zero_of_spectralRadius_eq_zero`,
  `isNilpotent_iff_spectralRadius_eq_zero`,
  `ilcInput`, `HasReducedGainCondition`,
  `HasSubsystemGainCondition`.

## Source correspondence

- `tilc_s.tex` (`arXiv:2101.04345v1`):
  - Section IV-A (``, lines 344–435, ``, ``,
    ``, `\eqref{eq8}`–`\eqref{eq9}`).
  - Section IV-B (``, lines 437–536, ``, ``,
    `\eqref{eq10}`–`\eqref{e019}`).
  - Section V (``, lines 594–615, `\eqref{eq19}`–`\eqref{eq21}`):
    `ilcInput`, `HasReducedGainCondition`, `HasSubsystemGainCondition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_04345

open Filter Matrix
open scoped Topology InnerProductSpace

/-! ### Section IV-A: Controllable $k$-states and controllability subspaces -/

section ControllabilitySubspaces

variable {p q : ℕ}

/-- A $k$-state `β : Fin p → ℝ` is *controllable* for the iteration-axis error system
`E_{k+1} = E_k + G *ᵥ Ψ_k` if some finite control sequence `Ψ : ℕ → Fin q → ℝ` steers `β`
to `0` in `l : ℕ` steps. -/
def IsControllableState (G : Matrix (Fin p) (Fin q) ℝ) (β : Fin p → ℝ) : Prop :=
  ∃ (l : ℕ) (Ψ : ℕ → Fin q → ℝ), errorState G β Ψ l = 0

/-- Definitional unfolding of `IsControllableState`. -/
theorem isControllableState_def (G : Matrix (Fin p) (Fin q) ℝ) (β : Fin p → ℝ) :
    IsControllableState G β = ∃ (l : ℕ) (Ψ : ℕ → Fin q → ℝ), errorState G β Ψ l = 0 := by rfl

/-- Characterization of `IsControllableState`. -/
@[simp, grind =]
theorem isControllableState_iff {G : Matrix (Fin p) (Fin q) ℝ} {β : Fin p → ℝ} :
    IsControllableState G β ↔ ∃ (l : ℕ) (Ψ : ℕ → Fin q → ℝ), errorState G β Ψ l = 0 := by rfl

/-- The zero $k$-state is controllable in zero iterations. -/
theorem isControllableState_zero (G : Matrix (Fin p) (Fin q) ℝ) :
    IsControllableState G 0 :=
  ⟨0, 0, errorState_zero G 0 0⟩

/-- Sum characterization: `β` is controllable iff `β = -∑ j ∈ range l, G *ᵥ Ψ j` for some horizon
`l` and control sequence `Ψ`. -/
theorem isControllableState_iff_exists_sum_mulVec {G : Matrix (Fin p) (Fin q) ℝ} {β : Fin p → ℝ} :
    IsControllableState G β ↔
      ∃ (l : ℕ) (Ψ : ℕ → Fin q → ℝ), β = -∑ j ∈ Finset.range l, G *ᵥ Ψ j := by
  simp only [isControllableState_iff, errorState_eq_add_sum, add_eq_zero_iff_eq_neg]

/-- Range membership characterization: `β` is controllable iff `β ∈ LinearMap.range G.mulVecLin`. -/
theorem isControllableState_iff_mem_range {G : Matrix (Fin p) (Fin q) ℝ} {β : Fin p → ℝ} :
    IsControllableState G β ↔ β ∈ LinearMap.range G.mulVecLin := by
  rw [isControllableState_iff_exists_sum_mulVec]
  refine ⟨fun ⟨l, Ψ, hβ⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · refine ⟨-∑ j ∈ Finset.range l, Ψ j, ?_⟩
    have hsum : G *ᵥ (∑ j ∈ Finset.range l, Ψ j) = ∑ j ∈ Finset.range l, G *ᵥ Ψ j :=
      map_sum G.mulVecLin Ψ (Finset.range l)
    rw [mulVecLin_apply, mulVec_neg, hsum]
    exact hβ.symm
  · refine ⟨1, fun _ ↦ -u, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, mulVec_neg, neg_neg]
    exact hu.symm

/-- Equivalence between `IsControllableState G β` and membership in the Kalman reachable
submodule `Matrix.reachableSubmodule 1 G`. -/
theorem isControllableState_iff_mem_reachableSubmodule {G : Matrix (Fin p) (Fin q) ℝ}
    {β : Fin p → ℝ} :
    IsControllableState G β ↔ β ∈ Matrix.reachableSubmodule 1 G := by
  rw [isControllableState_iff_mem_range]
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ Matrix.mulVec_mem_reachableSubmodule 1 G u, fun h ↦ ?_⟩
  obtain ⟨l, Ψ, htraj⟩ := Matrix.mem_reachableSubmodule_iff_exists_control.mp h
  have hctrl : errorState G (-β) Ψ l = 0 := by
    rw [errorState_eq_add_sum, neg_add_eq_zero]
    simpa [Matrix.controlTrajectory_eq_pow_add_sum] using htraj.symm
  obtain ⟨u, hu⟩ := isControllableState_iff_mem_range.mp ⟨l, Ψ, hctrl⟩
  refine ⟨-u, ?_⟩
  rw [mulVecLin_apply, mulVec_neg]
  exact neg_eq_iff_eq_neg.mpr hu

/-- The *controllability subspace* $\mathcal{C}_C \subseteq \mathbb{R}^p$ consisting of all
controllable $k$-states of `E_{k+1} = E_k + G *ᵥ Ψ_k`. -/
def controllabilitySubspace (G : Matrix (Fin p) (Fin q) ℝ) : Submodule ℝ (Fin p → ℝ) where
  carrier := { β | IsControllableState G β }
  zero_mem' := isControllableState_zero G
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, isControllableState_iff_mem_range] at hx hy ⊢
    exact add_mem hx hy
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq, isControllableState_iff_mem_range] at hx ⊢
    exact Submodule.smul_mem _ c hx

/-- Definitional unfolding of `controllabilitySubspace`. -/
theorem controllabilitySubspace_def (G : Matrix (Fin p) (Fin q) ℝ) :
    controllabilitySubspace G =
      { carrier := { β | IsControllableState G β }
        zero_mem' := isControllableState_zero G
        add_mem' := fun hx hy ↦
          isControllableState_iff_mem_range.mpr
            (add_mem (isControllableState_iff_mem_range.mp hx)
              (isControllableState_iff_mem_range.mp hy))
        smul_mem' := fun c _ hx ↦
          isControllableState_iff_mem_range.mpr
            (Submodule.smul_mem _ c (isControllableState_iff_mem_range.mp hx)) } := by rfl

/-- Membership characterization for `controllabilitySubspace`. -/
@[simp, grind =]
theorem mem_controllabilitySubspace_iff {G : Matrix (Fin p) (Fin q) ℝ} {β : Fin p → ℝ} :
    β ∈ controllabilitySubspace G ↔ IsControllableState G β := by rfl

/-- The controllability subspace coincides with `LinearMap.range G.mulVecLin`. -/
theorem controllabilitySubspace_eq_range (G : Matrix (Fin p) (Fin q) ℝ) :
    controllabilitySubspace G = LinearMap.range G.mulVecLin := by
  ext β
  rw [mem_controllabilitySubspace_iff, isControllableState_iff_mem_range]

/-- `controllabilitySubspace G` coincides with `Matrix.reachableSubmodule 1 G`. -/
theorem controllabilitySubspace_eq_reachableSubmodule (G : Matrix (Fin p) (Fin q) ℝ) :
    controllabilitySubspace G = Matrix.reachableSubmodule 1 G := by
  ext β
  rw [mem_controllabilitySubspace_iff, isControllableState_iff_mem_reachableSubmodule]

/-- The *uncontrollability subspace* $\mathcal{C}_{NC} = \mathcal{C}_C^{\bot} \subseteq
\mathbb{R}^p$ with respect to the Euclidean dot product. -/
def uncontrollabilitySubspace (G : Matrix (Fin p) (Fin q) ℝ) : Submodule ℝ (Fin p → ℝ) where
  carrier := { α | ∀ β ∈ controllabilitySubspace G, α ⬝ᵥ β = 0 }
  zero_mem' β _ := zero_dotProduct β
  add_mem' {x y} hx hy β hβ := by
    rw [add_dotProduct, hx β hβ, hy β hβ, add_zero]
  smul_mem' c {x} hx β hβ := by
    rw [smul_dotProduct, hx β hβ, smul_eq_mul, mul_zero]

/-- Membership characterization for `uncontrollabilitySubspace`. -/
@[simp, grind =]
theorem mem_uncontrollabilitySubspace_iff {G : Matrix (Fin p) (Fin q) ℝ} {α : Fin p → ℝ} :
    α ∈ uncontrollabilitySubspace G ↔ ∀ β ∈ controllabilitySubspace G, α ⬝ᵥ β = 0 := by rfl

/-- The uncontrollability subspace coincides with `LinearMap.ker Gᵀ.mulVecLin`. -/
theorem uncontrollabilitySubspace_eq_ker_transpose (G : Matrix (Fin p) (Fin q) ℝ) :
    uncontrollabilitySubspace G = LinearMap.ker Gᵀ.mulVecLin := by
  ext α
  rw [mem_uncontrollabilitySubspace_iff, controllabilitySubspace_eq_range, LinearMap.mem_ker,
    mulVecLin_apply]
  refine ⟨fun h ↦ ?_, fun h y ⟨u, hu⟩ ↦ ?_⟩
  · ext j
    have hj := h (G *ᵥ Pi.single j 1) ⟨Pi.single j 1, rfl⟩
    rw [dotProduct_comm] at hj
    simpa [mulVec, dotProduct, Pi.single_apply, mul_comm] using hj
  · rw [← hu, mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, h, zero_dotProduct]

/-- Direct-sum decomposition $\mathcal{C}_C \oplus \mathcal{C}_{NC} = \mathbb{R}^p$. -/
theorem isCompl_controllabilitySubspace_uncontrollabilitySubspace
    (G : Matrix (Fin p) (Fin q) ℝ) :
    IsCompl (controllabilitySubspace G) (uncontrollabilitySubspace G) := by
  obtain ⟨d⟩ := exists_columnSpaceDecomp G
  have hF₂ : uncontrollabilitySubspace G = LinearMap.range d.F₂.mulVecLin := by
    ext α
    rw [mem_uncontrollabilitySubspace_iff, controllabilitySubspace_eq_range]
    exact orthogonal_range_mulVecLin d α
  rw [controllabilitySubspace_eq_range, hF₂]
  exact isCompl_range_G_range_F₂ d

/-- Dimension of `controllabilitySubspace G` equals `G.rank`. -/
theorem finrank_controllabilitySubspace (G : Matrix (Fin p) (Fin q) ℝ) :
    Module.finrank ℝ (controllabilitySubspace G) = G.rank := by
  rw [controllabilitySubspace_eq_range, ← Matrix.rank]

/-- Dimension of `uncontrollabilitySubspace G` equals `p - G.rank`. -/
theorem finrank_uncontrollabilitySubspace (G : Matrix (Fin p) (Fin q) ℝ) :
    Module.finrank ℝ (uncontrollabilitySubspace G) = p - G.rank := by
  have hcompl := isCompl_controllabilitySubspace_uncontrollabilitySubspace G
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (controllabilitySubspace G) (uncontrollabilitySubspace G)
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    finrank_controllabilitySubspace, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
  omega

/-- The error system `E_{k+1} = E_k + G *ᵥ Ψ_k` is *completely controllable* if every nonzero
$k$-state in $\mathbb{R}^p$ is controllable. -/
def IsCompletelyControllable (G : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∀ β : Fin p → ℝ, β ≠ 0 → IsControllableState G β

/-- Definitional unfolding of `IsCompletelyControllable`. -/
theorem isCompletelyControllable_def (G : Matrix (Fin p) (Fin q) ℝ) :
    IsCompletelyControllable G = ∀ β : Fin p → ℝ, β ≠ 0 → IsControllableState G β := by rfl

/-- Characterization of `IsCompletelyControllable`. -/
@[simp, grind =]
theorem isCompletelyControllable_iff {G : Matrix (Fin p) (Fin q) ℝ} :
    IsCompletelyControllable G ↔ ∀ β : Fin p → ℝ, β ≠ 0 → IsControllableState G β := by rfl

/-- The error system `E_{k+1} = E_k + G *ᵥ Ψ_k` is *incompletely controllable* if some nonzero
$k$-state is controllable and some nonzero $k$-state is not controllable. -/
def IsIncompletelyControllable (G : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  (∃ β : Fin p → ℝ, β ≠ 0 ∧ IsControllableState G β) ∧
    (∃ β : Fin p → ℝ, β ≠ 0 ∧ ¬ IsControllableState G β)

/-- Definitional unfolding of `IsIncompletelyControllable`. -/
theorem isIncompletelyControllable_def (G : Matrix (Fin p) (Fin q) ℝ) :
    IsIncompletelyControllable G =
      ((∃ β : Fin p → ℝ, β ≠ 0 ∧ IsControllableState G β) ∧
        (∃ β : Fin p → ℝ, β ≠ 0 ∧ ¬ IsControllableState G β)) := by rfl

/-- The error system `E_{k+1} = E_k + G *ᵥ Ψ_k` is *completely uncontrollable* if no nonzero
$k$-state in $\mathbb{R}^p$ is controllable. -/
def IsCompletelyUncontrollable (G : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∀ β : Fin p → ℝ, β ≠ 0 → ¬ IsControllableState G β

/-- Definitional unfolding of `IsCompletelyUncontrollable`. -/
theorem isCompletelyUncontrollable_def (G : Matrix (Fin p) (Fin q) ℝ) :
    IsCompletelyUncontrollable G = ∀ β : Fin p → ℝ, β ≠ 0 → ¬ IsControllableState G β := by rfl

/-- Characterization of `IsCompletelyControllable G` as `controllabilitySubspace G = ⊤`. -/
theorem isCompletelyControllable_iff_controllabilitySubspace_eq_top
    {G : Matrix (Fin p) (Fin q) ℝ} :
    IsCompletelyControllable G ↔ controllabilitySubspace G = ⊤ := by
  rw [isCompletelyControllable_iff, Submodule.eq_top_iff']
  refine ⟨fun h β ↦ ?_, fun h β _ ↦ mem_controllabilitySubspace_iff.mp (h β)⟩
  by_cases hβ : β = 0
  · subst hβ
    exact (controllabilitySubspace G).zero_mem
  · exact mem_controllabilitySubspace_iff.mpr (h β hβ)

/-- Equivalence between `IsCompletelyControllable G` and Kalman controllability
`Matrix.IsControllable 1 G`. -/
theorem isCompletelyControllable_iff_matrix_isControllable {G : Matrix (Fin p) (Fin q) ℝ} :
    IsCompletelyControllable G ↔ Matrix.IsControllable 1 G := by
  rw [isCompletelyControllable_iff_controllabilitySubspace_eq_top,
    controllabilitySubspace_eq_reachableSubmodule, Matrix.isControllable_iff]

/-- Rank characterization `IsCompletelyControllable G ↔ G.rank = p`. -/
theorem isCompletelyControllable_iff_rank_eq {G : Matrix (Fin p) (Fin q) ℝ} :
    IsCompletelyControllable G ↔ G.rank = p := by
  rw [isCompletelyControllable_iff_controllabilitySubspace_eq_top,
    controllabilitySubspace_eq_range, LinearMap.range_eq_top]
  have hsurj : Function.Surjective G.mulVec ↔ G.rank = p := by
    simpa using mulVec_surjective_iff_rank_eq_card (M := G)
  exact hsurj

/-- Characterization `IsCompletelyUncontrollable G ↔ G = 0`. -/
theorem isCompletelyUncontrollable_iff_eq_zero {G : Matrix (Fin p) (Fin q) ℝ} :
    IsCompletelyUncontrollable G ↔ G = 0 := by
  simp_rw [isCompletelyUncontrollable_def, isControllableState_iff_mem_range]
  refine ⟨fun h ↦ ?_, fun hG β hβ hmem ↦ ?_⟩
  · ext i j
    have hj := h (G *ᵥ Pi.single j 1)
    by_cases hcol : G *ᵥ Pi.single j 1 = 0
    · simpa [mulVec, dotProduct, Pi.single_apply] using congr_fun hcol i
    · exact absurd ⟨Pi.single j 1, rfl⟩ (hj hcol)
  · subst hG
    obtain ⟨u, rfl⟩ := hmem
    exact hβ (by simp)

private lemma rank_eq_zero_iff_eq_zero (G : Matrix (Fin p) (Fin q) ℝ) :
    G.rank = 0 ↔ G = 0 := by
  refine ⟨fun h ↦ isCompletelyUncontrollable_iff_eq_zero.1 fun β hβ hctrl ↦ ?_,
    fun h ↦ by simp [h]⟩
  have hbot : LinearMap.range G.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h
  exact hβ (by simpa [hbot] using isControllableState_iff_mem_range.1 hctrl)

/-- Rank characterization `IsIncompletelyControllable G ↔ 0 < G.rank ∧ G.rank < p`. -/
theorem isIncompletelyControllable_iff_rank {G : Matrix (Fin p) (Fin q) ℝ} :
    IsIncompletelyControllable G ↔ 0 < G.rank ∧ G.rank < p := by
  rw [isIncompletelyControllable_def]
  have h1 : (∃ β : Fin p → ℝ, β ≠ 0 ∧ IsControllableState G β) ↔ 0 < G.rank := by
    rw [← not_iff_not, not_exists, Nat.not_lt, Nat.le_zero, rank_eq_zero_iff_eq_zero G,
      ← isCompletelyUncontrollable_iff_eq_zero, isCompletelyUncontrollable_def]
    push Not
    rfl
  have h2 : (∃ β : Fin p → ℝ, β ≠ 0 ∧ ¬ IsControllableState G β) ↔ G.rank < p := by
    have hle : G.rank ≤ p := by simpa using rank_le_card_height G
    rw [← not_iff_not, not_exists]
    push Not
    rw [← isCompletelyControllable_iff, isCompletelyControllable_iff_rank_eq]
    omega
  exact and_congr h1 h2

/-- Exhaustive controllability trichotomy: every error system `E_{k+1} = E_k + G *ᵥ Ψ_k` is
completely controllable, incompletely controllable, or completely uncontrollable. -/
theorem controllability_trichotomy (G : Matrix (Fin p) (Fin q) ℝ) :
    IsCompletelyControllable G ∨ IsIncompletelyControllable G ∨ IsCompletelyUncontrollable G := by
  rw [isCompletelyControllable_iff_rank_eq, isIncompletelyControllable_iff_rank,
    isCompletelyUncontrollable_iff_eq_zero, ← rank_eq_zero_iff_eq_zero G]
  have hle : G.rank ≤ p := by simpa using rank_le_card_height G
  omega

end ControllabilitySubspaces

/-! ### Section IV-B: $k$-Stabilizability, pole assignment, and controllability decomposition -/

section StabilizabilityAndDecomposition

variable {p q m : ℕ}

/-- The error system `E_{k+1} = E_k + G *ᵥ Ψ_k` is *$k$-stabilizable* if there exists a $k$-state
feedback gain `K : Matrix (Fin q) (Fin p) ℝ` such that `IsKStable G K`. -/
def IsKStabilizable (G : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∃ K : Matrix (Fin q) (Fin p) ℝ, IsKStable G K

/-- Definitional unfolding of `IsKStabilizable`. -/
theorem isKStabilizable_def (G : Matrix (Fin p) (Fin q) ℝ) :
    IsKStabilizable G = ∃ K : Matrix (Fin q) (Fin p) ℝ, IsKStable G K := by rfl

/-- Characterization of `IsKStabilizable`. -/
@[simp, grind =]
theorem isKStabilizable_iff {G : Matrix (Fin p) (Fin q) ℝ} :
    IsKStabilizable G ↔ ∃ K : Matrix (Fin q) (Fin p) ℝ, IsKStable G K := by rfl

/-- Equivalence between `IsKStabilizable G` and `Matrix.IsStabilizable 1 G`. -/
theorem isKStabilizable_iff_matrix_isStabilizable {G : Matrix (Fin p) (Fin q) ℝ} :
    IsKStabilizable G ↔ Matrix.IsStabilizable (1 : Matrix (Fin p) (Fin p) ℝ) G := by
  rw [isKStabilizable_iff, Matrix.isStabilizable_iff]
  simp only [isKStable_iff]

/-- Any full-row-rank real matrix `M : Matrix (Fin m) (Fin q) ℝ` has an invertible Gram matrix
`M * Mᵀ`. -/
theorem isUnit_self_mul_transpose_of_rank_eq {M : Matrix (Fin m) (Fin q) ℝ} (hM : M.rank = m) :
    IsUnit (M * Mᵀ) := by
  have hcard : M.rank = Fintype.card (Fin m) := by simpa using hM
  simpa using (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card M).2 hcard

/-- Any full-row-rank real matrix `M : Matrix (Fin m) (Fin q) ℝ` admits a right inverse
`R = Mᵀ * (M * Mᵀ)⁻¹` with `M * R = 1`. -/
theorem exists_mul_eq_one_of_rank_eq {M : Matrix (Fin m) (Fin q) ℝ} (hM : M.rank = m) :
    ∃ R : Matrix (Fin q) (Fin m) ℝ, M * R = 1 := by
  have hdet : IsUnit (M * Mᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_self_mul_transpose_of_rank_eq hM)
  refine ⟨Mᵀ * (M * Mᵀ)⁻¹, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]

/-- Exact closed-loop matrix assignment: if `M : Matrix (Fin m) (Fin q) ℝ` has full row rank
`M.rank = m`, then for any target matrix `B : Matrix (Fin m) (Fin m) ℝ`, setting
`K = Mᵀ * (M * Mᵀ)⁻¹ * (1 - B)` yields `1 - M * K = B`. -/
theorem exists_closedLoop_eq_of_rank_eq {M : Matrix (Fin m) (Fin q) ℝ} (hM : M.rank = m)
    (B : Matrix (Fin m) (Fin m) ℝ) :
    ∃ K : Matrix (Fin q) (Fin m) ℝ, 1 - M * K = B := by
  obtain ⟨R, hR⟩ := exists_mul_eq_one_of_rank_eq hM
  refine ⟨R * (1 - B), ?_⟩
  rw [← Matrix.mul_assoc, hR, Matrix.one_mul, sub_sub_cancel]

/-- Spectral radius strictly below `1` implies `1 - N` is a unit (`IsUnit (1 - N)`). -/
theorem isUnit_one_sub_of_spectralRadius_lt_one {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (h : spectralRadius ℂ (N.map Complex.ofRealHom) < 1) :
    IsUnit (1 - N) := by
  have hss : N.IsSchurStable := by
    have hK : IsKStable (1 : Matrix (Fin n) (Fin n) ℝ) (1 - N) :=
      isKStable_iff_spectralRadius_lt_one.2 (by simpa [sub_sub_cancel] using h)
    simpa [isKStable_iff] using hK
  have hspec := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.1 hss
  have h1_notMem : (1 : ℂ) ∉ spectrum ℂ (N.map Complex.ofRealHom) := fun hmem ↦ by
    have hlt := hspec 1 hmem
    norm_num at hlt
  rw [spectrum.notMem_iff] at h1_notMem
  have hsub : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) 1 - N.map Complex.ofRealHom) =
      (1 - N).map Complex.ofRealHom := by
    ext i j
    simp [Matrix.one_apply, apply_ite]
  rw [hsub] at h1_notMem
  have hdetℂ : ((1 - N).map Complex.ofRealHom).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 h1_notMem).ne_zero
  have hdetℝ : (1 - N).det ≠ 0 := fun h0 ↦ by
    have h0' : ((1 - N).map Complex.ofRealHom).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    exact hdetℂ h0'
  exact (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hdetℝ)

/-- If a gain `K` renders `E_{k+1} = E_k + G *ᵥ Ψ_k` $k$-stable, then `G` has full row rank
`G.rank = p`. -/
theorem rank_eq_of_isKStable {G : Matrix (Fin p) (Fin q) ℝ} {K : Matrix (Fin q) (Fin p) ℝ}
    (hK : IsKStable G K) :
    G.rank = p := by
  have hsr : spectralRadius ℂ ((1 - G * K).map Complex.ofRealHom) < 1 :=
    isKStable_iff_spectralRadius_lt_one.1 hK
  have hunit : IsUnit (G * K) := by
    simpa [sub_sub_cancel] using isUnit_one_sub_of_spectralRadius_lt_one hsr
  have hdet : (G * K).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (G * K)).1 hunit).ne_zero
  have hrGK : (G * K).rank = p := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  refine le_antisymm (by simpa using rank_le_card_height G) ?_
  calc p = (G * K).rank := hrGK.symm
    _ ≤ G.rank := rank_mul_le_left G K

/-- If `G` has full row rank `G.rank = p`, then `E_{k+1} = E_k + G *ᵥ Ψ_k` is $k$-stabilizable. -/
theorem isKStabilizable_of_rank_eq {G : Matrix (Fin p) (Fin q) ℝ} (hG : G.rank = p) :
    IsKStabilizable G := by
  obtain ⟨K, hK⟩ := exists_closedLoop_eq_of_rank_eq hG 0
  refine ⟨K, isKStable_iff.2 ?_⟩
  rw [hK]
  exact Matrix.isSchurStable_zero

/-- Five-way equivalence characterizing complete controllability of `E_{k+1} = E_k + G *ᵥ Ψ_k`:
1. `IsCompletelyControllable G`
2. `IsKStabilizable G`
3. `G.rank = p`
4. `Matrix.IsControllable (1 : Matrix (Fin p) (Fin p) ℝ) G`
5. `Matrix.IsStabilizable (1 : Matrix (Fin p) (Fin p) ℝ) G`. -/
theorem isCompletelyControllable_tfae (G : Matrix (Fin p) (Fin q) ℝ) :
    List.TFAE [
      IsCompletelyControllable G,
      IsKStabilizable G,
      G.rank = p,
      Matrix.IsControllable (1 : Matrix (Fin p) (Fin p) ℝ) G,
      Matrix.IsStabilizable (1 : Matrix (Fin p) (Fin p) ℝ) G
    ] := by
  tfae_have 1 ↔ 3 := isCompletelyControllable_iff_rank_eq
  tfae_have 2 → 3 := fun ⟨_, hK⟩ ↦ rank_eq_of_isKStable hK
  tfae_have 3 → 2 := isKStabilizable_of_rank_eq
  tfae_have 1 ↔ 4 := isCompletelyControllable_iff_matrix_isControllable
  tfae_have 2 ↔ 5 := isKStabilizable_iff_matrix_isStabilizable
  tfae_finish

/-- Equivalence `IsCompletelyControllable G ↔ IsKStabilizable G`. -/
theorem isCompletelyControllable_iff_isKStabilizable (G : Matrix (Fin p) (Fin q) ℝ) :
    IsCompletelyControllable G ↔ IsKStabilizable G :=
  (isCompletelyControllable_tfae G).out 1 2

/-- Equivalence `IsKStabilizable G ↔ G.rank = p`. -/
theorem isKStabilizable_iff_rank_eq (G : Matrix (Fin p) (Fin q) ℝ) :
    IsKStabilizable G ↔ G.rank = p :=
  (isCompletelyControllable_tfae G).out 2 3

/-- State-space similarity transformation `e ↦ (d.F₁ᵀ *ᵥ e, d.F₂ᵀ *ᵥ e)` associated with a
`ColumnSpaceDecomp G m`, with explicit inverse `(eC, eNC) ↦ d.H₁ *ᵥ eC + d.H₂ *ᵥ eNC`. -/
def decompLinearEquiv {G : Matrix (Fin p) (Fin q) ℝ} (d : ColumnSpaceDecomp G m) :
    (Fin p → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) × (Fin (p - m) → ℝ) where
  toFun e := (d.F₁ᵀ *ᵥ e, d.F₂ᵀ *ᵥ e)
  invFun v := d.H₁ *ᵥ v.1 + d.H₂ *ᵥ v.2
  left_inv e := by
    have h1 : (d.H₁ * d.F₁ᵀ + d.H₂ * d.F₂ᵀ) *ᵥ e = e := by
      rw [d.H₁_F₁_add_H₂_F₂, Matrix.one_mulVec]
    simpa [Matrix.add_mulVec, ← mulVec_mulVec] using h1
  right_inv v := by
    ext i
    · have h1 : d.F₁ᵀ *ᵥ (d.H₁ *ᵥ v.1 + d.H₂ *ᵥ v.2) = v.1 := by
        rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, d.F₁_transpose_mul_H₁,
          d.F₁_transpose_mul_H₂, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
      exact congr_fun h1 i
    · have h2 : d.F₂ᵀ *ᵥ (d.H₁ *ᵥ v.1 + d.H₂ *ᵥ v.2) = v.2 := by
        rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, d.F₂_transpose_mul_H₁,
          d.F₂_transpose_mul_H₂, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
      exact congr_fun h2 i
  map_add' x y := by
    ext i <;> simp [mulVec_add]
  map_smul' c x := by
    ext i <;> simp [mulVec_smul]

/-- Forward evaluation of `decompLinearEquiv`. -/
@[simp]
theorem decompLinearEquiv_apply {G : Matrix (Fin p) (Fin q) ℝ} (d : ColumnSpaceDecomp G m)
    (e : Fin p → ℝ) :
    decompLinearEquiv d e = (d.F₁ᵀ *ᵥ e, d.F₂ᵀ *ᵥ e) := by rfl

/-- Inverse evaluation of `decompLinearEquiv`. -/
@[simp]
theorem decompLinearEquiv_symm_apply {G : Matrix (Fin p) (Fin q) ℝ} (d : ColumnSpaceDecomp G m)
    (v : (Fin m → ℝ) × (Fin (p - m) → ℝ)) :
    (decompLinearEquiv d).symm v = d.H₁ *ᵥ v.1 + d.H₂ *ᵥ v.2 := by rfl

/-- Controllable subsystem recursion:
`d.F₁ᵀ *ᵥ E_{k+1} = d.F₁ᵀ *ᵥ E_k + (d.F₁ᵀ * G) *ᵥ Ψ_k`. -/
theorem F₁_transpose_mulVec_errorState_succ {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) (E₀ : Fin p → ℝ) (Ψ : ℕ → Fin q → ℝ) (k : ℕ) :
    d.F₁ᵀ *ᵥ errorState G E₀ Ψ (k + 1) =
      d.F₁ᵀ *ᵥ errorState G E₀ Ψ k + (d.F₁ᵀ * G) *ᵥ Ψ k := by
  rw [errorState_succ, mulVec_add, mulVec_mulVec]

/-- Closed-form equivalence
`d.F₁ᵀ *ᵥ errorState G E₀ Ψ k = errorState (d.F₁ᵀ * G) (d.F₁ᵀ *ᵥ E₀) Ψ k`. -/
theorem F₁_transpose_mulVec_errorState_eq {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) (E₀ : Fin p → ℝ) (Ψ : ℕ → Fin q → ℝ) (k : ℕ) :
    d.F₁ᵀ *ᵥ errorState G E₀ Ψ k = errorState (d.F₁ᵀ * G) (d.F₁ᵀ *ᵥ E₀) Ψ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [F₁_transpose_mulVec_errorState_succ, ih, errorState_succ]

/-- Uncontrollable subsystem invariance:
`d.F₂ᵀ *ᵥ errorState G E₀ Ψ k = d.F₂ᵀ *ᵥ E₀` for all `k : ℕ`. -/
@[simp]
theorem F₂_transpose_mulVec_errorState_eq {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) (E₀ : Fin p → ℝ) (Ψ : ℕ → Fin q → ℝ) (k : ℕ) :
    d.F₂ᵀ *ᵥ errorState G E₀ Ψ k = d.F₂ᵀ *ᵥ E₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [errorState_succ, mulVec_add, mulVec_mulVec, d.F₂_transpose_mul_G, zero_mulVec,
      add_zero, ih]

/-- The reduced controllable subsystem with transfer matrix `d.F₁ᵀ * G : Matrix (Fin m) (Fin q) ℝ`
is completely controllable. -/
theorem isCompletelyControllable_F₁_transpose_mul_G {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) :
    IsCompletelyControllable (d.F₁ᵀ * G) :=
  isCompletelyControllable_iff_rank_eq.2 d.rank_F₁_transpose_mul_G

/-- The reduced controllable subsystem with transfer matrix `d.F₁ᵀ * G` is $k$-stabilizable. -/
theorem isKStabilizable_F₁_transpose_mul_G {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) :
    IsKStabilizable (d.F₁ᵀ * G) :=
  isKStabilizable_of_rank_eq d.rank_F₁_transpose_mul_G

/-- When `E_{k+1} = E_k + G *ᵥ Ψ_k` is incompletely controllable, there exists a
`ColumnSpaceDecomp G G.rank` (with `0 < G.rank < p`) whose nonsingular linear transformation
`decompLinearEquiv d` decomposes the dynamics into a completely controllable `G.rank`-dimensional
subsystem and a static `(p - G.rank)`-dimensional uncontrollable subsystem. -/
theorem controllability_decomposition_of_incompletelyControllable
    {G : Matrix (Fin p) (Fin q) ℝ} (hinc : IsIncompletelyControllable G) :
    ∃ d : ColumnSpaceDecomp G G.rank,
      (0 < G.rank ∧ G.rank < p) ∧
      (∀ (E₀ : Fin p → ℝ) (Ψ : ℕ → Fin q → ℝ) (k : ℕ),
        d.F₁ᵀ *ᵥ errorState G E₀ Ψ (k + 1) =
          d.F₁ᵀ *ᵥ errorState G E₀ Ψ k + (d.F₁ᵀ * G) *ᵥ Ψ k) ∧
      (∀ (E₀ : Fin p → ℝ) (Ψ : ℕ → Fin q → ℝ) (k : ℕ),
        d.F₂ᵀ *ᵥ errorState G E₀ Ψ k = d.F₂ᵀ *ᵥ E₀) ∧
      IsCompletelyControllable (d.F₁ᵀ * G) := by
  obtain ⟨d⟩ := exists_columnSpaceDecomp G
  exact ⟨d, isIncompletelyControllable_iff_rank.1 hinc,
    F₁_transpose_mulVec_errorState_succ d, F₂_transpose_mulVec_errorState_eq d,
    isCompletelyControllable_F₁_transpose_mul_G d⟩

/-- Concrete non-degenerate witness of an incompletely controllable nonzero non-square transfer
matrix `G : Matrix (Fin 2) (Fin 3) ℝ` of rank `1`. -/
theorem exists_isIncompletelyControllable_witness :
    ∃ G : Matrix (Fin 2) (Fin 3) ℝ, IsIncompletelyControllable G ∧ G ≠ 0 ∧ G.rank = 1 := by
  let G : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 0, 0]]
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let B : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 0, 1]]
  have hG_ne : G ≠ 0 := by
    intro h0
    have h00 : G 0 0 = 0 := congr_fun (congr_fun h0 0) 0
    norm_num [G] at h00
  have hG_eq : G = A * B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, A, B, Matrix.mul_apply]
  have hrank_pos : 0 < G.rank :=
    Nat.pos_of_ne_zero (mt (rank_eq_zero_iff_eq_zero G).1 hG_ne)
  have hrank_le : G.rank ≤ 1 := by
    calc G.rank = (A * B).rank := by rw [hG_eq]
      _ ≤ B.rank := rank_mul_le_right A B
      _ ≤ Fintype.card (Fin 1) := rank_le_card_height B
      _ = 1 := Fintype.card_fin 1
  have hrank : G.rank = 1 := by omega
  exact ⟨G, isIncompletelyControllable_iff_rank.2 (by omega), hG_ne, hrank⟩

/-- Concrete non-degenerate witness of a `k`-stabilizing gain `K` for a full-row-rank matrix
`G : Matrix (Fin 2) (Fin 3) ℝ` with nonzero closed-loop matrix `1 - G * K ≠ 0`. -/
theorem exists_isKStable_nondegenerate_witness :
    ∃ (G : Matrix (Fin 2) (Fin 3) ℝ) (K : Matrix (Fin 3) (Fin 2) ℝ),
      IsKStable G K ∧ 1 - G * K ≠ 0 ∧ G.rank = 2 := by
  let G : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 0]]
  let K : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 1 / 2], ![0, 0]]
  have hcl : 1 - G * K = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, K] <;> norm_num
  have hcl_ne : 1 - G * K ≠ 0 := by
    intro h0
    have h00 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - G * K) 0 0 = 0 :=
      congr_fun (congr_fun h0 0) 0
    rw [hcl] at h00
    norm_num at h00
  have hK : IsKStable G K := by
    rw [isKStable_iff, Matrix.isSchurStable_iff]
    have hpow : ∀ k : ℕ, (1 - G * K) ^ k = ((1 / 2 : ℝ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro k
      rw [hcl, smul_pow, one_pow]
    simp_rw [hpow]
    have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_smul] using hlim.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
  exact ⟨G, K, hK, hcl_ne, rank_eq_of_isKStable hK⟩

end StabilizabilityAndDecomposition

/-! ### Spectral radius zero, nilpotency, and P-type ILC update law -/

section SpectralNilpotency

open scoped Matrix.Norms.Frobenius

/-- By Cayley–Hamilton, if `spectralRadius ℂ (N.map Complex.ofRealHom) = 0` for
`N : Matrix (Fin n) (Fin n) ℝ`, then `N ^ n = 0`. -/
theorem pow_card_eq_zero_of_spectralRadius_eq_zero {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hsr : spectralRadius ℂ (N.map Complex.ofRealHom) = 0) :
    N ^ n = 0 := by
  let Nℂ : Matrix (Fin n) (Fin n) ℂ := N.map Complex.ofRealHom
  have hspec0 : ∀ μ ∈ spectrum ℂ Nℂ, μ = 0 := by
    intro μ hμ
    by_contra hne
    have hμ_pos : 0 < ‖μ‖ / 2 := div_pos (norm_pos_iff.mpr hne) zero_lt_two
    let r : NNReal := ⟨‖μ‖ / 2, hμ_pos.le⟩
    have hr_lt : spectralRadius ℂ Nℂ < r := by
      rw [hsr]
      exact ENNReal.coe_pos.2 (Subtype.mk_lt_mk.2 hμ_pos)
    have hr_le : (r : ENNReal) ≤ ‖μ‖₊ :=
      ENNReal.coe_le_coe.2 (Subtype.mk_le_mk.2 (half_le_self (norm_nonneg μ)))
    have hnot : μ ∈ resolventSet ℂ Nℂ :=
      spectrum.mem_resolventSet_of_spectralRadius_lt (hr_lt.trans_le hr_le)
    exact hμ (spectrum.mem_resolventSet_iff.mp hnot)
  have hroots : ∀ μ ∈ Nℂ.charpoly.roots, μ = 0 := by
    intro μ hμ
    have hisRoot : Nℂ.charpoly.IsRoot μ := (Polynomial.mem_roots Nℂ.charpoly_monic.ne_zero).1 hμ
    exact hspec0 μ (Matrix.mem_spectrum_iff_isRoot_charpoly.2 hisRoot)
  have hchar : Nℂ.charpoly = Polynomial.X ^ n := by
    have hsplit : Polynomial.Splits Nℂ.charpoly := IsAlgClosed.splits Nℂ.charpoly
    have hprod := hsplit.eq_prod_roots_of_monic Nℂ.charpoly_monic
    have hmult : Nℂ.charpoly.roots = Multiset.replicate n (0 : ℂ) := by
      refine Multiset.eq_replicate.2 ⟨?_, hroots⟩
      rw [hsplit.natDegree_eq_card_roots.symm, Nℂ.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [hprod, hmult]
    simp
  have haeval : Polynomial.aeval Nℂ Nℂ.charpoly = 0 := Matrix.aeval_self_charpoly Nℂ
  rw [hchar, map_pow, Polynomial.aeval_X] at haeval
  have hpow : (N ^ n).map Complex.ofRealHom = 0 := by
    simpa [Nℂ] using (map_pow Complex.ofRealHom.mapMatrix N n).trans haeval
  ext i j
  have hij := congr_fun (congr_fun hpow i) j
  simpa using Complex.ofReal_injective (by simpa using hij)

/-- A real square matrix `N : Matrix (Fin n) (Fin n) ℝ` is nilpotent if and only if
`spectralRadius ℂ (N.map Complex.ofRealHom) = 0`. -/
theorem isNilpotent_iff_spectralRadius_eq_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) :
    IsNilpotent N ↔ spectralRadius ℂ (N.map Complex.ofRealHom) = 0 := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hsr ↦ ⟨n, pow_card_eq_zero_of_spectralRadius_eq_zero hsr⟩⟩
  let Nℂ : Matrix (Fin n) (Fin n) ℂ := N.map Complex.ofRealHom
  have hpowℂ : Nℂ ^ k = 0 := by
    simpa [Nℂ] using (map_pow Complex.ofRealHom.mapMatrix N k).symm.trans (by simp [hk])
  have hspec0 : ∀ μ ∈ spectrum ℂ Nℂ, μ = 0 := by
    intro μ hμ
    obtain ⟨v, hv_ne, hNv⟩ := (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul).1 hμ
    have hpowv : (Nℂ ^ k) *ᵥ v = (μ ^ k) • v := pow_mulVec_eq_pow_smul hNv k
    rw [hpowℂ, zero_mulVec] at hpowv
    exact eq_zero_of_pow_eq_zero ((smul_eq_zero_iff_left hv_ne).mp hpowv.symm)
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨μ, hμ, hsr⟩ := spectrum.exists_nnNorm_eq_spectralRadius Nℂ
    change spectralRadius ℂ Nℂ = 0
    rw [← hsr, hspec0 μ hμ, nnNorm_zero, ENNReal.coe_zero]
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have hzero : Nℂ = 0 := Subsingleton.elim _ _
    change spectralRadius ℂ Nℂ = 0
    rw [hzero, spectrum.spectralRadius_zero]

end SpectralNilpotency

section PTypeILCUpdate

variable {p q m : ℕ}

/-- P-type iterative learning control input sequence `U_{k+1} = U_k + K *ᵥ (Y_d - G *ᵥ U_k)`
starting from initial input `U₀ : Fin q → ℝ`. -/
def ilcInput (G : Matrix (Fin p) (Fin q) ℝ) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) : ℕ → Fin q → ℝ
  | 0 => U₀
  | k + 1 =>
    let Uk := ilcInput G K Y_d U₀ k
    Uk + K *ᵥ trackingError G Y_d Uk

/-- Structural recursion characterization of `ilcInput`. -/
theorem ilcInput_def (G : Matrix (Fin p) (Fin q) ℝ) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    ilcInput G K Y_d U₀ =
      Nat.rec U₀ (fun _ Uk ↦ Uk + K *ᵥ trackingError G Y_d Uk) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [ilcInput, ih]

/-- Initial iterate `ilcInput G K Y_d U₀ 0 = U₀`. -/
@[simp, grind =]
theorem ilcInput_zero (G : Matrix (Fin p) (Fin q) ℝ) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    ilcInput G K Y_d U₀ 0 = U₀ := by rfl

/-- One-step P-type update `ilcInput G K Y_d U₀ (k + 1) = U_k + K *ᵥ trackingError G Y_d U_k`. -/
@[simp, grind =]
theorem ilcInput_succ (G : Matrix (Fin p) (Fin q) ℝ) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (k : ℕ) :
    ilcInput G K Y_d U₀ (k + 1) =
      ilcInput G K Y_d U₀ k + K *ᵥ trackingError G Y_d (ilcInput G K Y_d U₀ k) := by rfl

/-- Reduced spectral-radius convergence condition
`spectralRadius ℂ ((1 - d.F₁ᵀ * G * K * d.H₁).map Complex.ofRealHom) < 1` for gain
`K : Matrix (Fin q) (Fin p) ℝ` with respect to `d : ColumnSpaceDecomp G m`. -/
def HasReducedGainCondition {G : Matrix (Fin p) (Fin q) ℝ} (d : ColumnSpaceDecomp G m)
    (K : Matrix (Fin q) (Fin p) ℝ) : Prop :=
  spectralRadius ℂ ((1 - d.F₁ᵀ * G * K * d.H₁).map Complex.ofRealHom) < 1

/-- Definitional unfolding of `HasReducedGainCondition`. -/
theorem hasReducedGainCondition_def {G : Matrix (Fin p) (Fin q) ℝ} (d : ColumnSpaceDecomp G m)
    (K : Matrix (Fin q) (Fin p) ℝ) :
    HasReducedGainCondition d K =
      (spectralRadius ℂ ((1 - d.F₁ᵀ * G * K * d.H₁).map Complex.ofRealHom) < 1) := by rfl

/-- Characterization of `HasReducedGainCondition`. -/
@[simp, grind =]
theorem hasReducedGainCondition_iff {G : Matrix (Fin p) (Fin q) ℝ} {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} :
    HasReducedGainCondition d K ↔
      spectralRadius ℂ ((1 - d.F₁ᵀ * G * K * d.H₁).map Complex.ofRealHom) < 1 := by rfl

/-- Controllable-subsystem spectral-radius convergence condition
`spectralRadius ℂ ((1 - d.F₁ᵀ * G * K̂).map Complex.ofRealHom) < 1` for reduced gain
`K̂ : Matrix (Fin q) (Fin m) ℝ` with respect to `d : ColumnSpaceDecomp G m`. -/
def HasSubsystemGainCondition {G : Matrix (Fin p) (Fin q) ℝ} (d : ColumnSpaceDecomp G m)
    (Khat : Matrix (Fin q) (Fin m) ℝ) : Prop :=
  spectralRadius ℂ ((1 - d.F₁ᵀ * G * Khat).map Complex.ofRealHom) < 1

/-- Definitional unfolding of `HasSubsystemGainCondition`. -/
theorem hasSubsystemGainCondition_def {G : Matrix (Fin p) (Fin q) ℝ} (d : ColumnSpaceDecomp G m)
    (Khat : Matrix (Fin q) (Fin m) ℝ) :
    HasSubsystemGainCondition d Khat =
      (spectralRadius ℂ ((1 - d.F₁ᵀ * G * Khat).map Complex.ofRealHom) < 1) := by rfl

/-- Characterization of `HasSubsystemGainCondition`. -/
@[simp, grind =]
theorem hasSubsystemGainCondition_iff {G : Matrix (Fin p) (Fin q) ℝ} {d : ColumnSpaceDecomp G m}
    {Khat : Matrix (Fin q) (Fin m) ℝ} :
    HasSubsystemGainCondition d Khat ↔
      spectralRadius ℂ ((1 - d.F₁ᵀ * G * Khat).map Complex.ofRealHom) < 1 := by rfl

end PTypeILCUpdate

end Papers.arxiv_2101_04345
