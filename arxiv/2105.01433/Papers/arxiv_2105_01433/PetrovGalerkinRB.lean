module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Keil, Mario Ohlberger, "Model Reduction
   for Large Scale Systems", arXiv:2105.01433, https://arxiv.org/abs/2105.01433. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01433.OptimalitySystem
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.PetrovGalerkin

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Petrov–Galerkin Model Reduction and A Posteriori Error Bounds

Formalizes Sections 2.1 and 2.2 (`paper.tex:197–280`) of Keil
and Ohlberger (`arXiv:2105.01433v1`):

1. **Discrete Petrov–Galerkin primal and dual systems**: `IsDiscretePrimalSolution`
   (`Eq. (5)`, `Eq. (7a)`), `IsDiscreteDualSolution`
   (`Eq. (6)`, `Eq. (7b)`), exact-constant Hilbert-space
   adjoint inf–sup stability (`satisfiesInfSupWith_flip_of_isAdjointNondegenerate`,
   `satisfiesInfSupWith_flip_of_finrank_eq`), existence and uniqueness under discrete inf–sup
   stability and equal finite dimensions (`existsUnique_discretePrimalSolution`,
   `existsUnique_discreteDualSolution`), and coercivity-to-inf–sup reduction in the conforming
   Galerkin case $W^{\mathrm{pr}} = W^{\mathrm{du}}$ (`satisfiesInfSupWith_self_of_isCoercive`).
2. **Conforming residual orthogonality and exact reduced gradient**: automatic vanishing of the
   primal residual on the reduced dual solution $r_\mu^{\mathrm{pr}}(u_{r,\mu})[p_{r,\mu}] = 0$
   (`primalResidual_pg_dual_eq_zero`), vanishing of the dual residual on the reduced primal
   solution (`dualResidual_pg_primal_eq_zero`), automatic Fréchet differentiability of the PG-RB
   solution map (`differentiableAt_pgSolution_of_infSup`), and the exact PG-RB gradient identity
   `Eq. (9)` (`hasFDerivAt_pgReducedObjective`, `partial_pgReducedObjective_eq`,
   `pgRieszGrad_apply_eq`, `differentiableAt_pgSolution_of_infSup`,
   `hasFDerivAt_pgReducedObjective_of_infSup`, `pgRieszGrad_apply_eq_of_infSup`).
3. **A posteriori error estimation (Proposition 2.1, `paper.tex:261–272`)**:
   `primalErrorEst`, `dualErrorEst`, `objectiveErrorEst`, upper error bounds for the reduced
   primal solution (`norm_primal_sub_pg_le`), reduced dual solution (`norm_dual_sub_pg_le`), and
   reduced objective functional (`abs_fomObjective_sub_pgObjective_le`), plus snapshot value and
   gradient exactness when FOM solutions belong to the reduced spaces (`pg_exact_of_mem_subspace`,
   `pg_grad_exact_of_mem_subspace`, `pg_rieszGrad_exact_of_mem_subspace`).

## Main declarations

- `Papers.arxiv_2105_01433.IsDiscretePrimalSolution`,
  `Papers.arxiv_2105_01433.IsDiscreteDualSolution`,
  `Papers.arxiv_2105_01433.satisfiesInfSupWith_flip_of_isAdjointNondegenerate`,
  `Papers.arxiv_2105_01433.satisfiesInfSupWith_flip_of_finrank_eq`,
  `Papers.arxiv_2105_01433.existsUnique_discretePrimalSolution`,
  `Papers.arxiv_2105_01433.existsUnique_discreteDualSolution`,
  `Papers.arxiv_2105_01433.satisfiesInfSupWith_self_of_isCoercive`.
- `Papers.arxiv_2105_01433.primalResidual_pg_dual_eq_zero`,
  `Papers.arxiv_2105_01433.dualResidual_pg_primal_eq_zero`,
  `Papers.arxiv_2105_01433.hasFDerivAt_pgReducedObjective`,
  `Papers.arxiv_2105_01433.partial_pgReducedObjective_eq`,
  `Papers.arxiv_2105_01433.pgRieszGrad_apply_eq`,
  `Papers.arxiv_2105_01433.differentiableAt_pgSolution_of_infSup`,
  `Papers.arxiv_2105_01433.hasFDerivAt_pgReducedObjective_of_infSup`,
  `Papers.arxiv_2105_01433.pgRieszGrad_apply_eq_of_infSup`.
- `Papers.arxiv_2105_01433.primalResidualNormOn`, `Papers.arxiv_2105_01433.dualResidualNormOn`,
  `Papers.arxiv_2105_01433.primalErrorEst`, `Papers.arxiv_2105_01433.dualErrorEst`,
  `Papers.arxiv_2105_01433.objectiveErrorEst`, `Papers.arxiv_2105_01433.norm_primal_sub_pg_le`,
  `Papers.arxiv_2105_01433.norm_dual_sub_pg_le`,
  `Papers.arxiv_2105_01433.abs_fomObjective_sub_pgObjective_le`,
  `Papers.arxiv_2105_01433.pg_exact_of_mem_subspace`,
  `Papers.arxiv_2105_01433.pg_grad_exact_of_mem_subspace`,
  `Papers.arxiv_2105_01433.pg_rieszGrad_exact_of_mem_subspace`.

## Source correspondence

- `paper.tex` (`arXiv:2105.01433v1`), Sections 2.1 and 2.2:
  - Discrete and RB primal equations `Eq. (5)`, `Eq. (7a)`:
    `IsDiscretePrimalSolution`, `existsUnique_discretePrimalSolution`.
  - Discrete and RB dual equations `Eq. (6)`, `Eq. (7b)`:
    `IsDiscreteDualSolution`, `satisfiesInfSupWith_flip_of_isAdjointNondegenerate`,
    `satisfiesInfSupWith_flip_of_finrank_eq`, `existsUnique_discreteDualSolution`.
  - Conforming residual property $r_\mu^{\mathrm{pr}}(u_{r,\mu})[p_{r,\mu}] = 0$ and exact
    reduced gradient `Eq. (9)`: `primalResidual_pg_dual_eq_zero`,
    `differentiableAt_pgSolution_of_infSup`, `hasFDerivAt_pgReducedObjective`,
    `hasFDerivAt_pgReducedObjective_of_infSup`, `partial_pgReducedObjective_eq`,
    `pgRieszGrad_apply_eq`, `pgRieszGrad_apply_eq_of_infSup`.
  - Proposition 2.1 (`paper.tex:261–272`):
    - `(i)` `primalErrorEst`, `norm_primal_sub_pg_le`, `norm_primal_sub_pg_le_full`.
    - `(ii)` `dualErrorEst`, `norm_dual_sub_pg_le`, `norm_dual_sub_pg_le_full`.
    - `(iii)` `objectiveErrorEst`, `abs_fomObjective_sub_pgObjective_le`,
      `abs_fomObjective_sub_pgObjective_le_full`.
  - Snapshot value and gradient exactness: `pg_exact_of_mem_subspace`,
    `pg_grad_exact_of_mem_subspace`, `pg_rieszGrad_exact_of_mem_subspace`.

## Formalization notes

None.
-/

public section

open Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2105_01433

/-! ### 1. Discrete and Reduced-Basis Petrov–Galerkin Systems -/

section DiscreteSystems

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Discrete Petrov–Galerkin primal equation (`Eq. (5)`, `Eq. (7a)`):
$u \in W^{\mathrm{pr}}$ satisfies $a(u, v) = l(v)$ for all $v \in W^{\mathrm{du}}$. -/
def IsDiscretePrimalSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (l : V →L[ℝ] ℝ)
    (Wpr Wdu : Submodule ℝ V) (u : V) : Prop :=
  u ∈ Wpr ∧ ∀ v ∈ Wdu, a u v = l v

/-- Definitional unfolding of `IsDiscretePrimalSolution`. -/
lemma isDiscretePrimalSolution_def (a : V →L[ℝ] V →L[ℝ] ℝ) (l : V →L[ℝ] ℝ)
    (Wpr Wdu : Submodule ℝ V) (u : V) :
    IsDiscretePrimalSolution a l Wpr Wdu u = (u ∈ Wpr ∧ ∀ v ∈ Wdu, a u v = l v) := by rfl

/-- Discrete Petrov–Galerkin dual equation (`Eq. (6)`,
`Eq. (7b)`): $p \in W^{\mathrm{du}}$ satisfies
$a(q, p) = j(q) + 2 k(q, u)$ for all $q \in W^{\mathrm{pr}}$. -/
def IsDiscreteDualSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] ℝ)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (Wpr Wdu : Submodule ℝ V) (u p : V) : Prop :=
  p ∈ Wdu ∧ ∀ q ∈ Wpr, a q p = j q + 2 * k q u

/-- Definitional unfolding of `IsDiscreteDualSolution`. -/
lemma isDiscreteDualSolution_def (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] ℝ)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (Wpr Wdu : Submodule ℝ V) (u p : V) :
    IsDiscreteDualSolution a j k Wpr Wdu u p = (p ∈ Wdu ∧ ∀ q ∈ Wpr, a q p = j q + 2 * k q u) := by
  rfl

/-- Uniqueness of a discrete primal solution under discrete trial inf–sup stability. -/
theorem eq_of_isDiscretePrimalSolution {a : V →L[ℝ] V →L[ℝ] ℝ} {l : V →L[ℝ] ℝ}
    {Wpr Wdu : Submodule ℝ V} {α : ℝ}
    (hα : (a.bilinearComp Wpr.subtypeL Wdu.subtypeL).SatisfiesInfSupWith α)
    {u₁ u₂ : V} (hu₁ : IsDiscretePrimalSolution a l Wpr Wdu u₁)
    (hu₂ : IsDiscretePrimalSolution a l Wpr Wdu u₂) : u₁ = u₂ := by
  let diff : Wpr := ⟨u₁ - u₂, Wpr.sub_mem hu₁.1 hu₂.1⟩
  have hzero : (a.bilinearComp Wpr.subtypeL Wdu.subtypeL) diff = 0 := by
    ext ⟨v, hv⟩
    simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, zero_apply, diff, map_sub, sub_apply]
    linarith [hu₁.2 v hv, hu₂.2 v hv]
  have hnorm : α * ‖diff‖ ≤ 0 := by
    simpa [hzero] using hα.mul_norm_le diff
  have hdiff0 : diff = 0 := by
    rw [← norm_eq_zero]
    exact le_antisymm (nonpos_of_mul_nonpos_right hnorm hα.pos) (norm_nonneg _)
  exact sub_eq_zero.mp (congrArg Subtype.val hdiff0)

/-- Existence and uniqueness of the discrete Petrov–Galerkin primal solution on equal-dimension
finite-dimensional subspaces `Wpr` and `Wdu` satisfying discrete inf–sup stability. -/
theorem existsUnique_discretePrimalSolution {a : V →L[ℝ] V →L[ℝ] ℝ} (l : V →L[ℝ] ℝ)
    (Wpr Wdu : Submodule ℝ V) [FiniteDimensional ℝ Wpr] [FiniteDimensional ℝ Wdu]
    (hdim : Module.finrank ℝ Wpr = Module.finrank ℝ Wdu) {α : ℝ}
    (hα : (a.bilinearComp Wpr.subtypeL Wdu.subtypeL).SatisfiesInfSupWith α) :
    ∃! u : V, IsDiscretePrimalSolution a l Wpr Wdu u := by
  let Bh := a.bilinearComp Wpr.subtypeL Wdu.subtypeL
  have hnd : Bh.IsAdjointNondegenerate :=
    Bh.isAdjointNondegenerate_of_finrank_eq hα hdim
  let e := Bh.necasBabuskaEquiv hα hnd
  let rhs : StrongDual ℝ Wdu := l.comp Wdu.subtypeL
  refine ⟨(e.symm rhs : V), ⟨(e.symm rhs).2, fun v hv ↦ ?_⟩,
    fun u' hu' ↦ eq_of_isDiscretePrimalSolution hα hu' ⟨(e.symm rhs).2, fun v hv ↦ ?_⟩⟩
  · have h := Bh.apply_necasBabuskaEquiv_symm hα hnd rhs ⟨v, hv⟩
    simpa [Bh, rhs] using h
  · have h := Bh.apply_necasBabuskaEquiv_symm hα hnd rhs ⟨v, hv⟩
    simpa [Bh, rhs] using h

/-- **Hilbert-Space Adjoint Inf–Sup Stability (Exact Constant)**: If a continuous bilinear form
`B : U →L[ℝ] W →L[ℝ] ℝ` on real Hilbert spaces `U, W` satisfies the trial inf–sup condition
`B.SatisfiesInfSupWith α` and is adjoint-nondegenerate, then `B.flip` satisfies the adjoint
inf–sup condition `B.flip.SatisfiesInfSupWith α` with the **exact same constant** `α`. -/
theorem satisfiesInfSupWith_flip_of_isAdjointNondegenerate
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {B : U →L[ℝ] W →L[ℝ] ℝ} {α : ℝ}
    (hα : B.SatisfiesInfSupWith α) (hnd : B.IsAdjointNondegenerate) :
    B.flip.SatisfiesInfSupWith α := by
  let e : U ≃L[ℝ] StrongDual ℝ W := B.necasBabuskaEquiv hα hnd
  let R_W : StrongDual ℝ W ≃ₗᵢ[ℝ] W := (InnerProductSpace.toDual ℝ W).symm
  let R_U : StrongDual ℝ U ≃ₗᵢ[ℝ] U := (InnerProductSpace.toDual ℝ U).symm
  let T : U ≃L[ℝ] W := e.trans R_W.toContinuousLinearEquiv
  have hT_symm_norm : ‖T.symm.toContinuousLinearMap‖ ≤ α⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.pos.le) fun w ↦ ?_
    change ‖e.symm (R_W.symm w)‖ ≤ α⁻¹ * ‖w‖
    have h1 := B.norm_necasBabuskaEquiv_symm_apply_le hα hnd (R_W.symm w)
    rw [R_W.symm.norm_map w, div_eq_inv_mul] at h1
    exact h1
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨hα.pos, fun w ↦ ?_⟩
  have hadj_w : T.toContinuousLinearMap.adjoint w = R_U (B.flip w) := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    change ⟪R_W (e u), w⟫_ℝ = ⟪R_U (B.flip w), u⟫_ℝ
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
      B.necasBabuskaEquiv_apply hα hnd u]
    rfl
  have hadj_inv :
      T.symm.toContinuousLinearMap.adjoint (T.toContinuousLinearMap.adjoint w) = w := by
    refine ext_inner_right ℝ fun w' ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    simp [T]
  let S := T.symm.toContinuousLinearMap
  have hnorm_adj : ‖S.adjoint‖ ≤ ‖S‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    by_cases hu : ‖S.adjoint u‖ = 0
    · simp [hu, mul_nonneg (norm_nonneg _) (norm_nonneg _)]
    · have hu_pos : 0 < ‖S.adjoint u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
      refine (mul_le_mul_iff_left₀ hu_pos).mp ?_
      calc ‖S.adjoint u‖ * ‖S.adjoint u‖ = ⟪S.adjoint u, S.adjoint u⟫_ℝ :=
            (real_inner_self_eq_norm_mul_norm _).symm
        _ = ⟪u, S (S.adjoint u)⟫_ℝ := ContinuousLinearMap.adjoint_inner_left _ _ _
        _ ≤ ‖u‖ * ‖S (S.adjoint u)‖ := real_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖S‖ * ‖S.adjoint u‖) :=
            mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)
        _ = ‖S‖ * ‖u‖ * ‖S.adjoint u‖ := by ring
  have hle : ‖w‖ ≤ α⁻¹ * ‖B.flip w‖ := by
    calc ‖w‖ = ‖S.adjoint (T.toContinuousLinearMap.adjoint w)‖ := by rw [hadj_inv]
      _ ≤ ‖S.adjoint‖ * ‖T.toContinuousLinearMap.adjoint w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖S‖ * ‖B.flip w‖ := by
          rw [hadj_w, R_U.norm_map]
          exact mul_le_mul_of_nonneg_right hnorm_adj (norm_nonneg _)
      _ ≤ α⁻¹ * ‖B.flip w‖ := mul_le_mul_of_nonneg_right hT_symm_norm (norm_nonneg _)
  exact (le_inv_mul_iff₀ hα.pos).mp hle

/-- Adjoint inf–sup stability on equal-dimension finite-dimensional subspaces `Wpr` and `Wdu`
follows from primal discrete inf–sup stability with the **exact same constant** `α`. -/
theorem satisfiesInfSupWith_flip_of_finrank_eq {a : V →L[ℝ] V →L[ℝ] ℝ}
    (Wpr Wdu : Submodule ℝ V) [FiniteDimensional ℝ Wpr] [FiniteDimensional ℝ Wdu]
    (hdim : Module.finrank ℝ Wpr = Module.finrank ℝ Wdu) {α : ℝ}
    (hα : (a.bilinearComp Wpr.subtypeL Wdu.subtypeL).SatisfiesInfSupWith α) :
    (a.bilinearComp Wpr.subtypeL Wdu.subtypeL).flip.SatisfiesInfSupWith α :=
  satisfiesInfSupWith_flip_of_isAdjointNondegenerate hα
    ((a.bilinearComp Wpr.subtypeL Wdu.subtypeL).isAdjointNondegenerate_of_finrank_eq hα hdim)

/-- Existence and uniqueness of the discrete Petrov–Galerkin dual solution on equal-dimension
finite-dimensional subspaces `Wpr` and `Wdu` satisfying discrete inf–sup stability. -/
theorem existsUnique_discreteDualSolution {a : V →L[ℝ] V →L[ℝ] ℝ} (j : V →L[ℝ] ℝ)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (Wpr Wdu : Submodule ℝ V)
    [FiniteDimensional ℝ Wpr] [FiniteDimensional ℝ Wdu]
    (hdim : Module.finrank ℝ Wpr = Module.finrank ℝ Wdu) {α : ℝ}
    (hα : (a.bilinearComp Wpr.subtypeL Wdu.subtypeL).SatisfiesInfSupWith α) (u : V) :
    ∃! p : V, IsDiscreteDualSolution a j k Wpr Wdu u p := by
  have hflip : (a.flip.bilinearComp Wdu.subtypeL Wpr.subtypeL) =
      (a.bilinearComp Wpr.subtypeL Wdu.subtypeL).flip := by
    ext p q; rfl
  have hα_flip : (a.flip.bilinearComp Wdu.subtypeL Wpr.subtypeL).SatisfiesInfSupWith α := by
    simpa [hflip] using satisfiesInfSupWith_flip_of_finrank_eq Wpr Wdu hdim hα
  simpa [IsDiscreteDualSolution, IsDiscretePrimalSolution] using
    existsUnique_discretePrimalSolution (stateDerivative j k u) Wdu Wpr hdim.symm hα_flip

/-- In the conforming Galerkin case $W^{\mathrm{pr}} = W^{\mathrm{du}} = W$, coercivity of `a`
with constant $\underline{a} > 0$ implies discrete inf–sup stability on `W × W` with the same
constant $\underline{a}$. -/
theorem satisfiesInfSupWith_self_of_isCoercive {a : V →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (hα : 0 < α) (hcoerc : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (W : Submodule ℝ V) :
    (a.bilinearComp W.subtypeL W.subtypeL).SatisfiesInfSupWith α := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨hα, fun u ↦ ?_⟩
  let Bw := a.bilinearComp W.subtypeL W.subtypeL
  by_cases hu : ‖u‖ = 0
  · simp [hu]
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    refine (mul_le_mul_iff_left₀ hu_pos).mp ?_
    calc α * ‖u‖ * ‖u‖ = α * ‖(u : V)‖ ^ 2 := by rw [Submodule.norm_coe]; ring
      _ ≤ a (u : V) (u : V) := hcoerc (u : V)
      _ = Bw u u := rfl
      _ ≤ |Bw u u| := le_abs_self _
      _ = ‖Bw u u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Bw u‖ * ‖u‖ := (Bw u).le_opNorm u

end DiscreteSystems

/-! ### 2. Conforming PG Residual Orthogonality and Exact Reduced Gradient -/

section ConformingPG

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Conforming PG-RB Residual Identity**: Because $p_{r,\mu} \in V_r^{\mathrm{du}}$ is a
valid test function for the PG-RB primal equation, the primal residual vanishes automatically on
$p_{r,\mu}$ ($r_\mu^{\mathrm{pr}}(u_{r,\mu})[p_{r,\mu}] = 0$) without any non-conforming dual
correction term. -/
theorem primalResidual_pg_dual_eq_zero {a : V →L[ℝ] V →L[ℝ] ℝ} {l j : V →L[ℝ] ℝ}
    {k : V →L[ℝ] V →L[ℝ] ℝ} {Vrpr Vrdu : Submodule ℝ V} {u_r p_r : V}
    (hu_r : IsDiscretePrimalSolution a l Vrpr Vrdu u_r)
    (hp_r : IsDiscreteDualSolution a j k Vrpr Vrdu u_r p_r) :
    primalResidual a l u_r p_r = 0 := by
  rw [primalResidual_apply]
  exact sub_eq_zero.mpr (hu_r.2 p_r hp_r.1).symm

/-- **Conforming PG-RB Dual Residual Identity**: Because $u_{r,\mu} \in V_r^{\mathrm{pr}}$ is a
valid test function for the PG-RB dual equation, the dual residual vanishes on $u_{r,\mu}$
($r_\mu^{\mathrm{du}}(u_{r,\mu}, p_{r,\mu})[u_{r,\mu}] = 0$). -/
theorem dualResidual_pg_primal_eq_zero {a : V →L[ℝ] V →L[ℝ] ℝ} {l j : V →L[ℝ] ℝ}
    {k : V →L[ℝ] V →L[ℝ] ℝ} {Vrpr Vrdu : Submodule ℝ V} {u_r p_r : V}
    (hu_r : IsDiscretePrimalSolution a l Vrpr Vrdu u_r)
    (hp_r : IsDiscreteDualSolution a j k Vrpr Vrdu u_r p_r) :
    dualResidual a j k u_r p_r u_r = 0 := by
  rw [dualResidual_apply]
  linarith [hp_r.2 u_r hu_r.1]

/-- **Exact PG-RB Reduced Gradient (`Eq. (9)`)**: Because the PG-RB primal and dual
systems form a conforming approximation on $V_r^{\mathrm{pr}} \times V_r^{\mathrm{du}}$, the
Fréchet derivative of $\hat{\mathcal{J}}_r(\mu) = \mathcal{J}(u_{r,\mu}, \mu)$ equals
`adjointFDeriv DΘ Da Dl Dj Dk (u_r_sub μ : V) p_r`, with zero state-sensitivity terms. -/
theorem hasFDerivAt_pgReducedObjective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Vrpr Vrdu : Submodule ℝ V}
    {Θ : E → ℝ} {DΘ : E →L[ℝ] ℝ}
    {a : E → V →L[ℝ] V →L[ℝ] ℝ} {Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {l : E → V →L[ℝ] ℝ} {Dl : E →L[ℝ] V →L[ℝ] ℝ}
    {j : E → V →L[ℝ] ℝ} {Dj : E →L[ℝ] V →L[ℝ] ℝ}
    {k : E → V →L[ℝ] V →L[ℝ] ℝ} {Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {u_r_sub : E → Vrpr} {Du_r_sub : E →L[ℝ] Vrpr} {μ : E} {p_r : V}
    (hΘ : HasFDerivAt Θ DΘ μ) (ha : HasFDerivAt a Da μ) (hl : HasFDerivAt l Dl μ)
    (hj : HasFDerivAt j Dj μ) (hk : HasFDerivAt k Dk μ)
    (hu_diff : HasFDerivAt u_r_sub Du_r_sub μ)
    (hk_symm : ∀ w₁ w₂ : V, k μ w₁ w₂ = k μ w₂ w₁)
    (hu_sol : ∀ᶠ ν in 𝓝 μ, IsDiscretePrimalSolution (a ν) (l ν) Vrpr Vrdu (u_r_sub ν : V))
    (hp_sol : IsDiscreteDualSolution (a μ) (j μ) (k μ) Vrpr Vrdu (u_r_sub μ : V) p_r) :
    HasFDerivAt (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r_sub ν : V))
      (adjointFDeriv DΘ Da Dl Dj Dk (u_r_sub μ : V) p_r) μ :=
  hasFDerivAt_reducedObjective_of_adjoint hΘ ha hl hj hk
    (Vrpr.subtypeL.hasFDerivAt.comp μ hu_diff) hk_symm
    (hu_sol.mono fun _ hν ↦ hν.2 p_r hp_sol.1)
    (fun h ↦ hp_sol.2 ((Vrpr.subtypeL.comp Du_r_sub) h) (Du_r_sub h).2)

/-- Coordinate partial-derivative form of `Eq. (9)` on `EuclideanSpace ℝ (Fin P)`:
$(\nabla_\mu \hat{\mathcal{J}}_r(\mu))_i = \partial_{\mu_i} \mathcal{J}(u_{r,\mu}, \mu) +
\partial_{\mu_i} r_\mu^{\mathrm{pr}}(u_{r,\mu})[p_{r,\mu}]$. -/
theorem partial_pgReducedObjective_eq {P : ℕ} {Vrpr Vrdu : Submodule ℝ V}
    {Θ : EuclideanSpace ℝ (Fin P) → ℝ} {DΘ : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ}
    {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {Da : EuclideanSpace ℝ (Fin P) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {l : EuclideanSpace ℝ (Fin P) → V →L[ℝ] ℝ} {Dl : EuclideanSpace ℝ (Fin P) →L[ℝ] V →L[ℝ] ℝ}
    {j : EuclideanSpace ℝ (Fin P) → V →L[ℝ] ℝ} {Dj : EuclideanSpace ℝ (Fin P) →L[ℝ] V →L[ℝ] ℝ}
    {k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {Dk : EuclideanSpace ℝ (Fin P) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {u_r_sub : EuclideanSpace ℝ (Fin P) → Vrpr} {Du_r_sub : EuclideanSpace ℝ (Fin P) →L[ℝ] Vrpr}
    {μ : EuclideanSpace ℝ (Fin P)} {p_r : V}
    (hΘ : HasFDerivAt Θ DΘ μ) (ha : HasFDerivAt a Da μ) (hl : HasFDerivAt l Dl μ)
    (hj : HasFDerivAt j Dj μ) (hk : HasFDerivAt k Dk μ) (hu_diff : HasFDerivAt u_r_sub Du_r_sub μ)
    (hk_symm : ∀ w₁ w₂ : V, k μ w₁ w₂ = k μ w₂ w₁)
    (hu_sol : ∀ᶠ ν in 𝓝 μ, IsDiscretePrimalSolution (a ν) (l ν) Vrpr Vrdu (u_r_sub ν : V))
    (hp_sol : IsDiscreteDualSolution (a μ) (j μ) (k μ) Vrpr Vrdu (u_r_sub μ : V) p_r)
    (i : Fin P) :
    fderiv ℝ (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r_sub ν : V)) μ
        (EuclideanSpace.single i 1) =
      (DΘ (EuclideanSpace.single i 1) + Dj (EuclideanSpace.single i 1) (u_r_sub μ : V) +
        Dk (EuclideanSpace.single i 1) (u_r_sub μ : V) (u_r_sub μ : V)) +
      (Dl (EuclideanSpace.single i 1) p_r -
        Da (EuclideanSpace.single i 1) (u_r_sub μ : V) p_r) := by
  have hd := hasFDerivAt_pgReducedObjective hΘ ha hl hj hk hu_diff hk_symm hu_sol hp_sol
  rw [hd.fderiv, adjointFDeriv_apply]
  ring

/-- Coordinate Riesz-gradient identity for `Eq. (9)` on `EuclideanSpace ℝ (Fin P)`:
the $i$-th coordinate of the Riesz gradient `(InnerProductSpace.toDual ℝ _).symm (fderiv ...)`
equals $\partial_{\mu_i} \mathcal{J}(u_{r,\mu}, \mu) +
\partial_{\mu_i} r_\mu^{\mathrm{pr}}(u_{r,\mu})[p_{r,\mu}]$. -/
theorem pgRieszGrad_apply_eq {P : ℕ} {Vrpr Vrdu : Submodule ℝ V}
    {Θ : EuclideanSpace ℝ (Fin P) → ℝ} {DΘ : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ}
    {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {Da : EuclideanSpace ℝ (Fin P) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {l : EuclideanSpace ℝ (Fin P) → V →L[ℝ] ℝ} {Dl : EuclideanSpace ℝ (Fin P) →L[ℝ] V →L[ℝ] ℝ}
    {j : EuclideanSpace ℝ (Fin P) → V →L[ℝ] ℝ} {Dj : EuclideanSpace ℝ (Fin P) →L[ℝ] V →L[ℝ] ℝ}
    {k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {Dk : EuclideanSpace ℝ (Fin P) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {u_r_sub : EuclideanSpace ℝ (Fin P) → Vrpr} {Du_r_sub : EuclideanSpace ℝ (Fin P) →L[ℝ] Vrpr}
    {μ : EuclideanSpace ℝ (Fin P)} {p_r : V}
    (hΘ : HasFDerivAt Θ DΘ μ) (ha : HasFDerivAt a Da μ) (hl : HasFDerivAt l Dl μ)
    (hj : HasFDerivAt j Dj μ) (hk : HasFDerivAt k Dk μ) (hu_diff : HasFDerivAt u_r_sub Du_r_sub μ)
    (hk_symm : ∀ w₁ w₂ : V, k μ w₁ w₂ = k μ w₂ w₁)
    (hu_sol : ∀ᶠ ν in 𝓝 μ, IsDiscretePrimalSolution (a ν) (l ν) Vrpr Vrdu (u_r_sub ν : V))
    (hp_sol : IsDiscreteDualSolution (a μ) (j μ) (k μ) Vrpr Vrdu (u_r_sub μ : V) p_r)
    (i : Fin P) :
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P))).symm
        (fderiv ℝ (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r_sub ν : V)) μ)) i =
      (DΘ (EuclideanSpace.single i 1) + Dj (EuclideanSpace.single i 1) (u_r_sub μ : V) +
        Dk (EuclideanSpace.single i 1) (u_r_sub μ : V) (u_r_sub μ : V)) +
      (Dl (EuclideanSpace.single i 1) p_r -
        Da (EuclideanSpace.single i 1) (u_r_sub μ : V) p_r) := by
  have hinner :
      ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P))).symm
          (fderiv ℝ (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r_sub ν : V)) μ),
        EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P))).symm
          (fderiv ℝ (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r_sub ν : V)) μ)) i := by
    simpa using EuclideanSpace.inner_single_right i (1 : ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P))).symm
        (fderiv ℝ (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r_sub ν : V)) μ))
  rw [← hinner, InnerProductSpace.toDual_symm_apply]
  exact partial_pgReducedObjective_eq hΘ ha hl hj hk hu_diff hk_symm hu_sol hp_sol i

/-- **Automatic Fréchet Differentiability of the PG-RB Solution Map**: On equal-dimension
finite-dimensional subspaces `Vrpr` and `Vrdu`, if `a` and `l` are Fréchet differentiable at `μ`,
the discrete inf–sup condition holds at `μ`, and `u_r_sub` solves the PG-RB primal system in a
neighborhood of `μ`, then `u_r_sub : E → Vrpr` is Fréchet differentiable at `μ`. -/
theorem differentiableAt_pgSolution_of_infSup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Vrpr Vrdu : Submodule ℝ V}
    [FiniteDimensional ℝ Vrpr] [FiniteDimensional ℝ Vrdu]
    (hdim : Module.finrank ℝ Vrpr = Module.finrank ℝ Vrdu)
    {a : E → V →L[ℝ] V →L[ℝ] ℝ} {Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {l : E → V →L[ℝ] ℝ} {Dl : E →L[ℝ] V →L[ℝ] ℝ}
    {u_r_sub : E → Vrpr} {μ : E} {α : ℝ}
    (ha : HasFDerivAt a Da μ) (hl : HasFDerivAt l Dl μ)
    (hα : ((a μ).bilinearComp Vrpr.subtypeL Vrdu.subtypeL).SatisfiesInfSupWith α)
    (hu_sol : ∀ᶠ ν in 𝓝 μ, IsDiscretePrimalSolution (a ν) (l ν) Vrpr Vrdu (u_r_sub ν : V)) :
    DifferentiableAt ℝ u_r_sub μ := by
  let B : E → Vrpr →L[ℝ] Vrdu →L[ℝ] ℝ := fun ν ↦ (a ν).bilinearComp Vrpr.subtypeL Vrdu.subtypeL
  have hnd : (B μ).IsAdjointNondegenerate := (B μ).isAdjointNondegenerate_of_finrank_eq hα hdim
  let e : Vrpr ≃L[ℝ] StrongDual ℝ Vrdu := (B μ).necasBabuskaEquiv hα hnd
  let restL : (V →L[ℝ] ℝ) →L[ℝ] StrongDual ℝ Vrdu :=
    (ContinuousLinearMap.compL ℝ Vrdu V ℝ).flip Vrdu.subtypeL
  let Φ : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (Vrpr →L[ℝ] Vrpr) :=
    (ContinuousLinearMap.compL ℝ Vrpr (StrongDual ℝ Vrdu) Vrpr e.symm.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ Vrpr (V →L[ℝ] ℝ) (StrongDual ℝ Vrdu) restL).comp
        ((ContinuousLinearMap.compL ℝ Vrpr V (V →L[ℝ] ℝ)).flip Vrpr.subtypeL))
  let Ψ : (V →L[ℝ] ℝ) →L[ℝ] Vrpr := e.symm.toContinuousLinearMap.comp restL
  let A : E → Vrpr →L[ℝ] Vrpr := fun ν ↦ Φ (a ν)
  let rhs : E → Vrpr := fun ν ↦ Ψ (l ν)
  have hA_diff : DifferentiableAt ℝ A μ := (Φ.hasFDerivAt.comp μ ha).differentiableAt
  have hrhs_diff : DifferentiableAt ℝ rhs μ := (Ψ.hasFDerivAt.comp μ hl).differentiableAt
  have hA_one : A μ = (1 : Vrpr →L[ℝ] Vrpr) := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    change e.symm ((B μ) u) = u
    rw [← (B μ).necasBabuskaEquiv_apply hα hnd u]
    exact e.symm_apply_apply u
  have hRingInv :
      DifferentiableAt ℝ (Ring.inverse : (Vrpr →L[ℝ] Vrpr) → Vrpr →L[ℝ] Vrpr) (A μ) := by
    rw [hA_one]
    exact (hasFDerivAt_ringInverse (1 : (Vrpr →L[ℝ] Vrpr)ˣ)).differentiableAt
  have hInv_diff : DifferentiableAt ℝ (fun ν ↦ Ring.inverse (A ν)) μ := hRingInv.comp μ hA_diff
  have hprod_diff : DifferentiableAt ℝ (fun ν ↦ (Ring.inverse (A ν)) (rhs ν)) μ :=
    (hInv_diff.hasFDerivAt.clm_apply hrhs_diff.hasFDerivAt).differentiableAt
  have hunit_nhds : ∀ᶠ ν in 𝓝 μ, IsUnit (A ν) :=
    hA_diff.continuousAt.tendsto.eventually
      (Units.isOpen.mem_nhds (by rw [hA_one]; exact isUnit_one))
  have heq_nhds : ∀ᶠ ν in 𝓝 μ, u_r_sub ν = (Ring.inverse (A ν)) (rhs ν) := by
    filter_upwards [hu_sol, hunit_nhds] with ν hν ⟨uA, huA⟩
    have hAu : A ν (u_r_sub ν) = rhs ν := by
      have hBu : B ν (u_r_sub ν) = restL (l ν) := ContinuousLinearMap.ext fun v ↦ hν.2 (v : V) v.2
      change e.symm (B ν (u_r_sub ν)) = e.symm (restL (l ν))
      rw [hBu]
    rw [← huA, Ring.inverse_unit uA, ← hAu, ← huA, ← mul_apply_eq_comp, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_apply_eq_self]
  exact hprod_diff.congr_of_eventuallyEq heq_nhds

/-- **Exact PG-RB Reduced Gradient Under Inf–Sup Stability (`Eq. (9)`)**:
Eliminates the explicit solution-differentiability assumption `hu_diff` from
`hasFDerivAt_pgReducedObjective` by deducing Fréchet differentiability of `u_r_sub` at `μ` via
`differentiableAt_pgSolution_of_infSup`. -/
theorem hasFDerivAt_pgReducedObjective_of_infSup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Vrpr Vrdu : Submodule ℝ V}
    [FiniteDimensional ℝ Vrpr] [FiniteDimensional ℝ Vrdu]
    (hdim : Module.finrank ℝ Vrpr = Module.finrank ℝ Vrdu)
    {Θ : E → ℝ} {DΘ : E →L[ℝ] ℝ}
    {a : E → V →L[ℝ] V →L[ℝ] ℝ} {Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {l : E → V →L[ℝ] ℝ} {Dl : E →L[ℝ] V →L[ℝ] ℝ}
    {j : E → V →L[ℝ] ℝ} {Dj : E →L[ℝ] V →L[ℝ] ℝ}
    {k : E → V →L[ℝ] V →L[ℝ] ℝ} {Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {u_r_sub : E → Vrpr} {μ : E} {p_r : V} {α : ℝ}
    (hΘ : HasFDerivAt Θ DΘ μ) (ha : HasFDerivAt a Da μ) (hl : HasFDerivAt l Dl μ)
    (hj : HasFDerivAt j Dj μ) (hk : HasFDerivAt k Dk μ)
    (hk_symm : ∀ w₁ w₂ : V, k μ w₁ w₂ = k μ w₂ w₁)
    (hα : ((a μ).bilinearComp Vrpr.subtypeL Vrdu.subtypeL).SatisfiesInfSupWith α)
    (hu_sol : ∀ᶠ ν in 𝓝 μ, IsDiscretePrimalSolution (a ν) (l ν) Vrpr Vrdu (u_r_sub ν : V))
    (hp_sol : IsDiscreteDualSolution (a μ) (j μ) (k μ) Vrpr Vrdu (u_r_sub μ : V) p_r) :
    HasFDerivAt (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r_sub ν : V))
      (adjointFDeriv DΘ Da Dl Dj Dk (u_r_sub μ : V) p_r) μ :=
  hasFDerivAt_pgReducedObjective hΘ ha hl hj hk
    (differentiableAt_pgSolution_of_infSup hdim ha hl hα hu_sol).hasFDerivAt
    hk_symm hu_sol hp_sol

/-- Coordinate Riesz-gradient identity for `Eq. (9)` on `EuclideanSpace ℝ (Fin P)`
under discrete inf–sup stability, eliminating `Du_r_sub` and `hu_diff` from
`pgRieszGrad_apply_eq` via `differentiableAt_pgSolution_of_infSup`. -/
theorem pgRieszGrad_apply_eq_of_infSup {P : ℕ} {Vrpr Vrdu : Submodule ℝ V}
    [FiniteDimensional ℝ Vrpr] [FiniteDimensional ℝ Vrdu]
    (hdim : Module.finrank ℝ Vrpr = Module.finrank ℝ Vrdu)
    {Θ : EuclideanSpace ℝ (Fin P) → ℝ} {DΘ : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ}
    {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {Da : EuclideanSpace ℝ (Fin P) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {l : EuclideanSpace ℝ (Fin P) → V →L[ℝ] ℝ} {Dl : EuclideanSpace ℝ (Fin P) →L[ℝ] V →L[ℝ] ℝ}
    {j : EuclideanSpace ℝ (Fin P) → V →L[ℝ] ℝ} {Dj : EuclideanSpace ℝ (Fin P) →L[ℝ] V →L[ℝ] ℝ}
    {k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {Dk : EuclideanSpace ℝ (Fin P) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {u_r_sub : EuclideanSpace ℝ (Fin P) → Vrpr} {μ : EuclideanSpace ℝ (Fin P)} {p_r : V}
    {α : ℝ}
    (hΘ : HasFDerivAt Θ DΘ μ) (ha : HasFDerivAt a Da μ) (hl : HasFDerivAt l Dl μ)
    (hj : HasFDerivAt j Dj μ) (hk : HasFDerivAt k Dk μ)
    (hk_symm : ∀ w₁ w₂ : V, k μ w₁ w₂ = k μ w₂ w₁)
    (hα : ((a μ).bilinearComp Vrpr.subtypeL Vrdu.subtypeL).SatisfiesInfSupWith α)
    (hu_sol : ∀ᶠ ν in 𝓝 μ, IsDiscretePrimalSolution (a ν) (l ν) Vrpr Vrdu (u_r_sub ν : V))
    (hp_sol : IsDiscreteDualSolution (a μ) (j μ) (k μ) Vrpr Vrdu (u_r_sub μ : V) p_r)
    (i : Fin P) :
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P))).symm
        (fderiv ℝ (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r_sub ν : V)) μ)) i =
      (DΘ (EuclideanSpace.single i 1) + Dj (EuclideanSpace.single i 1) (u_r_sub μ : V) +
        Dk (EuclideanSpace.single i 1) (u_r_sub μ : V) (u_r_sub μ : V)) +
      (Dl (EuclideanSpace.single i 1) p_r -
        Da (EuclideanSpace.single i 1) (u_r_sub μ : V) p_r) :=
  pgRieszGrad_apply_eq hΘ ha hl hj hk
    (differentiableAt_pgSolution_of_infSup hdim ha hl hα hu_sol).hasFDerivAt
    hk_symm hu_sol hp_sol i

end ConformingPG

/-! ### 3. A Posteriori Error Estimation (Proposition 2.1) -/

section APosteriori

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Dual norm of the primal residual restricted to the discrete FOM test space `Vhdu`. -/
noncomputable def primalResidualNormOn (a : V →L[ℝ] V →L[ℝ] ℝ) (l : V →L[ℝ] ℝ)
    (Vhdu : Submodule ℝ V) (u : V) : ℝ :=
  ‖(primalResidual a l u).comp Vhdu.subtypeL‖

/-- Definitional unfolding of `primalResidualNormOn`. -/
lemma primalResidualNormOn_def (a : V →L[ℝ] V →L[ℝ] ℝ) (l : V →L[ℝ] ℝ)
    (Vhdu : Submodule ℝ V) (u : V) :
    primalResidualNormOn a l Vhdu u = ‖(primalResidual a l u).comp Vhdu.subtypeL‖ := by rfl

/-- Dual norm of the dual residual restricted to the discrete FOM primal space `Vhpr`. -/
noncomputable def dualResidualNormOn (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] ℝ)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (Vhpr : Submodule ℝ V) (u p : V) : ℝ :=
  ‖(dualResidual a j k u p).comp Vhpr.subtypeL‖

/-- Definitional unfolding of `dualResidualNormOn`. -/
lemma dualResidualNormOn_def (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] ℝ)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (Vhpr : Submodule ℝ V) (u p : V) :
    dualResidualNormOn a j k Vhpr u p = ‖(dualResidual a j k u p).comp Vhpr.subtypeL‖ := by rfl

/-- The restricted primal residual norm is bounded above by the full dual norm on `V`. -/
theorem primalResidualNormOn_le_norm (a : V →L[ℝ] V →L[ℝ] ℝ) (l : V →L[ℝ] ℝ)
    (Vhdu : Submodule ℝ V) (u : V) :
    primalResidualNormOn a l Vhdu u ≤ ‖primalResidual a l u‖ := by
  rw [primalResidualNormOn]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  simpa using (primalResidual a l u).le_opNorm (v : V)

/-- The restricted dual residual norm is bounded above by the full dual norm on `V`. -/
theorem dualResidualNormOn_le_norm (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] ℝ)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (Vhpr : Submodule ℝ V) (u p : V) :
    dualResidualNormOn a j k Vhpr u p ≤ ‖dualResidual a j k u p‖ := by
  rw [dualResidualNormOn]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q ↦ ?_
  simpa using (dualResidual a j k u p).le_opNorm (q : V)

/-- Primal a posteriori error estimator
$\Delta_{\mathrm{pr}}(\mu) := \alpha_\mu^{-1} \|r_\mu^{\mathrm{pr}}(u_{r,\mu})\|$
(Proposition 2.1 `(i)`). -/
noncomputable def primalErrorEst (α resPr : ℝ) : ℝ :=
  α⁻¹ * resPr

/-- Definitional unfolding of `primalErrorEst`. -/
lemma primalErrorEst_def (α resPr : ℝ) :
    primalErrorEst α resPr = α⁻¹ * resPr := by rfl

/-- Dual a posteriori error estimator
$\Delta_{\mathrm{du}}(\mu) :=
\alpha_\mu^{-1} (2 \gamma_{k_\mu} \Delta_{\mathrm{pr}}(\mu) +
\|r_\mu^{\mathrm{du}}(u_{r,\mu}, p_{r,\mu})\|)$ (Proposition 2.1 `(ii)`). -/
noncomputable def dualErrorEst (α γk resPr resDu : ℝ) : ℝ :=
  α⁻¹ * (2 * γk * primalErrorEst α resPr + resDu)

/-- Definitional unfolding of `dualErrorEst`. -/
lemma dualErrorEst_def (α γk resPr resDu : ℝ) :
    dualErrorEst α γk resPr resDu = α⁻¹ * (2 * γk * primalErrorEst α resPr + resDu) := by rfl

/-- Objective functional a posteriori error estimator
$\Delta_{\hat{\mathcal{J}}_r}(\mu) :=
\Delta_{\mathrm{pr}}(\mu) \|r_\mu^{\mathrm{du}}(u_{r,\mu}, p_{r,\mu})\| +
\Delta_{\mathrm{pr}}(\mu)^2 \gamma_{k_\mu}$ (Proposition 2.1 `(iii)`). -/
noncomputable def objectiveErrorEst (α γk resPr resDu : ℝ) : ℝ :=
  primalErrorEst α resPr * resDu + (primalErrorEst α resPr) ^ 2 * γk

/-- Definitional unfolding of `objectiveErrorEst`. -/
lemma objectiveErrorEst_def (α γk resPr resDu : ℝ) :
    objectiveErrorEst α γk resPr resDu =
      primalErrorEst α resPr * resDu + (primalErrorEst α resPr) ^ 2 * γk := by rfl

/-- Nonnegativity of `primalErrorEst` for `0 < α` and `0 ≤ resPr`. -/
lemma primalErrorEst_nonneg {α resPr : ℝ} (hα : 0 < α) (hres : 0 ≤ resPr) :
    0 ≤ primalErrorEst α resPr :=
  mul_nonneg (inv_nonneg.mpr hα.le) hres

/-- Monotonicity of `primalErrorEst` in the residual norm for `0 < α`. -/
lemma primalErrorEst_mono {α r₁ r₂ : ℝ} (hα : 0 < α) (hr : r₁ ≤ r₂) :
    primalErrorEst α r₁ ≤ primalErrorEst α r₂ :=
  mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hα.le)

/-- Monotonicity of `dualErrorEst` in both residual norms for `0 < α` and `0 ≤ γk`. -/
lemma dualErrorEst_mono {α γk rPr₁ rPr₂ rDu₁ rDu₂ : ℝ} (hα : 0 < α) (hγk : 0 ≤ γk)
    (hrPr : rPr₁ ≤ rPr₂) (hrDu : rDu₁ ≤ rDu₂) :
    dualErrorEst α γk rPr₁ rDu₁ ≤ dualErrorEst α γk rPr₂ rDu₂ := by
  unfold dualErrorEst
  have hpr := primalErrorEst_mono hα hrPr
  gcongr

/-- Monotonicity of `objectiveErrorEst` in both residual norms for `0 < α`, `0 ≤ γk`,
and `0 ≤ rPr₁`, `0 ≤ rDu₁`. -/
lemma objectiveErrorEst_mono {α γk rPr₁ rPr₂ rDu₁ rDu₂ : ℝ} (hα : 0 < α) (hγk : 0 ≤ γk)
    (hrPr0 : 0 ≤ rPr₁) (hrDu0 : 0 ≤ rDu₁) (hrPr : rPr₁ ≤ rPr₂) (hrDu : rDu₁ ≤ rDu₂) :
    objectiveErrorEst α γk rPr₁ rDu₁ ≤ objectiveErrorEst α γk rPr₂ rDu₂ := by
  unfold objectiveErrorEst
  have hpr0 := primalErrorEst_nonneg hα hrPr0
  have hpr := primalErrorEst_mono hα hrPr
  have hpr2 : 0 ≤ primalErrorEst α rPr₂ := primalErrorEst_nonneg hα (hrPr0.trans hrPr)
  gcongr

/-- **Proposition 2.1 `(i)` (Primal PG-RB A Posteriori Error Bound)**:
$\|u_{h,\mu} - u_{r,\mu}\| \le \Delta_{\mathrm{pr}}(\mu)$. -/
theorem norm_primal_sub_pg_le {a : V →L[ℝ] V →L[ℝ] ℝ} {l : V →L[ℝ] ℝ}
    {Vhpr Vhdu Vrpr Vrdu : Submodule ℝ V}
    (hsub_pr : Vrpr ≤ Vhpr) {u_h u_r : V}
    (hu_h : IsDiscretePrimalSolution a l Vhpr Vhdu u_h)
    (hu_r : IsDiscretePrimalSolution a l Vrpr Vrdu u_r) {α : ℝ}
    (hα : (a.bilinearComp Vhpr.subtypeL Vhdu.subtypeL).SatisfiesInfSupWith α) :
    ‖u_h - u_r‖ ≤ primalErrorEst α (primalResidualNormOn a l Vhdu u_r) := by
  let diff : Vhpr := ⟨u_h - u_r, Vhpr.sub_mem hu_h.1 (hsub_pr hu_r.1)⟩
  let Bh := a.bilinearComp Vhpr.subtypeL Vhdu.subtypeL
  have hres_eq : Bh diff = (primalResidual a l u_r).comp Vhdu.subtypeL := by
    ext ⟨v, hv⟩
    simp only [Bh, ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, diff, map_sub, sub_apply,
      ContinuousLinearMap.comp_apply, primalResidual_apply]
    linarith [hu_h.2 v hv]
  have hinf : α * ‖diff‖ ≤ primalResidualNormOn a l Vhdu u_r := by
    rw [primalResidualNormOn, ← hres_eq]
    exact hα.mul_norm_le diff
  have hnorm_eq : ‖diff‖ = ‖u_h - u_r‖ := rfl
  rw [hnorm_eq] at hinf
  rw [primalErrorEst, inv_mul_eq_div, le_div_iff₀' hα.pos]
  exact hinf

/-- Full-$V'$ dual-norm corollary of Proposition 2.1 `(i)`. -/
theorem norm_primal_sub_pg_le_full {a : V →L[ℝ] V →L[ℝ] ℝ} {l : V →L[ℝ] ℝ}
    {Vhpr Vhdu Vrpr Vrdu : Submodule ℝ V}
    (hsub_pr : Vrpr ≤ Vhpr) {u_h u_r : V}
    (hu_h : IsDiscretePrimalSolution a l Vhpr Vhdu u_h)
    (hu_r : IsDiscretePrimalSolution a l Vrpr Vrdu u_r) {α : ℝ}
    (hα : (a.bilinearComp Vhpr.subtypeL Vhdu.subtypeL).SatisfiesInfSupWith α) :
    ‖u_h - u_r‖ ≤ primalErrorEst α ‖primalResidual a l u_r‖ :=
  (norm_primal_sub_pg_le hsub_pr hu_h hu_r hα).trans
    (primalErrorEst_mono hα.pos (primalResidualNormOn_le_norm a l Vhdu u_r))

/-- **Proposition 2.1 `(ii)` (Dual PG-RB A Posteriori Error Bound)**:
$\|p_{h,\mu} - p_{r,\mu}\| \le \Delta_{\mathrm{du}}(\mu) :=
\alpha_\mu^{-1}(2 \gamma_{k_\mu} \Delta_{\mathrm{pr}}(\mu) +
\|r_\mu^{\mathrm{du}}(u_{r,\mu}, p_{r,\mu})\|)$. -/
theorem norm_dual_sub_pg_le {a : V →L[ℝ] V →L[ℝ] ℝ} {l j : V →L[ℝ] ℝ}
    {k : V →L[ℝ] V →L[ℝ] ℝ} {Vhpr Vhdu Vrpr Vrdu : Submodule ℝ V}
    [FiniteDimensional ℝ Vhpr] [FiniteDimensional ℝ Vhdu]
    (hdim : Module.finrank ℝ Vhpr = Module.finrank ℝ Vhdu)
    (hsub_pr : Vrpr ≤ Vhpr) (hsub_du : Vrdu ≤ Vhdu) {u_h p_h u_r p_r : V}
    (hu_h : IsDiscretePrimalSolution a l Vhpr Vhdu u_h)
    (hp_h : IsDiscreteDualSolution a j k Vhpr Vhdu u_h p_h)
    (hu_r : IsDiscretePrimalSolution a l Vrpr Vrdu u_r)
    (hp_r : IsDiscreteDualSolution a j k Vrpr Vrdu u_r p_r) {α γk : ℝ}
    (hα : (a.bilinearComp Vhpr.subtypeL Vhdu.subtypeL).SatisfiesInfSupWith α)
    (hγk_nonneg : 0 ≤ γk) (hγk : ∀ w₁ w₂ : V, |k w₁ w₂| ≤ γk * ‖w₁‖ * ‖w₂‖) :
    ‖p_h - p_r‖ ≤
      dualErrorEst α γk (primalResidualNormOn a l Vhdu u_r)
        (dualResidualNormOn a j k Vhpr u_r p_r) := by
  have hα_du := satisfiesInfSupWith_flip_of_finrank_eq Vhpr Vhdu hdim hα
  let diff_p : Vhdu := ⟨p_h - p_r, Vhdu.sub_mem hp_h.1 (hsub_du hp_r.1)⟩
  let Bh := a.bilinearComp Vhpr.subtypeL Vhdu.subtypeL
  have hnorm_rhs : ‖Bh.flip diff_p‖ ≤
      2 * γk * primalErrorEst α (primalResidualNormOn a l Vhdu u_r) +
        dualResidualNormOn a j k Vhpr u_r p_r := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by
      have hpr0 : 0 ≤ primalErrorEst α (primalResidualNormOn a l Vhdu u_r) :=
        primalErrorEst_nonneg hα.pos (norm_nonneg _)
      have hdu0 : 0 ≤ dualResidualNormOn a j k Vhpr u_r p_r := norm_nonneg _
      positivity) fun q ↦ ?_
    have hval : Bh.flip diff_p q =
        dualResidual a j k u_r p_r (q : V) + 2 * k (q : V) (u_h - u_r) := by
      simp only [Bh, ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearComp_apply,
        Submodule.coe_subtypeL, Submodule.coe_subtype, diff_p, map_sub, dualResidual_apply]
      have h1 := hp_h.2 (q : V) q.2
      linarith
    rw [hval, Real.norm_eq_abs]
    have hres_le : |dualResidual a j k u_r p_r (q : V)| ≤
        dualResidualNormOn a j k Vhpr u_r p_r * ‖q‖ := by
      simpa [dualResidualNormOn] using ((dualResidual a j k u_r p_r).comp Vhpr.subtypeL).le_opNorm q
    have hk_le : |k (q : V) (u_h - u_r)| ≤ γk * ‖q‖ * ‖u_h - u_r‖ := by
      simpa [Submodule.norm_coe] using hγk (q : V) (u_h - u_r)
    have hpr_bd' : γk * ‖q‖ * ‖u_h - u_r‖ ≤
        γk * ‖q‖ * primalErrorEst α (primalResidualNormOn a l Vhdu u_r) := by
      have := norm_primal_sub_pg_le hsub_pr hu_h hu_r hα
      gcongr
    calc |dualResidual a j k u_r p_r (q : V) + 2 * k (q : V) (u_h - u_r)|
        ≤ |dualResidual a j k u_r p_r (q : V)| + |2 * k (q : V) (u_h - u_r)| :=
            abs_add_le _ _
      _ = |dualResidual a j k u_r p_r (q : V)| + 2 * |k (q : V) (u_h - u_r)| := by
            rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      _ ≤ dualResidualNormOn a j k Vhpr u_r p_r * ‖q‖ +
            2 * (γk * ‖q‖ * primalErrorEst α (primalResidualNormOn a l Vhdu u_r)) := by
            linarith
      _ = (2 * γk * primalErrorEst α (primalResidualNormOn a l Vhdu u_r) +
            dualResidualNormOn a j k Vhpr u_r p_r) * ‖q‖ := by ring
  have hinf : α * ‖p_h - p_r‖ ≤ ‖Bh.flip diff_p‖ := hα_du.mul_norm_le diff_p
  rw [dualErrorEst, inv_mul_eq_div, le_div_iff₀' hα.pos]
  exact hinf.trans hnorm_rhs

/-- Full-$V'$ dual-norm corollary of Proposition 2.1 `(ii)`. -/
theorem norm_dual_sub_pg_le_full {a : V →L[ℝ] V →L[ℝ] ℝ} {l j : V →L[ℝ] ℝ}
    {k : V →L[ℝ] V →L[ℝ] ℝ} {Vhpr Vhdu Vrpr Vrdu : Submodule ℝ V}
    [FiniteDimensional ℝ Vhpr] [FiniteDimensional ℝ Vhdu]
    (hdim : Module.finrank ℝ Vhpr = Module.finrank ℝ Vhdu)
    (hsub_pr : Vrpr ≤ Vhpr) (hsub_du : Vrdu ≤ Vhdu) {u_h p_h u_r p_r : V}
    (hu_h : IsDiscretePrimalSolution a l Vhpr Vhdu u_h)
    (hp_h : IsDiscreteDualSolution a j k Vhpr Vhdu u_h p_h)
    (hu_r : IsDiscretePrimalSolution a l Vrpr Vrdu u_r)
    (hp_r : IsDiscreteDualSolution a j k Vrpr Vrdu u_r p_r) {α γk : ℝ}
    (hα : (a.bilinearComp Vhpr.subtypeL Vhdu.subtypeL).SatisfiesInfSupWith α)
    (hγk_nonneg : 0 ≤ γk) (hγk : ∀ w₁ w₂ : V, |k w₁ w₂| ≤ γk * ‖w₁‖ * ‖w₂‖) :
    ‖p_h - p_r‖ ≤
      dualErrorEst α γk ‖primalResidual a l u_r‖ ‖dualResidual a j k u_r p_r‖ :=
  (norm_dual_sub_pg_le hdim hsub_pr hsub_du hu_h hp_h hu_r hp_r hα hγk_nonneg hγk).trans
    (dualErrorEst_mono hα.pos hγk_nonneg (primalResidualNormOn_le_norm a l Vhdu u_r)
      (dualResidualNormOn_le_norm a j k Vhpr u_r p_r))

/-- **Exact Error Representation for the Reduced Objective Functional**:
$\hat{\mathcal{J}}_h(\mu) - \hat{\mathcal{J}}_r(\mu) =
r_\mu^{\mathrm{du}}(u_{r,\mu}, p_{r,\mu})[u_{h,\mu} - u_{r,\mu}] +
k_\mu(u_{h,\mu} - u_{r,\mu}, u_{h,\mu} - u_{r,\mu})$,
because $p_{r,\mu} \in V_r^{\mathrm{du}} \subseteq V_h^{\mathrm{du}}$ implies
$a_\mu(u_{h,\mu} - u_{r,\mu}, p_{r,\mu}) = l_\mu(p_{r,\mu}) - l_\mu(p_{r,\mu}) = 0$. -/
theorem fomObjective_sub_pgObjective_eq {a : V →L[ℝ] V →L[ℝ] ℝ} {l j : V →L[ℝ] ℝ}
    {k : V →L[ℝ] V →L[ℝ] ℝ} {Vhpr Vhdu Vrpr Vrdu : Submodule ℝ V}
    (hsub_du : Vrdu ≤ Vhdu) (θ : ℝ) {u_h u_r p_r : V}
    (hu_h : IsDiscretePrimalSolution a l Vhpr Vhdu u_h)
    (hu_r : IsDiscretePrimalSolution a l Vrpr Vrdu u_r)
    (hp_r : IsDiscreteDualSolution a j k Vrpr Vrdu u_r p_r)
    (hk_symm : ∀ w₁ w₂ : V, k w₁ w₂ = k w₂ w₁) :
    quadraticObjective θ j k u_h - quadraticObjective θ j k u_r =
      dualResidual a j k u_r p_r (u_h - u_r) + k (u_h - u_r) (u_h - u_r) := by
  have ha_orth : a (u_h - u_r) p_r = 0 := by
    rw [map_sub, sub_apply, hu_h.2 p_r (hsub_du hp_r.1), hu_r.2 p_r hp_r.1, sub_self]
  have hk_expand : k u_h u_h - k u_r u_r =
      2 * k (u_h - u_r) u_r + k (u_h - u_r) (u_h - u_r) := by
    have h1 : k u_h u_h = k ((u_h - u_r) + u_r) ((u_h - u_r) + u_r) := by simp
    rw [h1, map_add, map_add]
    simp [hk_symm u_r (u_h - u_r)]
    ring
  rw [quadraticObjective_def, quadraticObjective_def, dualResidual_apply, map_sub j u_h u_r]
  linarith

/-- **Proposition 2.1 `(iii)` (Objective Functional PG-RB A Posteriori Error Bound)**:
$|\hat{\mathcal{J}}_h(\mu) - \hat{\mathcal{J}}_r(\mu)| \le
\Delta_{\hat{\mathcal{J}}_r}(\mu) :=
\Delta_{\mathrm{pr}}(\mu) \|r_\mu^{\mathrm{du}}(u_{r,\mu}, p_{r,\mu})\| +
\Delta_{\mathrm{pr}}(\mu)^2 \gamma_{k_\mu}$. -/
theorem abs_fomObjective_sub_pgObjective_le {a : V →L[ℝ] V →L[ℝ] ℝ} {l j : V →L[ℝ] ℝ}
    {k : V →L[ℝ] V →L[ℝ] ℝ} {Vhpr Vhdu Vrpr Vrdu : Submodule ℝ V}
    (hsub_pr : Vrpr ≤ Vhpr) (hsub_du : Vrdu ≤ Vhdu) (θ : ℝ) {u_h u_r p_r : V}
    (hu_h : IsDiscretePrimalSolution a l Vhpr Vhdu u_h)
    (hu_r : IsDiscretePrimalSolution a l Vrpr Vrdu u_r)
    (hp_r : IsDiscreteDualSolution a j k Vrpr Vrdu u_r p_r) {α γk : ℝ}
    (hα : (a.bilinearComp Vhpr.subtypeL Vhdu.subtypeL).SatisfiesInfSupWith α)
    (hk_symm : ∀ w₁ w₂ : V, k w₁ w₂ = k w₂ w₁)
    (hγk_nonneg : 0 ≤ γk) (hγk : ∀ w₁ w₂ : V, |k w₁ w₂| ≤ γk * ‖w₁‖ * ‖w₂‖) :
    |quadraticObjective θ j k u_h - quadraticObjective θ j k u_r| ≤
      objectiveErrorEst α γk (primalResidualNormOn a l Vhdu u_r)
        (dualResidualNormOn a j k Vhpr u_r p_r) := by
  rw [fomObjective_sub_pgObjective_eq hsub_du θ hu_h hu_r hp_r hk_symm, objectiveErrorEst]
  let diff : Vhpr := ⟨u_h - u_r, Vhpr.sub_mem hu_h.1 (hsub_pr hu_r.1)⟩
  have hres_le : |dualResidual a j k u_r p_r (u_h - u_r)| ≤
      dualResidualNormOn a j k Vhpr u_r p_r * ‖u_h - u_r‖ := by
    have h1 := ((dualResidual a j k u_r p_r).comp Vhpr.subtypeL).le_opNorm diff
    have hnorm_eq : ‖diff‖ = ‖u_h - u_r‖ := rfl
    rw [hnorm_eq] at h1
    simpa [dualResidualNormOn, diff] using h1
  have hk_le : |k (u_h - u_r) (u_h - u_r)| ≤ γk * ‖u_h - u_r‖ ^ 2 := by
    calc |k (u_h - u_r) (u_h - u_r)| ≤ γk * ‖u_h - u_r‖ * ‖u_h - u_r‖ := hγk _ _
      _ = γk * ‖u_h - u_r‖ ^ 2 := by ring
  have hpr_bd := norm_primal_sub_pg_le hsub_pr hu_h hu_r hα
  calc |dualResidual a j k u_r p_r (u_h - u_r) + k (u_h - u_r) (u_h - u_r)|
      ≤ |dualResidual a j k u_r p_r (u_h - u_r)| + |k (u_h - u_r) (u_h - u_r)| := abs_add_le _ _
    _ ≤ dualResidualNormOn a j k Vhpr u_r p_r * ‖u_h - u_r‖ + γk * ‖u_h - u_r‖ ^ 2 :=
        add_le_add hres_le hk_le
    _ ≤ dualResidualNormOn a j k Vhpr u_r p_r *
          primalErrorEst α (primalResidualNormOn a l Vhdu u_r) +
          γk * (primalErrorEst α (primalResidualNormOn a l Vhdu u_r)) ^ 2 := by
        have hdu0 : 0 ≤ dualResidualNormOn a j k Vhpr u_r p_r := norm_nonneg _
        gcongr
    _ = primalErrorEst α (primalResidualNormOn a l Vhdu u_r) *
          dualResidualNormOn a j k Vhpr u_r p_r +
          (primalErrorEst α (primalResidualNormOn a l Vhdu u_r)) ^ 2 * γk := by ring

/-- Full-$V'$ dual-norm corollary of Proposition 2.1 `(iii)`. -/
theorem abs_fomObjective_sub_pgObjective_le_full {a : V →L[ℝ] V →L[ℝ] ℝ} {l j : V →L[ℝ] ℝ}
    {k : V →L[ℝ] V →L[ℝ] ℝ} {Vhpr Vhdu Vrpr Vrdu : Submodule ℝ V}
    (hsub_pr : Vrpr ≤ Vhpr) (hsub_du : Vrdu ≤ Vhdu) (θ : ℝ) {u_h u_r p_r : V}
    (hu_h : IsDiscretePrimalSolution a l Vhpr Vhdu u_h)
    (hu_r : IsDiscretePrimalSolution a l Vrpr Vrdu u_r)
    (hp_r : IsDiscreteDualSolution a j k Vrpr Vrdu u_r p_r) {α γk : ℝ}
    (hα : (a.bilinearComp Vhpr.subtypeL Vhdu.subtypeL).SatisfiesInfSupWith α)
    (hk_symm : ∀ w₁ w₂ : V, k w₁ w₂ = k w₂ w₁)
    (hγk_nonneg : 0 ≤ γk) (hγk : ∀ w₁ w₂ : V, |k w₁ w₂| ≤ γk * ‖w₁‖ * ‖w₂‖) :
    |quadraticObjective θ j k u_h - quadraticObjective θ j k u_r| ≤
      objectiveErrorEst α γk ‖primalResidual a l u_r‖ ‖dualResidual a j k u_r p_r‖ :=
  (abs_fomObjective_sub_pgObjective_le hsub_pr hsub_du θ hu_h hu_r hp_r hα
      hk_symm hγk_nonneg hγk).trans
    (objectiveErrorEst_mono hα.pos hγk_nonneg (norm_nonneg _) (norm_nonneg _)
      (primalResidualNormOn_le_norm a l Vhdu u_r)
      (dualResidualNormOn_le_norm a j k Vhpr u_r p_r))

/-- **Snapshot Exactness at Enriched Parameters**: Whenever the FOM primal and dual solutions
$u_{h,\mu}$ and $p_{h,\mu}$ lie in the reduced spaces $V_r^{\mathrm{pr}}$ and $V_r^{\mathrm{du}}$,
the unique PG-RB solutions coincide with $(u_{h,\mu}, p_{h,\mu})$, the FOM-restricted residuals
vanish, and the error estimators $\Delta_{\mathrm{pr}}, \Delta_{\mathrm{du}},
\Delta_{\hat{\mathcal{J}}_r}$ all equal `0`. -/
theorem pg_exact_of_mem_subspace {a : V →L[ℝ] V →L[ℝ] ℝ} {l j : V →L[ℝ] ℝ}
    {k : V →L[ℝ] V →L[ℝ] ℝ} {Vhpr Vhdu Vrpr Vrdu : Submodule ℝ V}
    [FiniteDimensional ℝ Vrpr] [FiniteDimensional ℝ Vrdu]
    (hdim : Module.finrank ℝ Vrpr = Module.finrank ℝ Vrdu)
    (hsub_pr : Vrpr ≤ Vhpr) (hsub_du : Vrdu ≤ Vhdu) {u_h p_h u_r p_r : V}
    (hu_h : IsDiscretePrimalSolution a l Vhpr Vhdu u_h)
    (hp_h : IsDiscreteDualSolution a j k Vhpr Vhdu u_h p_h)
    (hu_h_mem : u_h ∈ Vrpr) (hp_h_mem : p_h ∈ Vrdu)
    (hu_r : IsDiscretePrimalSolution a l Vrpr Vrdu u_r)
    (hp_r : IsDiscreteDualSolution a j k Vrpr Vrdu u_r p_r) {α_r γk : ℝ}
    (hα_r : (a.bilinearComp Vrpr.subtypeL Vrdu.subtypeL).SatisfiesInfSupWith α_r) :
    u_r = u_h ∧ p_r = p_h ∧
      primalResidualNormOn a l Vhdu u_r = 0 ∧
      dualResidualNormOn a j k Vhpr u_r p_r = 0 ∧
      primalErrorEst α_r (primalResidualNormOn a l Vhdu u_r) = 0 ∧
      dualErrorEst α_r γk (primalResidualNormOn a l Vhdu u_r)
        (dualResidualNormOn a j k Vhpr u_r p_r) = 0 ∧
      objectiveErrorEst α_r γk (primalResidualNormOn a l Vhdu u_r)
        (dualResidualNormOn a j k Vhpr u_r p_r) = 0 := by
  have hα_du := satisfiesInfSupWith_flip_of_finrank_eq Vrpr Vrdu hdim hα_r
  have hu_eq : u_r = u_h :=
    eq_of_isDiscretePrimalSolution hα_r hu_r ⟨hu_h_mem, fun v hv ↦ hu_h.2 v (hsub_du hv)⟩
  have hp_eq : p_r = p_h := by
    let diff_p : Vrdu := ⟨p_r - p_h, Vrdu.sub_mem hp_r.1 hp_h_mem⟩
    have hzero : (a.bilinearComp Vrpr.subtypeL Vrdu.subtypeL).flip diff_p = 0 := by
      ext ⟨q, hq⟩
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearComp_apply,
        Submodule.coe_subtypeL, Submodule.coe_subtype, diff_p, map_sub, zero_apply]
      have h1 := hp_r.2 q hq
      have h2 := hp_h.2 q (hsub_pr hq)
      rw [hu_eq] at h1
      linarith
    have hnorm : α_r * ‖diff_p‖ ≤ 0 := by simpa [hzero] using hα_du.mul_norm_le diff_p
    have hdiff0 : diff_p = 0 :=
      norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hnorm hα_du.pos) (norm_nonneg _))
    exact sub_eq_zero.mp (congrArg Subtype.val hdiff0)
  have hres_pr : primalResidualNormOn a l Vhdu u_r = 0 := by
    rw [primalResidualNormOn, norm_eq_zero]
    ext ⟨v, hv⟩; simp [hu_eq, hu_h.2 v hv]
  have hres_du : dualResidualNormOn a j k Vhpr u_r p_r = 0 := by
    rw [dualResidualNormOn, norm_eq_zero]
    ext ⟨q, hq⟩
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      dualResidual_apply, zero_apply, hu_eq, hp_eq]
    linarith [hp_h.2 q hq]
  exact ⟨hu_eq, hp_eq, hres_pr, hres_du, by simp [primalErrorEst, hres_pr],
    by simp [dualErrorEst, primalErrorEst, hres_pr, hres_du],
    by simp [objectiveErrorEst, primalErrorEst, hres_pr, hres_du]⟩

/-- **PG-RB Objective and Gradient Exactness at Enriched Snapshots**: When the FOM primal and
dual solutions $u_{h,\mu}$ and $p_{h,\mu}$ lie in the reduced subspaces $V_r^{\mathrm{pr}}$ and
$V_r^{\mathrm{du}}$, both the reduced objective value $\hat{\mathcal{J}}_r(\mu)$ and its
Fréchet derivative $D\hat{\mathcal{J}}_r(\mu)$ match the full-order quantities at $\mu$. -/
theorem pg_grad_exact_of_mem_subspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Vhpr Vhdu Vrpr Vrdu : Submodule ℝ V} [FiniteDimensional ℝ Vhpr] [FiniteDimensional ℝ Vhdu]
    [FiniteDimensional ℝ Vrpr] [FiniteDimensional ℝ Vrdu]
    (hdim_h : Module.finrank ℝ Vhpr = Module.finrank ℝ Vhdu)
    (hdim_r : Module.finrank ℝ Vrpr = Module.finrank ℝ Vrdu)
    (hsub_pr : Vrpr ≤ Vhpr) (hsub_du : Vrdu ≤ Vhdu) {Θ : E → ℝ} {DΘ : E →L[ℝ] ℝ}
    {a : E → V →L[ℝ] V →L[ℝ] ℝ} {Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {l : E → V →L[ℝ] ℝ} {Dl : E →L[ℝ] V →L[ℝ] ℝ} {j : E → V →L[ℝ] ℝ} {Dj : E →L[ℝ] V →L[ℝ] ℝ}
    {k : E → V →L[ℝ] V →L[ℝ] ℝ} {Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {u_h_sub : E → Vhpr} {u_r_sub : E → Vrpr} {μ : E} {p_h p_r : V} {α_h α_r : ℝ}
    (hΘ : HasFDerivAt Θ DΘ μ) (ha : HasFDerivAt a Da μ) (hl : HasFDerivAt l Dl μ)
    (hj : HasFDerivAt j Dj μ) (hk : HasFDerivAt k Dk μ)
    (hk_symm : ∀ w₁ w₂ : V, k μ w₁ w₂ = k μ w₂ w₁)
    (hα_h : ((a μ).bilinearComp Vhpr.subtypeL Vhdu.subtypeL).SatisfiesInfSupWith α_h)
    (hα_r : ((a μ).bilinearComp Vrpr.subtypeL Vrdu.subtypeL).SatisfiesInfSupWith α_r)
    (hu_h_sol : ∀ᶠ ν in 𝓝 μ, IsDiscretePrimalSolution (a ν) (l ν) Vhpr Vhdu (u_h_sub ν : V))
    (hp_h : IsDiscreteDualSolution (a μ) (j μ) (k μ) Vhpr Vhdu (u_h_sub μ : V) p_h)
    (hu_h_mem : (u_h_sub μ : V) ∈ Vrpr) (hp_h_mem : p_h ∈ Vrdu)
    (hu_r_sol : ∀ᶠ ν in 𝓝 μ, IsDiscretePrimalSolution (a ν) (l ν) Vrpr Vrdu (u_r_sub ν : V))
    (hp_r : IsDiscreteDualSolution (a μ) (j μ) (k μ) Vrpr Vrdu (u_r_sub μ : V) p_r) :
    quadraticObjective (Θ μ) (j μ) (k μ) (u_r_sub μ : V) =
      quadraticObjective (Θ μ) (j μ) (k μ) (u_h_sub μ : V) ∧
    fderiv ℝ (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r_sub ν : V)) μ =
      fderiv ℝ (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_h_sub ν : V)) μ := by
  obtain ⟨hu_eq, hp_eq, _⟩ := pg_exact_of_mem_subspace (γk := 0) hdim_r hsub_pr hsub_du
    hu_h_sol.self_of_nhds hp_h hu_h_mem hp_h_mem hu_r_sol.self_of_nhds hp_r hα_r
  have hdr :=
    hasFDerivAt_pgReducedObjective_of_infSup hdim_r hΘ ha hl hj hk hk_symm hα_r hu_r_sol hp_r
  have hdh :=
    hasFDerivAt_pgReducedObjective_of_infSup hdim_h hΘ ha hl hj hk hk_symm hα_h hu_h_sol hp_h
  exact ⟨by rw [hu_eq], by rw [hdr.fderiv, hdh.fderiv, hu_eq, hp_eq]⟩

/-- **PG-RB Riesz Gradient Exactness at Enriched Snapshots**: On a real Hilbert parameter space
`E`, the Riesz gradient `(InnerProductSpace.toDual ℝ E).symm (fderiv ...)` of the PG-RB reduced
objective matches that of the FOM reduced objective whenever $u_{h,\mu} \in V_r^{\mathrm{pr}}$ and
$p_{h,\mu} \in V_r^{\mathrm{du}}$. -/
theorem pg_rieszGrad_exact_of_mem_subspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Vhpr Vhdu Vrpr Vrdu : Submodule ℝ V}
    [FiniteDimensional ℝ Vhpr] [FiniteDimensional ℝ Vhdu]
    [FiniteDimensional ℝ Vrpr] [FiniteDimensional ℝ Vrdu]
    (hdim_h : Module.finrank ℝ Vhpr = Module.finrank ℝ Vhdu)
    (hdim_r : Module.finrank ℝ Vrpr = Module.finrank ℝ Vrdu)
    (hsub_pr : Vrpr ≤ Vhpr) (hsub_du : Vrdu ≤ Vhdu) {Θ : E → ℝ} {DΘ : E →L[ℝ] ℝ}
    {a : E → V →L[ℝ] V →L[ℝ] ℝ} {Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {l : E → V →L[ℝ] ℝ} {Dl : E →L[ℝ] V →L[ℝ] ℝ} {j : E → V →L[ℝ] ℝ} {Dj : E →L[ℝ] V →L[ℝ] ℝ}
    {k : E → V →L[ℝ] V →L[ℝ] ℝ} {Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {u_h_sub : E → Vhpr} {u_r_sub : E → Vrpr} {μ : E} {p_h p_r : V} {α_h α_r : ℝ}
    (hΘ : HasFDerivAt Θ DΘ μ) (ha : HasFDerivAt a Da μ) (hl : HasFDerivAt l Dl μ)
    (hj : HasFDerivAt j Dj μ) (hk : HasFDerivAt k Dk μ)
    (hk_symm : ∀ w₁ w₂ : V, k μ w₁ w₂ = k μ w₂ w₁)
    (hα_h : ((a μ).bilinearComp Vhpr.subtypeL Vhdu.subtypeL).SatisfiesInfSupWith α_h)
    (hα_r : ((a μ).bilinearComp Vrpr.subtypeL Vrdu.subtypeL).SatisfiesInfSupWith α_r)
    (hu_h_sol : ∀ᶠ ν in 𝓝 μ, IsDiscretePrimalSolution (a ν) (l ν) Vhpr Vhdu (u_h_sub ν : V))
    (hp_h : IsDiscreteDualSolution (a μ) (j μ) (k μ) Vhpr Vhdu (u_h_sub μ : V) p_h)
    (hu_h_mem : (u_h_sub μ : V) ∈ Vrpr) (hp_h_mem : p_h ∈ Vrdu)
    (hu_r_sol : ∀ᶠ ν in 𝓝 μ, IsDiscretePrimalSolution (a ν) (l ν) Vrpr Vrdu (u_r_sub ν : V))
    (hp_r : IsDiscreteDualSolution (a μ) (j μ) (k μ) Vrpr Vrdu (u_r_sub μ : V) p_r) :
    (InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r_sub ν : V)) μ) =
      (InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_h_sub ν : V)) μ) :=
  congrArg (InnerProductSpace.toDual ℝ E).symm
    (pg_grad_exact_of_mem_subspace hdim_h hdim_r hsub_pr hsub_du hΘ ha hl hj hk hk_symm
      hα_h hα_r hu_h_sol hp_h hu_h_mem hp_h_mem hu_r_sol hp_r).2

end APosteriori

end Papers.arxiv_2105_01433
