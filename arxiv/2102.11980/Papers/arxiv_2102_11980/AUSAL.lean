module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Mou Sun, and Wotao Yin,
   "Decomposition Methods for Global Solutions of Mixed-Integer Linear Programs",
   arXiv:2102.11980 (2021-02-23), https://arxiv.org/abs/2102.11980. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2102_11980.Defs
public import Papers.arxiv_2102_11980.ExactPenalization
public import Papers.arxiv_2102_11980.ReverseNormCuts

/-!
# AUSAL Algorithm, Convergence, and Solution Guarantees

Formalization of the Alternating Update for the Sharp Augmented Lagrangian (AUSAL) algorithm,
its finite termination and iteration complexity estimate, the augmented Lagrangian suboptimality
inequality chain, and $\varepsilon$-solution guarantees under exact penalization or explicit
large penalties, formalized from Kaizhao Sun, Mou Sun, and Wotao Yin, "Decomposition Methods for
Global Solutions of Mixed-Integer Linear Programs" (`arXiv:2102.11980`, 2021-02-23).

## Main declarations

- **First-stage AUSAL objective**: `TwoBlockMILP.ausalObj`, `TwoBlockMILP.ausalObj_def`,
  `TwoBlockMILP.ausalObj_apply`, `TwoBlockMILP.continuous_ausalObj`,
  `TwoBlockMILP.alFun_eq_ausalObj_add_valueFun`,
  `TwoBlockMILP.alDualFun_eq_sInf_ausalObj_add_valueFun`.
- **AUSAL execution & convergence**: `IsAUSALRun`, `isAUSALRun_iff`, `IsAUSALRun.zStar_mem_Z`,
  `IsAUSALRun.ub_gap_le`, `IsAUSALRun.of_ubGap`, `IsAUSALRun_of_cutGap`,
  `IsAUSALRun.alFun_le_alDualFun_add`, `ausal_exists_minimal_run_and_complexity`,
  `ausal_exists_run_and_complexity`, `ausal_zero_dichotomy`.
- **Penalty inequalities & exact-penalization / penalty solves**:
  `alDual_subopt_ineq_chain`, `isEpsSolution_of_alSubopt_of_exactPenalization`,
  `IsAUSALRun.isEpsSolution_of_exactPenalization`, `ausal_exactPenalization_epsSolution`,
  `isEpsSolution_of_alSubopt_of_penalty`, `ausal_penalty_epsSolution`,
  `ausal_penalty_complexity_bound`.

## Source correspondence

- `S3_ALM.tex`, `\label{Subsection: primal}`:
  - `\label{alg1}`: `TwoBlockMILP.ausalObj`, `IsAUSALRun`,
    `IsAUSALRun.alFun_le_alDualFun_add`, `ausal_zero_dichotomy`.
  - `\label{thm: primal convergence}`: `ausal_exists_run_and_complexity`,
    `ausal_exists_minimal_run_and_complexity`.
- `S3_ALM.tex`, `\label{Subsection: penalty}`:
  - `\label{lemma: penalty}`: `alDual_subopt_ineq_chain`.
  - `\label{thm: exact_1}`: `isEpsSolution_of_alSubopt_of_exactPenalization`,
    `IsAUSALRun.isEpsSolution_of_exactPenalization`, `ausal_exactPenalization_epsSolution`.
  - `\label{thm: penalized}`: `isEpsSolution_of_alSubopt_of_penalty`,
    `ausal_penalty_epsSolution`, `ausal_penalty_complexity_bound`.

## Formalization notes

None (routine notation normalizations in `S3_ALM.tex` such as `g^\top \bar{z}` and
`A\bar{x} + B\bar{z}` in `\label{lemma: penalty}` and `\label{thm: penalized}` are formalized in
their intended sense).
-/

public section

namespace Papers.arxiv_2102_11980

open Optimization
open scoped Matrix

/-! ### 1. First-Stage AUSAL Objective and Two-Stage Splitting -/

namespace TwoBlockMILP

section AUSALObj

variable {m n d : ℕ} (P : TwoBlockMILP m n d)

/-- First-stage linear objective `z ↦ ⟨g + Bᵀ lam, z⟩` in the two-stage AUSAL decomposition
of the augmented Lagrangian subproblem. -/
noncomputable def ausalObj (lam : Fin m → ℝ) (z : Fin d → ℝ) : ℝ :=
  (P.gReal + P.bRealᵀ *ᵥ lam) ⬝ᵥ z

/-- Definitional formula for `TwoBlockMILP.ausalObj`. -/
lemma ausalObj_def (lam : Fin m → ℝ) (z : Fin d → ℝ) :
    P.ausalObj lam z = (P.gReal + P.bRealᵀ *ᵥ lam) ⬝ᵥ z := by rfl

/-- Evaluation rule for `TwoBlockMILP.ausalObj`. -/
@[simp, grind =] lemma ausalObj_apply (lam : Fin m → ℝ) (z : Fin d → ℝ) :
    P.ausalObj lam z = (P.gReal + P.bRealᵀ *ᵥ lam) ⬝ᵥ z := by rfl

/-- Continuity of `z ↦ P.ausalObj lam z` on `Fin d → ℝ`. -/
theorem continuous_ausalObj (lam : Fin m → ℝ) : Continuous (P.ausalObj lam) := by
  rw [show P.ausalObj lam = fun z ↦ (P.gReal + P.bRealᵀ *ᵥ lam) ⬝ᵥ z from
    funext (P.ausalObj_apply lam)]
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

private lemma alFun_eq_ausalObj_add_inner (x : Fin n → ℝ) (z : Fin d → ℝ) (lam : Fin m → ℝ)
    (rho : ℝ) :
    P.alFun x z lam rho = P.ausalObj lam z +
      ((P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ x + rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z)) := by
  rw [P.alFun_def, P.obj_def, P.residual_def, P.ausalObj_def, dotProduct_add, add_dotProduct,
    add_dotProduct, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  ring

/-- When `x` attains `P.valueFun z lam rho`, the augmented Lagrangian `P.alFun x z lam rho`
equals `P.ausalObj lam z + P.valueFun z lam rho`. -/
theorem alFun_eq_ausalObj_add_valueFun {x : Fin n → ℝ} {z : Fin d → ℝ} {lam : Fin m → ℝ}
    {rho : ℝ}
    (hx : (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ x +
      rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) = P.valueFun z lam rho) :
    P.alFun x z lam rho = P.ausalObj lam z + P.valueFun z lam rho := by
  rw [P.alFun_eq_ausalObj_add_inner, hx]

/-- Two-stage decomposition of `P.alDualFun lam rho` via `P.ausalObj` and `P.valueFun`. -/
theorem alDualFun_eq_sInf_ausalObj_add_valueFun (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (hZ : P.Z.Nonempty) (hZc : IsCompact P.Z) (lam : Fin m → ℝ) (rho : ℝ) :
    P.alDualFun lam rho =
      sInf ((fun z ↦ P.ausalObj lam z + P.valueFun z lam rho) '' P.Z) := by
  simpa [P.ausalObj_apply] using P.alDualFun_eq_sInf_valueFun hX hXc hZ hZc lam rho

end AUSALObj

end TwoBlockMILP

/-! ### 2. AUSAL Execution Predicate, Soundness, and Iteration Complexity -/

section AUSALAlgorithm

/-- Predicate characterizing a complete finite run of the AUSAL procedure on `P` at `(lam, rho)`
with tolerance `eps`: it executes a reverse norm cut sequence on `P.Z` for `P.ausalObj lam` and
`fun w ↦ P.valueFun w lam rho` with Lipschitz modulus `rho * matrixL1OpNorm P.bReal`, stops at
step `1 ≤ T` under either the upper-lower gap criterion (returning `zStar = zBest T`) or the
local cut-gap criterion (returning `zStar = z T`), and returns `xStar ∈ P.X` attaining
`P.valueFun zStar lam rho`. -/
structure IsAUSALRun {m n d : ℕ} (P : TwoBlockMILP m n d) (lam : Fin m → ℝ) (rho eps : ℝ)
    (z : ℕ → Fin d → ℝ) (t ub : ℕ → ℝ) (zBest : ℕ → Fin d → ℝ) (T : ℕ)
    (xStar : Fin n → ℝ) (zStar : Fin d → ℝ) : Prop where
  /-- Underlying reverse norm cut trajectory on `P.Z`. -/
  cutSeq : IsReverseNormCutSeq P.Z (P.ausalObj lam) (fun w ↦ P.valueFun w lam rho)
    (rho * matrixL1OpNorm P.bReal) z t ub zBest
  /-- Stopping step satisfies `1 ≤ T`. -/
  T_pos : 1 ≤ T
  /-- Stopping criterion and selected `z`-iterate. -/
  stop :
    (ub T - (P.ausalObj lam (z T) + t T) ≤ eps ∧ zStar = zBest T) ∨
      (P.valueFun (z T) lam rho - t T ≤ eps ∧ zStar = z T)
  /-- Returned `x`-iterate lies in `P.X`. -/
  xStar_mem : xStar ∈ P.X
  /-- Returned `x`-iterate minimizes the inner value function subproblem at `zStar`. -/
  xStar_opt :
    (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ xStar +
      rho * l1Norm (P.aReal *ᵥ xStar + P.bReal *ᵥ zStar) = P.valueFun zStar lam rho

/-- Equivalence characterization of `IsAUSALRun`. -/
@[grind =] lemma isAUSALRun_iff {m n d : ℕ} {P : TwoBlockMILP m n d} {lam : Fin m → ℝ}
    {rho eps : ℝ} {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ} {zBest : ℕ → Fin d → ℝ} {T : ℕ}
    {xStar : Fin n → ℝ} {zStar : Fin d → ℝ} :
    IsAUSALRun P lam rho eps z t ub zBest T xStar zStar ↔
      IsReverseNormCutSeq P.Z (P.ausalObj lam) (fun w ↦ P.valueFun w lam rho)
          (rho * matrixL1OpNorm P.bReal) z t ub zBest ∧
        1 ≤ T ∧
        ((ub T - (P.ausalObj lam (z T) + t T) ≤ eps ∧ zStar = zBest T) ∨
          (P.valueFun (z T) lam rho - t T ≤ eps ∧ zStar = z T)) ∧
        xStar ∈ P.X ∧
        (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ xStar +
          rho * l1Norm (P.aReal *ᵥ xStar + P.bReal *ᵥ zStar) = P.valueFun zStar lam rho :=
  ⟨fun h ↦ ⟨h.cutSeq, h.T_pos, h.stop, h.xStar_mem, h.xStar_opt⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Every `IsAUSALRun` output `zStar` belongs to `P.Z`. -/
theorem IsAUSALRun.zStar_mem_Z {m n d : ℕ} {P : TwoBlockMILP m n d} {lam : Fin m → ℝ}
    {rho eps : ℝ} {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ} {zBest : ℕ → Fin d → ℝ} {T : ℕ}
    {xStar : Fin n → ℝ} {zStar : Fin d → ℝ}
    (hRun : IsAUSALRun P lam rho eps z t ub zBest T xStar zStar) : zStar ∈ P.Z := by
  rcases hRun.stop with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact hRun.cutSeq.zBest_mem_Z hRun.T_pos
  · exact hRun.cutSeq.mem_Z T

/-- Every `IsAUSALRun` satisfies the upper-lower gap stopping inequality
`ub T - (P.ausalObj lam (z T) + t T) ≤ eps`. -/
theorem IsAUSALRun.ub_gap_le {m n d : ℕ} {P : TwoBlockMILP m n d} {lam : Fin m → ℝ}
    {rho eps : ℝ} {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ} {zBest : ℕ → Fin d → ℝ} {T : ℕ}
    {xStar : Fin n → ℝ} {zStar : Fin d → ℝ}
    (hRun : IsAUSALRun P lam rho eps z t ub zBest T xStar zStar) :
    ub T - (P.ausalObj lam (z T) + t T) ≤ eps := by
  rcases hRun.stop with ⟨hub, _⟩ | ⟨hq, _⟩
  · exact hub
  · have hub_le : ub T ≤ P.ausalObj lam (z T) + P.valueFun (z T) lam rho :=
      hRun.cutSeq.ub_le_obj hRun.T_pos le_rfl
    linarith

/-- Constructs an `IsAUSALRun` when terminating via the upper-lower gap criterion
`ub T - (P.ausalObj lam (z T) + t T) ≤ eps` with incumbent `zStar = zBest T`. -/
theorem IsAUSALRun.of_ubGap {m n d : ℕ} {P : TwoBlockMILP m n d} {lam : Fin m → ℝ}
    {rho eps : ℝ} {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ} {zBest : ℕ → Fin d → ℝ} {T : ℕ}
    {xStar : Fin n → ℝ} {zStar : Fin d → ℝ}
    (hseq : IsReverseNormCutSeq P.Z (P.ausalObj lam) (fun w ↦ P.valueFun w lam rho)
      (rho * matrixL1OpNorm P.bReal) z t ub zBest)
    (hT : 1 ≤ T) (hub : ub T - (P.ausalObj lam (z T) + t T) ≤ eps) (hz : zStar = zBest T)
    (hx : xStar ∈ P.X)
    (hxOpt : (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ xStar +
      rho * l1Norm (P.aReal *ᵥ xStar + P.bReal *ᵥ zStar) = P.valueFun zStar lam rho) :
    IsAUSALRun P lam rho eps z t ub zBest T xStar zStar :=
  ⟨hseq, hT, Or.inl ⟨hub, hz⟩, hx, hxOpt⟩

/-- Constructs an `IsAUSALRun` when terminating via the local cut-gap criterion
`P.valueFun (z T) lam rho - t T ≤ eps` with current iterate `zStar = z T`. -/
theorem IsAUSALRun_of_cutGap {m n d : ℕ} {P : TwoBlockMILP m n d} {lam : Fin m → ℝ}
    {rho eps : ℝ} {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ} {zBest : ℕ → Fin d → ℝ} {T : ℕ}
    {xStar : Fin n → ℝ} {zStar : Fin d → ℝ}
    (hseq : IsReverseNormCutSeq P.Z (P.ausalObj lam) (fun w ↦ P.valueFun w lam rho)
      (rho * matrixL1OpNorm P.bReal) z t ub zBest)
    (hT : 1 ≤ T) (hq : P.valueFun (z T) lam rho - t T ≤ eps) (hz : zStar = z T)
    (hx : xStar ∈ P.X)
    (hxOpt : (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ xStar +
      rho * l1Norm (P.aReal *ᵥ xStar + P.bReal *ᵥ zStar) = P.valueFun zStar lam rho) :
    IsAUSALRun P lam rho eps z t ub zBest T xStar zStar :=
  ⟨hseq, hT, Or.inr ⟨hq, hz⟩, hx, hxOpt⟩

private lemma valueFun_lipschitz_on_Z {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hX : P.X.Nonempty) (hXc : IsCompact P.X) (lam : Fin m → ℝ) {rho : ℝ} (hrho : 0 ≤ rho) :
    ∀ u ∈ P.Z, ∀ v ∈ P.Z,
      |P.valueFun u lam rho - P.valueFun v lam rho| ≤
        (rho * matrixL1OpNorm P.bReal) * l1Norm (u - v) :=
  fun u _ v _ ↦ P.valueFun_lipschitz hX hXc u v lam hrho

/-- Soundness of AUSAL: for compact `P.X` and `P.Z` and `0 ≤ rho`, any `IsAUSALRun` output
`(xStar, zStar)` satisfies `xStar ∈ P.X`, `zStar ∈ P.Z`, and
`P.alFun xStar zStar lam rho ≤ P.alDualFun lam rho + eps`. -/
theorem IsAUSALRun.alFun_le_alDualFun_add {m n d : ℕ} {P : TwoBlockMILP m n d}
    {lam : Fin m → ℝ} {rho eps : ℝ} {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ}
    {zBest : ℕ → Fin d → ℝ} {T : ℕ} {xStar : Fin n → ℝ} {zStar : Fin d → ℝ}
    (hRun : IsAUSALRun P lam rho eps z t ub zBest T xStar zStar)
    (hXc : IsCompact P.X) (hZc : IsCompact P.Z) (hrho : 0 ≤ rho) :
    xStar ∈ P.X ∧ zStar ∈ P.Z ∧ P.alFun xStar zStar lam rho ≤ P.alDualFun lam rho + eps := by
  have hX : P.X.Nonempty := ⟨xStar, hRun.xStar_mem⟩
  have hZ : P.Z.Nonempty := ⟨z 0, hRun.cutSeq.z0_mem⟩
  have hLip := valueFun_lipschitz_on_Z P hX hXc lam hrho
  have hopt := reverseNormCut_incumbent_eps_opt hRun.cutSeq hLip hRun.T_pos (eps := eps)
  have hStage : zStar ∈ P.Z ∧ P.ausalObj lam zStar + P.valueFun zStar lam rho ≤
      sInf ((fun w ↦ P.ausalObj lam w + P.valueFun w lam rho) '' P.Z) + eps := by
    rcases hRun.stop with ⟨hub, rfl⟩ | ⟨hq, rfl⟩
    · exact hopt.1 hub
    · obtain ⟨hzT, hle, _⟩ := hopt.2 hq
      exact ⟨hzT, hle⟩
  rw [← P.alDualFun_eq_sInf_ausalObj_add_valueFun hX hXc hZ hZc lam rho] at hStage
  refine ⟨hRun.xStar_mem, hStage.1, ?_⟩
  rw [P.alFun_eq_ausalObj_add_valueFun hRun.xStar_opt]
  exact hStage.2

/-- Existence of a minimal-stopping AUSAL execution together with the exponential iteration
complexity bound `(T : ℝ) ≤ (1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps) ^ d`. -/
theorem ausal_exists_minimal_run_and_complexity {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) (lam : Fin m → ℝ) {rho eps : ℝ} (hrho : 0 ≤ rho) (heps : 0 < eps)
    {z₀ zBar : Fin d → ℝ} (hz₀ : z₀ ∈ P.Z) {R : ℝ} (hR : 0 ≤ R)
    (hsub : P.Z ⊆ closedL1Ball zBar R) :
    ∃ z t ub zBest T xStar zStar,
      z 0 = z₀ ∧
      IsAUSALRun P lam rho eps z t ub zBest T xStar zStar ∧
      zStar = zBest T ∧
      (∀ j, 1 ≤ j → j < T → eps < ub j - (P.ausalObj lam (z j) + t j)) ∧
      (T : ℝ) ≤ (1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps) ^ d ∧
      P.alFun xStar zStar lam rho ≤ P.alDualFun lam rho + eps := by
  classical
  have hX : P.X.Nonempty := P.nonempty_X hA
  have hK : 0 ≤ rho * matrixL1OpNorm P.bReal := mul_nonneg hrho (matrixL1OpNorm_nonneg P.bReal)
  have hLip := valueFun_lipschitz_on_Z P hX hA.compact_X lam hrho
  obtain ⟨z, t, ub, zBest, hz0, hseq⟩ := exists_isReverseNormCutSeq hA.compact_Z hz₀
    (P.continuous_ausalObj lam) (fun w ↦ P.valueFun w lam rho) (rho * matrixL1OpNorm P.bReal)
  obtain ⟨T₁, hT₁_pos, hT₁_bd, _, hT₁_ub, _⟩ := reverseNormCut_complexity hA.compact_Z hK hLip
    heps hR hsub hseq
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ub k - (P.ausalObj lam (z k) + t k) ≤ eps :=
    ⟨T₁, hT₁_pos, hT₁_ub⟩
  let T : ℕ := Nat.find hex
  have hT_spec : 1 ≤ T ∧ ub T - (P.ausalObj lam (z T) + t T) ≤ eps := Nat.find_spec hex
  have hT_le : T ≤ T₁ := Nat.find_min' hex ⟨hT₁_pos, hT₁_ub⟩
  have hT_bd : (T : ℝ) ≤ (1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps) ^ d := by
    have hcast : (T : ℝ) ≤ (T₁ : ℝ) := by exact_mod_cast hT_le
    exact hcast.trans (by simpa [mul_assoc] using hT₁_bd)
  have hT_min : ∀ j, 1 ≤ j → j < T → eps < ub j - (P.ausalObj lam (z j) + t j) := by
    intro j hj1 hjlt
    have hnot : ¬ (1 ≤ j ∧ ub j - (P.ausalObj lam (z j) + t j) ≤ eps) := Nat.find_min hex hjlt
    exact lt_of_not_ge fun hle ↦ hnot ⟨hj1, hle⟩
  let zStar : Fin d → ℝ := zBest T
  obtain ⟨xStar, hxStar, hxOpt⟩ := P.valueFun_attained hX hA.compact_X zStar lam rho
  have hRun : IsAUSALRun P lam rho eps z t ub zBest T xStar zStar :=
    IsAUSALRun.of_ubGap hseq hT_spec.1 hT_spec.2 rfl hxStar hxOpt
  have hAL := (hRun.alFun_le_alDualFun_add hA.compact_X hA.compact_Z hrho).2.2
  exact ⟨z, t, ub, zBest, T, xStar, zStar, hz0, hRun, rfl, hT_min, hT_bd, hAL⟩

/-- Finite convergence and iteration complexity of AUSAL: under `P.IsAssumption21`, `0 ≤ rho`,
`0 < eps`, `z₀ ∈ P.Z`, and `P.Z ⊆ closedL1Ball zBar R` (`0 ≤ R`), there exists an AUSAL
execution starting at `z₀` and terminating in at most
`(1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps) ^ d` iterations with an `eps`-optimal solution
of the augmented Lagrangian relaxation at `(lam, rho)`. -/
theorem ausal_exists_run_and_complexity {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) (lam : Fin m → ℝ) {rho eps : ℝ} (hrho : 0 ≤ rho) (heps : 0 < eps)
    {z₀ zBar : Fin d → ℝ} (hz₀ : z₀ ∈ P.Z) {R : ℝ} (hR : 0 ≤ R)
    (hsub : P.Z ⊆ closedL1Ball zBar R) :
    ∃ z t ub zBest T xStar zStar,
      z 0 = z₀ ∧
      IsAUSALRun P lam rho eps z t ub zBest T xStar zStar ∧
      (T : ℝ) ≤ (1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps) ^ d ∧
      P.alFun xStar zStar lam rho ≤ P.alDualFun lam rho + eps := by
  obtain ⟨z, t, ub, zBest, T, xStar, zStar, hz0, hRun, _, _, hT_bd, hAL⟩ :=
    ausal_exists_minimal_run_and_complexity P hA lam hrho heps hz₀ hR hsub
  exact ⟨z, t, ub, zBest, T, xStar, zStar, hz0, hRun, hT_bd, hAL⟩

/-- Asymptotic dichotomy for AUSAL at zero tolerance (`eps = 0`): for any reverse norm cut
trajectory of AUSAL on `P` under `P.IsAssumption21` and `0 ≤ rho`, either it terminates finitely
with an exact global minimizer `(xStar, zBest T)` of `P.alFun _ _ lam rho` on `P.X × P.Z`, or
the cutting-plane lower bounds increase monotonically to `P.alDualFun lam rho` and every
cluster point of `{z k}` lifts to a global minimizer of `P.alFun _ _ lam rho`. -/
theorem ausal_zero_dichotomy {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) (lam : Fin m → ℝ) {rho : ℝ} (hrho : 0 ≤ rho)
    {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ} {zBest : ℕ → Fin d → ℝ}
    (hseq : IsReverseNormCutSeq P.Z (P.ausalObj lam) (fun w ↦ P.valueFun w lam rho)
      (rho * matrixL1OpNorm P.bReal) z t ub zBest) :
    (∃ T xStar, IsAUSALRun P lam rho 0 z t ub zBest T xStar (zBest T) ∧
      xStar ∈ P.X ∧ zBest T ∈ P.Z ∧ P.alFun xStar (zBest T) lam rho = P.alDualFun lam rho) ∨
    ((∀ k ≥ 1, 0 < ub k - (P.ausalObj lam (z k) + t k)) ∧
      MonotoneOn (fun k ↦ P.ausalObj lam (z k) + t k) (Set.Ici 1) ∧
      Filter.Tendsto (fun k ↦ P.ausalObj lam (z k) + t k) Filter.atTop
        (nhds (P.alDualFun lam rho)) ∧
      ∀ zStar, MapClusterPt zStar Filter.atTop z →
        ∃ xStar ∈ P.X, zStar ∈ P.Z ∧ P.alFun xStar zStar lam rho = P.alDualFun lam rho) := by
  have hX : P.X.Nonempty := P.nonempty_X hA
  have hZ : P.Z.Nonempty := P.nonempty_Z hA
  have hLip := valueFun_lipschitz_on_Z P hX hA.compact_X lam hrho
  have hd := reverseNormCut_zero_dichotomy hA.compact_Z (P.continuous_ausalObj lam) hLip hseq
  rw [← P.alDualFun_eq_sInf_ausalObj_add_valueFun hX hA.compact_X hZ hA.compact_Z lam rho] at hd
  rcases hd with ⟨T, hT, hgap, hzB_mem, hmin⟩ | ⟨hpos, hmono, htend, hcl⟩
  · refine Or.inl ?_
    obtain ⟨xStar, hxStar, hxOpt⟩ := P.valueFun_attained hX hA.compact_X (zBest T) lam rho
    have hRun : IsAUSALRun P lam rho 0 z t ub zBest T xStar (zBest T) :=
      IsAUSALRun.of_ubGap hseq hT hgap rfl hxStar hxOpt
    have hal_le : P.alFun xStar (zBest T) lam rho ≤ P.alDualFun lam rho := by
      simpa using (hRun.alFun_le_alDualFun_add hA.compact_X hA.compact_Z hrho).2.2
    have hle_al : P.alDualFun lam rho ≤ P.alFun xStar (zBest T) lam rho :=
      P.alDualFun_le_alFun hA.compact_X hA.compact_Z hxStar hzB_mem lam rho
    exact ⟨T, xStar, hRun, hxStar, hzB_mem, le_antisymm hal_le hle_al⟩
  · refine Or.inr ⟨hpos, hmono, htend, fun zStar hzStar ↦ ?_⟩
    obtain ⟨hzStar_mem, hzStar_min⟩ := hcl zStar hzStar
    obtain ⟨xStar, hxStar, hxOpt⟩ := P.valueFun_attained hX hA.compact_X zStar lam rho
    refine ⟨xStar, hxStar, hzStar_mem, le_antisymm ?_
      (P.alDualFun_le_alFun hA.compact_X hA.compact_Z hxStar hzStar_mem lam rho)⟩
    rw [P.alFun_eq_ausalObj_add_valueFun hxOpt,
      P.alDualFun_eq_sInf_ausalObj_add_valueFun hX hA.compact_X hZ hA.compact_Z lam rho]
    exact le_csInf (hZ.image _) fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ hzStar_min hw

end AUSALAlgorithm

/-! ### 3. Penalty Inequality Chain, Exact-Penalization Solve, and Explicit Penalty Solve -/

section PenaltyAndExact

/-- Augmented Lagrangian suboptimality inequality chain: under `P.IsAssumption21` and
`‖lam‖ ≤ rho`, every `(xBar, zBar)` with `P.alFun xBar zBar lam rho ≤ P.alDualFun lam rho + eps`
satisfies
`P.obj xBar zBar ≤ P.obj xBar zBar + (rho - ‖lam‖) * l1Norm (P.residual xBar zBar) ≤
P.alFun xBar zBar lam rho ≤ P.optVal + eps`. -/
theorem alDual_subopt_ineq_chain {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {lam : Fin m → ℝ} {rho eps : ℝ}
    (hnorm : ‖lam‖ ≤ rho) {xBar : Fin n → ℝ} {zBar : Fin d → ℝ}
    (hal : P.alFun xBar zBar lam rho ≤ P.alDualFun lam rho + eps) :
    P.obj xBar zBar ≤ P.obj xBar zBar + (rho - ‖lam‖) * l1Norm (P.residual xBar zBar) ∧
      P.obj xBar zBar + (rho - ‖lam‖) * l1Norm (P.residual xBar zBar) ≤
        P.alFun xBar zBar lam rho ∧
      P.alFun xBar zBar lam rho ≤ P.optVal + eps := by
  have hdiff_nn : 0 ≤ rho - ‖lam‖ := sub_nonneg.mpr hnorm
  have hl1_nn : 0 ≤ l1Norm (P.residual xBar zBar) := l1Norm_nonneg _
  have h1 : P.obj xBar zBar ≤
      P.obj xBar zBar + (rho - ‖lam‖) * l1Norm (P.residual xBar zBar) := by
    linarith [mul_nonneg hdiff_nn hl1_nn]
  have hholder : -(‖lam‖ * l1Norm (P.residual xBar zBar)) ≤ lam ⬝ᵥ P.residual xBar zBar :=
    (abs_le.mp (abs_dotProduct_le_norm_mul_l1Norm lam (P.residual xBar zBar))).1
  have h2 : P.obj xBar zBar + (rho - ‖lam‖) * l1Norm (P.residual xBar zBar) ≤
      P.alFun xBar zBar lam rho := by
    rw [P.alFun_def]
    linarith
  have h3 : P.alFun xBar zBar lam rho ≤ P.optVal + eps := by
    linarith [P.alDualFun_le_optVal hA.feasible hA.compact_X hA.compact_Z lam rho]
  exact ⟨h1, h2, h3⟩

/-- If `‖lam‖ ≤ rho` and `(lam, rho - 1)` supports exact penalization under `P.IsAssumption21`,
then any `eps`-optimal solution `(xBar, zBar) ∈ P.X × P.Z` of the augmented Lagrangian relaxation
at `(lam, rho)` is an `eps`-solution of `P`. -/
theorem isEpsSolution_of_alSubopt_of_exactPenalization {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {lam : Fin m → ℝ} {rho eps : ℝ}
    (hnorm : ‖lam‖ ≤ rho) (hExact : P.PairSupportsExactPenalization lam (rho - 1))
    {xBar : Fin n → ℝ} {zBar : Fin d → ℝ} (hxBar : xBar ∈ P.X) (hzBar : zBar ∈ P.Z)
    (hal : P.alFun xBar zBar lam rho ≤ P.alDualFun lam rho + eps) :
    P.IsEpsSolution xBar zBar eps := by
  obtain ⟨h1, h2, h3⟩ := alDual_subopt_ineq_chain P hA hnorm hal
  have hobj : P.obj xBar zBar ≤ P.optVal + eps := h1.trans (h2.trans h3)
  have hdual : P.alDualFun lam (rho - 1) = P.optVal :=
    P.alDualFun_eq_optVal_of_pairSupportsExactPenalization hA hExact
  have hlow : P.optVal ≤ P.alFun xBar zBar lam (rho - 1) :=
    hdual ▸ P.alDualFun_le_alFun hA.compact_X hA.compact_Z hxBar hzBar lam (rho - 1)
  have hdiff : P.alFun xBar zBar lam rho - P.alFun xBar zBar lam (rho - 1) =
      l1Norm (P.residual xBar zBar) := by
    rw [P.alFun_def, P.alFun_def]
    ring
  have hres : l1Norm (P.residual xBar zBar) ≤ eps := by linarith
  exact ⟨hxBar, hzBar, hobj, hres⟩

/-- Any `IsAUSALRun` output `(xStar, zStar)` under `‖lam‖ ≤ rho` and exact penalization at
`(lam, rho - 1)` is an `eps`-solution of `P`. -/
theorem IsAUSALRun.isEpsSolution_of_exactPenalization {m n d : ℕ} {P : TwoBlockMILP m n d}
    {lam : Fin m → ℝ} {rho eps : ℝ} {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ}
    {zBest : ℕ → Fin d → ℝ} {T : ℕ} {xStar : Fin n → ℝ} {zStar : Fin d → ℝ}
    (hRun : IsAUSALRun P lam rho eps z t ub zBest T xStar zStar)
    (hA : P.IsAssumption21) (hnorm : ‖lam‖ ≤ rho)
    (hExact : P.PairSupportsExactPenalization lam (rho - 1)) :
    P.IsEpsSolution xStar zStar eps := by
  have hrho : 0 ≤ rho := (norm_nonneg lam).trans hnorm
  obtain ⟨hxStar, hzStar, hal⟩ := hRun.alFun_le_alDualFun_add hA.compact_X hA.compact_Z hrho
  exact isEpsSolution_of_alSubopt_of_exactPenalization P hA hnorm hExact hxStar hzStar hal

/-- Under `P.IsAssumption21`, if `‖lam‖ ≤ rho`, `(lam, rho - 1)` supports exact penalization,
`0 < eps`, `z₀ ∈ P.Z`, and `P.Z ⊆ closedL1Ball zBar R` (`0 ≤ R`), then AUSAL exists, terminates
within `(1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps) ^ d` iterations, and returns an
`eps`-solution `(xStar, zStar)` of `P`. -/
theorem ausal_exactPenalization_epsSolution {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {lam : Fin m → ℝ} {rho eps : ℝ}
    (hnorm : ‖lam‖ ≤ rho) (hExact : P.PairSupportsExactPenalization lam (rho - 1))
    (heps : 0 < eps) {z₀ zBar : Fin d → ℝ} (hz₀ : z₀ ∈ P.Z) {R : ℝ} (hR : 0 ≤ R)
    (hsub : P.Z ⊆ closedL1Ball zBar R) :
    ∃ z t ub zBest T xStar zStar,
      z 0 = z₀ ∧
      IsAUSALRun P lam rho eps z t ub zBest T xStar zStar ∧
      (T : ℝ) ≤ (1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps) ^ d ∧
      P.IsEpsSolution xStar zStar eps := by
  have hrho : 0 ≤ rho := (norm_nonneg lam).trans hnorm
  obtain ⟨z, t, ub, zBest, T, xStar, zStar, hz0, hRun, hT_bd, _⟩ :=
    ausal_exists_run_and_complexity P hA lam hrho heps hz₀ hR hsub
  exact ⟨z, t, ub, zBest, T, xStar, zStar, hz0, hRun, hT_bd,
    hRun.isEpsSolution_of_exactPenalization hA hnorm hExact⟩

/-- Explicit large-penalty threshold: under `P.IsAssumption21` and `0 < eps`, for any `rho`
satisfying `(l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z) / eps +
‖lam‖ + 1 ≤ rho`, every `eps`-optimal solution `(xBar, zBar) ∈ P.X × P.Z` of the augmented
Lagrangian relaxation at `(lam, rho)` is an `eps`-solution of `P`. -/
theorem isEpsSolution_of_alSubopt_of_penalty {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {lam : Fin m → ℝ} {rho eps : ℝ} (heps : 0 < eps)
    (hrho_ge :
      (l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z) / eps + ‖lam‖ + 1 ≤
        rho)
    {xBar : Fin n → ℝ} {zBar : Fin d → ℝ} (hxBar : xBar ∈ P.X) (hzBar : zBar ∈ P.Z)
    (hal : P.alFun xBar zBar lam rho ≤ P.alDualFun lam rho + eps) :
    P.IsEpsSolution xBar zBar eps := by
  have hD_nn : 0 ≤ l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z :=
    add_nonneg (mul_nonneg (l1Norm_nonneg _) (diamLinfty_nonneg _))
      (mul_nonneg (l1Norm_nonneg _) (diamLinfty_nonneg _))
  have hdiv_nn :
      0 ≤ (l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z) / eps :=
    div_nonneg hD_nn heps.le
  have hnorm_le : ‖lam‖ ≤ rho := by linarith
  have hgap_pos : 0 < rho - ‖lam‖ := by linarith
  obtain ⟨h1, h2, h3⟩ := alDual_subopt_ineq_chain P hA hnorm_le hal
  have hobj : P.obj xBar zBar ≤ P.optVal + eps := h1.trans (h2.trans h3)
  have hpen_le : P.obj xBar zBar + (rho - ‖lam‖) * l1Norm (P.residual xBar zBar) ≤
      P.optVal + eps := h2.trans h3
  obtain ⟨xOpt, zOpt, hopt⟩ := P.exists_isPrimalOptimal hA
  have hOptVal : P.obj xOpt zOpt = P.optVal :=
    ((P.isPrimalOptimal_iff_obj_eq_optVal hA).mp hopt).2
  have hdiff_obj : P.optVal - P.obj xBar zBar =
      P.cReal ⬝ᵥ (xOpt - xBar) + P.gReal ⬝ᵥ (zOpt - zBar) := by
    rw [← hOptVal, P.obj_def, P.obj_def, dotProduct_sub, dotProduct_sub]
    ring
  have hx_bd : P.cReal ⬝ᵥ (xOpt - xBar) ≤ l1Norm P.cReal * diamLinfty P.X :=
    dotProduct_sub_le_l1Norm_mul_diamLinfty hA.compact_X.isBounded P.cReal hopt.mem_X hxBar
  have hz_bd : P.gReal ⬝ᵥ (zOpt - zBar) ≤ l1Norm P.gReal * diamLinfty P.Z :=
    dotProduct_sub_le_l1Norm_mul_diamLinfty hA.compact_Z.isBounded P.gReal hopt.mem_Z hzBar
  have hmul_le :
      (rho - ‖lam‖) * l1Norm (P.residual xBar zBar) ≤
        l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z + eps := by
    linarith
  have hmul_ge :
      l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z + eps ≤
        (rho - ‖lam‖) * eps := by
    have hdiv_le :
        (l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z) / eps + 1 ≤
          rho - ‖lam‖ := by linarith
    calc l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z + eps
        = ((l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z) / eps + 1) *
            eps := by
          field_simp [heps.ne']
      _ ≤ (rho - ‖lam‖) * eps := mul_le_mul_of_nonneg_right hdiv_le heps.le
  have hres : l1Norm (P.residual xBar zBar) ≤ eps :=
    le_of_mul_le_mul_left (hmul_le.trans hmul_ge) hgap_pos
  exact ⟨hxBar, hzBar, hobj, hres⟩

/-- Single-penalty AUSAL global approximate solve: under `P.IsAssumption21`, for any
`lam : Fin m → ℝ`, `0 < eps`, `0 ≤ R`, `P.Z ⊆ closedL1Ball zBar₀ R`, and `z₀ ∈ P.Z`, setting
`rho := (l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z) / eps + ‖lam‖ + 1`,
every `eps`-optimal AL solution `(xBar, zBar)` at `(lam, rho)` is an `eps`-solution of `P`, and
there exists an AUSAL execution starting at `z₀` terminating in `1 ≤ T` iterations with
`(T : ℝ) ≤ (1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps) ^ d` returning an `eps`-solution
`(xStar, zStar)` of `P`. -/
theorem ausal_penalty_epsSolution {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) (lam : Fin m → ℝ) {eps : ℝ} (heps : 0 < eps)
    {zBar₀ z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R) (hsub : P.Z ⊆ closedL1Ball zBar₀ R)
    (hz₀ : z₀ ∈ P.Z) :
    let rho : ℝ :=
      (l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z) / eps + ‖lam‖ + 1
    0 < rho ∧ ‖lam‖ ≤ rho ∧
      (∀ xBar ∈ P.X, ∀ zBar ∈ P.Z, P.alFun xBar zBar lam rho ≤ P.alDualFun lam rho + eps →
        P.IsEpsSolution xBar zBar eps) ∧
      ∃ z t ub zBest T xStar zStar,
        z 0 = z₀ ∧
        IsAUSALRun P lam rho eps z t ub zBest T xStar zStar ∧
        1 ≤ T ∧
        (T : ℝ) ≤ (1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps) ^ d ∧
        P.IsEpsSolution xStar zStar eps := by
  intro rho
  have hD_nn : 0 ≤ l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z :=
    add_nonneg (mul_nonneg (l1Norm_nonneg _) (diamLinfty_nonneg _))
      (mul_nonneg (l1Norm_nonneg _) (diamLinfty_nonneg _))
  have hdiv_nn :
      0 ≤ (l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z) / eps :=
    div_nonneg hD_nn heps.le
  have hnorm_nn : 0 ≤ ‖lam‖ := norm_nonneg lam
  have hrho_pos : 0 < rho := by dsimp only [rho]; linarith
  have hnorm_le : ‖lam‖ ≤ rho := by dsimp only [rho]; linarith
  have hAll :
      ∀ xBar ∈ P.X, ∀ zBar ∈ P.Z, P.alFun xBar zBar lam rho ≤ P.alDualFun lam rho + eps →
        P.IsEpsSolution xBar zBar eps :=
    fun xBar hxBar zBar hzBar hal ↦
      isEpsSolution_of_alSubopt_of_penalty P hA heps le_rfl hxBar hzBar hal
  obtain ⟨z, t, ub, zBest, T, xStar, zStar, hz0, hRun, hT_bd, hAL⟩ :=
    ausal_exists_run_and_complexity P hA lam hrho_pos.le heps hz₀ hR hsub
  obtain ⟨hxStar, hzStar, _⟩ := hRun.alFun_le_alDualFun_add hA.compact_X hA.compact_Z hrho_pos.le
  refine ⟨hrho_pos, hnorm_le, hAll, z, t, ub, zBest, T, xStar, zStar, hz0, hRun,
    hRun.T_pos, hT_bd, hAll xStar hxStar zStar hzStar hAL⟩

/-- Explicit $\mathcal{O}(\varepsilon^{-2d})$ upper bound on the penalty-AUSAL iteration
complexity factor for `0 < eps ≤ 1`. -/
theorem ausal_penalty_complexity_bound {m n d : ℕ} (P : TwoBlockMILP m n d)
    (lam : Fin m → ℝ) {eps R : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1) (hR : 0 ≤ R) :
    let D : ℝ := l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z
    let rho : ℝ := D / eps + ‖lam‖ + 1
    (1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps) ^ d ≤
      (1 + 4 * (D + ‖lam‖ + 1) * matrixL1OpNorm P.bReal * R) ^ d / eps ^ (2 * d) := by
  intro D rho
  have hD_nn : 0 ≤ D :=
    add_nonneg (mul_nonneg (l1Norm_nonneg _) (diamLinfty_nonneg _))
      (mul_nonneg (l1Norm_nonneg _) (diamLinfty_nonneg _))
  have hnorm_nn : 0 ≤ ‖lam‖ := norm_nonneg lam
  have hB_nn : 0 ≤ matrixL1OpNorm P.bReal := matrixL1OpNorm_nonneg P.bReal
  have heps2 : 0 < eps ^ 2 := sq_pos_of_pos heps
  have heps2_le1 : eps ^ 2 ≤ 1 := by nlinarith
  have hrho_le : rho ≤ (D + ‖lam‖ + 1) / eps := by
    have hconst : ‖lam‖ + 1 ≤ (‖lam‖ + 1) / eps :=
      le_div_iff₀ heps |>.mpr (by nlinarith)
    have hadd : D / eps + (‖lam‖ + 1) ≤ D / eps + (‖lam‖ + 1) / eps := by linarith
    have heq : D / eps + (‖lam‖ + 1) / eps = (D + ‖lam‖ + 1) / eps := by ring
    dsimp only [rho]
    linarith
  have hbase_nn : 0 ≤ 1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps := by
    have hrho_nn : 0 ≤ rho := by
      have : 0 ≤ D / eps := div_nonneg hD_nn heps.le
      dsimp only [rho]; linarith
    positivity
  have hbase_le :
      1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps ≤
        (1 + 4 * (D + ‖lam‖ + 1) * matrixL1OpNorm P.bReal * R) / eps ^ 2 := by
    have h1_le : 1 ≤ 1 / eps ^ 2 := (le_div_iff₀ heps2).mpr (by linarith)
    have hterm :
        4 * rho * matrixL1OpNorm P.bReal * R / eps ≤
          4 * ((D + ‖lam‖ + 1) / eps) * matrixL1OpNorm P.bReal * R / eps := by
      gcongr
    have heq :
        4 * ((D + ‖lam‖ + 1) / eps) * matrixL1OpNorm P.bReal * R / eps =
          (4 * (D + ‖lam‖ + 1) * matrixL1OpNorm P.bReal * R) / eps ^ 2 := by
      ring
    have hadd :
        1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps ≤
          1 / eps ^ 2 + (4 * (D + ‖lam‖ + 1) * matrixL1OpNorm P.bReal * R) / eps ^ 2 := by
      linarith
    exact hadd.trans_eq (by ring)
  calc (1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps) ^ d
      ≤ ((1 + 4 * (D + ‖lam‖ + 1) * matrixL1OpNorm P.bReal * R) / eps ^ 2) ^ d :=
        pow_le_pow_left₀ hbase_nn hbase_le d
    _ = (1 + 4 * (D + ‖lam‖ + 1) * matrixL1OpNorm P.bReal * R) ^ d / (eps ^ 2) ^ d :=
        div_pow _ _ d
    _ = (1 + 4 * (D + ‖lam‖ + 1) * matrixL1OpNorm P.bReal * R) ^ d / eps ^ (2 * d) := by
        rw [← pow_mul]

end PenaltyAndExact

end Papers.arxiv_2102_11980
