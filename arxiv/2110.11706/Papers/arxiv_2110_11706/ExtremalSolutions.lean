module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, "The convergence analysis
   of an accelerated iteration for solving algebraic Riccati equations", arXiv:2110.11706v1,
   https://arxiv.org/abs/2110.11706v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11706.Preliminaries
public import Papers.arxiv_2110_11706.SteinStability

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.GelfandRadius
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Extremal PSD Solutions, Existence Criteria, and Closed-Loop Asymptotic Rate Bound

Formalizes Section 3.1 (`\ref{lem-sayed}`, `\ref{thm:pd1}`) and the asymptotic closed-loop rate
bound (`\ref{lem4}`) from `arXiv:2110.11706v1`:

1. **Extremal PSD solutions & 1-indexed DARE iteration**: `isMinimalPosSemidefSol`,
   `isMaximalPosSemidefSol`, `dareIter`, `minimalDareSol`, and uniqueness/monotone convergence
   results (`\label{lem-sayed}`).
2. **Sufficient existence criteria (`\label{thm:pd1}`, repaired)**: `dareSuperSet A G H` is
   nonempty and a PSD solution exists whenever `G.PosDef`, `spectralRadius ℂ (Aᴴ * A) < 1`, or
   `H = 0`.
3. **Asymptotic convergence rate bound (`\label{lem4}`)**: `dareOp_sub_dareOp_closedLoop` and
   `dareIter_limsup_le_spectralRadius_sq`.

## Main declarations

* `Papers.arxiv_2110_11706.isMinimalPosSemidefSol`
* `Papers.arxiv_2110_11706.isMaximalPosSemidefSol`
* `Papers.arxiv_2110_11706.dareIter`
* `Papers.arxiv_2110_11706.minimalDareSol`
* `Papers.arxiv_2110_11706.dareIter_converges_minimalSol`
* `Papers.arxiv_2110_11706.dareIter_converges_of_mem_steinSuperSet`
* `Papers.arxiv_2110_11706.dareIter_converges_maximalSol_of_asympStable`
* `Papers.arxiv_2110_11706.exists_posSemidef_dareSol_of_posDef_or_norm_lt_one`
* `Papers.arxiv_2110_11706.dareOp_sub_dareOp_closedLoop`
* `Papers.arxiv_2110_11706.dareIter_limsup_le_spectralRadius_sq`

## Source correspondence

Corresponds to `CDARE_by_Chiang_1009_revise.tex`
(`arXiv:2110.11706v1`, 2021-10-22):
* Section 3.1, Lemma `\ref{lem-sayed}` (lines 572–589): `dareIter_converges_minimalSol`,
  `dareIter_converges_of_mem_steinSuperSet`, `dareIter_converges_maximalSol_of_asympStable`.
* Section 3.1, Corollary `\ref{thm:pd1}` (lines 592–662):
  `exists_posSemidef_dareSol_of_posDef_or_norm_lt_one`.
* Section 3.2, Lemma `\ref{lem4}` (lines 691–696): `dareIter_limsup_le_spectralRadius_sq`.

## Formalization notes

* Corollary `\ref{thm:pd1}` (2) (line 597) states `ρ(Aᴴ A) ≤ 1` though the proof (line 608)
  requires `< 1` (`G = 0, A = 1, H = 1` has no solution at `= 1`); formalized with
  `G.PosDef ∨ spectralRadius ℂ (Aᴴ * A) < 1 ∨ H = 0`.
-/

public section

open Filter Matrix
open scoped Topology MatrixOrder ComplexOrder

namespace Papers.arxiv_2110_11706

/-! ### 1. Extremal PSD Solution Predicates and 1-Indexed DARE Sequence -/

section MinimalMaximalPredicates

variable {n : ℕ}

/-- Minimal PSD DARE solution: `X ≥ 0`, `R_d(X) = X`, and `X ≤ S` for all PSD solutions `S`. -/
noncomputable def isMinimalPosSemidefSol (A G H X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  X.PosSemidef ∧ dareOp A G H X = X ∧ ∀ S, S.PosSemidef → dareOp A G H S = S → X ≤ S

/-- Definitional formula for `isMinimalPosSemidefSol`. -/
theorem isMinimalPosSemidefSol_def (A G H X : Matrix (Fin n) (Fin n) ℂ) :
    isMinimalPosSemidefSol A G H X = (X.PosSemidef ∧ dareOp A G H X = X ∧
      ∀ S, S.PosSemidef → dareOp A G H S = S → X ≤ S) := by rfl

@[simp, grind =]
lemma isMinimalPosSemidefSol_iff {A G H X : Matrix (Fin n) (Fin n) ℂ} :
    isMinimalPosSemidefSol A G H X ↔ X.PosSemidef ∧ dareOp A G H X = X ∧
      ∀ S, S.PosSemidef → dareOp A G H S = S → X ≤ S := by rfl

/-- Any PSD solution minimal over Hermitian solutions is minimal over PSD solutions. -/
theorem isMinimalPosSemidefSol_of_isMinimalSol {A G H X : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hpsd : X.PosSemidef) (hmin : isMinimalSol A G H X) :
    isMinimalPosSemidefSol A G H X :=
  isMinimalPosSemidefSol_iff.mpr ⟨hpsd, (isMinimalSol_iff.mp hmin).2.2.1,
    fun S hS ↦ (isMinimalSol_iff.mp hmin).2.2.2 S hS.isHermitian
      (one_add_mul_posSemidef_isUnit hG hS)⟩

/-- Any two minimal positive semidefinite DARE solutions are equal. -/
theorem isMinimalPosSemidefSol_unique {A G H X₁ X₂ : Matrix (Fin n) (Fin n) ℂ}
    (h₁ : isMinimalPosSemidefSol A G H X₁) (h₂ : isMinimalPosSemidefSol A G H X₂) : X₁ = X₂ :=
  le_antisymm ((isMinimalPosSemidefSol_iff.mp h₁).2.2 X₂ (isMinimalPosSemidefSol_iff.mp h₂).1
    (isMinimalPosSemidefSol_iff.mp h₂).2.1) ((isMinimalPosSemidefSol_iff.mp h₂).2.2 X₁
    (isMinimalPosSemidefSol_iff.mp h₁).1 (isMinimalPosSemidefSol_iff.mp h₁).2.1)

/-- Maximal PSD DARE solution: `X ≥ 0`, `R_d(X) = X`, and `S ≤ X` for all PSD solutions `S`. -/
noncomputable def isMaximalPosSemidefSol (A G H X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  X.PosSemidef ∧ dareOp A G H X = X ∧ ∀ S, S.PosSemidef → dareOp A G H S = S → S ≤ X

/-- Definitional formula for `isMaximalPosSemidefSol`. -/
theorem isMaximalPosSemidefSol_def (A G H X : Matrix (Fin n) (Fin n) ℂ) :
    isMaximalPosSemidefSol A G H X = (X.PosSemidef ∧ dareOp A G H X = X ∧
      ∀ S, S.PosSemidef → dareOp A G H S = S → S ≤ X) := by rfl

@[simp, grind =]
lemma isMaximalPosSemidefSol_iff {A G H X : Matrix (Fin n) (Fin n) ℂ} :
    isMaximalPosSemidefSol A G H X ↔ X.PosSemidef ∧ dareOp A G H X = X ∧
      ∀ S, S.PosSemidef → dareOp A G H S = S → S ≤ X := by rfl

/-- Any PSD solution maximal over Hermitian solutions is maximal over PSD solutions. -/
theorem isMaximalPosSemidefSol_of_isMaximalSol {A G H X : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hpsd : X.PosSemidef) (hmax : isMaximalSol A G H X) :
    isMaximalPosSemidefSol A G H X :=
  isMaximalPosSemidefSol_iff.mpr ⟨hpsd, (isMaximalSol_iff.mp hmax).2.2.1,
    fun S hS ↦ (isMaximalSol_iff.mp hmax).2.2.2 S hS.isHermitian
      (one_add_mul_posSemidef_isUnit hG hS)⟩

/-- Any two maximal positive semidefinite DARE solutions are equal. -/
theorem isMaximalPosSemidefSol_unique {A G H X₁ X₂ : Matrix (Fin n) (Fin n) ℂ}
    (h₁ : isMaximalPosSemidefSol A G H X₁) (h₂ : isMaximalPosSemidefSol A G H X₂) : X₁ = X₂ :=
  le_antisymm ((isMaximalPosSemidefSol_iff.mp h₂).2.2 X₁ (isMaximalPosSemidefSol_iff.mp h₁).1
    (isMaximalPosSemidefSol_iff.mp h₁).2.1) ((isMaximalPosSemidefSol_iff.mp h₁).2.2 X₂
    (isMaximalPosSemidefSol_iff.mp h₂).1 (isMaximalPosSemidefSol_iff.mp h₂).2.1)

/-- The 1-indexed DARE fixed-point iteration `X₁, X₂ = R_d(X₁), …, X_k = R_d^[k - 1](X₁)`. -/
noncomputable def dareIter (A G H X₁ : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ := (dareOp A G H)^[k - 1] X₁

/-- Definitional formula for `dareIter`. -/
theorem dareIter_def (A G H X₁ : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    dareIter A G H X₁ k = (dareOp A G H)^[k - 1] X₁ := by rfl

/-- Initial value `dareIter A G H X₁ 1 = X₁`. -/
@[simp]
theorem dareIter_one (A G H X₁ : Matrix (Fin n) (Fin n) ℂ) : dareIter A G H X₁ 1 = X₁ := by
  rw [dareIter_def, Nat.sub_self, Function.iterate_zero_apply]

/-- Recurrence step `dareIter A G H X₁ (k + 1) = dareOp A G H (dareIter A G H X₁ k)` for
`1 ≤ k`. -/
theorem dareIter_succ (A G H X₁ : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : 1 ≤ k) :
    dareIter A G H X₁ (k + 1) = dareOp A G H (dareIter A G H X₁ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [dareIter_def, dareIter_def, Nat.add_sub_cancel_left, add_assoc, Nat.add_sub_cancel_left,
    Function.iterate_succ_apply']

/-- `dareOp A G H 0 = H`. -/
@[simp]
theorem dareOp_zero (A G H : Matrix (Fin n) (Fin n) ℂ) : dareOp A G H 0 = H := by
  rw [dareOp_def, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- For `1 ≤ k`, `dareIter A G H H k = (dareOp A G H)^[k] 0`. -/
theorem dareIter_eq_iterate_zero (A G H : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : 1 ≤ k) :
    dareIter A G H H k = (dareOp A G H)^[k] 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [dareIter_def, Nat.add_sub_cancel_left, add_comm 1 m, Function.iterate_succ_apply, dareOp_zero]

/-- Positivity invariance of `dareIter` under `G ≥ 0`, `H ≥ 0`, and `X₁ ≥ 0`. -/
theorem posSemidef_dareIter {A G H X₁ : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX₁ : X₁.PosSemidef) (k : ℕ) :
    (dareIter A G H X₁ k).PosSemidef := by
  rw [dareIter_def]
  induction k - 1 with
  | zero => simpa using hX₁
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact posSemidef_dareOp hG hH ih

/-- The canonical minimal positive semidefinite DARE solution `X_⋆ = lim_{k → ∞} R_d^[k](0)`. -/
noncomputable def minimalDareSol (A G H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  loewnerLim fun k ↦ (dareOp A G H)^[k] 0

/-- Definitional formula for `minimalDareSol`. -/
theorem minimalDareSol_def (A G H : Matrix (Fin n) (Fin n) ℂ) :
    minimalDareSol A G H = loewnerLim fun k ↦ (dareOp A G H)^[k] 0 := by rfl

end MinimalMaximalPredicates

/-! ### 2. Extremal PSD Solutions (`\ref{lem-sayed}`) and Existence (`\ref{thm:pd1}`) -/

section ExtremalSolutions

variable {n : ℕ}

private lemma psd_nn {M : Matrix (Fin n) (Fin n) ℂ} (h : M.PosSemidef) : 0 ≤ M :=
  Matrix.nonneg_iff_posSemidef.mpr h

private lemma nn_psd {M : Matrix (Fin n) (Fin n) ℂ} (h : 0 ≤ M) : M.PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp h

private lemma dareOp_mapsTo_Icc_zero {A G H S : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hS : S ∈ dareSuperSet A G H) :
    Set.MapsTo (dareOp A G H) (Set.Icc 0 S) (Set.Icc 0 S) := fun _ hX ↦
  let hS' := mem_dareSuperSet_iff.mp hS
  ⟨psd_nn (posSemidef_dareOp hG hH (nn_psd hX.1)),
    (dareOp_monoOn A H hG (nn_psd hX.1) hS'.1 hX.2).trans hS'.2⟩

/-- **Lemma `\ref{lem-sayed}` (1)**: If `dareSuperSet A G H` is nonempty and `0 ≤ X₁ ≤ H`, then
`dareIter A G H X₁` is monotone increasing for `k ≥ 1`, converges to `minimalDareSol A G H`, and
`minimalDareSol A G H` is the minimal PSD DARE solution (below every `S ∈ dareSuperSet A G H`). -/
theorem dareIter_converges_minimalSol {A G H X₁ : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hne : (dareSuperSet A G H).Nonempty)
    (hX₁_psd : X₁.PosSemidef) (hX₁_le : X₁ ≤ H) :
    (∀ k, 1 ≤ k → dareIter A G H X₁ k ≤ dareIter A G H X₁ (k + 1)) ∧
      Tendsto (dareIter A G H X₁) atTop (𝓝 (minimalDareSol A G H)) ∧
      isMinimalPosSemidefSol A G H (minimalDareSol A G H) ∧
      ∀ S ∈ dareSuperSet A G H, minimalDareSol A G H ≤ S := by
  obtain ⟨S₀, hS₀⟩ := hne
  have hS₀' := mem_dareSuperSet_iff.mp hS₀
  have hmono : MonotoneOn (dareOp A G H) (Set.Icc 0 S₀) := fun _ hX _ hY ↦
    dareOp_monoOn A H hG (nn_psd hX.1) (nn_psd hY.1)
  have hcont : ContinuousOn (dareOp A G H) (Set.Icc 0 S₀) :=
    (dareOp_continuousOn_posSemidef A hG).mono fun _ hX ↦ nn_psd hX.1
  have hH_le_S₀ : H ≤ S₀ := (dareOp_zero A G H).symm.trans_le <|
    (dareOp_monoOn A H hG PosSemidef.zero hS₀'.1 (psd_nn hS₀'.1)).trans hS₀'.2
  have hrun_X₁ := monotone_subsol_tendsto_fixedPoint hmono hcont
    (dareOp_mapsTo_Icc_zero hG hH hS₀) ⟨psd_nn hX₁_psd, hX₁_le.trans hH_le_S₀⟩ <|
    hX₁_le.trans <| (dareOp_zero A G H).symm.trans_le <|
      dareOp_monoOn A H hG PosSemidef.zero hX₁_psd (psd_nn hX₁_psd)
  have hrun_0 := monotone_subsol_tendsto_fixedPoint hmono hcont
    (dareOp_mapsTo_Icc_zero hG hH hS₀) ⟨le_rfl, (psd_nn hH).trans hH_le_S₀⟩
    (by rw [dareOp_zero]; exact psd_nn hH)
  have hsqueeze (m : ℕ) : (dareOp A G H)^[m] 0 ≤ (dareOp A G H)^[m] X₁ ∧
      (dareOp A G H)^[m] X₁ ≤ (dareOp A G H)^[m + 1] 0 := by
    induction m with
    | zero => simpa [dareOp_zero] using ⟨psd_nn hX₁_psd, hX₁_le⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply' _ (m + 1)]
      exact ⟨hmono (hrun_0.1 m) (hrun_X₁.1 m) ih.1, hmono (hrun_X₁.1 m) (hrun_0.1 (m + 1)) ih.2⟩
  have hL_eq : loewnerLim (fun m ↦ (dareOp A G H)^[m] X₁) = minimalDareSol A G H := le_antisymm
    (isClosed_Iic.mem_of_tendsto hrun_X₁.2.2.1 <| Eventually.of_forall fun m ↦ (hsqueeze m).2.trans
      <| isClosed_Ici.mem_of_tendsto hrun_0.2.2.1 <|
        (eventually_ge_atTop (m + 1)).mono fun _ hk ↦ monotone_nat_of_le_succ hrun_0.2.1 hk)
    (isClosed_Iic.mem_of_tendsto hrun_0.2.2.1 <| Eventually.of_forall fun m ↦ (hsqueeze m).1.trans
      <| isClosed_Ici.mem_of_tendsto hrun_X₁.2.2.1 <|
        (eventually_ge_atTop m).mono fun _ hk ↦ monotone_nat_of_le_succ hrun_X₁.2.1 hk)
  have hle_super (S) (hS : S ∈ dareSuperSet A G H) : minimalDareSol A G H ≤ S := by
    have hS' := mem_dareSuperSet_iff.mp hS
    refine isClosed_Iic.mem_of_tendsto hrun_0.2.2.1 (Eventually.of_forall fun m ↦ ?_)
    induction m with
    | zero => exact psd_nn hS'.1
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (dareOp_monoOn A H hG (nn_psd (hrun_0.1 m).1) hS'.1 ih).trans hS'.2
  refine ⟨fun k hk ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; simpa only
      [dareIter_def, Nat.add_sub_cancel_left, add_assoc] using hrun_X₁.2.1 m,
    ((hL_eq ▸ hrun_X₁.2.2.1).comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun _ _ ↦ by
      omega⟩)).congr fun k ↦ (dareIter_def A G H X₁ k).symm,
    isMinimalPosSemidefSol_iff.mpr ⟨nn_psd hrun_0.2.2.2.1.1, hrun_0.2.2.2.2,
      fun S hS hsol ↦ hle_super S (mem_dareSuperSet_iff.mpr ⟨hS, hsol.le⟩)⟩, hle_super⟩

/-- **Lemma `\ref{lem-sayed}` (2)**: If `X₁ ∈ steinSuperSet A H` (with `G, H ≥ 0`), then
`dareIter A G H X₁` is monotone decreasing for `k ≥ 1` and converges to a PSD DARE solution
`X_⋆ = loewnerLim (fun k ↦ (dareOp A G H)^[k] X₁)`. -/
theorem dareIter_converges_of_mem_steinSuperSet {A G H X₁ : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX₁ : X₁ ∈ steinSuperSet A H) :
    let Xstar := loewnerLim fun k ↦ (dareOp A G H)^[k] X₁
    (∀ k, 1 ≤ k → dareIter A G H X₁ (k + 1) ≤ dareIter A G H X₁ k) ∧
      Tendsto (dareIter A G H X₁) atTop (𝓝 Xstar) ∧
      Xstar.PosSemidef ∧ dareOp A G H Xstar = Xstar := by
  have hX₁_dare := steinSuperSet_subset_dareSuperSet hG hX₁
  have hX₁' := mem_dareSuperSet_iff.mp hX₁_dare
  have hrun := monotone_supersol_tendsto_fixedPoint
    (fun _ hX _ hY ↦ dareOp_monoOn A H hG (nn_psd hX.1) (nn_psd hY.1))
    ((dareOp_continuousOn_posSemidef A hG).mono fun _ hX ↦ nn_psd hX.1)
    (dareOp_mapsTo_Icc_zero hG hH hX₁_dare) ⟨psd_nn hX₁'.1, le_rfl⟩ hX₁'.2
  exact ⟨fun k hk ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; simpa only
      [dareIter_def, add_assoc, Nat.add_sub_cancel_left] using hrun.2.1 m,
    (hrun.2.2.1.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun _ _ ↦ by omega⟩)).congr
      fun k ↦ (dareIter_def A G H X₁ k).symm, nn_psd hrun.2.2.2.1.1, hrun.2.2.2.2⟩

/-- **Lemma `\ref{lem-sayed}` (3)**: If `isDiscreteAsympStable A` (with `G, H ≥ 0`), then
`steinSuperSet A H` is nonempty (containing `steinSeries A H`), and for every
`X₁ ∈ steinSuperSet A H`, `dareIter A G H X₁` converges decreasingly to the maximal PSD DARE
solution. -/
theorem dareIter_converges_maximalSol_of_asympStable {A G H : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hA : isDiscreteAsympStable A) :
    (steinSuperSet A H).Nonempty ∧
      ∀ X₁ ∈ steinSuperSet A H, let Xstar := loewnerLim fun k ↦ (dareOp A G H)^[k] X₁
        (∀ k, 1 ≤ k → dareIter A G H X₁ (k + 1) ≤ dareIter A G H X₁ k) ∧
          Tendsto (dareIter A G H X₁) atTop (𝓝 Xstar) ∧ isMaximalPosSemidefSol A G H Xstar := by
  refine ⟨⟨steinSeries A H, mem_steinSuperSet_iff.mpr
      ⟨posSemidef_steinSeries hA hH, (steinOp_steinSeries hA H).ge⟩⟩, fun X₁ hX₁ ↦ ?_⟩
  have hconv := dareIter_converges_of_mem_steinSuperSet hG hH hX₁
  refine ⟨hconv.1, hconv.2.1, isMaximalPosSemidefSol_iff.mpr ⟨hconv.2.2.1, hconv.2.2.2,
    fun S hS hsol ↦ ?_⟩⟩
  have hS_le_X₁ : S ≤ X₁ := by
    rw [← steinSeries_steinOp hA S, ← steinSeries_steinOp hA X₁]
    exact steinSeries_mono hA ((mem_steinSubSet_iff.mp (dareSubSet_subset_steinSubSet hG
      (mem_dareSubSet_iff.mpr ⟨hS, hsol.ge⟩))).2.trans (mem_steinSuperSet_iff.mp hX₁).2)
  have hstep (m : ℕ) : S ≤ dareIter A G H X₁ (m + 1) := by
    induction m with
    | zero => simpa using hS_le_X₁
    | succ m ih =>
      rw [dareIter_succ A G H X₁ (Nat.succ_pos m), ← hsol]
      exact dareOp_monoOn A H hG hS
        (posSemidef_dareIter hG hH (mem_steinSuperSet_iff.mp hX₁).1 (m + 1)) ih
  refine isClosed_Ici.mem_of_tendsto hconv.2.1 (Eventually.of_forall fun k ↦ ?_)
  cases k with
  | zero => simpa [dareIter_def] using hS_le_X₁
  | succ m => exact hstep m

open scoped Matrix.Norms.L2Operator ENNReal NNReal in
private lemma isDiscreteAsympStable_of_rad_conjTranspose_mul {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : spectralRadius ℂ (Aᴴ * A) < 1) : isDiscreteAsympStable A := by
  rw [isDiscreteAsympStable_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim A 0, spectrum.spectralRadius_zero]
    exact zero_lt_one
  · have : NeZero n := ⟨hn.ne'⟩
    have hnorm_sq : ‖A‖ ^ 2 < 1 := by
      by_contra! hge
      obtain ⟨v, hv_norm, hv_eig, _⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self A
      have hmem : ((‖A‖ ^ 2 : ℝ) : ℂ) ∈ spectrum ℂ (Aᴴ * A) :=
        Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
          ⟨v, fun h0 ↦ by simp [WithLp.ofLp_injective 2 h0] at hv_norm,
            by simpa using congrArg WithLp.ofLp hv_eig⟩
      exact hmem (spectrum.mem_resolventSet_of_spectralRadius_lt (hA.trans_le (by
        exact_mod_cast (show (1 : ℝ) ≤ ‖((‖A‖ ^ 2 : ℝ) : ℂ)‖ by
          rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          exact hge))))
    have hnn : ‖A‖₊ < (1 : ℝ≥0) := by exact_mod_cast (by nlinarith [norm_nonneg A] : ‖A‖ < 1)
    exact (spectralRadius_le_nnNorm A).trans_lt (by exact_mod_cast hnn)

/-- **Corollary `\ref{thm:pd1}` (repaired)**: Under `G ≥ 0` and `H ≥ 0`, if `G > 0`,
`spectralRadius ℂ (Aᴴ * A) < 1`, or `H = 0`, then `dareSuperSet A G H` is nonempty and there
exists a positive semidefinite solution `X` of `dareOp A G H X = X`. -/
theorem exists_posSemidef_dareSol_of_posDef_or_norm_lt_one {A G H : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef)
    (hcond : G.PosDef ∨ spectralRadius ℂ (Aᴴ * A) < 1 ∨ H = 0) :
    (∃ X, X.PosSemidef ∧ dareOp A G H X = X) ∧ (dareSuperSet A G H).Nonempty := by
  rcases hcond with hG_pos | hA_rad | rfl
  · let M : Matrix (Fin n) (Fin n) ℂ := H + Aᴴ * G⁻¹ * A
    have hM_psd : M.PosSemidef := hH.add (hG_pos.inv.posSemidef.conjTranspose_mul_mul_same A)
    have hM_super : M ∈ dareSuperSet A G H := mem_dareSuperSet_iff.mpr ⟨hM_psd, by
      have hGd := (Matrix.isUnit_iff_isUnit_det G).mp hG_pos.isUnit
      have hUd := (Matrix.isUnit_iff_isUnit_det _).mp (one_add_mul_posSemidef_isUnit hG hM_psd)
      have hcomm : (1 + G * M)ᴴ * G⁻¹ = G⁻¹ + M := by
        rw [conjTranspose_add, conjTranspose_one, conjTranspose_mul, hM_psd.isHermitian.eq,
          hG.isHermitian.eq, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv G hGd, Matrix.mul_one, add_comm]
      have hstep : G⁻¹ - M * (1 + G * M)⁻¹ = G⁻¹ * (1 + G * M)⁻¹ := by
        have hinv : (G⁻¹ + M) * (1 + G * M)⁻¹ = G⁻¹ := by
          rw [show G⁻¹ + M = G⁻¹ * (1 + G * M) by rw [Matrix.mul_add, Matrix.mul_one,
              ← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hGd, Matrix.one_mul],
            Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hUd, Matrix.mul_one]
        conv_lhs => rw [← hinv, Matrix.add_mul]; abel_nf
      rw [Matrix.le_iff, dareOp_def, show M - (H + Aᴴ * M * (1 + G * M)⁻¹ * A) =
          Aᴴ * (G⁻¹ - M * (1 + G * M)⁻¹) * A by
          dsimp only [M]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel,
        hstep, show G⁻¹ * (1 + G * M)⁻¹ = ((1 + G * M)⁻¹)ᴴ * (G⁻¹ + M) * (1 + G * M)⁻¹ by
          rw [← hcomm, ← Matrix.mul_assoc ((1 + G * M)⁻¹)ᴴ, ← conjTranspose_mul,
            Matrix.mul_nonsing_inv _ hUd, conjTranspose_one, Matrix.one_mul]]
      exact ((hG_pos.inv.posSemidef.add hM_psd).conjTranspose_mul_mul_same
        (1 + G * M)⁻¹).conjTranspose_mul_mul_same A⟩
    have hmin := isMinimalPosSemidefSol_iff.mp (dareIter_converges_minimalSol hG hH ⟨M, hM_super⟩
      PosSemidef.zero (psd_nn hH)).2.2.1
    exact ⟨⟨minimalDareSol A G H, hmin.1, hmin.2.1⟩, ⟨M, hM_super⟩⟩
  · obtain ⟨⟨X₁, hX₁⟩, hconv⟩ := dareIter_converges_maximalSol_of_asympStable hG hH
      (isDiscreteAsympStable_of_rad_conjTranspose_mul hA_rad)
    have hmax := isMaximalPosSemidefSol_iff.mp (hconv X₁ hX₁).2.2
    exact ⟨⟨_, hmax.1, hmax.2.1⟩, ⟨X₁, steinSuperSet_subset_dareSuperSet hG hX₁⟩⟩
  · exact ⟨⟨0, PosSemidef.zero, dareOp_zero A G 0⟩,
      ⟨0, mem_dareSuperSet_iff.mpr ⟨PosSemidef.zero, (dareOp_zero A G 0).le⟩⟩⟩

end ExtremalSolutions

/-! ### 3. Asymptotic Convergence Rate Bound (`Lemma \ref{lem4}`) -/

section AsymptoticRateBound

variable {n : ℕ}

/-- Closed-loop difference identity for the DARE operator: whenever `G` and `Zstar` are Hermitian
and `1 + G * Zstar` and `1 + G * Y` are units,
`dareOp A G H Zstar - dareOp A G H Y = (closedLoop A G Zstar)ᴴ * (Zstar - Y) * closedLoop A G Y`. -/
theorem dareOp_sub_dareOp_closedLoop {A G H Zstar Y : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.IsHermitian) (hZstar : Zstar.IsHermitian)
    (hUstar : IsUnit (1 + G * Zstar)) (hUY : IsUnit (1 + G * Y)) :
    dareOp A G H Zstar - dareOp A G H Y =
      (closedLoop A G Zstar)ᴴ * (Zstar - Y) * closedLoop A G Y := by
  have hinv : ((1 + G * Zstar)⁻¹)ᴴ = (1 + Zstar * G)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_one, conjTranspose_mul,
      hZstar.eq, hG.eq]
  rw [dareOp_def, dareOp_def, closedLoop_def, closedLoop_def, conjTranspose_mul,
    show (H + Aᴴ * Zstar * (1 + G * Zstar)⁻¹ * A) - (H + Aᴴ * Y * (1 + G * Y)⁻¹ * A) =
      Aᴴ * (Zstar * (1 + G * Zstar)⁻¹ - Y * (1 + G * Y)⁻¹) * A by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel,
    mul_one_add_mul_inv_sub_eq hUstar hUY, hinv]
  simp only [Matrix.mul_assoc]

private def fwdProd (Tseq : ℕ → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => 1
  | d + 1 => fwdProd Tseq k d * Tseq (k + d)

/-- Negation invariance of `inducedMatrixNorm e`. -/
theorem inducedMatrixNorm_neg {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (M : Matrix (Fin n) (Fin n) ℂ) :
    inducedMatrixNorm e (-M) = inducedMatrixNorm e M := by
  have : FiniteDimensional ℂ V := e.finiteDimensional
  let L : V →L[ℂ] V := ContinuousLinearMap.mk (e.toLinearMap ∘ₗ M.mulVecLin ∘ₗ e.symm.toLinearMap)
    (LinearMap.continuous_of_finiteDimensional _)
  rw [inducedMatrixNorm_eq_opNorm e (-M) (-L) fun v ↦ by
      change -(e (M *ᵥ e.symm v)) = e ((-M) *ᵥ e.symm v); rw [Matrix.neg_mulVec, map_neg],
    norm_neg, inducedMatrixNorm_eq_opNorm e M L fun _ ↦ rfl]

open scoped Matrix.Norms.L2Operator ENNReal in
/-- **Lemma `\ref{lem4}`**: If `Z k` is a sequence of positive semidefinite matrices satisfying
`Z (k + 1) = dareOp A G H (Z k)` for `k ≥ 1` and converging to `Zstar` (with `G ≥ 0`), then
`dareOp A G H Zstar = Zstar` and for every induced matrix norm `(V, e)`,
`limsup_{k → ∞} (inducedMatrixNorm e (Zstar - Z k))^(1/k) ≤ ρ(closedLoop A G Zstar)^2`. -/
theorem dareIter_limsup_le_spectralRadius_sq {A G H Zstar : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) {Z : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hZ_psd : ∀ k, 1 ≤ k → (Z k).PosSemidef)
    (hZ_step : ∀ k, 1 ≤ k → Z (k + 1) = dareOp A G H (Z k)) (hlim : Tendsto Z atTop (𝓝 Zstar))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (e : (Fin n → ℂ) ≃ₗ[ℂ] V) :
    Filter.limsup (fun k : ℕ ↦ (inducedMatrixNorm e (Zstar - Z k)) ^ ((k : ℝ)⁻¹)) Filter.atTop ≤
      (ENNReal.toReal (spectralRadius ℂ (closedLoop A G Zstar))) ^ 2 := by
  rw [show (fun k : ℕ ↦ (inducedMatrixNorm e (Zstar - Z k)) ^ ((k : ℝ)⁻¹)) =
        (fun k : ℕ ↦ (inducedMatrixNorm e (Z k - Zstar)) ^ ((k : ℝ)⁻¹)) from
      funext fun k ↦ by rw [← neg_sub (Z k) Zstar, inducedMatrixNorm_neg],
    limsup_inducedMatrixNorm_rpow_inv_eq_l2,
    show (fun k : ℕ ↦ ‖Z k - Zstar‖ ^ ((k : ℝ)⁻¹)) = (fun k : ℕ ↦ ‖Zstar - Z k‖ ^ ((k : ℝ)⁻¹))
      from funext fun k ↦ by rw [norm_sub_rev]]
  have hZstar_psd : Zstar.PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto hlim ((eventually_ge_atTop 1).mono hZ_psd)
  have hsol : dareOp A G H Zstar = Zstar := by
    have hcont : Tendsto (fun k ↦ dareOp A G H (Z k)) atTop (𝓝 (dareOp A G H Zstar)) :=
      (dareOp_continuousOn_posSemidef A hG Zstar hZstar_psd).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          ((eventually_ge_atTop 1).mono fun k hk ↦ hZ_psd k hk))
    have hshift : Tendsto (fun k ↦ dareOp A G H (Z k)) atTop (𝓝 Zstar) :=
      (hlim.comp (tendsto_add_atTop_nat 1)).congr'
        ((eventually_ge_atTop 1).mono fun k hk ↦ hZ_step k hk)
    exact tendsto_nhds_unique hcont hshift
  have hUstar := one_add_mul_posSemidef_isUnit hG hZstar_psd
  let T := closedLoop A G Zstar
  let Tseq := fun k ↦ closedLoop A G (Z k)
  have hTseq_lim : Tendsto Tseq atTop (𝓝 T) := by
    have hinv_eq : (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ Y⁻¹) = Ring.inverse := funext fun Y ↦ by
      by_cases hU : IsUnit Y
      · have hd := (Matrix.isUnit_iff_isUnit_det Y).mp hU
        exact (Ring.inverse_unit ⟨Y, Y⁻¹, Matrix.mul_nonsing_inv Y hd,
          Matrix.nonsing_inv_mul Y hd⟩).symm
      · simp [Ring.inverse_non_unit Y hU, Matrix.inv_def,
          Ring.inverse_non_unit Y.det (mt (Matrix.isUnit_iff_isUnit_det Y).mpr hU)]
    have h_inv_at : ContinuousAt (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ Y⁻¹) (1 + G * Zstar) := by
      rw [hinv_eq]
      exact NormedRing.inverse_continuousAt hUstar.unit
    have hinv : ContinuousAt (closedLoop A G) Zstar := by
      rw [show closedLoop A G = fun Y ↦ (1 + G * Y)⁻¹ * A from
        funext fun Y ↦ by ext i j; exact closedLoop_apply A G Y i j]
      exact Tendsto.mul (h_inv_at.tendsto.comp
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))) continuousAt_const
    exact hinv.tendsto.comp hlim
  have hdiff_id (j : ℕ) (hj : 1 ≤ j) : Zstar - Z (j + 1) = Tᴴ * (Zstar - Z j) * Tseq j := by
    conv_lhs => rw [← hsol]; rw [hZ_step j hj]
    exact dareOp_sub_dareOp_closedLoop hG.isHermitian hZstar_psd.isHermitian hUstar
      (one_add_mul_posSemidef_isUnit hG (hZ_psd j hj))
  have hdiff_iter (k d : ℕ) (hk : 1 ≤ k) :
      Zstar - Z (k + d) = (Tᴴ) ^ d * (Zstar - Z k) * fwdProd Tseq k d := by
    induction d with
    | zero => simp [fwdProd]
    | succ d ih =>
      rw [← add_assoc, hdiff_id (k + d) (by omega), ih, fwdProd, pow_succ' (Tᴴ) d]
      simp only [Matrix.mul_assoc]
  rw [show ENNReal.toReal (spectralRadius ℂ T) = gelfandRadius T by
    rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.toReal_ofReal (gelfandRadius_nonneg T)]]
  have hpow_le {x B r : ℝ} {k : ℕ} (hx : 0 ≤ x) (hB : 0 ≤ B) (hr : 0 ≤ r) (hk : 1 ≤ k)
      (h : x ≤ B * r ^ k) : x ^ ((k : ℝ)⁻¹) ≤ B ^ ((k : ℝ)⁻¹) * r :=
    (Real.rpow_le_rpow hx h (inv_nonneg.mpr (Nat.cast_nonneg k))).trans_eq <| by
      rw [Real.mul_rpow hB (pow_nonneg hr k), Real.pow_rpow_inv_natCast hr (by omega)]
  have hex_bound (s : ℝ) (hs : gelfandRadius T < s) :
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ‖Zstar - Z k‖ ≤ B * (s ^ 2) ^ k := by
    have hs_pos : 0 < s := (gelfandRadius_nonneg T).trans_lt hs
    have hm_ev : ∀ᶠ m : ℕ in atTop, ‖T ^ m‖ < s ^ m := by
      filter_upwards [(tendsto_gelfandRadius T).eventually_lt_const hs,
        eventually_ge_atTop 1] with m hm hm1
      exact (Real.rpow_lt_rpow_iff (norm_nonneg _) (pow_nonneg hs_pos.le m)
        (inv_pos.mpr (by exact_mod_cast hm1 : (0 : ℝ) < m))).mp
        (by rwa [Real.pow_rpow_inv_natCast hs_pos.le (by omega)])
    obtain ⟨m, hm_lt, hm_ge1⟩ := (hm_ev.and (eventually_ge_atTop 1)).exists
    have hfwd_lim : Tendsto (fun k ↦ fwdProd Tseq k m) atTop (𝓝 (T ^ m)) := by
      clear hm_lt hm_ge1
      induction m with
      | zero => simp [fwdProd]
      | succ m ih =>
        simpa only [fwdProd, pow_succ, Function.comp_apply] using
          ih.mul (hTseq_lim.comp (tendsto_add_atTop_nat m))
    obtain ⟨K, hK⟩ := ((hfwd_lim.norm.eventually_le_const hm_lt).and
      (hTseq_lim.norm.eventually_le_const (by linarith : ‖T‖ < ‖T‖ + 1))).and
      (eventually_ge_atTop 1) |>.exists_forall_of_atTop
    let M : ℝ := ‖T‖ + 1
    have hconj_pow : ‖(Tᴴ) ^ m‖ ≤ s ^ m := by
      rw [← star_eq_conjTranspose, ← star_pow, norm_star]
      exact hm_lt.le
    have hblock (q : ℕ) : ‖Zstar - Z (K + q * m)‖ ≤ ‖Zstar - Z K‖ * (s ^ 2) ^ (q * m) := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show K + (q + 1) * m = (K + q * m) + m by ring,
          hdiff_iter (K + q * m) m (by have := (hK K le_rfl).2; omega)]
        refine (((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (norm_nonneg _))).trans (mul_le_mul (mul_le_mul hconj_pow ih (norm_nonneg _)
          (by positivity)) (hK (K + q * m) (by omega)).1.1 (norm_nonneg _)
          (by positivity))).trans_eq (by
            rw [show s ^ m * (‖Zstar - Z K‖ * (s ^ 2) ^ (q * m)) * s ^ m =
                ‖Zstar - Z K‖ * ((s ^ m * s ^ m) * (s ^ 2) ^ (q * m)) by ring, ← pow_add s m m,
              ← two_mul, pow_mul, ← pow_add, show m + q * m = (q + 1) * m by ring])
    have hrem (j r : ℕ) (hj : K ≤ j) : ‖Zstar - Z (j + r)‖ ≤ (M ^ 2) ^ r * ‖Zstar - Z j‖ := by
      induction r with
      | zero => simp
      | succ r ih =>
        have hK1 := (hK K le_rfl).2
        rw [← add_assoc, hdiff_id (j + r) (by omega)]
        have hconj_T : ‖Tᴴ‖ ≤ M := by rw [← star_eq_conjTranspose, norm_star]; dsimp [M]; linarith
        exact (((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (norm_nonneg _))).trans (mul_le_mul (mul_le_mul hconj_T ih (norm_nonneg _)
          (by positivity)) (hK (j + r) (by omega)).1.2 (norm_nonneg _) (by positivity))).trans_eq
          (by rw [pow_succ]; ring)
    refine ⟨(‖Zstar - Z K‖ + 1) * (M ^ 2) ^ m * (max 1 (s⁻¹ ^ 2)) ^ (K + m), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop K] with k hk
    let q := (k - K) / m
    let r := (k - K) % m
    have hk_eq : k = (K + q * m) + r := by
      have hdm := Nat.div_add_mod (k - K) m
      rw [mul_comm] at hdm
      exact (Nat.add_sub_cancel' hk).symm.trans (by rw [← hdm]; ring)
    have hs_adj : (s ^ 2) ^ (q * m) ≤ (max 1 (s⁻¹ ^ 2)) ^ (K + m) * (s ^ 2) ^ (K + q * m + r) := by
      rw [show (s ^ 2) ^ (q * m) = ((s⁻¹ ^ 2) ^ (K + r) * (s ^ 2) ^ (K + r)) * (s ^ 2) ^ (q * m) by
          rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ hs_pos.ne', one_pow, one_pow, one_mul],
        mul_assoc, ← pow_add, show K + r + q * m = K + q * m + r by ring]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
        |>.trans (pow_le_pow_right₀ (le_max_left _ _)
          (by have := Nat.mod_lt (k - K) hm_ge1; omega))) (by positivity)
    rw [hk_eq]
    refine (hrem (K + q * m) r (Nat.le_add_right K _)).trans <|
      (mul_le_mul (pow_le_pow_right₀ (by dsimp [M]; nlinarith [norm_nonneg T])
        (Nat.mod_lt (k - K) hm_ge1).le) (hblock q) (norm_nonneg _) (by positivity)).trans ?_
    calc (M ^ 2) ^ m * (‖Zstar - Z K‖ * (s ^ 2) ^ (q * m))
        ≤ (M ^ 2) ^ m * ((‖Zstar - Z K‖ + 1) *
            ((max 1 (s⁻¹ ^ 2)) ^ (K + m) * (s ^ 2) ^ (K + q * m + r))) := by gcongr; linarith
      _ = _ := by ring
  refine (Filter.limsup_le_iff (Filter.isCoboundedUnder_le_of_eventually_le atTop <|
      Eventually.of_forall fun k : ℕ ↦ Real.rpow_nonneg (norm_nonneg (Zstar - Z k)) ((k : ℝ)⁻¹))
      (by obtain ⟨B, hB, hev⟩ := hex_bound (gelfandRadius T + 1) (by linarith)
          refine ⟨max B 1 * ((gelfandRadius T + 1) ^ 2), Filter.eventually_map.2 ?_⟩
          filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
          exact (hpow_le (norm_nonneg _) hB.le (by positivity) hk1 hk).trans <|
            mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow hB.le (le_max_left B 1) (inv_nonneg.mpr
              (Nat.cast_nonneg k))).trans (Real.rpow_le_self_of_one_le (le_max_right B 1)
                (inv_le_one_of_one_le₀ (by exact_mod_cast hk1)))) (by positivity))).2 fun y hy ↦ ?_
  let s : ℝ := Real.sqrt ((gelfandRadius T ^ 2 + y) / 2)
  have hs_sq : s ^ 2 = (gelfandRadius T ^ 2 + y) / 2 :=
    Real.sq_sqrt (by nlinarith [gelfandRadius_nonneg T])
  obtain ⟨B, hB, hev⟩ := hex_bound s (by
    by_contra! hle
    linarith [(sq_le_sq₀ (Real.sqrt_nonneg _) (gelfandRadius_nonneg T)).mpr hle])
  have hB_lim : Tendsto (fun k : ℕ ↦ B ^ ((k : ℝ)⁻¹) * s ^ 2) atTop (𝓝 (s ^ 2)) := by
    simpa using (((Real.continuous_const_rpow hB.ne').tendsto' 0 1 (Real.rpow_zero B)).comp
      tendsto_inv_atTop_nhds_zero_nat).mul_const (s ^ 2)
  filter_upwards [hev, eventually_ge_atTop 1,
    hB_lim.eventually (Iio_mem_nhds (by linarith : s ^ 2 < y))] with k hk hk1 hBy
  exact (hpow_le (norm_nonneg _) hB.le (sq_nonneg s) hk1 hk).trans_lt hBy

end AsymptoticRateBound

end Papers.arxiv_2110_11706
