module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Gyuyoung Hwang, Hansol Park,
   "Emergent behaviors of homogeneous Lohe Hermitian sphere particles under time-delayed
   interactions", arXiv:2101.03451 (v1), https://arxiv.org/abs/2101.03451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03451.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2101_03451.SystemReductions
import Papers.arxiv_2101_03451.WellPosedness
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Global Well-Posedness for Specializations and Reductions of the LHS System

Global uniqueness and existence of solutions under standard Lean axioms for all specialized,
reduced, and zero-delay systems derived from the homogeneous Lohe Hermitian sphere (LHS) model
(`arXiv:2101.03451v1`, Sections 1–2):

1. **Complete-graph delayed LHS** (`IsGlobalCompleteLHSSol`): `eqOn_of_isGlobalCompleteLHSSol`,
   `existsUnique_isGlobalCompleteLHSSol`.
2. **Close-to-SL delayed LHS** (`IsGlobalCloseSLLHSSol`):
   `isGlobalCloseSLLHSSol_iff_isGlobalLHSSol`, `eqOn_of_isGlobalCloseSLLHSSol`,
   `existsUnique_isGlobalCloseSLLHSSol`.
3. **Stuart–Landau delayed LHS** (`IsGlobalSLLHSSol`):
   `isGlobalSLLHSSol_iff_isGlobalCloseSLLHSSol_zero`, `eqOn_of_isGlobalSLLHSSol`,
   `existsUnique_isGlobalSLLHSSol`.
4. **Zero-delay complete-graph and reduced LHS**: `eqOn_of_isGlobalZeroDelayLHSSol`,
   `existsUnique_isGlobalZeroDelayLHSSol`, `existsUnique_isGlobalReducedZeroDelaySol`.
5. **Delayed real Lohe sphere**: `eqOn_of_isGlobalDelayedLSSol`,
   `existsUnique_isGlobalDelayedLSSol`.
6. **Delayed Kuramoto phase oscillators**: `eqOn_of_isGlobalDelayedKuramotoSol`,
   `existsUnique_isGlobalDelayedKuramotoSol`, `existsUnique_delayedKuramoto_to_delayedLS`.

## Source correspondence

* `arXiv:2101.03451v1`, Sections 1–2 (`\eqref{A-2}`–`\eqref{A-3}`, `\eqref{B-2-1}`,
  `\eqref{B-3}`–`\eqref{B-5}`, `\eqref{C-1}`–`\eqref{C-2}`, `\eqref{C-7-1}`).

## Formalization notes

None.
-/

public section

open Filter Finset Function Metric Real Set Topology
open scoped BigOperators ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2101_03451

private lemma hasDerivAt_fin_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {z : ℝ → Fin N → E} {z' : Fin N → E} {t : ℝ} :
    HasDerivAt z z' t ↔ ∀ j : Fin N, HasDerivAt (fun s ↦ z s j) (z' j) t := by
  refine ⟨fun h j ↦ by simpa [Function.comp_def] using
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) j).hasFDerivAt.comp
      t h).hasDerivAt, fun h ↦ ?_⟩
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun s j ↦ z s j)
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.toSpanSingleton ℝ (z' j)) t :=
    hasFDerivAt_pi.mpr h
  have heq : (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.toSpanSingleton ℝ (z' j)) =
      ContinuousLinearMap.toSpanSingleton ℝ z' := by ext x; simp
  rwa [heq] at hpi

/-! ### 1. Complete-Graph Delayed LHS System -/

/-- Global uniqueness for the complete-graph zero-free-flow delayed LHS system (`0 < τ`). -/
theorem eqOn_of_isGlobalCompleteLHSSol (κ₀ κ₁ : ℝ) {d N : ℕ} (φ : ℝ → Ensemble d N)
    {τ : ℝ} (hτ : 0 < τ) {z₁ z₂ : ℝ → Ensemble d N}
    (hz₁ : IsGlobalCompleteLHSSol κ₀ κ₁ φ τ z₁)
    (hz₂ : IsGlobalCompleteLHSSol κ₀ κ₁ φ τ z₂) :
    Set.EqOn z₁ z₂ (Set.Ici (-τ)) :=
  eqOn_of_isGlobalLHSSol κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0) φ hτ
    ((isGlobalCompleteLHSSol_iff κ₀ κ₁ φ τ z₁).mp hz₁)
    ((isGlobalCompleteLHSSol_iff κ₀ κ₁ φ τ z₂).mp hz₂)

/-- Global existence and uniqueness for the complete-graph zero-free-flow delayed LHS system. -/
theorem existsUnique_isGlobalCompleteLHSSol (κ₀ κ₁ : ℝ) {d N : ℕ} (φ : ℝ → Ensemble d N)
    {τ : ℝ} (hτ : 0 < τ) (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) :
    ∃ z : ℝ → Ensemble d N, IsGlobalCompleteLHSSol κ₀ κ₁ φ τ z ∧
      ∀ w : ℝ → Ensemble d N, IsGlobalCompleteLHSSol κ₀ κ₁ φ τ w →
        Set.EqOn w z (Set.Ici (-τ)) := by
  obtain ⟨z, hz, huniq⟩ := existsUnique_isGlobalLHSSol κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ zero_mem _) φ hτ hφ
  exact ⟨z, (isGlobalCompleteLHSSol_iff κ₀ κ₁ φ τ z).mpr hz,
    fun w hw ↦ huniq w ((isGlobalCompleteLHSSol_iff κ₀ κ₁ φ τ w).mp hw)⟩

/-! ### 2. Close-to-SL Delayed LHS System -/

/-- Equivalence between `IsGlobalCloseSLLHSSol κ₀ κtilde` and `IsGlobalLHSSol` on the complete
graph with zero free flow and coupling gain `κ₁ = κtilde - κ₀ / 2`. -/
theorem isGlobalCloseSLLHSSol_iff_isGlobalLHSSol (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (z : ℝ → Ensemble d N) :
    IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z ↔
      IsGlobalLHSSol κ₀ (κtilde - κ₀ / 2) (fun _ _ ↦ 1) (fun _ ↦ 0) φ τ z := by
  rw [isGlobalCloseSLLHSSol_iff, isGlobalLHSSol_iff]
  have hvec : ∀ u v : Ensemble d N, closeSLRHS κ₀ κtilde u v =
      lhsRHS κ₀ (κtilde - κ₀ / 2) (fun _ _ ↦ 1) (fun _ ↦ 0) u v := fun u v ↦ by
    rw [lhsRHS_complete_eq_closeSLRHS, show κ₀ / 2 + (κtilde - κ₀ / 2) = κtilde by ring]
  simp_rw [hvec]

/-- Global uniqueness for the close-to-SL delayed LHS system (`0 < τ`). -/
theorem eqOn_of_isGlobalCloseSLLHSSol (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) {τ : ℝ} (hτ : 0 < τ) {z₁ z₂ : ℝ → Ensemble d N}
    (hz₁ : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z₁)
    (hz₂ : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z₂) :
    Set.EqOn z₁ z₂ (Set.Ici (-τ)) :=
  eqOn_of_isGlobalLHSSol κ₀ (κtilde - κ₀ / 2) (fun _ _ ↦ 1) (fun _ ↦ 0) φ hτ
    ((isGlobalCloseSLLHSSol_iff_isGlobalLHSSol κ₀ κtilde φ τ z₁).mp hz₁)
    ((isGlobalCloseSLLHSSol_iff_isGlobalLHSSol κ₀ κtilde φ τ z₂).mp hz₂)

/-- Global existence and uniqueness for the close-to-SL delayed LHS system. -/
theorem existsUnique_isGlobalCloseSLLHSSol (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) {τ : ℝ} (hτ : 0 < τ) (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) :
    ∃ z : ℝ → Ensemble d N, IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z ∧
      ∀ w : ℝ → Ensemble d N, IsGlobalCloseSLLHSSol κ₀ κtilde φ τ w →
        Set.EqOn w z (Set.Ici (-τ)) := by
  obtain ⟨z, hz, huniq⟩ := existsUnique_isGlobalLHSSol κ₀ (κtilde - κ₀ / 2)
    (fun _ _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ zero_mem _) φ hτ hφ
  exact ⟨z, (isGlobalCloseSLLHSSol_iff_isGlobalLHSSol κ₀ κtilde φ τ z).mpr hz,
    fun w hw ↦ huniq w ((isGlobalCloseSLLHSSol_iff_isGlobalLHSSol κ₀ κtilde φ τ w).mp hw)⟩

/-! ### 3. Stuart–Landau Delayed LHS System -/

private lemma closeSLRHS_zero_eq_slRHS (κ₀ : ℝ) {d N : ℕ} {z zτ : Ensemble d N}
    (hz : ∀ j : Fin N, ‖z j‖ = 1) :
    closeSLRHS κ₀ 0 z zτ = slRHS κ₀ z zτ := by
  ext j α
  have hinner : inner ℂ (z j) (z j) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hz j]; norm_num
  simp only [closeSLRHS_apply, slRHS_apply, hinner, one_smul, Complex.ofReal_zero, zero_div,
    zero_smul, add_zero]

/-- Equivalence between `IsGlobalSLLHSSol κ₀` and `IsGlobalCloseSLLHSSol κ₀ 0` when `0 ≤ τ` and
the initial history lies on the unit sphere `‖φ t j‖ = 1`. -/
theorem isGlobalSLLHSSol_iff_isGlobalCloseSLLHSSol_zero (κ₀ : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) {τ : ℝ} (hτ : 0 ≤ τ)
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    (z : ℝ → Ensemble d N) :
    IsGlobalSLLHSSol κ₀ φ τ z ↔ IsGlobalCloseSLLHSSol κ₀ 0 φ τ z := by
  constructor
  · intro hz
    have hnorm := norm_eq_one_of_isGlobalSLLHSSol κ₀ φ τ hτ hφ_norm hz
    rw [isGlobalSLLHSSol_iff] at hz; rw [isGlobalCloseSLLHSSol_iff]
    exact ⟨hz.1, hz.2.1, fun j t ht ↦ by
      rw [closeSLRHS_zero_eq_slRHS κ₀ (fun k ↦ hnorm k t ht.le)]; exact hz.2.2 j t ht⟩
  · intro hz
    have hnorm := norm_eq_one_of_isGlobalCloseSLLHSSol κ₀ 0 φ τ hτ hφ_norm hz
    rw [isGlobalCloseSLLHSSol_iff] at hz; rw [isGlobalSLLHSSol_iff]
    exact ⟨hz.1, hz.2.1, fun j t ht ↦ by
      rw [← closeSLRHS_zero_eq_slRHS κ₀ (fun k ↦ hnorm k t ht.le)]; exact hz.2.2 j t ht⟩

/-- Global uniqueness for the Stuart–Landau delayed LHS system (`0 < τ`, unit-sphere history). -/
theorem eqOn_of_isGlobalSLLHSSol (κ₀ : ℝ) {d N : ℕ} (φ : ℝ → Ensemble d N)
    {τ : ℝ} (hτ : 0 < τ) (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    {z₁ z₂ : ℝ → Ensemble d N} (hz₁ : IsGlobalSLLHSSol κ₀ φ τ z₁)
    (hz₂ : IsGlobalSLLHSSol κ₀ φ τ z₂) :
    Set.EqOn z₁ z₂ (Set.Ici (-τ)) :=
  eqOn_of_isGlobalCloseSLLHSSol κ₀ 0 φ hτ
    ((isGlobalSLLHSSol_iff_isGlobalCloseSLLHSSol_zero κ₀ φ hτ.le hφ_norm z₁).mp hz₁)
    ((isGlobalSLLHSSol_iff_isGlobalCloseSLLHSSol_zero κ₀ φ hτ.le hφ_norm z₂).mp hz₂)

/-- Global existence and uniqueness for the Stuart–Landau delayed LHS system. -/
theorem existsUnique_isGlobalSLLHSSol (κ₀ : ℝ) {d N : ℕ} (φ : ℝ → Ensemble d N)
    {τ : ℝ} (hτ : 0 < τ) (hφ : ContinuousOn φ (Set.Icc (-τ) 0))
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1) :
    ∃ z : ℝ → Ensemble d N, IsGlobalSLLHSSol κ₀ φ τ z ∧
      ∀ w : ℝ → Ensemble d N, IsGlobalSLLHSSol κ₀ φ τ w → Set.EqOn w z (Set.Ici (-τ)) := by
  obtain ⟨z, hz, huniq⟩ := existsUnique_isGlobalCloseSLLHSSol κ₀ 0 φ hτ hφ
  exact ⟨z, (isGlobalSLLHSSol_iff_isGlobalCloseSLLHSSol_zero κ₀ φ hτ.le hφ_norm z).mpr hz,
    fun w hw ↦ huniq w
      ((isGlobalSLLHSSol_iff_isGlobalCloseSLLHSSol_zero κ₀ φ hτ.le hφ_norm w).mp hw)⟩

/-! ### 4. Zero-Delay Complete-Graph and Reduced LHS Systems -/

private noncomputable def radialScale (M : ℝ) {d : ℕ} (w : HS d) : ℝ :=
  if ‖w‖ ≤ M then 1 else M / ‖w‖

private noncomputable def cutoff (M : ℝ) {d : ℕ} (w : HS d) : HS d :=
  radialScale M w • w

private lemma radialScale_pos {M : ℝ} (hM : 0 < M) {d : ℕ} (w : HS d) :
    0 < radialScale M w := by
  rw [radialScale]; split_ifs with h
  · exact zero_lt_one
  · exact div_pos hM (lt_of_lt_of_le hM (not_le.mp h).le)

private lemma cutoff_eq_self_of_norm_le {M : ℝ} {d : ℕ} {w : HS d} (hw : ‖w‖ ≤ M) :
    cutoff M w = w := by simp [cutoff, radialScale, hw]

private lemma norm_cutoff_le {M : ℝ} (hM : 0 ≤ M) {d : ℕ} (w : HS d) :
    ‖cutoff M w‖ ≤ M := by
  rw [cutoff, radialScale]; split_ifs with hw
  · simpa using hw
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt hM (not_le.mp hw)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM hw_pos.le), div_mul_cancel₀ _ hw_pos.ne']

private lemma norm_cutoff_sub_cutoff_le_ordered {M : ℝ} (hM : 0 < M) {d : ℕ} {x y : HS d}
    (hxy : ‖x‖ ≤ ‖y‖) :
    ‖cutoff M x - cutoff M y‖ ≤ 2 * ‖x - y‖ := by
  by_cases hx : ‖x‖ ≤ M
  · rw [cutoff_eq_self_of_norm_le hx]
    by_cases hy : ‖y‖ ≤ M
    · rw [cutoff_eq_self_of_norm_le hy]; linarith [norm_nonneg (x - y)]
    · have hy_pos : 0 < ‖y‖ := lt_trans hM (not_le.mp hy)
      have hnorm_y : ‖cutoff M y - y‖ = ‖y‖ - M := by
        rw [show cutoff M y - y = (M / ‖y‖ - 1) • y by simp [cutoff, radialScale, hy, sub_smul],
          norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr
            ((div_le_one hy_pos).mpr (not_le.mp hy).le)), neg_sub, sub_mul, one_mul,
          div_mul_cancel₀ _ hy_pos.ne']
      have h1 := norm_sub_le (x - y) (cutoff M y - y)
      have h2 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := norm_sub_rev y x ▸ norm_sub_norm_le y x
      rw [show x - cutoff M y = (x - y) - (cutoff M y - y) by abel]; linarith
  · have hx_lt : M < ‖x‖ := not_le.mp hx
    have hy_lt : M < ‖y‖ := lt_of_lt_of_le hx_lt hxy
    have hy_not : ¬ ‖y‖ ≤ M := not_le.mpr hy_lt
    have hx_pos : 0 < ‖x‖ := lt_trans hM hx_lt
    have hy_pos : 0 < ‖y‖ := lt_trans hM hy_lt
    have h1 : ‖(M / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM.le hx_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hx_pos).mpr hx_lt.le)
    have h2 : ‖(M / ‖x‖ - M / ‖y‖) • y‖ ≤ ‖x - y‖ := by
      rw [norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left hM.le hx_pos hxy)),
        show (M / ‖x‖ - M / ‖y‖) * ‖y‖ = (M / ‖x‖) * (‖y‖ - ‖x‖) by
          field_simp [hx_pos.ne', hy_pos.ne']]
      exact (mul_le_of_le_one_left (sub_nonneg.mpr hxy) ((div_le_one hx_pos).mpr hx_lt.le)).trans
        ((norm_sub_norm_le y x).trans_eq (norm_sub_rev y x))
    rw [show cutoff M x - cutoff M y = (M / ‖x‖) • (x - y) + (M / ‖x‖ - M / ‖y‖) • y by
      simp only [cutoff, radialScale, hx, hy_not, ↓reduceIte, smul_sub, sub_smul]; abel]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)

private lemma norm_cutoff_sub_cutoff_le {M : ℝ} (hM : 0 < M) {d : ℕ} (x y : HS d) :
    ‖cutoff M x - cutoff M y‖ ≤ 2 * ‖x - y‖ := by
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact norm_cutoff_sub_cutoff_le_ordered hM hxy
  · rw [norm_sub_rev x y, norm_sub_rev (cutoff M x) (cutoff M y)]
    exact norm_cutoff_sub_cutoff_le_ordered hM hyx

private lemma lhsRHS_diag_eq (κ₀ κ₁ : ℝ) {d N : ℕ}
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (z : Ensemble d N) (j : Fin N) :
    lhsRHS κ₀ κ₁ (fun _ _ ↦ 1) Ω z z j =
      (Ω j).toEuclideanLin (z j) +
        ((κ₀ / (N : ℝ) : ℝ) : ℂ) •
          ∑ k : Fin N, (inner ℂ (z j) (z j) • z k - inner ℂ (z k) (z j) • z j) +
        ((κ₁ / (N : ℝ) : ℝ) : ℂ) •
          ∑ k : Fin N, (inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j := by
  simp only [lhsRHS_apply, Complex.ofReal_one, one_smul]
  rw [← Finset.add_sum_erase _ (fun k ↦ inner ℂ (z j) (z j) • z k - inner ℂ (z k) (z j) • z j)
      (Finset.mem_univ j), sub_self, zero_add,
    ← Finset.add_sum_erase _ (fun k ↦ (inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j)
      (Finset.mem_univ j), sub_self, zero_smul, zero_add]

private lemma isGlobalZeroDelayLHSSol_iff_lhsRHS (κ₀ κ₁ : ℝ) {d N : ℕ}
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (z0 : Ensemble d N) (z : ℝ → Ensemble d N) :
    IsGlobalZeroDelayLHSSol κ₀ κ₁ Ω z0 z ↔
      z 0 = z0 ∧ (∀ j : Fin N, ContinuousOn (fun t ↦ z t j) (Set.Ici 0)) ∧
        (∀ j : Fin N, ∀ t ∈ Set.Ioi 0,
          HasDerivAt (fun s ↦ z s j) (lhsRHS κ₀ κ₁ (fun _ _ ↦ 1) Ω (z t) (z t) j) t) := by
  rw [isGlobalZeroDelayLHSSol_iff]; simp_rw [lhsRHS_diag_eq]

private noncomputable def zeroDelayField (κ₀ κ₁ : ℝ) {d N : ℕ}
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (M : ℝ) (z : Ensemble d N) : Ensemble d N :=
  lhsRHS κ₀ κ₁ (fun _ _ ↦ 1) Ω (fun k ↦ cutoff M (z k)) (fun k ↦ cutoff M (z k))

private noncomputable def zeroDelayLipConst (κ₀ κ₁ : ℝ) {d N : ℕ}
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (M : ℝ) : ℝ≥0 :=
  2 * (Finset.univ.sup (fun j : Fin N ↦
    ‖((Ω j).toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ‖₊) +
    Real.toNNReal ((|κ₀| + |κ₁|) * (6 * M ^ 2)))

private lemma norm_smul_sub_smul_le {d : ℕ} (c₁ c₂ : ℂ) (x₁ x₂ : HS d) :
    ‖c₁ • x₁ - c₂ • x₂‖ ≤ ‖c₁‖ * ‖x₁ - x₂‖ + ‖c₁ - c₂‖ * ‖x₂‖ := by
  rw [show c₁ • x₁ - c₂ • x₂ = c₁ • (x₁ - x₂) + (c₁ - c₂) • x₂ by module,
    ← norm_smul c₁ (x₁ - x₂), ← norm_smul (c₁ - c₂) x₂]
  exact norm_add_le _ _

private lemma norm_inner_smul_sub_le {d : ℕ} {a₁ a₂ b₁ b₂ c₁ c₂ : HS d} {M : ℝ}
    (hM : 0 ≤ M) (ha₁ : ‖a₁‖ ≤ M) (hb₁ : ‖b₁‖ ≤ M) (ha₂ : ‖a₂‖ ≤ M) (hc₂ : ‖c₂‖ ≤ M)
    {δ : ℝ} (ha : ‖a₁ - a₂‖ ≤ δ) (hb : ‖b₁ - b₂‖ ≤ δ) (hc : ‖c₁ - c₂‖ ≤ δ) :
    ‖inner ℂ a₁ b₁ • c₁ - inner ℂ a₂ b₂ • c₂‖ ≤ 3 * M ^ 2 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans ha
  refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
  have hn1 : ‖inner ℂ a₁ b₁‖ ≤ M * M :=
    (norm_inner_le_norm (𝕜 := ℂ) a₁ b₁).trans (mul_le_mul ha₁ hb₁ (norm_nonneg _) hM)
  have hn2 : ‖inner ℂ a₁ b₁ - inner ℂ a₂ b₂‖ ≤ 2 * M * δ := by
    rw [show inner ℂ a₁ b₁ - inner ℂ a₂ b₂ = inner ℂ (a₁ - a₂) b₁ + inner ℂ a₂ (b₁ - b₂) by
      simp only [inner_sub_left, inner_sub_right]; ring]
    have h1 := (norm_inner_le_norm (𝕜 := ℂ) (a₁ - a₂) b₁).trans
      (mul_le_mul ha hb₁ (norm_nonneg _) hδ)
    have h2 := (norm_inner_le_norm (𝕜 := ℂ) a₂ (b₁ - b₂)).trans
      (mul_le_mul ha₂ hb (norm_nonneg _) hM)
    linarith [norm_add_le (inner ℂ (a₁ - a₂) b₁) (inner ℂ a₂ (b₁ - b₂))]
  exact (add_le_add (mul_le_mul hn1 hc (norm_nonneg _) (by positivity))
    (mul_le_mul hn2 hc₂ (norm_nonneg _) (by positivity))).trans_eq (by ring)

private lemma norm_erase_sum_sub_le {d N : ℕ} (κ B : ℝ) (hB : 0 ≤ B)
    (j : Fin N) (g₁ g₂ : Fin N → HS d) (hg : ∀ k, ‖g₁ k - g₂ k‖ ≤ B) :
    ‖((κ / (N : ℝ) : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase j, g₁ k -
      ((κ / (N : ℝ) : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase j, g₂ k‖ ≤ |κ| * B := by
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  by_cases hN0 : N = 0
  · subst hN0
    simp only [Nat.cast_zero, div_zero, Complex.ofReal_zero, zero_smul, norm_zero]
    exact mul_nonneg (abs_nonneg κ) hB
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
    have hs_le : ‖∑ k ∈ Finset.univ.erase j, (g₁ k - g₂ k)‖ ≤ (N : ℝ) * B :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hg k).trans
        (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_erase_le.trans_eq (Finset.card_fin N)) hB))
    exact (mul_le_mul_of_nonneg_left hs_le (div_nonneg (abs_nonneg κ) hN_pos.le)).trans_eq
      (by field_simp [hN_pos.ne'])

private lemma norm_lhsRHS_complete_sub_le (κ₀ κ₁ : ℝ) {d N : ℕ}
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) {M : ℝ} (hM : 0 ≤ M)
    {u v : Ensemble d N} (hu : ∀ k, ‖u k‖ ≤ M) (hv : ∀ k, ‖v k‖ ≤ M) :
    ‖lhsRHS κ₀ κ₁ (fun _ _ ↦ 1) Ω u u - lhsRHS κ₀ κ₁ (fun _ _ ↦ 1) Ω v v‖ ≤
      ((Finset.univ.sup (fun j : Fin N ↦
        ‖((Ω j).toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ‖₊) : ℝ≥0) +
        (|κ₀| + |κ₁|) * (6 * M ^ 2)) * ‖u - v‖ := by
  let fΩ : Fin N → ℝ≥0 := fun j ↦
    ‖((Ω j).toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ‖₊
  let CΩ : ℝ := (Finset.univ.sup fΩ : ℝ≥0)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  intro j
  simp only [Pi.sub_apply, lhsRHS_apply, Complex.ofReal_one, one_smul]
  have huv_j : ‖u j - v j‖ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) j
  have h1 : ‖(Ω j).toEuclideanLin (u j) - (Ω j).toEuclideanLin (v j)‖ ≤ CΩ * ‖u - v‖ := by
    rw [← map_sub]
    have hle := (((Ω j).toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ).le_opNorm
      (u j - v j)
    have hCΩ : ‖((Ω j).toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ‖ ≤ CΩ :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fΩ) (Finset.mem_univ j))
    exact hle.trans ((mul_le_mul_of_nonneg_right hCΩ (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left huv_j (NNReal.coe_nonneg _)))
  have hs1 := norm_erase_sum_sub_le κ₀ (6 * M ^ 2 * ‖u - v‖) (by positivity) j
    (fun k ↦ inner ℂ (u j) (u j) • u k - inner ℂ (u k) (u j) • u j)
    (fun k ↦ inner ℂ (v j) (v j) • v k - inner ℂ (v k) (v j) • v j) fun k ↦ by
      have huv_k : ‖u k - v k‖ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) k
      rw [show (inner ℂ (u j) (u j) • u k - inner ℂ (u k) (u j) • u j) -
          (inner ℂ (v j) (v j) • v k - inner ℂ (v k) (v j) • v j) =
          (inner ℂ (u j) (u j) • u k - inner ℂ (v j) (v j) • v k) -
            (inner ℂ (u k) (u j) • u j - inner ℂ (v k) (v j) • v j) by module]
      exact (norm_sub_le _ _).trans (by
        linarith [norm_inner_smul_sub_le hM (hu j) (hu j) (hv j) (hv k) huv_j huv_j huv_k,
          norm_inner_smul_sub_le hM (hu k) (hu j) (hv k) (hv j) huv_k huv_j huv_j])
  have hs2 := norm_erase_sum_sub_le κ₁ (6 * M ^ 2 * ‖u - v‖) (by positivity) j
    (fun k ↦ (inner ℂ (u j) (u k) - inner ℂ (u k) (u j)) • u j)
    (fun k ↦ (inner ℂ (v j) (v k) - inner ℂ (v k) (v j)) • v j) fun k ↦ by
      have huv_k : ‖u k - v k‖ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) k
      rw [show (inner ℂ (u j) (u k) - inner ℂ (u k) (u j)) • u j -
          (inner ℂ (v j) (v k) - inner ℂ (v k) (v j)) • v j =
          (inner ℂ (u j) (u k) • u j - inner ℂ (v j) (v k) • v j) -
            (inner ℂ (u k) (u j) • u j - inner ℂ (v k) (v j) • v j) by
        simp only [sub_smul]; module]
      exact (norm_sub_le _ _).trans (by
        linarith [norm_inner_smul_sub_le hM (hu j) (hu k) (hv j) (hv j) huv_j huv_k huv_j,
          norm_inner_smul_sub_le hM (hu k) (hu j) (hv k) (hv j) huv_k huv_j huv_j])
  have hsub : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : HS d,
      (a₁ + b₁ + c₁) - (a₂ + b₂ + c₂) = (a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂) :=
    fun _ _ _ _ _ _ ↦ by abel
  rw [hsub]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  exact (add_le_add (add_le_add h1 hs1) hs2).trans_eq (by ring)

private lemma norm_zeroDelayField_sub_le (κ₀ κ₁ : ℝ) {d N : ℕ}
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) {M : ℝ} (hM : 0 < M) (x y : Ensemble d N) :
    ‖zeroDelayField κ₀ κ₁ Ω M x - zeroDelayField κ₀ κ₁ Ω M y‖ ≤
      (zeroDelayLipConst κ₀ κ₁ Ω M : ℝ) * ‖x - y‖ := by
  have h1 := norm_lhsRHS_complete_sub_le κ₀ κ₁ Ω hM.le
    (fun k ↦ norm_cutoff_le hM.le (x k)) (fun k ↦ norm_cutoff_le hM.le (y k))
  have hxy : ‖(fun k ↦ cutoff M (x k)) - (fun k ↦ cutoff M (y k))‖ ≤ 2 * ‖x - y‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦
      (norm_cutoff_sub_cutoff_le hM (x k) (y k)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) k) zero_le_two)
  refine (h1.trans (mul_le_mul_of_nonneg_left hxy (by positivity))).trans_eq ?_
  rw [zeroDelayLipConst, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_add,
    Real.coe_toNNReal _ (by positivity)]
  ring

private lemma lipschitzWith_zeroDelayField (κ₀ κ₁ : ℝ) {d N : ℕ}
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) {M : ℝ} (hM : 0 < M) :
    LipschitzWith (zeroDelayLipConst κ₀ κ₁ Ω M) (zeroDelayField κ₀ κ₁ Ω M) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using norm_zeroDelayField_sub_le κ₀ κ₁ Ω hM x y

private lemma zeroDelayField_eq_of_norm_le (κ₀ κ₁ : ℝ) {d N : ℕ}
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) {M : ℝ} {z : Ensemble d N}
    (hz : ∀ k : Fin N, ‖z k‖ ≤ M) :
    zeroDelayField κ₀ κ₁ Ω M z = lhsRHS κ₀ κ₁ (fun _ _ ↦ 1) Ω z z := by
  simp only [zeroDelayField]
  congr 1 <;> funext k <;> exact cutoff_eq_self_of_norm_le (hz k)

private lemma re_inner_zeroDelayField_eq_zero (κ₀ κ₁ : ℝ) {d N : ℕ}
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    {M : ℝ} (hM : 0 < M) (z : Ensemble d N) (j : Fin N) :
    (inner ℂ (z j) (zeroDelayField κ₀ κ₁ Ω M z j)).re = 0 := by
  let c : ℝ := radialScale M (z j)
  have hc_pos : 0 < c := radialScale_pos hM (z j)
  have hz_eq : z j = c⁻¹ • cutoff M (z j) := by
    dsimp [cutoff, c]; rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  rw [hz_eq, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
  have hzero := re_inner_lhsRHS_eq_zero κ₀ κ₁ (fun _ _ ↦ 1) Ω hΩ
    (fun k ↦ cutoff M (z k)) (fun k ↦ cutoff M (z k)) j
  change (inner ℂ (cutoff M (z j))
    (lhsRHS κ₀ κ₁ (fun _ _ ↦ 1) Ω (fun k ↦ cutoff M (z k))
      (fun k ↦ cutoff M (z k)) j)).re * c⁻¹ = 0
  rw [hzero, zero_mul]

/-- Global uniqueness for the zero-delay complete-graph LHS system on `Set.Ici 0`. -/
theorem eqOn_of_isGlobalZeroDelayLHSSol (κ₀ κ₁ : ℝ) {d N : ℕ}
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (z0 : Ensemble d N)
    {z₁ z₂ : ℝ → Ensemble d N}
    (hz₁ : IsGlobalZeroDelayLHSSol κ₀ κ₁ Ω z0 z₁)
    (hz₂ : IsGlobalZeroDelayLHSSol κ₀ κ₁ Ω z0 z₂) :
    Set.EqOn z₁ z₂ (Set.Ici 0) := by
  intro t ht
  rw [isGlobalZeroDelayLHSSol_iff_lhsRHS] at hz₁ hz₂
  rcases hz₁ with ⟨hz₁_0, hz₁_cont_j, hz₁_deriv⟩
  rcases hz₂ with ⟨hz₂_0, hz₂_cont_j, hz₂_deriv⟩
  have hz₁_cont : ContinuousOn z₁ (Set.Ici 0) := continuousOn_pi.mpr hz₁_cont_j
  have hz₂_cont : ContinuousOn z₂ (Set.Ici 0) := continuousOn_pi.mpr hz₂_cont_j
  let T : ℝ := max t 0
  obtain ⟨R₁, hR₁⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hz₁_cont.mono Icc_subset_Ici_self)
  obtain ⟨R₂, hR₂⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hz₂_cont.mono Icc_subset_Ici_self)
  let M : ℝ := max (max R₁ R₂) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun s ↦ z₁ s - z₂ s)
    (f' := fun s ↦ zeroDelayField κ₀ κ₁ Ω M (z₁ s) - zeroDelayField κ₀ κ₁ Ω M (z₂ s))
    (a := 0) (b := T) (t₀ := 0) (δ := 0) (K := (zeroDelayLipConst κ₀ κ₁ Ω M : ℝ)) (ε := 0)
    ⟨le_rfl, le_max_right t 0⟩
    ((hz₁_cont.mono Icc_subset_Ici_self).sub (hz₂_cont.mono Icc_subset_Ici_self))
    (fun s hs ↦ by
      have hs_cc : s ∈ Set.Icc 0 T := Ioo_subset_Icc_self hs
      have hd₁ := hasDerivAt_fin_iff.mpr fun j ↦ hz₁_deriv j s hs.1
      have hd₂ := hasDerivAt_fin_iff.mpr fun j ↦ hz₂_deriv j s hs.1
      rw [← zeroDelayField_eq_of_norm_le κ₀ κ₁ Ω fun k ↦ (norm_le_pi_norm (z₁ s) k).trans
        ((hR₁ s hs_cc).trans ((le_max_left R₁ R₂).trans (le_max_left _ 1)))] at hd₁
      rw [← zeroDelayField_eq_of_norm_le κ₀ κ₁ Ω fun k ↦ (norm_le_pi_norm (z₂ s) k).trans
        ((hR₂ s hs_cc).trans ((le_max_right R₁ R₂).trans (le_max_left _ 1)))] at hd₂
      exact hd₁.sub hd₂)
    (by simp [hz₁_0, hz₂_0])
    (fun s _ ↦ by rw [add_zero]; exact norm_zeroDelayField_sub_le κ₀ κ₁ Ω hM (z₁ s) (z₂ s))
    t ⟨ht, le_max_left t 0⟩
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- Global existence and uniqueness for the zero-delay complete-graph LHS system on `Set.Ici 0`. -/
theorem existsUnique_isGlobalZeroDelayLHSSol (κ₀ κ₁ : ℝ) {d N : ℕ}
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (z0 : Ensemble d N) :
    ∃ z : ℝ → Ensemble d N, IsGlobalZeroDelayLHSSol κ₀ κ₁ Ω z0 z ∧
      ∀ w : ℝ → Ensemble d N, IsGlobalZeroDelayLHSSol κ₀ κ₁ Ω z0 w →
        Set.EqOn w z (Set.Ici 0) := by
  let M : ℝ := max ‖z0‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right ‖z0‖ 1)
  have hlip := lipschitzWith_zeroDelayField κ₀ κ₁ Ω hM
  let z : ℝ → Ensemble d N := ODE.globalSolution (zeroDelayField κ₀ κ₁ Ω M) hlip z0
  have hz0 : z 0 = z0 := ODE.globalSolution_zero _ hlip z0
  have hz_deriv : ∀ t, HasDerivAt z (zeroDelayField κ₀ κ₁ Ω M (z t)) t :=
    ODE.hasDerivAt_globalSolution _ hlip z0
  have hz_norm : ∀ t : ℝ, ∀ j : Fin N, ‖z t j‖ = ‖z0 j‖ := fun t j ↦ by
    have hderiv_sq : ∀ s : ℝ, HasDerivAt (fun u ↦ ‖z u j‖ ^ 2) 0 s := fun s ↦ by
      have hd := hasDerivAt_norm_sq (hasDerivAt_fin_iff.mp (hz_deriv s) j)
      rwa [re_inner_zeroDelayField_eq_zero κ₀ κ₁ Ω hΩ hM (z s) j, mul_zero] at hd
    have hsq := is_const_of_deriv_eq_zero
      (fun s ↦ (hderiv_sq s).differentiableAt) (fun s ↦ (hderiv_sq s).deriv) t 0
    rw [hz0] at hsq
    nlinarith [norm_nonneg (z t j), norm_nonneg (z0 j)]
  have hz_sol : IsGlobalZeroDelayLHSSol κ₀ κ₁ Ω z0 z := by
    rw [isGlobalZeroDelayLHSSol_iff_lhsRHS]
    refine ⟨hz0, fun j ↦
      ((continuous_pi_iff.mp (ODE.continuous_globalSolution_apply _ hlip z0)) j).continuousOn,
      fun j t _ ↦ ?_⟩
    have hd := hasDerivAt_fin_iff.mp (hz_deriv t) j
    rwa [zeroDelayField_eq_of_norm_le κ₀ κ₁ Ω fun k ↦ by
      rw [hz_norm t k]; exact (norm_le_pi_norm z0 k).trans (le_max_left ‖z0‖ 1)] at hd
  exact ⟨z, hz_sol, fun w hw ↦ eqOn_of_isGlobalZeroDelayLHSSol κ₀ κ₁ Ω z0 hw hz_sol⟩

/-- Global uniqueness for the zero-free-flow reduced zero-delay LHS system on `Set.Ici 0`. -/
theorem eqOn_of_isGlobalReducedZeroDelaySol (κ₀ κ₁ : ℝ) {d N : ℕ} (w0 : Ensemble d N)
    {u₁ u₂ : ℝ → Ensemble d N}
    (hu₁ : IsGlobalReducedZeroDelaySol κ₀ κ₁ w0 u₁)
    (hu₂ : IsGlobalReducedZeroDelaySol κ₀ κ₁ w0 u₂) :
    Set.EqOn u₁ u₂ (Set.Ici 0) :=
  eqOn_of_isGlobalZeroDelayLHSSol κ₀ κ₁ (fun _ ↦ 0) w0
    ((isGlobalReducedZeroDelaySol_iff κ₀ κ₁ w0 u₁).mp hu₁)
    ((isGlobalReducedZeroDelaySol_iff κ₀ κ₁ w0 u₂).mp hu₂)

/-- Global existence and uniqueness for the zero-free-flow reduced zero-delay LHS system. -/
theorem existsUnique_isGlobalReducedZeroDelaySol (κ₀ κ₁ : ℝ) {d N : ℕ} (w0 : Ensemble d N) :
    ∃ w : ℝ → Ensemble d N, IsGlobalReducedZeroDelaySol κ₀ κ₁ w0 w ∧
      ∀ u : ℝ → Ensemble d N, IsGlobalReducedZeroDelaySol κ₀ κ₁ w0 u →
        Set.EqOn u w (Set.Ici 0) := by
  simpa only [isGlobalReducedZeroDelaySol_iff] using
    existsUnique_isGlobalZeroDelayLHSSol κ₀ κ₁ (fun _ ↦ 0) (fun _ ↦ zero_mem _) w0

/-! ### 5. Delayed Real Lohe Sphere System -/

/-- Global uniqueness for the delayed real Lohe sphere system on `Set.Ici (-τ)` (`0 < τ`). -/
theorem eqOn_of_isGlobalDelayedLSSol (κ : ℝ) {d N : ℕ}
    (Ω_real : Fin N → Matrix (Fin d) (Fin d) ℝ) (φ_real : ℝ → Fin N → RealSphereVec d)
    {τ : ℝ} (hτ : 0 < τ) {x₁ x₂ : ℝ → Fin N → RealSphereVec d}
    (hx₁ : IsGlobalDelayedLSSol κ Ω_real φ_real τ x₁)
    (hx₂ : IsGlobalDelayedLSSol κ Ω_real φ_real τ x₂) :
    Set.EqOn x₁ x₂ (Set.Ici (-τ)) := by
  have heq := eqOn_of_isGlobalLHSSol κ 0 (fun _ _ ↦ 1)
    (fun j ↦ (Ω_real j).map Complex.ofReal) (fun t j ↦ realToHS (φ_real t j)) hτ
    ((isGlobalDelayedLSSol_iff_isGlobalLHSSol κ 0 Ω_real φ_real τ x₁).mp hx₁)
    ((isGlobalDelayedLSSol_iff_isGlobalLHSSol κ 0 Ω_real φ_real τ x₂).mp hx₂)
  intro t ht; funext j; exact realToHS.injective (congr_fun (heq ht) j)

/-- Global existence and uniqueness for the delayed real Lohe sphere system (`0 < τ`). -/
theorem existsUnique_isGlobalDelayedLSSol (κ : ℝ) {d N : ℕ}
    (Ω_real : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (hΩ : ∀ j : Fin N, Ω_real j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℝ))
    (φ_real : ℝ → Fin N → RealSphereVec d) {τ : ℝ} (hτ : 0 < τ)
    (hφ : ContinuousOn φ_real (Set.Icc (-τ) 0)) :
    ∃ x : ℝ → Fin N → RealSphereVec d, IsGlobalDelayedLSSol κ Ω_real φ_real τ x ∧
      ∀ y : ℝ → Fin N → RealSphereVec d, IsGlobalDelayedLSSol κ Ω_real φ_real τ y →
        Set.EqOn y x (Set.Ici (-τ)) := by
  let φ : ℝ → Ensemble d N := fun t j ↦ realToHS (φ_real t j)
  obtain ⟨z, hz, _⟩ := existsUnique_isGlobalLHSSol κ 0 (fun _ _ ↦ 1)
    (fun j ↦ (Ω_real j).map Complex.ofReal) (fun j ↦ mem_skewAdjoint_map_ofReal (hΩ j)) φ hτ
    (continuousOn_pi.mpr fun j ↦ realToHS.continuous.comp_continuousOn ((continuousOn_pi.mp hφ) j))
  have hx_sol : IsGlobalDelayedLSSol κ Ω_real φ_real τ
      (fun t j ↦ WithLp.toLp 2 (fun α ↦ (z t j α).re)) := by
    have h := isGlobalDelayedLSSol_of_real_lhs κ 0 Ω_real φ hτ
      (fun t _ j α ↦ by simp [φ, realToHS_apply]) hz
    have hφ_eq : (fun t j ↦ WithLp.toLp 2 (fun α ↦ (φ t j α).re)) = φ_real := by
      ext t j α; simp [φ, realToHS_apply]
    rwa [hφ_eq] at h
  exact ⟨fun t j ↦ WithLp.toLp 2 (fun α ↦ (z t j α).re), hx_sol,
    fun y hy ↦ eqOn_of_isGlobalDelayedLSSol κ Ω_real φ_real hτ hy hx_sol⟩

/-! ### 6. Delayed Kuramoto Phase Oscillator System -/

private noncomputable def kuramotoRHS (κ : ℝ) {N : ℕ} (ν : Fin N → ℝ)
    (θ θτ : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ ν j + (κ / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (θτ k - θ j)

private lemma isGlobalDelayedKuramotoSol_iff_constantDelay (κ : ℝ) {N : ℕ}
    (ν : Fin N → ℝ) (α : ℝ → Fin N → ℝ) (τ : ℝ) (θ : ℝ → Fin N → ℝ) :
    IsGlobalDelayedKuramotoSol κ ν α τ θ ↔
      ODE.IsGlobalConstantDelaySol τ (fun _ ↦ kuramotoRHS κ ν) α θ := by
  rw [isGlobalDelayedKuramotoSol_iff, ODE.isGlobalConstantDelaySol_iff, Set.EqOn,
    continuousOn_pi]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h t ht ↦ hasDerivAt_fin_iff.mpr fun j ↦ h j t ht,
     fun h j t ht ↦ hasDerivAt_fin_iff.mp (h t ht) j⟩)

private lemma isStepLipschitz_kuramotoRHS (κ : ℝ) {N : ℕ} (ν : Fin N → ℝ) :
    ODE.IsStepLipschitz (fun _ : ℝ ↦ kuramotoRHS κ ν) := by
  rw [ODE.isStepLipschitz_iff]
  refine ODE.isStepLipschitzOn_of_lipschitz (K := |κ|) ?_ fun _ _ v x y ↦ ?_
  · refine Continuous.continuousOn (continuous_pi fun j ↦ ?_)
    dsimp only [kuramotoRHS]; fun_prop
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg κ) (norm_nonneg (x - y)))]
    intro j
    simp only [Pi.sub_apply, kuramotoRHS, Real.norm_eq_abs]
    by_cases hN0 : N = 0
    · subst hN0
      simp only [Nat.cast_zero, div_zero, zero_mul, sub_self, abs_zero]
      exact mul_nonneg (abs_nonneg κ) (norm_nonneg (x - y))
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      rw [show (ν j + (κ / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (v k - x j)) -
          (ν j + (κ / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (v k - y j)) =
          (κ / (N : ℝ)) * (∑ k ∈ Finset.univ.erase j, Real.sin (v k - x j) -
            ∑ k ∈ Finset.univ.erase j, Real.sin (v k - y j)) by ring,
        ← Finset.sum_sub_distrib, abs_mul, abs_div, abs_of_pos hN_pos]
      have hs_le : |∑ k ∈ Finset.univ.erase j, (Real.sin (v k - x j) - Real.sin (v k - y j))| ≤
          (N : ℝ) * ‖x - y‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
          (Real.abs_sin_sub_sin_le (v k - x j) (v k - y j)).trans ((le_of_eq (by
            rw [show (v k - x j) - (v k - y j) = -(x j - y j) by ring, abs_neg])).trans
            ((Real.norm_eq_abs (x j - y j)).symm.trans_le (norm_le_pi_norm (x - y) j)))).trans
          (by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_erase_le.trans_eq (Finset.card_fin N))
              (norm_nonneg (x - y))))
      exact (mul_le_mul_of_nonneg_left hs_le (div_nonneg (abs_nonneg κ) hN_pos.le)).trans_eq
        (by field_simp [hN_pos.ne'])

/-- Global uniqueness for the delayed Kuramoto phase oscillator system on `Set.Ici (-τ)`. -/
theorem eqOn_of_isGlobalDelayedKuramotoSol (κ : ℝ) {N : ℕ} (ν : Fin N → ℝ)
    (α : ℝ → Fin N → ℝ) {τ : ℝ} (hτ : 0 < τ) {θ₁ θ₂ : ℝ → Fin N → ℝ}
    (hθ₁ : IsGlobalDelayedKuramotoSol κ ν α τ θ₁)
    (hθ₂ : IsGlobalDelayedKuramotoSol κ ν α τ θ₂) :
    Set.EqOn θ₁ θ₂ (Set.Ici (-τ)) :=
  ODE.eqOn_of_isGlobalConstantDelaySol hτ (isStepLipschitz_kuramotoRHS κ ν)
    ((isGlobalDelayedKuramotoSol_iff_constantDelay κ ν α τ θ₁).mp hθ₁)
    ((isGlobalDelayedKuramotoSol_iff_constantDelay κ ν α τ θ₂).mp hθ₂)

/-- Global existence and uniqueness for the delayed Kuramoto phase oscillator system (`0 < τ`). -/
theorem existsUnique_isGlobalDelayedKuramotoSol (κ : ℝ) {N : ℕ} (ν : Fin N → ℝ)
    (α : ℝ → Fin N → ℝ) {τ : ℝ} (hτ : 0 < τ) (hα : ContinuousOn α (Set.Icc (-τ) 0)) :
    ∃ θ : ℝ → Fin N → ℝ, IsGlobalDelayedKuramotoSol κ ν α τ θ ∧
      ∀ ψ : ℝ → Fin N → ℝ, IsGlobalDelayedKuramotoSol κ ν α τ ψ →
        Set.EqOn ψ θ (Set.Ici (-τ)) := by
  obtain ⟨θ, hθ, huniq⟩ :=
    ODE.existsUnique_isGlobalConstantDelaySol hτ hα (isStepLipschitz_kuramotoRHS κ ν)
  exact ⟨θ, (isGlobalDelayedKuramotoSol_iff_constantDelay κ ν α τ θ).mpr hθ,
    fun ψ hψ ↦ huniq ψ ((isGlobalDelayedKuramotoSol_iff_constantDelay κ ν α τ ψ).mp hψ)⟩

/-- Global existence and uniqueness for the delayed Kuramoto system paired with its planar polar
solution on `𝕊¹ ⊂ ℝ²` to the delayed real Lohe sphere system. -/
theorem existsUnique_delayedKuramoto_to_delayedLS (κ : ℝ) {N : ℕ} (ν : Fin N → ℝ)
    (α : ℝ → Fin N → ℝ) {τ : ℝ} (hτ : 0 < τ) (hα : ContinuousOn α (Set.Icc (-τ) 0)) :
    ∃ θ : ℝ → Fin N → ℝ,
      IsGlobalDelayedKuramotoSol κ ν α τ θ ∧
        (∀ ψ : ℝ → Fin N → ℝ, IsGlobalDelayedKuramotoSol κ ν α τ ψ →
          Set.EqOn ψ θ (Set.Ici (-τ))) ∧
        IsGlobalDelayedLSSol κ (fun j ↦ Matrix.of ![![0, -ν j], ![ν j, 0]])
          (fun t j ↦ WithLp.toLp 2 ![Real.cos (α t j), Real.sin (α t j)]) τ
          (fun t j ↦ WithLp.toLp 2 ![Real.cos (θ t j), Real.sin (θ t j)]) := by
  obtain ⟨θ, hθ, huniq⟩ := existsUnique_isGlobalDelayedKuramotoSol κ ν α hτ hα
  exact ⟨θ, hθ, huniq, isGlobalDelayedLSSol_of_isGlobalDelayedKuramotoSol κ ν α τ θ hθ⟩

end Papers.arxiv_2101_03451
