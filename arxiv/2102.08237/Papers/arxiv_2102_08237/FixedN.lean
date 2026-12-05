module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Alberto Fernández and Lucía Fernández, "Analytical solution to the radiotherapy fractionation
problem including dose bound constraints", arXiv:2102.08237 (v1),
https://arxiv.org/abs/2102.08237. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2102_08237.QuadBox
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Fixed-Fraction-Count Optimization for `(P_1^N)` and `(P_2^N)`

This module solves the fixed-`N` radiotherapy fractionation optimization problems `(P_1^N)` and
`(P_2^N)` together with their reduced total-dose formulations `(P_1^{N,\pm})` and `(P_2^{N,\pm})`.
Both families are unified through a general quadratic box optimization engine for strictly
increasing convex quadratic functions `\varphi(r) = a r + b r^2` on `[d_{\min}, d_{\max}]^N`.

## Main declarations

- `Papers.«arxiv-2102.08237».LQParams.isUniqueSolP1N_const_dMax`,
  `Papers.«arxiv-2102.08237».LQParams.isUniqueSolP1N_one`,
  `Papers.«arxiv-2102.08237».LQParams.exists_isSolP1N`:
  boundary, single-fraction, and general existence results for `(P_1^N)`.
- `Papers.«arxiv-2102.08237».LQParams.effectOAR_eq_of_isSolP1N`,
  `Papers.«arxiv-2102.08237».LQParams.effectT_eq_of_effectOAR_eq`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1N_iff_isSolP1NPlus`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1N_iff_isSolP1NMinus`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1N_iff_mem_feasibleEqP1N_of_ωδ_eq_zero`:
  active constraint and reduction of `(P_1^N)` to `(P_1^{N,\pm})`.
- `Papers.«arxiv-2102.08237».LQParams.isSolP1NPlus_iff_eq_const_equalDoseOAR`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1NMinus_init_of_isSolP1NMinus`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1NMinus_hypoDoseOAR`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1NMinus_twoLevelDose`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1NMinus_threeLevelDose`,
  `Papers.«arxiv-2102.08237».LQParams.sum_hypoDoseOAR_le_of_effectOAR_ge`,
  `Papers.«arxiv-2102.08237».LQParams.sum_le_of_isSolP1NMinus_of_effectOAR_ge`:
  analytical solutions to `(P_1^{N,+})` and `(P_1^{N,-})` and the inequality-relaxation property.
- `Papers.«arxiv-2102.08237».LQParams.isUniqueSolP2N_const_dMin`,
  `Papers.«arxiv-2102.08237».LQParams.exists_isSolP2N`,
  `Papers.«arxiv-2102.08237».LQParams.effectT_eq_of_isSolP2N`,
  `Papers.«arxiv-2102.08237».LQParams.effectOAR_eq_of_effectT_eq`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2N_iff_isSolP2NPlus`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2N_iff_isSolP2NMinus`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2N_iff_mem_feasibleEqP2N_of_ωδ_eq_zero`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2NPlus_iff_eq_const_equalDoseT`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2NMinus_hypoDoseT`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2NMinus_twoLevelDose`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2NMinus_threeLevelDose`,
  `Papers.«arxiv-2102.08237».LQParams.sum_hypoDoseT_le_of_effectT_ge`,
  `Papers.«arxiv-2102.08237».LQParams.sum_le_of_isSolP2NMinus_of_effectT_ge`:
  complete fixed-`N` theory for `(P_2^N)`, `(P_2^{N,+})`, and `(P_2^{N,-})`.

## Source correspondence

- `arXiv:2102.08237v1`, `RadioterapiaFdez3.tex`:
  Theorem `exist`, Theorem `teoAct`, equation `eq1`, Proposition `PROP1`, Theorem `teo2`,
  Proposition 2 (dimension reduction for `(P_1^{N,-})`), Theorem `teo2-`, Remark `R2`,
  Theorem `teo20` (fixed-`N` steps), Theorem `desig`, equation `e1`, Proposition `PROP2`,
  Theorem `teo22`.

## Formalization notes

- In Proposition `PROP1`(iii) and Proposition `PROP2`(iii) (`\omega_\delta = 0`), optimality holds
  for every feasible vector whose inequality constraint is active (i.e. `d \in \mathbb{K}_1^N` or
  `d \in \mathbb{K}_2^N`), rather than for feasible vectors with a strictly inactive constraint.
-/

@[expose] public section

namespace Papers.arxiv_2102_08237

open scoped BigOperators

private lemma isCompact_box (dMin dMax : ℝ) (N : ℕ) :
    IsCompact {d : Fin N → ℝ | ∀ i, dMin ≤ d i ∧ d i ≤ dMax} := by
  have h : {d : Fin N → ℝ | ∀ i, dMin ≤ d i ∧ d i ≤ dMax} =
      Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc dMin dMax) := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  rw [h]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma isCompact_box_and_le {N : ℕ} (dMin dMax : ℝ) {f : (Fin N → ℝ) → ℝ}
    (hf : Continuous f) (γ : ℝ) :
    IsCompact {d : Fin N → ℝ | f d ≤ γ ∧ ∀ i, dMin ≤ d i ∧ d i ≤ dMax} := by
  have h : {d : Fin N → ℝ | f d ≤ γ ∧ ∀ i, dMin ≤ d i ∧ d i ≤ dMax} =
      {d : Fin N → ℝ | ∀ i, dMin ≤ d i ∧ d i ≤ dMax} ∩ f ⁻¹' Set.Iic γ := by
    ext d; simp [and_comm]
  rw [h]
  exact (isCompact_box dMin dMax N).inter_right (isClosed_Iic.preimage hf)

private lemma isCompact_box_and_ge {N : ℕ} (dMin dMax : ℝ) {f : (Fin N → ℝ) → ℝ}
    (hf : Continuous f) (γ : ℝ) :
    IsCompact {d : Fin N → ℝ | γ ≤ f d ∧ ∀ i, dMin ≤ d i ∧ d i ≤ dMax} := by
  have h : {d : Fin N → ℝ | γ ≤ f d ∧ ∀ i, dMin ≤ d i ∧ d i ≤ dMax} =
      {d : Fin N → ℝ | ∀ i, dMin ≤ d i ∧ d i ≤ dMax} ∩ f ⁻¹' Set.Ici γ := by
    ext d; simp [and_comm]
  rw [h]
  exact (isCompact_box dMin dMax N).inter_right (isClosed_Ici.preimage hf)

/-! ### Fixed-`N` results for `(P_1^N)` -/

namespace LQParams

section P1N

variable {p : LQParams}

/-- When `N \varphi_0(d_{\max}) \le \gamma_{\mathrm{OAR}}`, the constant maximum-dose schedule
`(d_{\max}, \dots, d_{\max})` is the unique solution of `(P_1^N)`. -/
theorem isUniqueSolP1N_const_dMax (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hN : (N : ℝ) * p.φ0 p.dMax ≤ γOAR) :
    p.IsUniqueSolP1N γOAR (fun _ : Fin N ↦ p.dMax) := by
  have hfeas : p.IsFeasibleP1N γOAR (fun _ : Fin N ↦ p.dMax) := by
    rw [isFeasibleP1N_iff, effectOAR_const]
    exact ⟨hN, fun _ ↦ ⟨hp.dMin_le_dMax, le_rfl⟩⟩
  have hopt : p.IsSolP1N γOAR (fun _ : Fin N ↦ p.dMax) := by
    rw [isSolP1N_iff]
    refine ⟨hfeas, fun d' hd' ↦ ?_⟩
    rw [effectT_eq_sum_φT, effectT_eq_sum_φT]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (isFeasibleP1N_iff p γOAR d').mp hd' |>.2 i
    exact (φT_le_φT hp (le_trans hp.dMin_nonneg hi.1) hp.dMax_pos.le).mpr hi.2
  rw [isUniqueSolP1N_iff]
  refine ⟨hopt, fun d' hd' ↦ funext fun i ↦ ?_⟩
  have hd'_feas := (isSolP1N_iff p γOAR d').mp hd' |>.1
  have hi := (isFeasibleP1N_iff p γOAR d').mp hd'_feas |>.2 i
  by_contra hne
  have hlt : d' i < p.dMax := lt_of_le_of_ne hi.2 hne
  have hstrict : p.effectT d' < p.effectT (fun _ : Fin N ↦ p.dMax) := by
    rw [effectT_eq_sum_φT, effectT_eq_sum_φT]
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · have hj := (isFeasibleP1N_iff p γOAR d').mp hd'_feas |>.2 j
      exact (φT_le_φT hp (le_trans hp.dMin_nonneg hj.1) hp.dMax_pos.le).mpr hj.2
    · exact (φT_lt_φT hp (le_trans hp.dMin_nonneg hi.1) hp.dMax_pos.le).mpr hlt
  have hge := (isSolP1N_iff p γOAR d').mp hd' |>.2 _ hfeas
  linarith

/-- For a single fraction (`N = 1`), `\min(d_{\max}, \mathrm{quadRootOAR}(\gamma_{\mathrm{OAR}}))`
is the unique solution of `(P_1^1)` whenever `d_{\min} > 0` and `\rho_0 \ge 1`. -/
theorem isUniqueSolP1N_one (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : 1 ≤ p.ρ0 γOAR) :
    p.IsUniqueSolP1N γOAR (fun _ : Fin 1 ↦ min p.dMax (p.quadRootOAR γOAR)) := by
  have hφmin : 0 < p.φ0 p.dMin := φ0_dMin_pos hp hdMin
  have hγ_ge : p.φ0 p.dMin ≤ γOAR := by
    rw [ρ0_def, le_div_iff₀ hφmin] at hρ
    linarith
  have hγ_pos : 0 < γOAR := lt_of_lt_of_le hφmin hγ_ge
  set d0 : ℝ := min p.dMax (p.quadRootOAR γOAR)
  have hdMin_le_r : p.dMin ≤ p.quadRootOAR γOAR :=
    (le_quadRootOAR_iff hp hp.dMin_nonneg hγ_pos.le).mpr hγ_ge
  have hd0_min : p.dMin ≤ d0 := le_min hp.dMin_le_dMax hdMin_le_r
  have hd0_max : d0 ≤ p.dMax := min_le_left _ _
  have hd0_nn : 0 ≤ d0 := le_trans hp.dMin_nonneg hd0_min
  have hd0_oar : p.φ0 d0 ≤ γOAR := by
    have hle : d0 ≤ p.quadRootOAR γOAR := min_le_right _ _
    have h1 := (φ0_le_φ0 hp hd0_nn (quadRootOAR_nonneg hp hγ_pos.le)).mpr hle
    rwa [φ0_quadRootOAR hp hγ_pos.le] at h1
  have hfeas : p.IsFeasibleP1N γOAR (fun _ : Fin 1 ↦ d0) := by
    rw [isFeasibleP1N_iff, effectOAR_const]
    exact ⟨by simpa using hd0_oar, fun _ ↦ ⟨hd0_min, hd0_max⟩⟩
  have hle_d0 : ∀ d' : Fin 1 → ℝ, p.IsFeasibleP1N γOAR d' → d' 0 ≤ d0 := by
    intro d' hd'
    rcases (isFeasibleP1N_iff p γOAR d').mp hd' with ⟨hOAR, hBox⟩
    have h0 := hBox 0
    have hφ : p.φ0 (d' 0) ≤ γOAR := by
      rw [effectOAR_eq_sum_φ0, Fin.sum_univ_one] at hOAR
      exact hOAR
    exact le_min h0.2 ((le_quadRootOAR_iff hp (le_trans hp.dMin_nonneg h0.1) hγ_pos.le).mpr hφ)
  have hopt : p.IsSolP1N γOAR (fun _ : Fin 1 ↦ d0) := by
    rw [isSolP1N_iff]
    refine ⟨hfeas, fun d' hd' ↦ ?_⟩
    rw [effectT_eq_sum_φT, effectT_eq_sum_φT, Fin.sum_univ_one, Fin.sum_univ_one]
    have h0 := (isFeasibleP1N_iff p γOAR d').mp hd' |>.2 0
    exact (φT_le_φT hp (le_trans hp.dMin_nonneg h0.1) hd0_nn).mpr (hle_d0 d' hd')
  rw [isUniqueSolP1N_iff]
  refine ⟨hopt, fun d' hd' ↦ funext fun i ↦ ?_⟩
  rw [Fin.eq_zero i]
  have hd'_feas := (isSolP1N_iff p γOAR d').mp hd' |>.1
  have hle := hle_d0 d' hd'_feas
  have hge_T := (isSolP1N_iff p γOAR d').mp hd' |>.2 _ hfeas
  rw [effectT_eq_sum_φT, effectT_eq_sum_φT, Fin.sum_univ_one, Fin.sum_univ_one] at hge_T
  have h0 := (isFeasibleP1N_iff p γOAR d').mp hd'_feas |>.2 0
  have hge := (φT_le_φT hp hd0_nn (le_trans hp.dMin_nonneg h0.1)).mp hge_T
  exact le_antisymm hle hge

/-- Existence of a solution for `(P_1^N)` whenever `d_{\min} > 0` and `1 \le N \le \rho_0`. -/
theorem exists_isSolP1N (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ} {N : ℕ}
    (hNρ : (N : ℝ) ≤ p.ρ0 γOAR) :
    ∃ d : Fin N → ℝ, p.IsSolP1N γOAR d := by
  have hφmin : 0 < p.φ0 p.dMin := φ0_dMin_pos hp hdMin
  have hmin_le : (N : ℝ) * p.φ0 p.dMin ≤ γOAR := by
    rw [ρ0_def, le_div_iff₀ hφmin] at hNρ
    exact hNρ
  set S : Set (Fin N → ℝ) := {d | p.effectOAR d ≤ γOAR ∧ ∀ i, p.dMin ≤ d i ∧ d i ≤ p.dMax}
  have hK : IsCompact S := isCompact_box_and_le p.dMin p.dMax (p.continuous_effectOAR N) γOAR
  have hne : S.Nonempty := ⟨fun _ ↦ p.dMin, by rw [effectOAR_const]; exact hmin_le,
    fun _ ↦ ⟨le_rfl, hp.dMin_le_dMax⟩⟩
  rcases hK.exists_isMaxOn hne (p.continuous_effectT N).continuousOn with ⟨d, hd_mem, hd_max⟩
  refine ⟨d, ?_⟩
  rw [isSolP1N_iff]
  exact ⟨hd_mem, fun d' hd' ↦ hd_max hd'⟩

/-- Active OAR constraint for `(P_1^N)`: whenever `\gamma_{\mathrm{OAR}} < N \varphi_0(d_{\max})`,
every solution `d` of `(P_1^N)` satisfies `E_{\mathrm{OAR}}(N, d) = \gamma_{\mathrm{OAR}}`. -/
theorem effectOAR_eq_of_isSolP1N (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hN : γOAR < (N : ℝ) * p.φ0 p.dMax) {d : Fin N → ℝ} (hd : p.IsSolP1N γOAR d) :
    p.effectOAR d = γOAR := by
  classical
  rcases (isSolP1N_iff p γOAR d).mp hd with ⟨hfeas, hmax⟩
  rcases (isFeasibleP1N_iff p γOAR d).mp hfeas with ⟨hOAR, hBox⟩
  by_contra hne
  have hlt : p.effectOAR d < γOAR := lt_of_le_of_ne hOAR hne
  have hex : ∃ j : Fin N, d j < p.dMax := by
    by_contra hall
    push Not at hall
    have halleq : ∀ j : Fin N, d j = p.dMax := fun j ↦ le_antisymm (hBox j).2 (hall j)
    have heq : p.effectOAR d = (N : ℝ) * p.φ0 p.dMax := by
      rw [show d = fun _ ↦ p.dMax from funext halleq, effectOAR_const]
    linarith
  rcases hex with ⟨j, hj⟩
  set δ := γOAR - p.effectOAR d
  have hδ : 0 < δ := sub_pos.mpr hlt
  set M := p.α0 * p.δ + 2 * p.β0 * p.δ ^ 2 * p.dMax
  have hM : 0 < M := by
    have := hp.α0_pos; have := hp.β0_pos; have := hp.δ_pos; have := hp.dMax_pos
    positivity
  set ε := min ((p.dMax - d j) / 2) (δ / (2 * M))
  have hε : 0 < ε := lt_min (by linarith) (div_pos hδ (by linarith))
  have hε_le1 : ε ≤ p.dMax - d j := by
    have := min_le_left ((p.dMax - d j) / 2) (δ / (2 * M))
    linarith
  have hε_le2 : ε * M ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * M) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hM.le
    have h3 : δ / (2 * M) * M = δ / 2 := by field_simp
    linarith
  set d' : Fin N → ℝ := Function.update d j (d j + ε)
  have hd'Box : p.IsBoxFeasible d' := by
    intro k
    by_cases hk : k = j
    · subst hk
      simp only [d', Function.update_self]
      exact ⟨by linarith [(hBox k).1], by linarith⟩
    · simp only [d', Function.update_of_ne hk]
      exact hBox k
  have hφ0_diff : p.φ0 (d j + ε) - p.φ0 (d j) ≤ ε * M := by
    have : p.φ0 (d j + ε) - p.φ0 (d j) =
        ε * (p.α0 * p.δ + p.β0 * p.δ ^ 2 * (2 * d j + ε)) := by
      rw [φ0_def, φ0_def]; ring
    rw [this]
    have hle : p.α0 * p.δ + p.β0 * p.δ ^ 2 * (2 * d j + ε) ≤ M := by
      have hβδ : 0 < p.β0 * p.δ ^ 2 := mul_pos hp.β0_pos (sq_pos_of_pos hp.δ_pos)
      dsimp [M]
      nlinarith
    exact mul_le_mul_of_nonneg_left hle hε.le
  have hd'OAR : p.effectOAR d' ≤ γOAR := by
    have hupd : (fun k ↦ p.φ0 (d' k)) =
        Function.update (fun k ↦ p.φ0 (d k)) j (p.φ0 (d j + ε)) := by
      ext k; by_cases hk : k = j <;> simp [d', hk]
    have hsum_OAR : p.effectOAR d' = p.effectOAR d - p.φ0 (d j) + p.φ0 (d j + ε) := by
      rw [effectOAR_eq_sum_φ0, hupd, Finset.sum_update_of_mem (Finset.mem_univ j),
        effectOAR_eq_sum_φ0, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Finset.sdiff_singleton_eq_erase]
      ring
    linarith
  have hT_lt : p.effectT d < p.effectT d' := by
    have hupd : (fun k ↦ p.φT (d' k)) =
        Function.update (fun k ↦ p.φT (d k)) j (p.φT (d j + ε)) := by
      ext k; by_cases hk : k = j <;> simp [d', hk]
    have hsum_T : p.effectT d' = p.effectT d - p.φT (d j) + p.φT (d j + ε) := by
      rw [effectT_eq_sum_φT, hupd, Finset.sum_update_of_mem (Finset.mem_univ j),
        effectT_eq_sum_φT, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Finset.sdiff_singleton_eq_erase]
      ring
    have hφT_lt : p.φT (d j) < p.φT (d j + ε) :=
      (φT_lt_φT hp (le_trans hp.dMin_nonneg (hBox j).1)
        (by linarith [(hBox j).1, hp.dMin_nonneg])).mpr (by linarith)
    linarith
  have hle_T := hmax d' ((isFeasibleP1N_iff p γOAR d').mpr ⟨hd'OAR, hd'Box⟩)
  linarith

/-- Corollary of `effectOAR_eq_of_isSolP1N` phrased in terms of `\lambda_0 < N`. -/
theorem «effectOAR_eq_of_isSolP1N_of_λ0_lt» (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hN : p.«λ0» γOAR < N) {d : Fin N → ℝ} (hd : p.IsSolP1N γOAR d) :
    p.effectOAR d = γOAR := by
  have hdiv : γOAR / p.φ0 p.dMax < N := lt_of_le_of_lt (p.«div_le_λ0» γOAR) hN
  have hlt : γOAR < (N : ℝ) * p.φ0 p.dMax := (div_lt_iff₀ (φ0_dMax_pos hp)).mp hdiv
  exact effectOAR_eq_of_isSolP1N hp hlt hd

/-- Affine expression for `E_T(N, d)` when `E_{\mathrm{OAR}}(N, d) = \gamma_{\mathrm{OAR}}`. -/
theorem effectT_eq_of_effectOAR_eq (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ} {d : Fin N → ℝ}
    (h : p.effectOAR d = γOAR) :
    p.effectT d = p.βT * p.ωδ * (∑ i, d i) + p.βT * γOAR / (p.β0 * p.δ ^ 2) := by
  have hβT : p.βT ≠ 0 := hp.βT_pos.ne'
  have hβ0 : p.β0 ≠ 0 := hp.β0_pos.ne'
  have hδ : p.δ ≠ 0 := hp.δ_pos.ne'
  rw [effectT_def, ωδ_def]
  rw [effectOAR_def] at h
  have hsq : ∑ i, (d i) ^ 2 = (γOAR - p.α0 * p.δ * (∑ i, d i)) / (p.β0 * p.δ ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hβ0 (pow_ne_zero 2 hδ))]
    linarith
  rw [hsq]
  field_simp
  ring

/-- Inequality version of `effectT_eq_of_effectOAR_eq` when
`E_{\mathrm{OAR}}(N, d) \le \gamma_{\mathrm{OAR}}`. -/
private lemma effectT_le_of_effectOAR_le (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ} {d : Fin N → ℝ}
    (h : p.effectOAR d ≤ γOAR) :
    p.effectT d ≤ p.βT * p.ωδ * (∑ i, d i) + p.βT * γOAR / (p.β0 * p.δ ^ 2) := by
  have h1 := effectT_eq_of_effectOAR_eq hp (γOAR := p.effectOAR d) rfl
  rw [h1]
  have hpos : 0 < p.βT / (p.β0 * p.δ ^ 2) := by
    have := hp.βT_pos; have := hp.β0_pos; have := hp.δ_pos; positivity
  have : p.βT * p.effectOAR d / (p.β0 * p.δ ^ 2) ≤ p.βT * γOAR / (p.β0 * p.δ ^ 2) := by
    rw [mul_div_right_comm, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left h hpos.le
  linarith

/-- Equivalence of `(P_1^N)` and `(P_1^{N,+})` when `\gamma_{\mathrm{OAR}} < N \varphi_0(d_{\max})`
and `\omega_\delta > 0`. -/
theorem isSolP1N_iff_isSolP1NPlus (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hN : γOAR < (N : ℝ) * p.φ0 p.dMax) (hω : 0 < p.ωδ) (d : Fin N → ℝ) :
    p.IsSolP1N γOAR d ↔ p.IsSolP1NPlus γOAR d := by
  have hc : 0 < p.βT * p.ωδ := mul_pos hp.βT_pos hω
  constructor
  · intro hd
    have hEq := effectOAR_eq_of_isSolP1N hp hN hd
    rcases (isSolP1N_iff p γOAR d).mp hd with ⟨hfeas, hmax⟩
    rw [isSolP1NPlus_iff]
    refine ⟨⟨hEq, hfeas.2⟩, fun d' hd' ↦ ?_⟩
    have hT := hmax d' ⟨hd'.1.le, hd'.2⟩
    rw [effectT_eq_of_effectOAR_eq hp hEq, effectT_eq_of_effectOAR_eq hp hd'.1] at hT
    nlinarith
  · intro hd
    rcases (isSolP1NPlus_iff p γOAR d).mp hd with ⟨⟨hEq, hBox⟩, hmax⟩
    have hfeas : p.IsFeasibleP1N γOAR d := ⟨hEq.le, hBox⟩
    rw [isSolP1N_iff]
    refine ⟨hfeas, fun d' hd' ↦ ?_⟩
    set S : Set (Fin N → ℝ) := {x | p.effectOAR x ≤ γOAR ∧ ∀ i, p.dMin ≤ x i ∧ x i ≤ p.dMax}
    have hK : IsCompact S := isCompact_box_and_le p.dMin p.dMax (p.continuous_effectOAR N) γOAR
    rcases hK.exists_isMaxOn ⟨d, hfeas⟩ (p.continuous_effectT N).continuousOn with
      ⟨dOpt, hdOpt_mem, hdOpt_max⟩
    have hdOpt_sol : p.IsSolP1N γOAR dOpt := ⟨hdOpt_mem, fun x hx ↦ hdOpt_max hx⟩
    have hdOpt_eq := effectOAR_eq_of_isSolP1N hp hN hdOpt_sol
    have hsum_le := hmax dOpt ⟨hdOpt_eq, hdOpt_mem.2⟩
    have hT_opt_le : p.effectT dOpt ≤ p.effectT d := by
      rw [effectT_eq_of_effectOAR_eq hp hdOpt_eq, effectT_eq_of_effectOAR_eq hp hEq]
      nlinarith
    exact le_trans (hdOpt_max hd') hT_opt_le

/-- Equivalence of `(P_1^N)` and `(P_1^{N,-})` when `\gamma_{\mathrm{OAR}} < N \varphi_0(d_{\max})`
and `\omega_\delta < 0`. -/
theorem isSolP1N_iff_isSolP1NMinus (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hN : γOAR < (N : ℝ) * p.φ0 p.dMax) (hω : p.ωδ < 0) (d : Fin N → ℝ) :
    p.IsSolP1N γOAR d ↔ p.IsSolP1NMinus γOAR d := by
  have hc : p.βT * p.ωδ < 0 := mul_neg_of_pos_of_neg hp.βT_pos hω
  constructor
  · intro hd
    have hEq := effectOAR_eq_of_isSolP1N hp hN hd
    rcases (isSolP1N_iff p γOAR d).mp hd with ⟨hfeas, hmax⟩
    rw [isSolP1NMinus_iff]
    refine ⟨⟨hEq, hfeas.2⟩, fun d' hd' ↦ ?_⟩
    have hT := hmax d' ⟨hd'.1.le, hd'.2⟩
    rw [effectT_eq_of_effectOAR_eq hp hEq, effectT_eq_of_effectOAR_eq hp hd'.1] at hT
    nlinarith
  · intro hd
    rcases (isSolP1NMinus_iff p γOAR d).mp hd with ⟨⟨hEq, hBox⟩, hmin⟩
    have hfeas : p.IsFeasibleP1N γOAR d := ⟨hEq.le, hBox⟩
    rw [isSolP1N_iff]
    refine ⟨hfeas, fun d' hd' ↦ ?_⟩
    set S : Set (Fin N → ℝ) := {x | p.effectOAR x ≤ γOAR ∧ ∀ i, p.dMin ≤ x i ∧ x i ≤ p.dMax}
    have hK : IsCompact S := isCompact_box_and_le p.dMin p.dMax (p.continuous_effectOAR N) γOAR
    rcases hK.exists_isMaxOn ⟨d, hfeas⟩ (p.continuous_effectT N).continuousOn with
      ⟨dOpt, hdOpt_mem, hdOpt_max⟩
    have hdOpt_sol : p.IsSolP1N γOAR dOpt := ⟨hdOpt_mem, fun x hx ↦ hdOpt_max hx⟩
    have hdOpt_eq := effectOAR_eq_of_isSolP1N hp hN hdOpt_sol
    have hsum_le := hmin dOpt ⟨hdOpt_eq, hdOpt_mem.2⟩
    have hT_opt_le : p.effectT dOpt ≤ p.effectT d := by
      rw [effectT_eq_of_effectOAR_eq hp hdOpt_eq, effectT_eq_of_effectOAR_eq hp hEq]
      nlinarith
    exact le_trans (hdOpt_max hd') hT_opt_le

/-- Characterization of solutions of `(P_1^N)` when `\omega_\delta = 0` and
`\gamma_{\mathrm{OAR}} < N \varphi_0(d_{\max})`: a vector is optimal if and only if it belongs to
`\mathbb{K}_1^N` (active OAR equality constraint). -/
theorem isSolP1N_iff_mem_feasibleEqP1N_of_ωδ_eq_zero (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hN : γOAR < (N : ℝ) * p.φ0 p.dMax) (hω : p.ωδ = 0) (d : Fin N → ℝ) :
    p.IsSolP1N γOAR d ↔ d ∈ p.FeasibleEqP1N γOAR N := by
  constructor
  · intro hd
    exact ⟨effectOAR_eq_of_isSolP1N hp hN hd, hd.1.2⟩
  · rintro ⟨hEq, hBox⟩
    rw [isSolP1N_iff]
    refine ⟨⟨hEq.le, hBox⟩, fun d' hd' ↦ ?_⟩
    have h1 := effectT_le_of_effectOAR_le hp hd'.1
    have h2 := effectT_eq_of_effectOAR_eq hp hEq
    rw [hω] at h1 h2
    linarith

/-- Unique solution of `(P_1^{N,+})`: uniform dose vector `(\bar d_0, \dots, \bar d_0)`. -/
theorem isSolP1NPlus_iff_eq_const_equalDoseOAR (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hN0 : 0 < N) (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax)
    (d : Fin N → ℝ) :
    p.IsSolP1NPlus γOAR d ↔ d = fun _ ↦ p.equalDoseOAR γOAR N := by
  have hγ_nn : 0 ≤ γOAR :=
    le_trans (mul_nonneg (Nat.cast_nonneg N) (φ0_nonneg hp hp.dMin_nonneg)) hmin
  have hr0_mem := equalDoseOAR_mem_Icc hp hN0 hmin hmax
  have hr0_eq : (N : ℝ) * qfun (p.α0 * p.δ) (p.β0 * p.δ ^ 2) (p.equalDoseOAR γOAR N) = γOAR := by
    have h := effectOAR_const_equalDoseOAR hp hγ_nn hN0.ne'
    rw [effectOAR_const, φ0_def] at h
    exact h
  have hq_eq : ∀ x : Fin N → ℝ,
      p.effectOAR x = ∑ i, qfun (p.α0 * p.δ) (p.β0 * p.δ ^ 2) (x i) := by
    intro x
    rw [effectOAR_eq_sum_φ0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [φ0_def, qfun_def]
  rw [isSolP1NPlus_iff]
  simp_rw [mem_feasibleEqP1N_iff, isBoxFeasible_iff, hq_eq]
  exact quad_sum_max_iff (mul_pos hp.α0_pos hp.δ_pos)
    (mul_pos hp.β0_pos (sq_pos_of_pos hp.δ_pos)) hp.dMin_nonneg hN0 hr0_mem hr0_eq d

/-- Corollary of `isSolP1NPlus_iff_eq_const_equalDoseOAR` using `\lambda_0 < N \le \rho_0`. -/
theorem «isSolP1NPlus_iff_eq_const_equalDoseOAR_of_λ0_lt» (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γOAR : ℝ} {N : ℕ} (hNlam : p.«λ0» γOAR < N) (hNρ : (N : ℝ) ≤ p.ρ0 γOAR) (d : Fin N → ℝ) :
    p.IsSolP1NPlus γOAR d ↔ d = fun _ ↦ p.equalDoseOAR γOAR N := by
  have hN0 : 0 < N := by
    have : (1 : ℝ) < N := lt_of_le_of_lt (p.«one_le_λ0» γOAR) hNlam
    exact_mod_cast (by linarith : (0 : ℝ) < N)
  have hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR := by
    rw [ρ0_def, le_div_iff₀ (φ0_dMin_pos hp hdMin)] at hNρ; exact hNρ
  have hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax :=
    ((div_lt_iff₀ (φ0_dMax_pos hp)).mp (lt_of_le_of_lt (p.«div_le_λ0» γOAR) hNlam)).le
  exact isSolP1NPlus_iff_eq_const_equalDoseOAR hp hN0 hmin hmax d

/-- Dimension reduction for `(P_1^{N+1,-})`: dropping the last coordinate of a solution produces
a solution of `(P_1^{N,-})` with reduced OAR budget `\gamma_{\mathrm{OAR}} - \varphi_0(d_N)`. -/
theorem isSolP1NMinus_init_of_isSolP1NMinus {γOAR : ℝ} {N : ℕ} {d : Fin (N + 1) → ℝ}
    (hd : p.IsSolP1NMinus γOAR d) :
    p.IsSolP1NMinus (γOAR - p.φ0 (d (Fin.last N))) (Fin.init d) := by
  rcases (isSolP1NMinus_iff p γOAR d).mp hd with ⟨⟨hEq, hBox⟩, hmin⟩
  have hsplit_OAR : ∀ x : Fin (N + 1) → ℝ,
      p.effectOAR x = p.effectOAR (Fin.init x) + p.φ0 (x (Fin.last N)) := by
    intro x; rw [effectOAR_eq_sum_φ0, effectOAR_eq_sum_φ0, Fin.sum_univ_castSucc]; rfl
  rw [isSolP1NMinus_iff]
  refine ⟨⟨by linarith [hsplit_OAR d], fun i ↦ hBox i.castSucc⟩, fun d' hd' ↦ ?_⟩
  set x : Fin (N + 1) → ℝ := Fin.snoc d' (d (Fin.last N))
  have hx_init : Fin.init x = d' := by
    funext i; simp [x]
  have hx_last : x (Fin.last N) = d (Fin.last N) := by simp [x]
  have hx_eq : p.effectOAR x = γOAR := by
    rw [hsplit_OAR x, hx_init, hx_last, hd'.1]; ring
  have hx_box : p.IsBoxFeasible x := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · rw [hx_last]; exact hBox (Fin.last N)
    · intro j; simpa [x] using hd'.2 j
  have hle := hmin x ⟨hx_eq, hx_box⟩
  have hsum_d : ∑ i : Fin (N + 1), d i = (∑ i : Fin N, Fin.init d i) + d (Fin.last N) :=
    Fin.sum_univ_castSucc d
  have hsum_x : ∑ i : Fin (N + 1), x i = (∑ i : Fin N, d' i) + d (Fin.last N) := by
    rw [Fin.sum_univ_castSucc, hx_last]
    have : (fun i : Fin N ↦ x i.castSucc) = d' := funext fun i ↦ by simp [x]
    rw [this]
  linarith

/-- Inequality-relaxed optimality for `hypoDoseOAR`: it minimizes `\sum d'_i` over ALL
box-feasible `d'` satisfying `\gamma_{\mathrm{OAR}} \le E_{\mathrm{OAR}}(N, d')`. -/
theorem sum_hypoDoseOAR_le_of_effectOAR_ge (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax)
    {d' : Fin N → ℝ} (hd'Ge : γOAR ≤ p.effectOAR d') (hd'Box : p.IsBoxFeasible d') :
    ∑ i, p.hypoDoseOAR γOAR N i ≤ ∑ i, d' i := by
  have hq_eq : ∀ x : Fin N → ℝ,
      p.effectOAR x = ∑ i, qfun (p.α0 * p.δ) (p.β0 * p.δ ^ 2) (x i) := by
    intro x
    rw [effectOAR_eq_sum_φ0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [φ0_def, qfun_def]
  have hq_pt : ∀ r : ℝ, qfun (p.α0 * p.δ) (p.β0 * p.δ ^ 2) r = p.φ0 r := fun r ↦ by
    rw [φ0_def, qfun_def]
  have hcan_eq : ∑ i, qfun (p.α0 * p.δ) (p.β0 * p.δ ^ 2) (p.hypoDoseOAR γOAR N i) = γOAR := by
    rw [← hq_eq, effectOAR_hypoDoseOAR hp hmin hmax]
  have hcan_box := isBoxFeasible_hypoDoseOAR hp hmin hmax
  refine quad_min_ge_canonical (mul_pos hp.α0_pos hp.δ_pos)
    (mul_pos hp.β0_pos (sq_pos_of_pos hp.δ_pos)) hp.dMin_nonneg hp.dMin_lt_dMax
    (by simpa [hq_pt] using hmin) hcan_eq hcan_box ?_ ?_ d' ⟨by rwa [← hq_eq], hd'Box⟩
  · intro K hK
    have hK' : (K : ℝ) = p.ratioK0 γOAR N := by
      rw [ratioK0_def]; simpa [hq_pt] using hK
    have hmem := ratioK0_mem_Icc hp hmin hmax
    have hKN : K ≤ N := by exact_mod_cast hK'.symm ▸ hmem.2
    rw [p.hypoDoseOAR_eq_twoLevelDose γOAR N hK', sum_twoLevelDose p.dMin p.dMax hKN]
  · intro hnot dStar hdStar_nn hqStar
    have hnot' : ¬ ∃ K : ℕ, (K : ℝ) = p.ratioK0 γOAR N := by
      simpa [ratioK0_def, hq_pt] using hnot
    have hKN : ⌊p.ratioK0 γOAR N⌋₊ < N := floor_ratioK0_lt hp hmin hmax hnot'
    have hStar_eq : dStar = p.dStarOAR γOAR N := by
      have hφ : p.φ0 dStar =
          γOAR - ⌊p.ratioK0 γOAR N⌋₊ * p.φ0 p.dMin -
            (N - ⌊p.ratioK0 γOAR N⌋₊ - 1 : ℕ) * p.φ0 p.dMax := by
        simpa [ratioK0_def, hq_pt] using hqStar
      rw [dStarOAR_def]
      exact quadRootOAR_eq_of_φ0_eq hp hdStar_nn hφ
    rw [p.hypoDoseOAR_eq_threeLevelDose γOAR N hnot',
      sum_threeLevelDose p.dMin (p.dStarOAR γOAR N) p.dMax hKN, ← hStar_eq]
    simp only [ratioK0_def, hq_pt]

/-- Canonical hypofractionated schedule solves `(P_1^{N,-})`. -/
theorem isSolP1NMinus_hypoDoseOAR (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax) :
    p.IsSolP1NMinus γOAR (p.hypoDoseOAR γOAR N) := by
  rw [isSolP1NMinus_iff]
  refine ⟨⟨effectOAR_hypoDoseOAR hp hmin hmax, isBoxFeasible_hypoDoseOAR hp hmin hmax⟩,
    fun d' hd' ↦ sum_hypoDoseOAR_le_of_effectOAR_ge hp hmin hmax hd'.1.ge hd'.2⟩

/-- Explicit integer-`K` branch of the solution to `(P_1^{N,-})`. -/
theorem isSolP1NMinus_twoLevelDose (hp : p.WellPosed) {γOAR : ℝ} {N K : ℕ}
    (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax)
    (hK : (K : ℝ) = p.ratioK0 γOAR N) :
    p.IsSolP1NMinus γOAR (twoLevelDose p.dMin p.dMax N K) := by
  rw [← p.hypoDoseOAR_eq_twoLevelDose γOAR N hK]
  exact isSolP1NMinus_hypoDoseOAR hp hmin hmax

/-- Explicit non-integer branch of the solution to `(P_1^{N,-})`. -/
theorem isSolP1NMinus_threeLevelDose (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax)
    (hnot : ¬ ∃ K : ℕ, (K : ℝ) = p.ratioK0 γOAR N) :
    p.IsSolP1NMinus γOAR
      (threeLevelDose p.dMin (p.dStarOAR γOAR N) p.dMax N ⌊p.ratioK0 γOAR N⌋₊) := by
  rw [← p.hypoDoseOAR_eq_threeLevelDose γOAR N hnot]
  exact isSolP1NMinus_hypoDoseOAR hp hmin hmax

/-- Any solution of `(P_1^{N,-})` also minimizes `\sum d'_i` over the inequality-relaxed feasible
set `{d' \in [d_{\min}, d_{\max}]^N : \gamma_{\mathrm{OAR}} \le E_{\mathrm{OAR}}(N, d')}`. -/
theorem sum_le_of_isSolP1NMinus_of_effectOAR_ge (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    {d : Fin N → ℝ} (hd : p.IsSolP1NMinus γOAR d)
    {d' : Fin N → ℝ} (hd'Ge : γOAR ≤ p.effectOAR d') (hd'Box : p.IsBoxFeasible d') :
    ∑ i, d i ≤ ∑ i, d' i := by
  have hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR := by
    rw [← hd.1.1, effectOAR_eq_sum_φ0]
    have : (N : ℝ) * p.φ0 p.dMin = ∑ _ : Fin N, p.φ0 p.dMin := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [this]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (φ0_le_φ0 hp hp.dMin_nonneg (le_trans hp.dMin_nonneg (hd.1.2 i).1)).mpr (hd.1.2 i).1
  have hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax := by
    rw [← hd.1.1, effectOAR_eq_sum_φ0]
    have : (N : ℝ) * p.φ0 p.dMax = ∑ _ : Fin N, p.φ0 p.dMax := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [this]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (φ0_le_φ0 hp (le_trans hp.dMin_nonneg (hd.1.2 i).1) hp.dMax_pos.le).mpr (hd.1.2 i).2
  have hcan := isSolP1NMinus_hypoDoseOAR hp hmin hmax
  have hle1 : ∑ i, d i ≤ ∑ i, p.hypoDoseOAR γOAR N i := hd.2 _ hcan.1
  have hle2 := sum_hypoDoseOAR_le_of_effectOAR_ge hp hmin hmax hd'Ge hd'Box
  exact le_trans hle1 hle2

end P1N

/-! ### Fixed-`N` results for `(P_2^N)` -/

section P2N

variable {p : LQParams}

/-- When `\gamma_T \le N \varphi_T(d_{\min})`, the constant minimum-dose schedule
`(d_{\min}, \dots, d_{\min})` is the unique solution of `(P_2^N)`. -/
theorem isUniqueSolP2N_const_dMin (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hN : γT ≤ (N : ℝ) * p.φT p.dMin) :
    p.IsUniqueSolP2N γT (fun _ : Fin N ↦ p.dMin) := by
  have hfeas : p.IsFeasibleP2N γT (fun _ : Fin N ↦ p.dMin) := by
    rw [isFeasibleP2N_iff, effectT_const]
    exact ⟨hN, fun _ ↦ ⟨le_rfl, hp.dMin_le_dMax⟩⟩
  have hopt : p.IsSolP2N γT (fun _ : Fin N ↦ p.dMin) := by
    rw [isSolP2N_iff]
    refine ⟨hfeas, fun d' hd' ↦ ?_⟩
    rw [effectOAR_eq_sum_φ0, effectOAR_eq_sum_φ0]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (isFeasibleP2N_iff p γT d').mp hd' |>.2 i
    exact (φ0_le_φ0 hp hp.dMin_nonneg (le_trans hp.dMin_nonneg hi.1)).mpr hi.1
  rw [isUniqueSolP2N_iff]
  refine ⟨hopt, fun d' hd' ↦ funext fun i ↦ ?_⟩
  have hd'_feas := (isSolP2N_iff p γT d').mp hd' |>.1
  have hi := (isFeasibleP2N_iff p γT d').mp hd'_feas |>.2 i
  by_contra hne
  have hlt : p.dMin < d' i := lt_of_le_of_ne hi.1 (Ne.symm hne)
  have hstrict : p.effectOAR (fun _ : Fin N ↦ p.dMin) < p.effectOAR d' := by
    rw [effectOAR_eq_sum_φ0, effectOAR_eq_sum_φ0]
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · have hj := (isFeasibleP2N_iff p γT d').mp hd'_feas |>.2 j
      exact (φ0_le_φ0 hp hp.dMin_nonneg (le_trans hp.dMin_nonneg hj.1)).mpr hj.1
    · exact (φ0_lt_φ0 hp hp.dMin_nonneg (le_trans hp.dMin_nonneg hi.1)).mpr hlt
  have hle := (isSolP2N_iff p γT d').mp hd' |>.2 _ hfeas
  linarith

/-- Corollary of `isUniqueSolP2N_const_dMin` phrased with `\rho_T \le N`. -/
theorem isUniqueSolP2N_const_dMin_of_ρT_le (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    {N : ℕ} (hNρ : p.ρT γT ≤ N) :
    p.IsUniqueSolP2N γT (fun _ : Fin N ↦ p.dMin) := by
  have hdiv : γT / p.φT p.dMin ≤ N := le_trans (p.div_le_ρT γT) hNρ
  have hle : γT ≤ (N : ℝ) * p.φT p.dMin := (div_le_iff₀ (φT_dMin_pos hp hdMin)).mp hdiv
  exact isUniqueSolP2N_const_dMin hp hle

/-- Existence of a solution for `(P_2^N)` whenever `\lambda_T \le N`. -/
theorem exists_isSolP2N (hp : p.WellPosed) {γT : ℝ} {N : ℕ} (hNlam : p.«λT» γT ≤ N) :
    ∃ d : Fin N → ℝ, p.IsSolP2N γT d := by
  have hmax : γT ≤ (N : ℝ) * p.φT p.dMax :=
    (div_le_iff₀ (φT_dMax_pos hp)).mp (le_trans (p.«div_le_λT» γT) hNlam)
  set S : Set (Fin N → ℝ) := {d | γT ≤ p.effectT d ∧ ∀ i, p.dMin ≤ d i ∧ d i ≤ p.dMax}
  have hK : IsCompact S := isCompact_box_and_ge p.dMin p.dMax (p.continuous_effectT N) γT
  have hne : S.Nonempty := ⟨fun _ ↦ p.dMax, by rw [effectT_const]; exact hmax,
    fun _ ↦ ⟨hp.dMin_le_dMax, le_rfl⟩⟩
  rcases hK.exists_isMinOn hne (p.continuous_effectOAR N).continuousOn with ⟨d, hd_mem, hd_min⟩
  exact ⟨d, by rw [isSolP2N_iff]; exact ⟨hd_mem, fun d' hd' ↦ hd_min hd'⟩⟩

/-- Active tumor constraint for `(P_2^N)`: whenever `N \varphi_T(d_{\min}) < \gamma_T`,
every solution `d` of `(P_2^N)` satisfies `E_T(N, d) = \gamma_T`. -/
theorem effectT_eq_of_isSolP2N (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hN : (N : ℝ) * p.φT p.dMin < γT) {d : Fin N → ℝ} (hd : p.IsSolP2N γT d) :
    p.effectT d = γT := by
  classical
  rcases (isSolP2N_iff p γT d).mp hd with ⟨hfeas, hmin⟩
  rcases (isFeasibleP2N_iff p γT d).mp hfeas with ⟨hT, hBox⟩
  by_contra hne
  have hgt : γT < p.effectT d := lt_of_le_of_ne hT (Ne.symm hne)
  have hex : ∃ j : Fin N, p.dMin < d j := by
    by_contra hall
    push Not at hall
    have halleq : ∀ j : Fin N, d j = p.dMin := fun j ↦ le_antisymm (hall j) (hBox j).1
    have heq : p.effectT d = (N : ℝ) * p.φT p.dMin := by
      rw [show d = fun _ ↦ p.dMin from funext halleq, effectT_const]
    linarith
  rcases hex with ⟨j, hj⟩
  set δ := p.effectT d - γT
  have hδ : 0 < δ := sub_pos.mpr hgt
  set M := p.αT + 2 * p.βT * p.dMax
  have hM : 0 < M := by
    have := hp.αT_pos; have := hp.βT_pos; have := hp.dMax_pos
    positivity
  set ε := min ((d j - p.dMin) / 2) (δ / (2 * M))
  have hε : 0 < ε := lt_min (by linarith) (div_pos hδ (by linarith))
  have hε_le1 : ε ≤ d j - p.dMin := by
    have := min_le_left ((d j - p.dMin) / 2) (δ / (2 * M))
    linarith
  have hε_le2 : ε * M ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * M) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hM.le
    have h3 : δ / (2 * M) * M = δ / 2 := by field_simp
    linarith
  set d' : Fin N → ℝ := Function.update d j (d j - ε)
  have hd'Box : p.IsBoxFeasible d' := by
    intro k
    by_cases hk : k = j
    · subst hk
      simp only [d', Function.update_self]
      exact ⟨by linarith, by linarith [(hBox k).2]⟩
    · simp only [d', Function.update_of_ne hk]
      exact hBox k
  have hφT_diff : p.φT (d j) - p.φT (d j - ε) ≤ ε * M := by
    have : p.φT (d j) - p.φT (d j - ε) = ε * (p.αT + p.βT * (2 * d j - ε)) := by
      rw [φT_def, φT_def]; ring
    rw [this]
    have hle : p.αT + p.βT * (2 * d j - ε) ≤ M := by
      have hβ := hp.βT_pos
      dsimp [M]
      nlinarith [(hBox j).2]
    exact mul_le_mul_of_nonneg_left hle hε.le
  have hd'T : γT ≤ p.effectT d' := by
    have hupd : (fun k ↦ p.φT (d' k)) =
        Function.update (fun k ↦ p.φT (d k)) j (p.φT (d j - ε)) := by
      ext k; by_cases hk : k = j <;> simp [d', hk]
    have hsum_T : p.effectT d' = p.effectT d - p.φT (d j) + p.φT (d j - ε) := by
      rw [effectT_eq_sum_φT, hupd, Finset.sum_update_of_mem (Finset.mem_univ j),
        effectT_eq_sum_φT, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Finset.sdiff_singleton_eq_erase]
      ring
    linarith
  have hOAR_lt : p.effectOAR d' < p.effectOAR d := by
    have hupd : (fun k ↦ p.φ0 (d' k)) =
        Function.update (fun k ↦ p.φ0 (d k)) j (p.φ0 (d j - ε)) := by
      ext k; by_cases hk : k = j <;> simp [d', hk]
    have hsum_OAR : p.effectOAR d' = p.effectOAR d - p.φ0 (d j) + p.φ0 (d j - ε) := by
      rw [effectOAR_eq_sum_φ0, hupd, Finset.sum_update_of_mem (Finset.mem_univ j),
        effectOAR_eq_sum_φ0, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Finset.sdiff_singleton_eq_erase]
      ring
    have hφ0_lt : p.φ0 (d j - ε) < p.φ0 (d j) :=
      (φ0_lt_φ0 hp (by linarith [hp.dMin_nonneg]) (le_trans hp.dMin_nonneg (hBox j).1)).mpr
        (by linarith)
    linarith
  have hle_OAR := hmin d' ((isFeasibleP2N_iff p γT d').mpr ⟨hd'T, hd'Box⟩)
  linarith

/-- Corollary of `effectT_eq_of_isSolP2N` phrased with `1 \le N < \rho_T`. -/
theorem effectT_eq_of_isSolP2N_of_lt_ρT (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    {N : ℕ} (hN1 : 1 ≤ N) (hNρ : (N : ℝ) < p.ρT γT) {d : Fin N → ℝ} (hd : p.IsSolP2N γT d) :
    p.effectT d = γT := by
  have hρ_gt : 1 < p.ρT γT := lt_of_le_of_lt (by exact_mod_cast hN1) hNρ
  have hρ_eq : p.ρT γT = γT / p.φT p.dMin := by
    rw [ρT_def] at hρ_gt ⊢
    exact max_eq_right (le_of_lt (lt_max_iff.mp hρ_gt |>.resolve_left (lt_irrefl 1)))
  rw [hρ_eq, lt_div_iff₀ (φT_dMin_pos hp hdMin)] at hNρ
  exact effectT_eq_of_isSolP2N hp hNρ hd

/-- Affine expression for `E_{\mathrm{OAR}}(N, d)` when `E_T(N, d) = \gamma_T`. -/
theorem effectOAR_eq_of_effectT_eq (hp : p.WellPosed) {γT : ℝ} {N : ℕ} {d : Fin N → ℝ}
    (h : p.effectT d = γT) :
    p.effectOAR d = -p.β0 * p.δ ^ 2 * p.ωδ * (∑ i, d i) + p.β0 * p.δ ^ 2 * γT / p.βT := by
  have hβT : p.βT ≠ 0 := hp.βT_pos.ne'
  have hβ0 : p.β0 ≠ 0 := hp.β0_pos.ne'
  have hδ : p.δ ≠ 0 := hp.δ_pos.ne'
  rw [effectOAR_def, ωδ_def]
  rw [effectT_def] at h
  have hsq : ∑ i, (d i) ^ 2 = (γT - p.αT * (∑ i, d i)) / p.βT := by
    rw [eq_div_iff hβT]; linarith
  rw [hsq]
  field_simp
  ring

private lemma effectOAR_ge_of_effectT_ge (hp : p.WellPosed) {γT : ℝ} {N : ℕ} {d : Fin N → ℝ}
    (h : γT ≤ p.effectT d) :
    -p.β0 * p.δ ^ 2 * p.ωδ * (∑ i, d i) + p.β0 * p.δ ^ 2 * γT / p.βT ≤ p.effectOAR d := by
  have h1 := effectOAR_eq_of_effectT_eq hp (γT := p.effectT d) rfl
  have hpos : 0 < p.β0 * p.δ ^ 2 / p.βT := by
    have := hp.β0_pos; have := hp.δ_pos; have := hp.βT_pos; positivity
  have hle : (p.β0 * p.δ ^ 2 / p.βT) * γT ≤ (p.β0 * p.δ ^ 2 / p.βT) * p.effectT d :=
    mul_le_mul_of_nonneg_left h hpos.le
  linarith [h1, show p.β0 * p.δ ^ 2 * γT / p.βT = (p.β0 * p.δ ^ 2 / p.βT) * γT by ring,
    show p.β0 * p.δ ^ 2 * p.effectT d / p.βT = (p.β0 * p.δ ^ 2 / p.βT) * p.effectT d by ring]

/-- Equivalence of `(P_2^N)` and `(P_2^{N,+})` when `N \varphi_T(d_{\min}) < \gamma_T`
and `\omega_\delta > 0`. -/
theorem isSolP2N_iff_isSolP2NPlus (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hN : (N : ℝ) * p.φT p.dMin < γT) (hω : 0 < p.ωδ) (d : Fin N → ℝ) :
    p.IsSolP2N γT d ↔ p.IsSolP2NPlus γT d := by
  have hc : 0 < p.β0 * p.δ ^ 2 * p.ωδ := by
    have := hp.β0_pos; have := hp.δ_pos; positivity
  constructor
  · intro hd
    have hEq := effectT_eq_of_isSolP2N hp hN hd
    rcases (isSolP2N_iff p γT d).mp hd with ⟨hfeas, hmin⟩
    rw [isSolP2NPlus_iff]
    refine ⟨⟨hEq, hfeas.2⟩, fun d' hd' ↦ ?_⟩
    have hOAR := hmin d' ⟨hd'.1.ge, hd'.2⟩
    rw [effectOAR_eq_of_effectT_eq hp hEq, effectOAR_eq_of_effectT_eq hp hd'.1] at hOAR
    nlinarith
  · intro hd
    rcases (isSolP2NPlus_iff p γT d).mp hd with ⟨⟨hEq, hBox⟩, hmax⟩
    have hfeas : p.IsFeasibleP2N γT d := ⟨hEq.ge, hBox⟩
    rw [isSolP2N_iff]
    refine ⟨hfeas, fun d' hd' ↦ ?_⟩
    set S : Set (Fin N → ℝ) := {x | γT ≤ p.effectT x ∧ ∀ i, p.dMin ≤ x i ∧ x i ≤ p.dMax}
    have hK : IsCompact S := isCompact_box_and_ge p.dMin p.dMax (p.continuous_effectT N) γT
    rcases hK.exists_isMinOn ⟨d, hfeas⟩ (p.continuous_effectOAR N).continuousOn with
      ⟨dOpt, hdOpt_mem, hdOpt_min⟩
    have hdOpt_sol : p.IsSolP2N γT dOpt := ⟨hdOpt_mem, fun x hx ↦ hdOpt_min hx⟩
    have hdOpt_eq := effectT_eq_of_isSolP2N hp hN hdOpt_sol
    have hsum_le := hmax dOpt ⟨hdOpt_eq, hdOpt_mem.2⟩
    have hOAR_le : p.effectOAR d ≤ p.effectOAR dOpt := by
      rw [effectOAR_eq_of_effectT_eq hp hEq, effectOAR_eq_of_effectT_eq hp hdOpt_eq]
      nlinarith
    exact le_trans hOAR_le (hdOpt_min hd')

/-- Equivalence of `(P_2^N)` and `(P_2^{N,-})` when `N \varphi_T(d_{\min}) < \gamma_T`
and `\omega_\delta < 0`. -/
theorem isSolP2N_iff_isSolP2NMinus (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hN : (N : ℝ) * p.φT p.dMin < γT) (hω : p.ωδ < 0) (d : Fin N → ℝ) :
    p.IsSolP2N γT d ↔ p.IsSolP2NMinus γT d := by
  have hc : p.β0 * p.δ ^ 2 * p.ωδ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hp.β0_pos (sq_pos_of_pos hp.δ_pos)) hω
  constructor
  · intro hd
    have hEq := effectT_eq_of_isSolP2N hp hN hd
    rcases (isSolP2N_iff p γT d).mp hd with ⟨hfeas, hmin⟩
    rw [isSolP2NMinus_iff]
    refine ⟨⟨hEq, hfeas.2⟩, fun d' hd' ↦ ?_⟩
    have hOAR := hmin d' ⟨hd'.1.ge, hd'.2⟩
    rw [effectOAR_eq_of_effectT_eq hp hEq, effectOAR_eq_of_effectT_eq hp hd'.1] at hOAR
    nlinarith
  · intro hd
    rcases (isSolP2NMinus_iff p γT d).mp hd with ⟨⟨hEq, hBox⟩, hmin⟩
    have hfeas : p.IsFeasibleP2N γT d := ⟨hEq.ge, hBox⟩
    rw [isSolP2N_iff]
    refine ⟨hfeas, fun d' hd' ↦ ?_⟩
    set S : Set (Fin N → ℝ) := {x | γT ≤ p.effectT x ∧ ∀ i, p.dMin ≤ x i ∧ x i ≤ p.dMax}
    have hK : IsCompact S := isCompact_box_and_ge p.dMin p.dMax (p.continuous_effectT N) γT
    rcases hK.exists_isMinOn ⟨d, hfeas⟩ (p.continuous_effectOAR N).continuousOn with
      ⟨dOpt, hdOpt_mem, hdOpt_min⟩
    have hdOpt_sol : p.IsSolP2N γT dOpt := ⟨hdOpt_mem, fun x hx ↦ hdOpt_min hx⟩
    have hdOpt_eq := effectT_eq_of_isSolP2N hp hN hdOpt_sol
    have hsum_le := hmin dOpt ⟨hdOpt_eq, hdOpt_mem.2⟩
    have hOAR_le : p.effectOAR d ≤ p.effectOAR dOpt := by
      rw [effectOAR_eq_of_effectT_eq hp hEq, effectOAR_eq_of_effectT_eq hp hdOpt_eq]
      nlinarith
    exact le_trans hOAR_le (hdOpt_min hd')

/-- Characterization of solutions of `(P_2^N)` when `\omega_\delta = 0` and
`N \varphi_T(d_{\min}) < \gamma_T`: a vector is optimal if and only if it belongs to
`\mathbb{K}_2^N` (active tumor equality constraint). -/
theorem isSolP2N_iff_mem_feasibleEqP2N_of_ωδ_eq_zero (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hN : (N : ℝ) * p.φT p.dMin < γT) (hω : p.ωδ = 0) (d : Fin N → ℝ) :
    p.IsSolP2N γT d ↔ d ∈ p.FeasibleEqP2N γT N := by
  constructor
  · intro hd
    exact ⟨effectT_eq_of_isSolP2N hp hN hd, hd.1.2⟩
  · rintro ⟨hEq, hBox⟩
    rw [isSolP2N_iff]
    refine ⟨⟨hEq.ge, hBox⟩, fun d' hd' ↦ ?_⟩
    have h1 := effectOAR_ge_of_effectT_ge hp hd'.1
    have h2 := effectOAR_eq_of_effectT_eq hp hEq
    rw [hω] at h1 h2
    linarith

/-- Unique solution of `(P_2^{N,+})`: uniform dose vector `(\bar d_1, \dots, \bar d_1)`. -/
theorem isSolP2NPlus_iff_eq_const_equalDoseT (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hN0 : 0 < N) (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax)
    (d : Fin N → ℝ) :
    p.IsSolP2NPlus γT d ↔ d = fun _ ↦ p.equalDoseT γT N := by
  have hγ_nn : 0 ≤ γT :=
    le_trans (mul_nonneg (Nat.cast_nonneg N) (φT_nonneg hp hp.dMin_nonneg)) hmin
  have hr0_mem := equalDoseT_mem_Icc hp hN0 hmin hmax
  have hr0_eq : (N : ℝ) * qfun p.αT p.βT (p.equalDoseT γT N) = γT := by
    have h := effectT_const_equalDoseT hp hγ_nn hN0.ne'
    rw [effectT_const, φT_def] at h
    exact h
  have hq_eq : ∀ x : Fin N → ℝ, p.effectT x = ∑ i, qfun p.αT p.βT (x i) := by
    intro x
    rw [effectT_eq_sum_φT]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [φT_def, qfun_def]
  rw [isSolP2NPlus_iff]
  simp_rw [mem_feasibleEqP2N_iff, isBoxFeasible_iff, hq_eq]
  exact quad_sum_max_iff hp.αT_pos hp.βT_pos hp.dMin_nonneg hN0 hr0_mem hr0_eq d

/-- Inequality-relaxed optimality for `hypoDoseT`: it minimizes `\sum d'_i` over ALL
box-feasible `d'` satisfying `\gamma_T \le E_T(N, d')`. -/
theorem sum_hypoDoseT_le_of_effectT_ge (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax)
    {d' : Fin N → ℝ} (hd'Ge : γT ≤ p.effectT d') (hd'Box : p.IsBoxFeasible d') :
    ∑ i, p.hypoDoseT γT N i ≤ ∑ i, d' i := by
  have hq_eq : ∀ x : Fin N → ℝ, p.effectT x = ∑ i, qfun p.αT p.βT (x i) := by
    intro x
    rw [effectT_eq_sum_φT]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [φT_def, qfun_def]
  have hq_pt : ∀ r : ℝ, qfun p.αT p.βT r = p.φT r := fun r ↦ by
    rw [φT_def, qfun_def]
  have hcan_eq : ∑ i, qfun p.αT p.βT (p.hypoDoseT γT N i) = γT := by
    rw [← hq_eq, effectT_hypoDoseT hp hmin hmax]
  have hcan_box := isBoxFeasible_hypoDoseT hp hmin hmax
  refine quad_min_ge_canonical hp.αT_pos hp.βT_pos hp.dMin_nonneg hp.dMin_lt_dMax
    (by simpa [hq_pt] using hmin) hcan_eq hcan_box ?_ ?_ d' ⟨by rwa [← hq_eq], hd'Box⟩
  · intro K hK
    have hK' : (K : ℝ) = p.ratioKT γT N := by
      rw [ratioKT_def]; simpa [hq_pt] using hK
    have hmem := ratioKT_mem_Icc hp hmin hmax
    have hKN : K ≤ N := by exact_mod_cast hK'.symm ▸ hmem.2
    rw [p.hypoDoseT_eq_twoLevelDose γT N hK', sum_twoLevelDose p.dMin p.dMax hKN]
  · intro hnot dStar hdStar_nn hqStar
    have hnot' : ¬ ∃ K : ℕ, (K : ℝ) = p.ratioKT γT N := by
      simpa [ratioKT_def, hq_pt] using hnot
    have hKN : ⌊p.ratioKT γT N⌋₊ < N := floor_ratioKT_lt hp hmin hmax hnot'
    have hStar_eq : dStar = p.dStarT γT N := by
      have hφ : p.φT dStar =
          γT - ⌊p.ratioKT γT N⌋₊ * p.φT p.dMin -
            (N - ⌊p.ratioKT γT N⌋₊ - 1 : ℕ) * p.φT p.dMax := by
        simpa [ratioKT_def, hq_pt] using hqStar
      rw [dStarT_def]
      exact quadRootT_eq_of_φT_eq hp hdStar_nn hφ
    rw [p.hypoDoseT_eq_threeLevelDose γT N hnot',
      sum_threeLevelDose p.dMin (p.dStarT γT N) p.dMax hKN, ← hStar_eq]
    simp only [ratioKT_def, hq_pt]

/-- Canonical hypofractionated schedule solves `(P_2^{N,-})`. -/
theorem isSolP2NMinus_hypoDoseT (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax) :
    p.IsSolP2NMinus γT (p.hypoDoseT γT N) := by
  rw [isSolP2NMinus_iff]
  refine ⟨⟨effectT_hypoDoseT hp hmin hmax, isBoxFeasible_hypoDoseT hp hmin hmax⟩,
    fun d' hd' ↦ sum_hypoDoseT_le_of_effectT_ge hp hmin hmax hd'.1.ge hd'.2⟩

/-- Explicit integer-`K` branch of the solution to `(P_2^{N,-})`. -/
theorem isSolP2NMinus_twoLevelDose (hp : p.WellPosed) {γT : ℝ} {N K : ℕ}
    (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax)
    (hK : (K : ℝ) = p.ratioKT γT N) :
    p.IsSolP2NMinus γT (twoLevelDose p.dMin p.dMax N K) := by
  rw [← p.hypoDoseT_eq_twoLevelDose γT N hK]
  exact isSolP2NMinus_hypoDoseT hp hmin hmax

/-- Explicit non-integer branch of the solution to `(P_2^{N,-})`. -/
theorem isSolP2NMinus_threeLevelDose (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax)
    (hnot : ¬ ∃ K : ℕ, (K : ℝ) = p.ratioKT γT N) :
    p.IsSolP2NMinus γT
      (threeLevelDose p.dMin (p.dStarT γT N) p.dMax N ⌊p.ratioKT γT N⌋₊) := by
  rw [← p.hypoDoseT_eq_threeLevelDose γT N hnot]
  exact isSolP2NMinus_hypoDoseT hp hmin hmax

/-- Any solution of `(P_2^{N,-})` also minimizes `\sum d'_i` over the inequality-relaxed feasible
set `{d' \in [d_{\min}, d_{\max}]^N : \gamma_T \le E_T(N, d')}`. -/
theorem sum_le_of_isSolP2NMinus_of_effectT_ge (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    {d : Fin N → ℝ} (hd : p.IsSolP2NMinus γT d)
    {d' : Fin N → ℝ} (hd'Ge : γT ≤ p.effectT d') (hd'Box : p.IsBoxFeasible d') :
    ∑ i, d i ≤ ∑ i, d' i := by
  have hmin : (N : ℝ) * p.φT p.dMin ≤ γT := by
    rw [← hd.1.1, effectT_eq_sum_φT]
    have : (N : ℝ) * p.φT p.dMin = ∑ _ : Fin N, p.φT p.dMin := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [this]
    exact Finset.sum_le_sum fun i _ ↦
      (φT_le_φT hp hp.dMin_nonneg (le_trans hp.dMin_nonneg (hd.1.2 i).1)).mpr (hd.1.2 i).1
  have hmax : γT ≤ (N : ℝ) * p.φT p.dMax := by
    rw [← hd.1.1, effectT_eq_sum_φT]
    have : (N : ℝ) * p.φT p.dMax = ∑ _ : Fin N, p.φT p.dMax := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [this]
    exact Finset.sum_le_sum fun i _ ↦
      (φT_le_φT hp (le_trans hp.dMin_nonneg (hd.1.2 i).1) hp.dMax_pos.le).mpr (hd.1.2 i).2
  have hcan := isSolP2NMinus_hypoDoseT hp hmin hmax
  exact le_trans (hd.2 _ hcan.1) (sum_hypoDoseT_le_of_effectT_ge hp hmin hmax hd'Ge hd'Box)

end P2N

end LQParams

end Papers.arxiv_2102_08237
