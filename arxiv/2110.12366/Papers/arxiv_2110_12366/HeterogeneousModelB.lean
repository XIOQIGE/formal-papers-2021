module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2110_12366.HeterogeneousModelCLocking

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2110_12366.ContinuousFlowProperties
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Heterogeneous Discrete Lohe Matrix Model B: Invariant Sets and Orbital Stability

Formalizes Sections 6.1.1–6.1.2 of the paper for Discrete Lohe Matrix Model B (`dlmBStep` /
`dlmBFlow`): Proposition 6.2 on positively invariant balls and finite-time
entry, Theorem 6.4 on exponential orbital stability and asymptotic convergence
of the right-quotient `U_i(n)ᴴ \tilde{U}_i(n)` (together with a 0-`sorry` standard-Lean-axioms
disproof of the literal printed left-quotient `U_i(n) \tilde{U}_i(n)ᴴ` for `d = 2, N = 2`), and
Remark 6.5 (the numerical coupling remark at `\beta = 0.1`), all proved under standard Lean axioms.

## Main declarations

- Proposition 6.2: `ensembleDiam_dlmBStep_le`,
  `dlmBFlow_mem_closedEnsembleBall_of_ge_alpha1`, `dlmBFlow_mem_closedEnsembleBall_alpha1`,
  `dlmBFlow_mem_ensembleBall_alpha2`, `dlmBFlow_eventually_mem_ensembleBall`.
- Theorem 6.4 and Remark 6.5: `unitary_tendsto_limit_of_geometric`,
  `dlmBFlow_relPosDist_le`, `dlmBFlow_exists_conjTranspose_mul_limit`,
  `dlmBFlow_exists_mul_conjTranspose_limit_one`, `dlmBFlow_literal_leftQuotient_false`,
  `remark_beta_one_tenth_threshold`.

## Source correspondence

Corresponds to Sections 6.1.1–6.1.2 of `main.tex`
(`arXiv:2110.12366v3`):
- Proposition 6.2 (`\label{P6.1}`, lines 1168–1211).
- Theorem 6.4 (`\label{T6.1}`, lines 1335–1374) and Remark 6.5 (lines 1376–1380).

## Formalization notes

- Theorem 6.4(ii) (`\label{T6.1}`, `main.tex:1343–1344`, proof `1360–1373`): the printed
  left-quotient `U_i(n) \tilde{U}_i(n)ᴴ` is false for `d \ge 2` (disproved in
  `dlmBFlow_literal_leftQuotient_false`); the sharp right-quotient `U_i(n)ᴴ \tilde{U}_i(n)`
  converges to a common unitary matrix `L^\infty \in \mathbf{U}(d)`
  (`dlmBFlow_exists_conjTranspose_mul_limit`), and for `d = 1` both quotients converge
  (`dlmBFlow_exists_mul_conjTranspose_limit_one`). See `Papers/arxiv_2110_12366/README.md`.
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Set Topology
open scoped Matrix ComplexOrder

/-! ### Section 6.1.1: Positively Invariant Set (Proposition 6.2) -/

section Proposition61

variable {N d : ℕ}

/-- One-step diameter estimate (`main.tex:1206`) for Discrete Lohe Matrix Model B:
`D(U(n+1)) \le D(U(n)) - (\beta / 2) (\Lambda(\beta) D(U(n)) - D(U(n))^3 - 2 D(H) / \kappa)`. -/
theorem ensembleDiam_dlmBStep_le {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ensembleDiam (dlmBStep H κ h U) ≤
      ensembleDiam U -
        (κ * h / 2) *
          (lambdaFn (κ * h) * ensembleDiam U - ensembleDiam U ^ 3 - 2 * ensembleDiam H / κ) := by
  cases N with
  | zero =>
    simp [ensembleDiam_def]
  | succ m =>
    have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    have hβ₀ : 0 ≤ κ * h := mul_nonneg hκ.le hh.le
    have hβΛ : (κ * h) * lambdaFn (κ * h) < 1 := mul_lambdaFn_lt_one hβ₀
    have hβΛ2 : (κ * h) / 2 * lambdaFn (κ * h) < 1 := half_mul_lambdaFn_lt_one hβ₀
    have hDU : 0 ≤ ensembleDiam U := ensembleDiam_nonneg U
    have hfac_nonneg : 0 ≤ 1 - (κ * h) * (lambdaFn (κ * h) - ensembleDiam U ^ 2) := by
      have : 0 ≤ (κ * h) * ensembleDiam U ^ 2 := mul_nonneg hβ₀ (sq_nonneg _)
      linarith
    have hlin_nonneg : 0 ≤ 1 - (κ * h / 2) * (lambdaFn (κ * h) - ensembleDiam U ^ 2) := by
      have : 0 ≤ (κ * h / 2) * ensembleDiam U ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      linarith
    rw [ensembleDiam_le_iff]
    intro i j
    have hVi : homogDlmStep (κ * h) U i ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      homogDlmStep_mem_unitaryGroup hU i
    have hEj : NormedSpace.exp (-(Complex.I * (h : ℂ)) • H j) ∈
        Matrix.unitaryGroup (Fin d) ℂ := exp_neg_I_smul_mem_unitaryGroup (hH j) h
    have hstep_eq : ∀ k, dlmBStep H κ h U k =
        NormedSpace.exp (-(Complex.I * (h : ℂ)) • H k) * homogDlmStep (κ * h) U k := fun k ↦ by
      rw [dlmBStep_def, homogDlmStep_def, Matrix.mul_assoc]
    rw [hstep_eq i, hstep_eq j]
    have htri : frobNorm (NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i) *
          homogDlmStep (κ * h) U i -
          NormedSpace.exp (-(Complex.I * (h : ℂ)) • H j) * homogDlmStep (κ * h) U j) ≤
        frobNorm (NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i) -
          NormedSpace.exp (-(Complex.I * (h : ℂ)) • H j)) +
        frobNorm (homogDlmStep (κ * h) U i - homogDlmStep (κ * h) U j) :=
      frobNorm_mul_sub_mul_le (opNorm_unitary_le_one hVi) (opNorm_unitary_le_one hEj)
    have hE_le : frobNorm (NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i) -
        NormedSpace.exp (-(Complex.I * (h : ℂ)) • H j)) ≤ h * ensembleDiam H := by
      have h1 := frobNorm_exp_neg_I_smul_sub_le (hH i) (hH j) h
      rw [abs_of_pos hh] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (frobNorm_sub_le_ensembleDiam H i j) hh.le)
    have hV_sq : frobNorm (homogDlmStep (κ * h) U i - homogDlmStep (κ * h) U j) ^ 2 ≤
        ((1 - (κ * h / 2) * (lambdaFn (κ * h) - ensembleDiam U ^ 2)) * ensembleDiam U) ^ 2 := by
      have h1 := frobNorm_homogDlmStep_sub_sq_le hU hβ₀ i j
      have h2 : frobNorm (U i - U j) ^ 2 ≤ ensembleDiam U ^ 2 :=
        (sq_le_sq₀ (frobNorm_nonneg _) hDU).mpr (frobNorm_sub_le_ensembleDiam U i j)
      have h3 : (1 - (κ * h) * (lambdaFn (κ * h) - ensembleDiam U ^ 2)) *
            frobNorm (U i - U j) ^ 2 ≤
          (1 - (κ * h) * (lambdaFn (κ * h) - ensembleDiam U ^ 2)) * ensembleDiam U ^ 2 :=
        mul_le_mul_of_nonneg_left h2 hfac_nonneg
      have h4 : 1 - (κ * h) * (lambdaFn (κ * h) - ensembleDiam U ^ 2) ≤
          (1 - (κ * h / 2) * (lambdaFn (κ * h) - ensembleDiam U ^ 2)) ^ 2 := by
        nlinarith [sq_nonneg ((κ * h / 2) * (lambdaFn (κ * h) - ensembleDiam U ^ 2))]
      calc frobNorm (homogDlmStep (κ * h) U i - homogDlmStep (κ * h) U j) ^ 2
          ≤ (1 - (κ * h) * (lambdaFn (κ * h) - ensembleDiam U ^ 2)) * ensembleDiam U ^ 2 :=
            h1.trans h3
        _ ≤ (1 - (κ * h / 2) * (lambdaFn (κ * h) - ensembleDiam U ^ 2)) ^ 2 *
              ensembleDiam U ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
        _ = ((1 - (κ * h / 2) * (lambdaFn (κ * h) - ensembleDiam U ^ 2)) *
              ensembleDiam U) ^ 2 := by ring
    have hV_le : frobNorm (homogDlmStep (κ * h) U i - homogDlmStep (κ * h) U j) ≤
        (1 - (κ * h / 2) * (lambdaFn (κ * h) - ensembleDiam U ^ 2)) * ensembleDiam U :=
      (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg hlin_nonneg hDU)).mp hV_sq
    have halg : (1 - (κ * h / 2) * (lambdaFn (κ * h) - ensembleDiam U ^ 2)) * ensembleDiam U +
        h * ensembleDiam H =
        ensembleDiam U -
          (κ * h / 2) *
            (lambdaFn (κ * h) * ensembleDiam U - ensembleDiam U ^ 3 - 2 * ensembleDiam H / κ) := by
      field_simp [hκ.ne']; ring
    linarith

private theorem cubic_eval_eq_prod {Λ c x : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) :
    Λ * x - x ^ 3 - c =
      (x - cubicAlpha1 Λ c) * (cubicAlpha2 Λ c - x) * (x - cubicAlpha3 Λ c) := by
  have hv := cubic_vieta_factorization hΛ hc₀ hc x
  linarith

private theorem cubic_step_le_alpha1 {β Λ c x : ℝ} (hβ₀ : 0 ≤ β) (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) (hβΛ : β / 2 * Λ < 1)
    (hx₁ : x ≤ cubicAlpha1 Λ c) :
    x - (β / 2) * (Λ * x - x ^ 3 - c) ≤ cubicAlpha1 Λ c := by
  rw [cubic_eval_eq_prod hΛ hc₀ hc]
  have hα₃ : cubicAlpha3 Λ c < 0 := cubicAlpha3_neg hΛ hc₀ hc
  have hα₁₂ : cubicAlpha1 Λ c < cubicAlpha2 Λ c := cubicAlpha1_lt_cubicAlpha2 hΛ hc₀ hc
  have hdiff1 : 0 ≤ cubicAlpha1 Λ c - x := sub_nonneg.2 hx₁
  have hprod_le : (x - cubicAlpha3 Λ c) * (cubicAlpha2 Λ c - x) ≤ Λ := by
    have hamgm : (x - cubicAlpha3 Λ c) * (cubicAlpha2 Λ c - x) ≤
        ((cubicAlpha2 Λ c - cubicAlpha3 Λ c) / 2) ^ 2 := by
      nlinarith [sq_nonneg ((x - cubicAlpha3 Λ c) - (cubicAlpha2 Λ c - x))]
    exact hamgm.trans (cubicAlpha2_sub_cubicAlpha3_half_sq_le hΛ hc₀ hc)
  have hfac_le : (β / 2) * ((x - cubicAlpha3 Λ c) * (cubicAlpha2 Λ c - x)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans hβΛ.le
  have hrew : x - (β / 2) * ((x - cubicAlpha1 Λ c) * (cubicAlpha2 Λ c - x) *
      (x - cubicAlpha3 Λ c)) =
      x + (β / 2) * ((x - cubicAlpha3 Λ c) * (cubicAlpha2 Λ c - x)) *
        (cubicAlpha1 Λ c - x) := by ring
  rw [hrew]
  nlinarith

private lemma prop61_cubic_params {N d : ℕ} (H : Fin N → Matrix (Fin d) (Fin d) ℂ)
    {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hβ : κ * h < betaZero)
    (hDH : ensembleDiam H / κ < (lambdaFn (κ * h) / 3) ^ ((3 : ℝ) / 2)) :
    0 ≤ κ * h ∧ 0 < lambdaFn (κ * h) ∧ 0 ≤ 2 * ensembleDiam H / κ ∧
      2 * ensembleDiam H / κ < 2 * (lambdaFn (κ * h) / 3) ^ ((3 : ℝ) / 2) := by
  have hβ₀ : 0 ≤ κ * h := mul_nonneg hκ.le hh.le
  refine ⟨hβ₀, (lambdaFn_pos_iff hβ₀).2 hβ,
    div_nonneg (mul_nonneg zero_le_two (ensembleDiam_nonneg H)) hκ.le, ?_⟩
  have : 2 * ensembleDiam H / κ = 2 * (ensembleDiam H / κ) := by ring
  linarith

/-- Positive invariance of `closedEnsembleBall α` for any `\alpha \in [\alpha_1, \alpha_2]`
under Discrete Lohe Matrix Model B (Proposition 6.2). -/
theorem dlmBFlow_mem_closedEnsembleBall_of_ge_alpha1
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    {κ h α : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hβ : κ * h < betaZero)
    (hDH : ensembleDiam H / κ < (lambdaFn (κ * h) / 3) ^ ((3 : ℝ) / 2))
    (hα₁ : cubicAlpha1 (lambdaFn (κ * h)) (2 * ensembleDiam H / κ) ≤ α)
    (hα₂ : α ≤ cubicAlpha2 (lambdaFn (κ * h)) (2 * ensembleDiam H / κ))
    {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : U₀ ∈ closedEnsembleBall α) (n : ℕ) :
    dlmBFlow H κ h U₀ n ∈ closedEnsembleBall α := by
  obtain ⟨hβ₀, hΛ, hc₀, hc⟩ := prop61_cubic_params H hκ hh hβ hDH
  have hβΛ2 : κ * h / 2 * lambdaFn (κ * h) < 1 := half_mul_lambdaFn_lt_one hβ₀
  induction n with
  | zero => simpa using hinit
  | succ m ih =>
    rw [mem_closedEnsembleBall_iff] at ih ⊢
    rw [dlmBFlow_succ]
    have hstep := ensembleDiam_dlmBStep_le hH hκ hh
      (dlmBFlow_mem_unitaryGroup hH hU₀ (κ := κ) (h := h) m)
    set x := ensembleDiam (dlmBFlow H κ h U₀ m)
    rcases le_or_gt x (cubicAlpha1 (lambdaFn (κ * h)) (2 * ensembleDiam H / κ)) with hx₁ | hx₁
    · exact hstep.trans
        ((cubic_step_le_alpha1 hβ₀ hΛ hc₀ hc hβΛ2 hx₁).trans hα₁)
    · have hα₃ : cubicAlpha3 (lambdaFn (κ * h)) (2 * ensembleDiam H / κ) < 0 :=
        cubicAlpha3_neg hΛ hc₀ hc
      have heval : 0 ≤ lambdaFn (κ * h) * x - x ^ 3 - 2 * ensembleDiam H / κ := by
        rw [cubic_eval_eq_prod hΛ hc₀ hc]
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (by linarith [ensembleDiam_nonneg (dlmBFlow H κ h U₀ m)])
      nlinarith

/-- **Proposition 6.2(iii)** (`\label{P6.1}`, `main.tex:1177`): if `\mathcal{U}^0 \in
\overline{\mathcal{B}(\alpha_1)}`, then `\mathcal{U}(n) \in \overline{\mathcal{B}(\alpha_1)}`
for all `n \ge 0`. -/
theorem dlmBFlow_mem_closedEnsembleBall_alpha1
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hβ : κ * h < betaZero)
    (hDH : ensembleDiam H / κ < (lambdaFn (κ * h) / 3) ^ ((3 : ℝ) / 2))
    {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : U₀ ∈ closedEnsembleBall (cubicAlpha1 (lambdaFn (κ * h)) (2 * ensembleDiam H / κ)))
    (n : ℕ) :
    dlmBFlow H κ h U₀ n ∈
      closedEnsembleBall (cubicAlpha1 (lambdaFn (κ * h)) (2 * ensembleDiam H / κ)) := by
  obtain ⟨_, hΛ, hc₀, hc⟩ := prop61_cubic_params H hκ hh hβ hDH
  exact dlmBFlow_mem_closedEnsembleBall_of_ge_alpha1 hH hκ hh hβ hDH le_rfl
    (cubicAlpha1_lt_cubicAlpha2 hΛ hc₀ hc).le hU₀ hinit n

/-- **Proposition 6.2(i)** (`\label{P6.1}`, `main.tex:1173`): if `\mathcal{U}^0 \in
\mathcal{B}(\alpha_2)`, then `\mathcal{U}(n) \in \mathcal{B}(\alpha_2)` for all `n \ge 0`. -/
theorem dlmBFlow_mem_ensembleBall_alpha2
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hβ : κ * h < betaZero)
    (hDH : ensembleDiam H / κ < (lambdaFn (κ * h) / 3) ^ ((3 : ℝ) / 2))
    {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : U₀ ∈ ensembleBall (cubicAlpha2 (lambdaFn (κ * h)) (2 * ensembleDiam H / κ)))
    (n : ℕ) :
    dlmBFlow H κ h U₀ n ∈
      ensembleBall (cubicAlpha2 (lambdaFn (κ * h)) (2 * ensembleDiam H / κ)) := by
  obtain ⟨_, hΛ, hc₀, hc⟩ := prop61_cubic_params H hκ hh hβ hDH
  rw [mem_ensembleBall_iff] at hinit ⊢
  let α : ℝ := max (cubicAlpha1 (lambdaFn (κ * h)) (2 * ensembleDiam H / κ)) (ensembleDiam U₀)
  have hα_lt : α < cubicAlpha2 (lambdaFn (κ * h)) (2 * ensembleDiam H / κ) :=
    max_lt (cubicAlpha1_lt_cubicAlpha2 hΛ hc₀ hc) hinit
  have hmem := dlmBFlow_mem_closedEnsembleBall_of_ge_alpha1 hH hκ hh hβ hDH (le_max_left _ _)
    hα_lt.le hU₀ (mem_closedEnsembleBall_iff.2 (le_max_right _ _)) n
  exact (mem_closedEnsembleBall_iff.1 hmem).trans_lt hα_lt

/-- **Proposition 6.2(ii)** (`\label{P6.1}`, `main.tex:1175`): if `\mathcal{U}^0 \in
\mathcal{B}(\alpha_2)`, then for every `\alpha \in (\alpha_1, \alpha_2)` there exists `n_\alpha`
such that `\mathcal{U}(n) \in \mathcal{B}(\alpha)` for all `n \ge n_\alpha`. -/
theorem dlmBFlow_eventually_mem_ensembleBall
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hβ : κ * h < betaZero)
    (hDH : ensembleDiam H / κ < (lambdaFn (κ * h) / 3) ^ ((3 : ℝ) / 2))
    {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : U₀ ∈ ensembleBall (cubicAlpha2 (lambdaFn (κ * h)) (2 * ensembleDiam H / κ)))
    {α : ℝ} (hα₁ : cubicAlpha1 (lambdaFn (κ * h)) (2 * ensembleDiam H / κ) < α)
    (hα₂ : α < cubicAlpha2 (lambdaFn (κ * h)) (2 * ensembleDiam H / κ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, dlmBFlow H κ h U₀ n ∈ ensembleBall α := by
  have hβ₀ : 0 < κ * h := mul_pos hκ hh
  obtain ⟨_, hΛ, hc₀, hc⟩ := prop61_cubic_params H hκ hh hβ hDH
  set Λ := lambdaFn (κ * h)
  set c := 2 * ensembleDiam H / κ
  let α' : ℝ := (cubicAlpha1 Λ c + α) / 2
  have hα'₁ : cubicAlpha1 Λ c < α' := by dsimp only [α']; linarith
  have hα'_lt : α' < α := by dsimp only [α']; linarith
  have hα'₂ : α' < cubicAlpha2 Λ c := hα'_lt.trans hα₂
  rcases le_or_gt (ensembleDiam U₀) α' with hD₀ | hD₀
  · refine ⟨0, fun n _ ↦ mem_ensembleBall_iff.2 ?_⟩
    have hmem := dlmBFlow_mem_closedEnsembleBall_of_ge_alpha1 hH hκ hh hβ hDH hα'₁.le hα'₂.le
      hU₀ (mem_closedEnsembleBall_iff.2 hD₀) n
    exact (mem_closedEnsembleBall_iff.1 hmem).trans_lt hα'_lt
  · have hD₀_lt : ensembleDiam U₀ < cubicAlpha2 Λ c := mem_ensembleBall_iff.1 hinit
    have hα₃ : cubicAlpha3 Λ c < 0 := cubicAlpha3_neg hΛ hc₀ hc
    have hα'₃ : 0 < α' - cubicAlpha3 Λ c := by
      linarith [cubicAlpha1_nonneg hΛ hc₀ hc]
    let δ : ℝ := (κ * h / 2) * ((α' - cubicAlpha1 Λ c) * (cubicAlpha2 Λ c - ensembleDiam U₀) *
      (α' - cubicAlpha3 Λ c))
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      exact mul_pos (by positivity) (mul_pos (mul_pos (by linarith) (by linarith)) hα'₃)
    have hinv_D₀ : ∀ n : ℕ, ensembleDiam (dlmBFlow H κ h U₀ n) ≤ ensembleDiam U₀ := fun n ↦ by
      have hmem := dlmBFlow_mem_closedEnsembleBall_of_ge_alpha1 hH hκ hh hβ hDH
        (hα'₁.le.trans hD₀.le) hD₀_lt.le hU₀ (mem_closedEnsembleBall_iff.2 le_rfl) n
      exact mem_closedEnsembleBall_iff.1 hmem
    have hex : ∃ n₀ : ℕ, ensembleDiam (dlmBFlow H κ h U₀ n₀) ≤ α' := by
      by_contra hno
      push Not at hno
      have hdec : ∀ n : ℕ, ensembleDiam (dlmBFlow H κ h U₀ n) ≤ ensembleDiam U₀ - (n : ℝ) * δ := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          rw [dlmBFlow_succ]
          have hstep := ensembleDiam_dlmBStep_le hH hκ hh
            (dlmBFlow_mem_unitaryGroup hH hU₀ (κ := κ) (h := h) m)
          set x := ensembleDiam (dlmBFlow H κ h U₀ m)
          have hx_ge : α' < x := hno m
          have hx_le : x ≤ ensembleDiam U₀ := hinv_D₀ m
          have heval : (α' - cubicAlpha1 Λ c) * (cubicAlpha2 Λ c - ensembleDiam U₀) *
              (α' - cubicAlpha3 Λ c) ≤ Λ * x - x ^ 3 - c := by
            rw [cubic_eval_eq_prod hΛ hc₀ hc]
            have h1 : (α' - cubicAlpha1 Λ c) * (cubicAlpha2 Λ c - ensembleDiam U₀) ≤
                (x - cubicAlpha1 Λ c) * (cubicAlpha2 Λ c - x) :=
              mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
            exact mul_le_mul h1 (by linarith) hα'₃.le (by nlinarith)
          have hmul : δ ≤ (κ * h / 2) * (Λ * x - x ^ 3 - c) :=
            mul_le_mul_of_nonneg_left heval (by positivity)
          push_cast
          linarith
      obtain ⟨M, hM⟩ := exists_nat_gt (ensembleDiam U₀ / δ)
      have h1 := hdec M
      have h2 : ensembleDiam U₀ < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).1 hM
      linarith [ensembleDiam_nonneg (dlmBFlow H κ h U₀ M)]
    obtain ⟨n₀, hn₀⟩ := hex
    refine ⟨n₀, fun n hn ↦ mem_ensembleBall_iff.2 ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [dlmBFlow_add]
    have hmem := dlmBFlow_mem_closedEnsembleBall_of_ge_alpha1 hH hκ hh hβ hDH hα'₁.le hα'₂.le
      (dlmBFlow_mem_unitaryGroup hH hU₀ (κ := κ) (h := h) n₀)
      (mem_closedEnsembleBall_iff.2 hn₀) m
    exact (mem_closedEnsembleBall_iff.1 hmem).trans_lt hα'_lt

end Proposition61

/-! ### Section 6.1.2: Orbital Stability & Disproof (Theorem 6.4, Remark 6.5) -/

section Theorem61

variable {N d : ℕ}

/-- Geometric Cauchy convergence of a sequence of unitary matrices to a unitary limit. -/
theorem unitary_tendsto_limit_of_geometric {f : ℕ → Matrix (Fin d) (Fin d) ℂ}
    (hf : ∀ n, f n ∈ Matrix.unitaryGroup (Fin d) ℂ) {r A : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hA : 0 ≤ A)
    (hstep : ∀ n, frobNorm (f (n + 1) - f n) ≤ A * r ^ n) :
    ∃ L ∈ Matrix.unitaryGroup (Fin d) ℂ,
      (open scoped Matrix.Norms.Frobenius in Tendsto f atTop (𝓝 L)) ∧
      ∀ n : ℕ, frobNorm (f n - L) ≤ (A / (1 - r)) * r ^ n := by
  open scoped Matrix.Norms.Frobenius in
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have hdist : ∀ n, dist (f n) (f (n + 1)) ≤ A * r ^ n := fun n ↦ by
    rw [dist_comm, dist_eq_norm, ← frobNorm_eq_norm]; exact hstep n
  have hcauchy : CauchySeq f := cauchySeq_of_le_geometric r A hr₁ hdist
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hbound : ∀ n : ℕ, frobNorm (f n - L) ≤ (A / (1 - r)) * r ^ n := fun n ↦ by
    have hlim : Tendsto (fun m ↦ frobNorm (f n - f m)) atTop (𝓝 (frobNorm (f n - L))) := by
      simp_rw [frobNorm_eq_norm]; exact (tendsto_const_nhds.sub hL).norm
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have htele : ∀ j : ℕ, frobNorm (f n - f (n + j)) ≤
        ∑ t ∈ Finset.range j, A * r ^ (n + t) := fun j ↦ by
      induction j with
      | zero => simp
      | succ t ih =>
        have htri := frobNorm_sub_le (f n) (f (n + t)) (f (n + (t + 1)))
        rw [frobNorm_sub_rev (f (n + t)) (f (n + (t + 1)))] at htri
        rw [Finset.sum_range_succ]
        rw [show n + (t + 1) = (n + t) + 1 by omega] at htri ⊢
        linarith [hstep (n + t)]
    have hsum_eq : ∑ t ∈ Finset.range k, A * r ^ (n + t) =
        A * r ^ n * ∑ t ∈ Finset.range k, r ^ t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [pow_add]; ring
    have hgeom : ∑ t ∈ Finset.range k, r ^ t ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq hr₁.ne, show (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) by
        rw [← neg_sub, ← neg_sub (1 : ℝ) r, neg_div_neg_eq], ← one_div]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr₀ k)) h1r.le
    calc frobNorm (f n - f (n + k))
        ≤ A * r ^ n * ∑ t ∈ Finset.range k, r ^ t := (htele k).trans_eq hsum_eq
      _ ≤ A * r ^ n * (1 - r)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg hA (pow_nonneg hr₀ n))
      _ = (A / (1 - r)) * r ^ n := by ring
  have hL_u : L ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hct : Tendsto (fun n ↦ (f n)ᴴ) atTop (𝓝 Lᴴ) :=
      ((continuous_conjTranspose_frob d).tendsto L).comp hL
    have hmul : Tendsto (fun n ↦ (f n)ᴴ * f n) atTop (𝓝 (Lᴴ * L)) := hct.mul hL
    have hconst : (fun n ↦ (f n)ᴴ * f n) = fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℂ) :=
      funext fun n ↦ (Matrix.mem_unitaryGroup_iff'.mp (hf n))
    rw [hconst] at hmul
    exact tendsto_nhds_unique hmul tendsto_const_nhds
  exact ⟨L, hL_u, hL, hbound⟩

/-- **Theorem 6.4(i)** (`\label{T6.1}`, `main.tex:1341–1342`): exponential synchronization of
relative positions `d(\mathcal{U}(n), \tilde{\mathcal{U}}(n)) \le C^n d(\mathcal{U}^0,
\tilde{\mathcal{U}}^0)` with `C = \sqrt{1 - 6 \beta (M(\beta) - \alpha)} \in (0, 1)`. -/
theorem dlmBFlow_relPosDist_le {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) {κ h α : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (hβ : κ * h < betaOne) (hα₀ : 0 < α) (hα : α < mFn (κ * h))
    {U₀ Utilde₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUtilde₀ : ∀ k, Utilde₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hballU : ∀ n : ℕ, dlmBFlow H κ h U₀ n ∈ closedEnsembleBall α)
    (hballUtilde : ∀ n : ℕ, dlmBFlow H κ h Utilde₀ n ∈ closedEnsembleBall α) :
    let C := Real.sqrt (1 - 6 * (κ * h) * (mFn (κ * h) - α))
    C ∈ Ioo (0 : ℝ) 1 ∧
      ∀ n : ℕ, relPosDist (dlmBFlow H κ h U₀ n) (dlmBFlow H κ h Utilde₀ n) ≤
        C ^ n * relPosDist U₀ Utilde₀ := by
  intro C
  have hβ₀ : 0 < κ * h := mul_pos hκ hh
  have hC_mem : C ∈ Ioo (0 : ℝ) 1 :=
    dlmB_contraction_factor_mem_Ioo hβ₀ hβ hα₀.le hα
  refine ⟨hC_mem, fun n ↦ ?_⟩
  induction n with
  | zero => simp
  | succ m ih =>
    rw [dlmBFlow_succ, dlmBFlow_succ]
    have hstep := relPosDist_dlmBStep_le hH (κ := κ) (h := h)
      (dlmBFlow_mem_unitaryGroup hH hU₀ (κ := κ) (h := h) m)
      (dlmBFlow_mem_unitaryGroup hH hUtilde₀ (κ := κ) (h := h) m)
      hβ₀.le (by linarith [betaOne_lt_quarter])
      (mem_closedEnsembleBall_iff.mp (hballU m))
      (mem_closedEnsembleBall_iff.mp (hballUtilde m))
    calc relPosDist (dlmBStep H κ h (dlmBFlow H κ h U₀ m))
            (dlmBStep H κ h (dlmBFlow H κ h Utilde₀ m))
        ≤ C * relPosDist (dlmBFlow H κ h U₀ m) (dlmBFlow H κ h Utilde₀ m) := hstep
      _ ≤ C * (C ^ m * relPosDist U₀ Utilde₀) :=
          mul_le_mul_of_nonneg_left ih hC_mem.1.le
      _ = C ^ (m + 1) * relPosDist U₀ Utilde₀ := by rw [pow_succ']; ring

/-- **Theorem 6.4(ii) (sharp repair)** (`\label{T6.1}`, `main.tex:1343–1344`): under the hypotheses
of Theorem 6.4, there exists a common unitary matrix `L^\infty \in \mathbf{U}(d)`
independent of `i` such that `\lim_{n \to \infty} U_i(n)ᴴ \tilde{U}_i(n) = L^\infty`. -/
theorem dlmBFlow_exists_conjTranspose_mul_limit {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) {κ h α : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (hβ : κ * h < betaOne) (hα₀ : 0 < α) (hα : α < mFn (κ * h))
    {U₀ Utilde₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUtilde₀ : ∀ k, Utilde₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hballU : ∀ n : ℕ, dlmBFlow H κ h U₀ n ∈ closedEnsembleBall α)
    (hballUtilde : ∀ n : ℕ, dlmBFlow H κ h Utilde₀ n ∈ closedEnsembleBall α) :
    ∃ LInf ∈ Matrix.unitaryGroup (Fin d) ℂ, ∀ i : Fin N,
      open scoped Matrix.Norms.Frobenius in
      Tendsto (fun n ↦ (dlmBFlow H κ h U₀ n i)ᴴ * dlmBFlow H κ h Utilde₀ n i)
        atTop (𝓝 LInf) := by
  cases N with
  | zero => exact ⟨1, Submonoid.one_mem _, fun i ↦ i.elim0⟩
  | succ m =>
    open scoped Matrix.Norms.Frobenius in
    have hβ₀ : 0 < κ * h := mul_pos hκ hh
    obtain ⟨hC_mem, hrate⟩ :=
      dlmBFlow_relPosDist_le hH hκ hh hβ hα₀ hα hU₀ hUtilde₀ hballU hballUtilde
    set C := Real.sqrt (1 - 6 * (κ * h) * (mFn (κ * h) - α))
    have hstep_quot : ∀ (i : Fin (m + 1)) (n : ℕ),
        frobNorm ((dlmBFlow H κ h U₀ (n + 1) i)ᴴ * dlmBFlow H κ h Utilde₀ (n + 1) i -
          (dlmBFlow H κ h U₀ n i)ᴴ * dlmBFlow H κ h Utilde₀ n i) ≤
        ((κ * h) * relPosDist U₀ Utilde₀) * C ^ n := fun i n ↦ by
      set Un := dlmBFlow H κ h U₀ n
      set Wn := dlmBFlow H κ h Utilde₀ n
      have hUn := dlmBFlow_mem_unitaryGroup hH hU₀ (κ := κ) (h := h) n
      have hWn := dlmBFlow_mem_unitaryGroup hH hUtilde₀ (κ := κ) (h := h) n
      have hE_u := exp_neg_I_smul_mem_unitaryGroup (hH i) h
      have hEA_u : NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Un i) ∈
          Matrix.unitaryGroup (Fin d) ℂ := by
        refine exp_mem_unitaryGroup_of_skewHermitian ?_
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          conjTranspose_skewCoupling, smul_neg]
      have hEA_h : (NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Un i))ᴴ *
          NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Un i) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hEA_u
      have hE_h : (NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i))ᴴ *
          NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hE_u
      have hUi_ct : (Un i)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := Matrix.mem_unitaryGroup_iff.2
        (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact (hUn i).1)
      have hid : (dlmBFlow H κ h U₀ (n + 1) i)ᴴ * dlmBFlow H κ h Utilde₀ (n + 1) i -
            (Un i)ᴴ * Wn i =
          (Un i)ᴴ * ((NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Un i))ᴴ *
            (NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Wn i) -
              NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Un i))) * Wn i := by
        rw [dlmBFlow_succ, dlmBFlow_succ, dlmBStep_def, dlmBStep_def]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        have h1 : (NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i))ᴴ *
            (NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i) *
              (NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Wn i) * Wn i)) =
            NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Wn i) * Wn i := by
          rw [← Matrix.mul_assoc, hE_h, Matrix.one_mul]
        have h2 : (NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Un i))ᴴ *
            (NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Un i) * Wn i) = Wn i := by
          rw [← Matrix.mul_assoc, hEA_h, Matrix.one_mul]
        rw [h1, h2]
      have hEA_ct : (NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Un i))ᴴ ∈
          Matrix.unitaryGroup (Fin d) ℂ := Matrix.mem_unitaryGroup_iff.2
        (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hEA_u.1)
      rw [hid, frobNorm_mul_unitary (hWn i), frobNorm_unitary_mul hUi_ct,
        frobNorm_unitary_mul hEA_ct, frobNorm_sub_rev]
      calc frobNorm (NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Un i) -
              NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Wn i))
          ≤ |κ * h| * frobNorm (skewCoupling Un i - skewCoupling Wn i) :=
            frobNorm_exp_skewHermitian_sub_le (conjTranspose_skewCoupling Un i)
              (conjTranspose_skewCoupling Wn i) (κ * h)
        _ = (κ * h) * frobNorm (skewCoupling Un i - skewCoupling Wn i) := by
            rw [abs_of_pos hβ₀]
        _ ≤ (κ * h) * relPosDist Un Wn :=
            mul_le_mul_of_nonneg_left (frobNorm_skewCoupling_sub_le_relPosDist Un Wn i) hβ₀.le
        _ ≤ (κ * h) * (C ^ n * relPosDist U₀ Utilde₀) :=
            mul_le_mul_of_nonneg_left (hrate n) hβ₀.le
        _ = ((κ * h) * relPosDist U₀ Utilde₀) * C ^ n := by ring
    have hmem_q : ∀ (i : Fin (m + 1)) (n : ℕ),
        (dlmBFlow H κ h U₀ n i)ᴴ * dlmBFlow H κ h Utilde₀ n i ∈
          Matrix.unitaryGroup (Fin d) ℂ := fun i n ↦ by
      have hUi_ct : (dlmBFlow H κ h U₀ n i)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
        Matrix.mem_unitaryGroup_iff.2 (by
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
          exact (dlmBFlow_mem_unitaryGroup hH hU₀ (κ := κ) (h := h) n i).1)
      exact Submonoid.mul_mem _ hUi_ct
        (dlmBFlow_mem_unitaryGroup hH hUtilde₀ (κ := κ) (h := h) n i)
    obtain ⟨LInf, hLInf_u, hL0, _⟩ := unitary_tendsto_limit_of_geometric (hmem_q 0)
      hC_mem.1.le hC_mem.2 (mul_nonneg hβ₀.le (relPosDist_nonneg _ _)) (hstep_quot 0)
    refine ⟨LInf, hLInf_u, fun i ↦ ?_⟩
    obtain ⟨Li, _, hLi, _⟩ := unitary_tendsto_limit_of_geometric (hmem_q i)
      hC_mem.1.le hC_mem.2 (mul_nonneg hβ₀.le (relPosDist_nonneg _ _)) (hstep_quot i)
    have hdiff_eq : ∀ n : ℕ,
        frobNorm ((dlmBFlow H κ h U₀ n i)ᴴ * dlmBFlow H κ h Utilde₀ n i -
          (dlmBFlow H κ h U₀ n 0)ᴴ * dlmBFlow H κ h Utilde₀ n 0) ≤
        relPosDist (dlmBFlow H κ h U₀ n) (dlmBFlow H κ h Utilde₀ n) := fun n ↦ by
      set Un := dlmBFlow H κ h U₀ n
      set Wn := dlmBFlow H κ h Utilde₀ n
      have hUn := dlmBFlow_mem_unitaryGroup hH hU₀ (κ := κ) (h := h) n
      have hWn := dlmBFlow_mem_unitaryGroup hH hUtilde₀ (κ := κ) (h := h) n
      have hW0_ct : (Wn 0)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := Matrix.mem_unitaryGroup_iff.2 (by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact (hWn 0).1)
      have hrel2 : Un i * (Un 0)ᴴ - Wn i * (Wn 0)ᴴ =
          Un i * ((Un 0)ᴴ * Wn 0 - (Un i)ᴴ * Wn i) * (Wn 0)ᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        have hW0_u : Wn 0 * (Wn 0)ᴴ = 1 := (hWn 0).2
        have hUi_u : Un i * (Un i)ᴴ = 1 := (hUn i).2
        have h1 : Un i * ((Un 0)ᴴ * Wn 0) * (Wn 0)ᴴ = Un i * (Un 0)ᴴ := by
          rw [Matrix.mul_assoc (Un i), Matrix.mul_assoc (Un 0)ᴴ, hW0_u, Matrix.mul_one]
        have h2 : Un i * ((Un i)ᴴ * Wn i) * (Wn 0)ᴴ = Wn i * (Wn 0)ᴴ := by
          rw [← Matrix.mul_assoc (Un i), hUi_u, Matrix.one_mul]
        rw [h1, h2]
      have hfrob : frobNorm ((Un i)ᴴ * Wn i - (Un 0)ᴴ * Wn 0) =
          frobNorm (Un i * (Un 0)ᴴ - Wn i * (Wn 0)ᴴ) := by
        rw [hrel2, frobNorm_mul_unitary hW0_ct, frobNorm_unitary_mul (hUn i), frobNorm_sub_rev]
      rw [hfrob]
      exact frobNorm_relPos_le_relPosDist Un Wn i 0
    have hC_lim : Tendsto (fun n : ℕ ↦ C ^ n * relPosDist U₀ Utilde₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hC_mem.1.le hC_mem.2).mul_const
        (relPosDist U₀ Utilde₀)
    have hdiff_lim : Tendsto (fun n : ℕ ↦
        frobNorm ((dlmBFlow H κ h U₀ n i)ᴴ * dlmBFlow H κ h Utilde₀ n i -
          (dlmBFlow H κ h U₀ n 0)ᴴ * dlmBFlow H κ h Utilde₀ n 0)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ frobNorm_nonneg _) (fun n ↦ (hdiff_eq n).trans (hrate n)) hC_lim
    have hdiff_L : Tendsto (fun n : ℕ ↦
        frobNorm ((dlmBFlow H κ h U₀ n i)ᴴ * dlmBFlow H κ h Utilde₀ n i -
          (dlmBFlow H κ h U₀ n 0)ᴴ * dlmBFlow H κ h Utilde₀ n 0))
        atTop (𝓝 (frobNorm (Li - LInf))) := by
      simp_rw [frobNorm_eq_norm]; exact (hLi.sub hL0).norm
    have hzero : frobNorm (Li - LInf) = 0 := tendsto_nhds_unique hdiff_L hdiff_lim
    have hEq : Li = LInf := sub_eq_zero.mp (frobNorm_eq_zero.mp hzero)
    exact hEq ▸ hLi

/-- In the scalar commutative case `d = 1`, Theorem 6.4(ii) holds for the literal
left-quotient `U_i(n) \tilde{U}_i(n)ᴴ` as well. -/
theorem dlmBFlow_exists_mul_conjTranspose_limit_one {H : Fin N → Matrix (Fin 1) (Fin 1) ℂ}
    (hH : ∀ k, (H k).IsHermitian) {κ h α : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (hβ : κ * h < betaOne) (hα₀ : 0 < α) (hα : α < mFn (κ * h))
    {U₀ Utilde₀ : Fin N → Matrix (Fin 1) (Fin 1) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin 1) ℂ)
    (hUtilde₀ : ∀ k, Utilde₀ k ∈ Matrix.unitaryGroup (Fin 1) ℂ)
    (hballU : ∀ n : ℕ, dlmBFlow H κ h U₀ n ∈ closedEnsembleBall α)
    (hballUtilde : ∀ n : ℕ, dlmBFlow H κ h Utilde₀ n ∈ closedEnsembleBall α) :
    ∃ LInf ∈ Matrix.unitaryGroup (Fin 1) ℂ, ∀ i : Fin N,
      open scoped Matrix.Norms.Frobenius in
      Tendsto (fun n ↦ dlmBFlow H κ h U₀ n i * (dlmBFlow H κ h Utilde₀ n i)ᴴ)
        atTop (𝓝 LInf) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨LInf, hLInf, htend⟩ :=
    dlmBFlow_exists_conjTranspose_mul_limit hH hκ hh hβ hα₀ hα hU₀ hUtilde₀ hballU hballUtilde
  refine ⟨LInfᴴ, Matrix.mem_unitaryGroup_iff.2 (by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hLInf.1),
    fun i ↦ ?_⟩
  have hct : Tendsto (fun n ↦ ((dlmBFlow H κ h U₀ n i)ᴴ * dlmBFlow H κ h Utilde₀ n i)ᴴ)
      atTop (𝓝 LInfᴴ) := ((continuous_conjTranspose_frob 1).tendsto LInf).comp (htend i)
  refine hct.congr fun n ↦ ?_
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]

/-- **Disproof of literal Theorem 6.4(ii)** (`\label{T6.1}`, `main.tex:1343–1344`): there exists
a `d = 2, N = 2` heterogeneous system satisfying ALL standing and local hypotheses of Theorem 6.4
(as well as the coupling threshold of Theorem 6.6 and
`U_0, \tilde{U}_0 \in \mathcal{B}(\alpha_2)`) for which no matrix `L^\infty` is the common limit
of the printed left-quotient `U_i(n) \tilde{U}_i(n)ᴴ`. -/
theorem dlmBFlow_literal_leftQuotient_false :
    ∃ (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (κ h α : ℝ)
      (U₀ Utilde₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k, (H k).IsHermitian) ∧
      ∑ k : Fin 2, H k = 0 ∧
      0 < ensembleDiam H ∧
      0 < κ ∧ 0 < h ∧ κ * h < betaOne ∧
      ensembleDiam H / κ < (1 / 2) * (lambdaFn (κ * h) * mFn (κ * h) - mFn (κ * h) ^ 3) ∧
      0 < α ∧ α < mFn (κ * h) ∧
      (∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ k, Utilde₀ k ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      U₀ ∈ closedEnsembleBall α ∧
      Utilde₀ ∈ closedEnsembleBall α ∧
      (∀ n : ℕ, dlmBFlow H κ h U₀ n ∈ closedEnsembleBall α) ∧
      (∀ n : ℕ, dlmBFlow H κ h Utilde₀ n ∈ closedEnsembleBall α) ∧
      ¬ ∃ LInf : Matrix (Fin 2) (Fin 2) ℂ, ∀ i : Fin 2,
        open scoped Matrix.Norms.Frobenius in
        Tendsto (fun n ↦ dlmBFlow H κ h U₀ n i * (dlmBFlow H κ h Utilde₀ n i)ᴴ)
          atTop (𝓝 LInf) := by
  let ω : ℝ := 1 / 128
  let κ : ℝ := 1
  let h : ℝ := 1 / 16
  let α : ℝ := 1 / 16
  let H := diag2Hamiltonian ω
  let U₀ := diag2Ensemble 0
  let Utilde₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ diag2Ensemble 0 k * diag2Swap
  have hH := isHermitian_diag2Hamiltonian ω
  have hsum := sum_diag2Hamiltonian_eq_zero ω
  have hκ : 0 < κ := by norm_num
  have hh : 0 < h := by norm_num
  have hβ_one : κ * h < betaOne := by simpa [κ, h] using one_div_sixteen_lt_betaOne
  have hDH_eq : ensembleDiam H = Real.sqrt 8 * ω := by
    rw [ensembleDiam_diag2Hamiltonian, abs_of_pos (by norm_num : 0 < ω)]
  have hDH_pos : 0 < ensembleDiam H := by rw [hDH_eq]; positivity
  have hsqrt8 : Real.sqrt 8 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hDH_le : ensembleDiam H / κ ≤ 3 / 128 := by
    rw [hDH_eq]; simp only [κ, div_one]; dsimp only [ω]; nlinarith
  have hm_ge : (21 / 96 : ℝ) ≤ mFn (κ * h) := by
    linarith [mFn_ge_one_third_sub (by norm_num : (0 : ℝ) ≤ κ * h) (by norm_num : κ * h ≤ 1 / 16)]
  have hm_le : mFn (κ * h) ≤ 1 / 3 := by
    have h1 := strictAntiOn_mFn.antitoneOn (by norm_num : (0 : ℝ) ∈ Ici 0)
      (by norm_num : κ * h ∈ Ici 0) (by norm_num : (0 : ℝ) ≤ κ * h)
    rwa [mFn_zero] at h1
  have hΛ_ge : (1 : ℝ) ≤ lambdaFn (κ * h) := by
    have hlam_eq : lambdaFn (1 / 16 : ℝ) = 4 - Real.exp (1 / 8) - 8 * (Real.exp (1 / 8) - 1) := by
      rw [lambdaFn_of_ne_zero (by norm_num), show (2 : ℝ) * (1 / 16) = 1 / 8 by norm_num]; ring
    have hexp_le : Real.exp (1 / 8 : ℝ) ≤ 6 / 5 := by
      have h1 := Real.exp_bound (x := (1 / 8 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      rw [abs_le] at h1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
      norm_num at h1; linarith [h1.2]
    have hkh : κ * h = 1 / 16 := by norm_num [κ, h]
    rw [hkh, hlam_eq]; linarith
  have hthresh : ensembleDiam H / κ <
      (1 / 2) * (lambdaFn (κ * h) * mFn (κ * h) - mFn (κ * h) ^ 3) := by
    have hm_nonneg : 0 ≤ mFn (κ * h) := le_trans (by norm_num) hm_ge
    have h1 : (21 / 96 : ℝ) ≤ lambdaFn (κ * h) * mFn (κ * h) :=
      hm_ge.trans (le_mul_of_one_le_left hm_nonneg hΛ_ge)
    have h2 : mFn (κ * h) ^ 3 ≤ (1 / 3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hm_nonneg hm_le 3
    have h3 : (3 / 128 : ℝ) < (1 / 2) * ((21 / 96 : ℝ) - (1 / 3 : ℝ) ^ 3) := by norm_num
    exact hDH_le.trans_lt
      (h3.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub h1 h2) (by norm_num)))
  have hU₀ := diag2Ensemble_mem_unitaryGroup 0
  have hUtilde₀ : ∀ k, Utilde₀ k ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun k ↦
    Submonoid.mul_mem _ (diag2Ensemble_mem_unitaryGroup 0 k) diag2Swap_mem_unitaryGroup
  have hballU : ∀ n : ℕ, dlmBFlow H κ h U₀ n ∈ closedEnsembleBall α := fun n ↦ by
    rw [mem_closedEnsembleBall_iff, dlmBFlow_diag2Ensemble, ensembleDiam_diag2Ensemble]
    have hbd := diag2Angle_mem_Icc hκ hh.le (by norm_num [κ, h]) (by norm_num [ω] : 0 ≤ ω)
      (by norm_num [ω, κ]) (le_rfl : (0 : ℝ) ≤ 0) (by norm_num [ω, κ]) n
    have habs : |Real.sin (diag2Angle ω κ h 0 n)| ≤ diag2Angle ω κ h 0 n := by
      simpa [abs_of_nonneg hbd.1] using Real.abs_sin_le_abs (x := diag2Angle ω κ h 0 n)
    have h1 : Real.sqrt 8 * |Real.sin (diag2Angle ω κ h 0 n)| ≤ 3 * (2 * ω / κ) :=
      (mul_le_mul hsqrt8.le habs (abs_nonneg _) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left hbd.2 (by norm_num))
    dsimp only [α, ω, κ] at h1 ⊢; linarith
  have hballUtilde : ∀ n : ℕ, dlmBFlow H κ h Utilde₀ n ∈ closedEnsembleBall α := fun n ↦ by
    rw [mem_closedEnsembleBall_iff]
    have hrew : dlmBFlow H κ h Utilde₀ n = fun k ↦ dlmBFlow H κ h U₀ n k * diag2Swap :=
      funext fun k ↦ dlmBFlow_mul_unitary H κ h U₀ diag2Swap_mem_unitaryGroup n k
    rw [hrew]
    have hdiam : ensembleDiam (fun k ↦ dlmBFlow H κ h U₀ n k * diag2Swap) =
        ensembleDiam (dlmBFlow H κ h U₀ n) := by
      rw [ensembleDiam_def, ensembleDiam_def]
      split_ifs with hne
      · refine Finset.sup'_congr hne rfl fun p _ ↦ ?_
        rw [← Matrix.sub_mul, frobNorm_mul_unitary diag2Swap_mem_unitaryGroup]
      · rfl
    rw [hdiam]; exact mem_closedEnsembleBall_iff.1 (hballU n)
  refine ⟨H, κ, h, α, U₀, Utilde₀, hH, hsum, hDH_pos, hκ, hh, hβ_one, hthresh,
    by norm_num [α], by dsimp only [α]; linarith, hU₀, hUtilde₀,
    by simpa using hballU 0, by simpa using hballUtilde 0, hballU, hballUtilde, ?_⟩
  rintro ⟨LInf, hLInf⟩
  open scoped Matrix.Norms.Frobenius in
  have hdiff_tend : Tendsto (fun n ↦
      dlmBFlow H κ h U₀ n 0 * (dlmBFlow H κ h Utilde₀ n 0)ᴴ -
        dlmBFlow H κ h U₀ n 1 * (dlmBFlow H κ h Utilde₀ n 1)ᴴ) atTop (𝓝 0) := by
    simpa only [sub_self] using (hLInf 0).sub (hLInf 1)
  have hnorm_tend : Tendsto (fun n ↦
      frobNorm (dlmBFlow H κ h U₀ n 0 * (dlmBFlow H κ h Utilde₀ n 0)ᴴ -
        dlmBFlow H κ h U₀ n 1 * (dlmBFlow H κ h Utilde₀ n 1)ᴴ)) atTop (𝓝 0) := by
    simp_rw [frobNorm_eq_norm]; simpa only [norm_zero] using hdiff_tend.norm
  have hlb : ∀ n ≥ 1, 2 * (ω * h) ≤
      frobNorm (dlmBFlow H κ h U₀ n 0 * (dlmBFlow H κ h Utilde₀ n 0)ᴴ -
        dlmBFlow H κ h U₀ n 1 * (dlmBFlow H κ h Utilde₀ n 1)ᴴ) := fun n hn ↦ by
    rw [dlmBFlow_mul_unitary H κ h U₀ diag2Swap_mem_unitaryGroup n 0,
      dlmBFlow_mul_unitary H κ h U₀ diag2Swap_mem_unitaryGroup n 1, dlmBFlow_diag2Ensemble]
    set φn := diag2Angle ω κ h 0 n
    have hφ_mem := diag2Angle_mem_Icc hκ hh.le (by norm_num [κ, h]) (by norm_num [ω] : 0 ≤ ω)
      (by norm_num [ω, κ]) (le_rfl : (0 : ℝ) ≤ 0) (by norm_num [ω, κ]) n
    have hφ_ge := diag2Angle_ge_of_pos hκ hh.le (by norm_num [κ, h]) (by norm_num [ω] : 0 ≤ ω)
      (by norm_num [ω, κ]) (le_rfl : (0 : ℝ) ≤ 0) (by norm_num [ω, κ]) hn
    have h2φ_le : 2 * φn ≤ 1 := by dsimp only [ω, κ] at hφ_mem; linarith [hφ_mem.2]
    have hsin_ge : φn ≤ Real.sin (2 * φn) := by
      have hlt := Real.sin_gt_sub_cube (x := 2 * φn)
        (by linarith [mul_pos (by norm_num : 0 < ω) hh])
      nlinarith [sq_nonneg φn]
    have h01_eq : (diag2Ensemble φn 0 * (diag2Ensemble φn 0 * diag2Swap)ᴴ -
        diag2Ensemble φn 1 * (diag2Ensemble φn 1 * diag2Swap)ᴴ) 0 1 =
        -(2 : ℂ) * Complex.I * (Real.sin (2 * φn) : ℂ) := by
      have hct : ∀ θ : ℝ, (diag2Unit θ)ᴴ = diag2Unit (-θ) := fun θ ↦ by
        ext a b; fin_cases a <;> fin_cases b <;> simp [diag2Unit_def, ← Complex.exp_conj]
      rw [diag2Ensemble_zero, diag2Ensemble_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, diag2Swap_conjTranspose, hct, hct]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, diag2Swap_def,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, diag2Unit_apply_zero_zero,
        diag2Unit_apply_one_one, diag2Unit_apply_zero_one, mul_zero, zero_mul, add_zero, zero_add,
        one_mul, Complex.ofReal_neg, mul_neg, neg_neg, ← Complex.exp_add]
      rw [show -(Complex.I * (φn : ℂ)) + -(Complex.I * (φn : ℂ)) =
          -((2 * φn : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * (φn : ℂ) + Complex.I * (φn : ℂ) =
          ((2 * φn : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.ofReal_sin, Complex.sin]
      field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    have he_le : ‖(diag2Ensemble φn 0 * (diag2Ensemble φn 0 * diag2Swap)ᴴ -
          diag2Ensemble φn 1 * (diag2Ensemble φn 1 * diag2Swap)ᴴ) 0 1‖ ≤
        frobNorm (diag2Ensemble φn 0 * (diag2Ensemble φn 0 * diag2Swap)ᴴ -
          diag2Ensemble φn 1 * (diag2Ensemble φn 1 * diag2Swap)ᴴ) :=
      frobNorm_eq_norm _ ▸ Matrix.norm_apply_le_frobenius_norm _ 0 1
    have he_norm : ‖(diag2Ensemble φn 0 * (diag2Ensemble φn 0 * diag2Swap)ᴴ -
          diag2Ensemble φn 1 * (diag2Ensemble φn 1 * diag2Swap)ᴴ) 0 1‖ =
        2 * Real.sin (2 * φn) := by
      rw [h01_eq, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [mul_pos (by norm_num : 0 < ω) hh])]
    linarith
  have hge : 2 * (ω * h) ≤ 0 := ge_of_tendsto hnorm_tend (eventually_atTop.mpr ⟨1, hlb⟩)
  linarith [mul_pos (by norm_num : 0 < ω) hh]

/-- **Remark 6.5** (after Theorem 6.4, `main.tex:1376–1380`): at `\beta = 0.1`,
the Theorem 6.6 coupling condition
`\mathcal{D}(\mathcal{H}) / \kappa < \frac{1}{2}(\Lambda(0.1) M(0.1) - M(0.1)^3)` is implied
by `\kappa > 6.67134 \cdot \mathcal{D}(\mathcal{H})`. -/
theorem remark_beta_one_tenth_threshold {D κ : ℝ} (hD : 0 < D) (hκ : (6.67134 : ℝ) * D < κ) :
    D / κ < (1 / 2) * (lambdaFn (1 / 10) * mFn (1 / 10) - mFn (1 / 10) ^ 3) := by
  have hκ_pos : 0 < κ := lt_trans (by positivity) hκ
  have hdiv : D / κ < 1 / 6.67134 := by
    rw [div_lt_div_iff₀ hκ_pos (by norm_num)]; linarith
  have hexp2 : |Real.exp (1 / 5 : ℝ) - ∑ k ∈ Finset.range 9, (1 / 5 : ℝ) ^ k / (k.factorial : ℝ)| ≤
      (1 / 5 : ℝ) ^ 9 * (10 / ((9).factorial * 9 : ℝ)) := by
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)] using
      Real.exp_bound (x := (1 / 5 : ℝ)) (n := 9) (by norm_num) (by norm_num)
  have hexp4 : |Real.exp (2 / 5 : ℝ) - ∑ k ∈ Finset.range 10, (2 / 5 : ℝ) ^ k / (k.factorial : ℝ)| ≤
      (2 / 5 : ℝ) ^ 10 * (11 / ((10).factorial * 10 : ℝ)) := by
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5)] using
      Real.exp_bound (x := (2 / 5 : ℝ)) (n := 10) (by norm_num) (by norm_num)
  rw [abs_le] at hexp2 hexp4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp2 hexp4
  have he2_lo : (1.22140275 : ℝ) ≤ Real.exp (1 / 5) := by norm_num at hexp2; linarith [hexp2.1]
  have he2_hi : Real.exp (1 / 5) ≤ (1.22140276 : ℝ) := by norm_num at hexp2; linarith [hexp2.2]
  have he4_lo : (1.49182469 : ℝ) ≤ Real.exp (2 / 5) := by norm_num at hexp4; linarith [hexp4.1]
  have he4_hi : Real.exp (2 / 5) ≤ (1.49182470 : ℝ) := by norm_num at hexp4; linarith [hexp4.2]
  have hΛ_eq : lambdaFn (1 / 10 : ℝ) = 4 - Real.exp (1 / 5) - 5 * (Real.exp (1 / 5) - 1) := by
    rw [lambdaFn_of_ne_zero (by norm_num), show (2 : ℝ) * (1 / 10) = 1 / 5 by norm_num]; ring
  have hM_eq : mFn (1 / 10 : ℝ) =
      (6 - 2 * Real.exp (1 / 5) - 5 * (Real.exp (2 / 5) - 1)) / 6 := by
    rw [mFn_of_ne_zero (by norm_num), show (2 : ℝ) * (1 / 10) = 1 / 5 by norm_num,
      show (4 : ℝ) * (1 / 10) = 2 / 5 by norm_num]; ring
  have hΛ_lo : (1.67158344 : ℝ) ≤ lambdaFn (1 / 10) := by rw [hΛ_eq]; linarith
  have hM_lo : (0.18301182 : ℝ) ≤ mFn (1 / 10) := by rw [hM_eq]; linarith
  have hM_hi : mFn (1 / 10) ≤ (0.18301184 : ℝ) := by rw [hM_eq]; linarith
  have hprod : (1.67158344 : ℝ) * 0.18301182 ≤ lambdaFn (1 / 10) * mFn (1 / 10) :=
    mul_le_mul hΛ_lo hM_lo (by norm_num) (by linarith)
  have hcube : mFn (1 / 10) ^ 3 ≤ (0.18301184 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith) hM_hi 3
  linarith

end Theorem61


end Papers.arxiv_2110_12366
