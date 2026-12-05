module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Marzban, Ahmed El Shafie, Naofal
   Al-Dhahir, "Novel Secret-Key-Assisted Schemes for Secure MISOME-OFDM Systems",
   arXiv:2110.08707 (v1), https://arxiv.org/abs/2110.08707. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FinCases

/-!
# Secret-Key Queue Markov Chain Analysis (Exact and Approximated Models)

This module formalizes Appendix B (``, Eqs. (34)--(44), Fig. `figmc1`),
Appendix C (Eqs. (45)--(49)), and Section IV (Eq. (26)) of `arXiv:2110.08707v1` (*Novel
Secret-Key-Assisted Schemes for Secure MISOME-OFDM Systems* by M. Marzban, A. El Shafie,
and N. Al-Dhahir).

## Main declarations

* `queueTransitionMatrix`: the $(Q_{\max} + 1) \times (Q_{\max} + 1)$ transition matrix
  $\mathbf{P}_T$ of the secret-key buffer Markov chain (Fig. `figmc1`, Appendix B) with arrival
  probability $\lambda$, OTP service probability $f$ for states $i \ge K$, and
  $\overline{f} = 1 - f$, proved row-stochastic (`isStochasticMatrix_queueTransitionMatrix`).
* `queueBalance_zero`, `queueBalance_low`, `queueBalance_at_K`, `queueBalance_mid`,
  `queueBalance_top_minus_K_succ`, `queueBalance_upper_tail`, `queueBalance_top`,
  `queueBalance_top_tail_pow`: exact stationary balance equations around states
  $0, 1, \dots, Q_{\max}$ (Eqs. (34)--(42)) and the exact upper-tail geometric product formula
  Eq. (43) for $\pi_{Q_{\max}}$ in terms of $\pi_{Q_{\max} - k}$.
* `approxQueueTransitionMatrix`, `approxQueueStationary`: the approximated ($f = 1$)
  $(K + 1) \times (K + 1)$ Markov chain on states $\{0, 1, \dots, K\}$ (Appendix C), proved
  row-stochastic (`isStochasticMatrix_approxQueueTransitionMatrix`), unichain
  (`isUnichain_approxQueueTransitionMatrix`), and solved in closed form (Eq. (26) / Eq. (49)):
  $$\pi_0 = \frac{1 - \lambda}{K}, \qquad \pi_K = \frac{\lambda}{K}, \qquad
  \pi_\ell = \frac{1}{K} \;\; (1 \le \ell < K).$$
* `approxQueueStationary_unique`: uniqueness of the closed-form stationary distribution via
  `Matrix.IsUnichain` and Cesàro / matrix-power convergence $\mathbf{\Pi}^{(0)} \mathbf{P}_T^n
  \to \mathbf{\Pi}$ (Eq. (44)).

## Source correspondence

* `main.tex`: Section IV (Eq. (26)), Appendix B
  (Eqs. (34)--(44), Fig. `figmc1`), and Appendix C (Eqs. (45)--(49)).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2110_08707/README.md` for index-shift and boundary
notes on Eqs. (35), (36), (40)--(43) of Appendix B and Eq. (46) of Appendix C.
-/

@[expose] public section

noncomputable section

open Filter Matrix ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2110_08707

/-! ### Exact finite-buffer Markov chain (Appendix B, Fig. `figmc1`, Eqs. (34)--(44)) -/

/-- Transition matrix $\mathbf{P}_T$ on `Fin (Qmax + 1)` for the secret-key queue in Fig.
`figmc1` (Appendix B) with packet ratio $K$, arrival probability $\lambda$, and service
probability $f$ (when the queue occupancy is at least $K$, $K$ packets are consumed with
probability $f$). Notice that at state $i = Q_{\max}$:
- if an arrival occurs and service occurs (prob $\lambda f$), $Q$ becomes $Q_{\max} - K + 1$
  (or $Q_{\max} - K$ if arrivals are clamped before service; Eq. (37)/(38) uses
  $Q_{\max} - K + 1$ for $\lambda f$ and $Q_{\max} - K$ for $(1-\lambda)f$). -/
def queueTransitionMatrix (Qmax K : ℕ) (lam f : ℝ) :
    Matrix (Fin (Qmax + 1)) (Fin (Qmax + 1)) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) < K then
      if (i : ℕ) + 1 ≤ Qmax then
        (if (j : ℕ) = (i : ℕ) + 1 then lam else 0) +
          (if (j : ℕ) = (i : ℕ) then 1 - lam else 0)
      else
        if (j : ℕ) = (i : ℕ) then 1 else 0
    else if (i : ℕ) < Qmax then
      (if (j : ℕ) = (i : ℕ) - K then (1 - lam) * f else 0) +
        (if (j : ℕ) = (i : ℕ) - K + 1 then lam * f else 0) +
        (if (j : ℕ) = (i : ℕ) then (1 - lam) * (1 - f) else 0) +
        (if (j : ℕ) = (i : ℕ) + 1 then lam * (1 - f) else 0)
    else
      (if (j : ℕ) = Qmax - K then (1 - lam) * f else 0) +
        (if (j : ℕ) = Qmax - K + 1 then lam * f else 0) +
        (if (j : ℕ) = Qmax then 1 - f else 0)

/-- Entrywise evaluation of `queueTransitionMatrix`. -/
theorem queueTransitionMatrix_apply (Qmax K : ℕ) (lam f : ℝ) (i j : Fin (Qmax + 1)) :
    queueTransitionMatrix Qmax K lam f i j =
      if (i : ℕ) < K then
        if (i : ℕ) + 1 ≤ Qmax then
          (if (j : ℕ) = (i : ℕ) + 1 then lam else 0) +
            (if (j : ℕ) = (i : ℕ) then 1 - lam else 0)
        else
          if (j : ℕ) = (i : ℕ) then 1 else 0
      else if (i : ℕ) < Qmax then
        (if (j : ℕ) = (i : ℕ) - K then (1 - lam) * f else 0) +
          (if (j : ℕ) = (i : ℕ) - K + 1 then lam * f else 0) +
          (if (j : ℕ) = (i : ℕ) then (1 - lam) * (1 - f) else 0) +
          (if (j : ℕ) = (i : ℕ) + 1 then lam * (1 - f) else 0)
      else
        (if (j : ℕ) = Qmax - K then (1 - lam) * f else 0) +
          (if (j : ℕ) = Qmax - K + 1 then lam * f else 0) +
          (if (j : ℕ) = Qmax then 1 - f else 0) :=
  rfl

private lemma sum_ite_fin_eq_of_lt {n k : ℕ} (hk : k < n) (c : ℝ) :
    (∑ j : Fin n, if (j : ℕ) = k then c else 0) = c := by
  have hmem : (⟨k, hk⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hj
    have hj' : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
    simp [hj']
  · intro h
    exact (h hmem).elim

private lemma fin_sum_ite_one {n : ℕ} {j₀ : Fin n} (f : Fin n → ℝ) (v₀ : ℝ)
    (h0 : f j₀ = v₀) (hother : ∀ i : Fin n, i ≠ j₀ → f i = 0) :
    (∑ i : Fin n, f i) = v₀ := by
  have h1 := Finset.sum_eq_single j₀ (fun i _ hi ↦ hother i hi)
    (fun h ↦ (h (Finset.mem_univ j₀)).elim)
  rwa [h1]

private lemma fin_sum_ite_two {n : ℕ} {j₀ j₁ : Fin n} (hne : j₀ ≠ j₁)
    (f : Fin n → ℝ) (v₀ v₁ : ℝ) (h0 : f j₀ = v₀) (h1 : f j₁ = v₁)
    (hother : ∀ i : Fin n, i ≠ j₀ → i ≠ j₁ → f i = 0) :
    (∑ i : Fin n, f i) = v₀ + v₁ := by
  have hsplit : ∀ i : Fin n, f i = (if i = j₀ then v₀ else 0) + (if i = j₁ then v₁ else 0) := by
    intro i
    by_cases hi0 : i = j₀
    · subst hi0; simp [h0, hne]
    · by_cases hi1 : i = j₁
      · subst hi1; simp [h1, hne.symm]
      · simp [hi0, hi1, hother i hi0 hi1]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp

private lemma fin_sum_ite_three {n : ℕ} {j₀ j₁ j₂ : Fin n}
    (h01 : j₀ ≠ j₁) (h02 : j₀ ≠ j₂) (h12 : j₁ ≠ j₂)
    (f : Fin n → ℝ) (v₀ v₁ v₂ : ℝ)
    (h0 : f j₀ = v₀) (h1 : f j₁ = v₁) (h2 : f j₂ = v₂)
    (hother : ∀ i : Fin n, i ≠ j₀ → i ≠ j₁ → i ≠ j₂ → f i = 0) :
    (∑ i : Fin n, f i) = v₀ + v₁ + v₂ := by
  have hsplit : ∀ i : Fin n,
      f i = (if i = j₀ then v₀ else 0) + (if i = j₁ then v₁ else 0) +
        (if i = j₂ then v₂ else 0) := by
    intro i
    by_cases hi0 : i = j₀
    · subst hi0; simp [h0, h01, h02]
    · by_cases hi1 : i = j₁
      · subst hi1; simp [h1, h01.symm, h12]
      · by_cases hi2 : i = j₂
        · subst hi2; simp [h2, h02.symm, h12.symm]
        · simp [hi0, hi1, hi2, hother i hi0 hi1 hi2]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp

private lemma fin_sum_ite_four {n : ℕ} {j₀ j₁ j₂ j₃ : Fin n}
    (h01 : j₀ ≠ j₁) (h02 : j₀ ≠ j₂) (h03 : j₀ ≠ j₃)
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    (f : Fin n → ℝ) (v₀ v₁ v₂ v₃ : ℝ)
    (h0 : f j₀ = v₀) (h1 : f j₁ = v₁) (h2 : f j₂ = v₂) (h3 : f j₃ = v₃)
    (hother : ∀ i : Fin n, i ≠ j₀ → i ≠ j₁ → i ≠ j₂ → i ≠ j₃ → f i = 0) :
    (∑ i : Fin n, f i) = v₀ + v₁ + v₂ + v₃ := by
  have hsplit : ∀ i : Fin n,
      f i = (if i = j₀ then v₀ else 0) + (if i = j₁ then v₁ else 0) +
        (if i = j₂ then v₂ else 0) + (if i = j₃ then v₃ else 0) := by
    intro i
    by_cases hi0 : i = j₀
    · subst hi0; simp [h0, h01, h02, h03]
    · by_cases hi1 : i = j₁
      · subst hi1; simp [h1, h01.symm, h12, h13]
      · by_cases hi2 : i = j₂
        · subst hi2; simp [h2, h02.symm, h12.symm, h23]
        · by_cases hi3 : i = j₃
          · subst hi3; simp [h3, h03.symm, h13.symm, h23.symm]
          · simp [hi0, hi1, hi2, hi3, hother i hi0 hi1 hi2 hi3]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp

private lemma fin_sum_ite_three_mk {n : ℕ} (a₀ a₁ a₂ : ℕ)
    (ha₀ : a₀ < n) (ha₁ : a₁ < n) (ha₂ : a₂ < n)
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂)
    (f : Fin n → ℝ) (v₀ v₁ v₂ : ℝ)
    (h0 : f ⟨a₀, ha₀⟩ = v₀) (h1 : f ⟨a₁, ha₁⟩ = v₁) (h2 : f ⟨a₂, ha₂⟩ = v₂)
    (hother : ∀ i : Fin n, (i : ℕ) ≠ a₀ → (i : ℕ) ≠ a₁ → (i : ℕ) ≠ a₂ → f i = 0) :
    (∑ i : Fin n, f i) = v₀ + v₁ + v₂ :=
  fin_sum_ite_three (fun h ↦ h01 (congrArg Fin.val h))
    (fun h ↦ h02 (congrArg Fin.val h)) (fun h ↦ h12 (congrArg Fin.val h))
    f v₀ v₁ v₂ h0 h1 h2 fun i hi0 hi1 hi2 ↦
      hother i (fun h ↦ hi0 (Fin.ext h)) (fun h ↦ hi1 (Fin.ext h)) (fun h ↦ hi2 (Fin.ext h))

private lemma fin_sum_ite_four_mk {n : ℕ} (a₀ a₁ a₂ a₃ : ℕ)
    (ha₀ : a₀ < n) (ha₁ : a₁ < n) (ha₂ : a₂ < n) (ha₃ : a₃ < n)
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (f : Fin n → ℝ) (v₀ v₁ v₂ v₃ : ℝ)
    (h0 : f ⟨a₀, ha₀⟩ = v₀) (h1 : f ⟨a₁, ha₁⟩ = v₁)
    (h2 : f ⟨a₂, ha₂⟩ = v₂) (h3 : f ⟨a₃, ha₃⟩ = v₃)
    (hother : ∀ i : Fin n, (i : ℕ) ≠ a₀ → (i : ℕ) ≠ a₁ → (i : ℕ) ≠ a₂ → (i : ℕ) ≠ a₃ →
      f i = 0) :
    (∑ i : Fin n, f i) = v₀ + v₁ + v₂ + v₃ :=
  fin_sum_ite_four (fun h ↦ h01 (congrArg Fin.val h)) (fun h ↦ h02 (congrArg Fin.val h))
    (fun h ↦ h03 (congrArg Fin.val h)) (fun h ↦ h12 (congrArg Fin.val h))
    (fun h ↦ h13 (congrArg Fin.val h)) (fun h ↦ h23 (congrArg Fin.val h))
    f v₀ v₁ v₂ v₃ h0 h1 h2 h3 fun i hi0 hi1 hi2 hi3 ↦
      hother i (fun h ↦ hi0 (Fin.ext h)) (fun h ↦ hi1 (Fin.ext h))
        (fun h ↦ hi2 (Fin.ext h)) (fun h ↦ hi3 (Fin.ext h))

private lemma qtm_lower_apply {Qmax K : ℕ} (hKQ : K ≤ Qmax) (lam f : ℝ)
    {i j : Fin (Qmax + 1)} (hiK : (i : ℕ) < K) :
    queueTransitionMatrix Qmax K lam f i j =
      (if (j : ℕ) = (i : ℕ) + 1 then lam else 0) +
        (if (j : ℕ) = (i : ℕ) then 1 - lam else 0) := by
  have hiQ : (i : ℕ) + 1 ≤ Qmax := le_trans hiK hKQ
  rw [queueTransitionMatrix_apply]
  simp [hiK, hiQ]

private lemma qtm_mid_apply {Qmax K : ℕ} (lam f : ℝ)
    {i j : Fin (Qmax + 1)} (hiK : K ≤ (i : ℕ)) (hiQ : (i : ℕ) < Qmax) :
    queueTransitionMatrix Qmax K lam f i j =
      (if (j : ℕ) = (i : ℕ) - K then (1 - lam) * f else 0) +
        (if (j : ℕ) = (i : ℕ) - K + 1 then lam * f else 0) +
        (if (j : ℕ) = (i : ℕ) then (1 - lam) * (1 - f) else 0) +
        (if (j : ℕ) = (i : ℕ) + 1 then lam * (1 - f) else 0) := by
  have hiK' : ¬ (i : ℕ) < K := not_lt.mpr hiK
  rw [queueTransitionMatrix_apply]
  simp [hiK', hiQ]

private lemma qtm_top_apply {Qmax K : ℕ} (hKQ : K ≤ Qmax) (lam f : ℝ)
    {i j : Fin (Qmax + 1)} (hiQ : (i : ℕ) = Qmax) :
    queueTransitionMatrix Qmax K lam f i j =
      (if (j : ℕ) = Qmax - K then (1 - lam) * f else 0) +
        (if (j : ℕ) = Qmax - K + 1 then lam * f else 0) +
        (if (j : ℕ) = Qmax then 1 - f else 0) := by
  have hiK : ¬ (i : ℕ) < K := not_lt.mpr (by omega)
  have hiQ' : ¬ (i : ℕ) < Qmax := by omega
  rw [queueTransitionMatrix_apply]
  simp [hiK, hiQ']

private lemma qtm_eq_zero_of_ne {Qmax K : ℕ} (hKQ : K ≤ Qmax)
    (lam f : ℝ) {i j : Fin (Qmax + 1)}
    (h1 : (j : ℕ) ≠ (i : ℕ)) (h2 : (j : ℕ) ≠ (i : ℕ) + 1)
    (h3 : K ≤ (i : ℕ) → (j : ℕ) ≠ (i : ℕ) - K)
    (h4 : K ≤ (i : ℕ) → (j : ℕ) ≠ (i : ℕ) - K + 1) :
    queueTransitionMatrix Qmax K lam f i j = 0 := by
  by_cases hiK : (i : ℕ) < K
  · rw [qtm_lower_apply hKQ lam f hiK]
    simp [h1, h2]
  · have hKi : K ≤ (i : ℕ) := not_lt.mp hiK
    by_cases hiQ : (i : ℕ) < Qmax
    · rw [qtm_mid_apply lam f hKi hiQ]
      simp [h1, h2, h3 hKi, h4 hKi]
    · have hi_eq : (i : ℕ) = Qmax := by have := i.isLt; omega
      have h3' := h3 hKi
      have h4' := h4 hKi
      rw [hi_eq] at h1 h3' h4'
      rw [qtm_top_apply hKQ lam f hi_eq]
      simp [h1, h3', h4']

private lemma qtm_lower_diag {Qmax K : ℕ} (hKQ : K ≤ Qmax) (lam f : ℝ)
    {i : Fin (Qmax + 1)} (hiK : (i : ℕ) < K) :
    queueTransitionMatrix Qmax K lam f i i = 1 - lam := by
  rw [qtm_lower_apply hKQ lam f hiK]
  have hne : (i : ℕ) ≠ (i : ℕ) + 1 := by omega
  rw [ite_eq_right hne, ite_eq_left rfl, zero_add]

private lemma qtm_lower_step {Qmax K : ℕ} (hKQ : K ≤ Qmax) (lam f : ℝ)
    {i j : Fin (Qmax + 1)} (hiK : (i : ℕ) < K) (heq : (j : ℕ) = (i : ℕ) + 1) :
    queueTransitionMatrix Qmax K lam f i j = lam := by
  rw [qtm_lower_apply hKQ lam f hiK]
  have hne : (j : ℕ) ≠ (i : ℕ) := by omega
  rw [ite_eq_left heq, ite_eq_right hne, add_zero]

private lemma qtm_mid_down {Qmax K : ℕ} (hK : 1 ≤ K) (lam f : ℝ)
    {i j : Fin (Qmax + 1)} (hiK : K ≤ (i : ℕ)) (hiQ : (i : ℕ) < Qmax)
    (heq : (j : ℕ) = (i : ℕ) - K) :
    queueTransitionMatrix Qmax K lam f i j = (1 - lam) * f := by
  rw [qtm_mid_apply lam f hiK hiQ]
  have hn2 : (j : ℕ) ≠ (i : ℕ) - K + 1 := by omega
  have hn3 : (j : ℕ) ≠ (i : ℕ) := by omega
  have hn4 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
  rw [ite_eq_left heq, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4,
    add_zero, add_zero, add_zero]

private lemma qtm_mid_down1 {Qmax K : ℕ} (hK : 2 ≤ K) (lam f : ℝ)
    {i j : Fin (Qmax + 1)} (hiK : K ≤ (i : ℕ)) (hiQ : (i : ℕ) < Qmax)
    (heq : (j : ℕ) = (i : ℕ) - K + 1) :
    queueTransitionMatrix Qmax K lam f i j = lam * f := by
  rw [qtm_mid_apply lam f hiK hiQ]
  have hn1 : (j : ℕ) ≠ (i : ℕ) - K := by omega
  have hn3 : (j : ℕ) ≠ (i : ℕ) := by omega
  have hn4 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
  rw [ite_eq_right hn1, ite_eq_left heq, ite_eq_right hn3, ite_eq_right hn4,
    zero_add, add_zero, add_zero]

private lemma qtm_mid_diag {Qmax K : ℕ} (hK : 2 ≤ K) (lam f : ℝ)
    {i : Fin (Qmax + 1)} (hiK : K ≤ (i : ℕ)) (hiQ : (i : ℕ) < Qmax) :
    queueTransitionMatrix Qmax K lam f i i = (1 - lam) * (1 - f) := by
  rw [qtm_mid_apply lam f hiK hiQ]
  have hn1 : (i : ℕ) ≠ (i : ℕ) - K := by omega
  have hn2 : (i : ℕ) ≠ (i : ℕ) - K + 1 := by omega
  have hn4 : (i : ℕ) ≠ (i : ℕ) + 1 := by omega
  rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_left rfl, ite_eq_right hn4,
    zero_add, zero_add, add_zero]

private lemma qtm_mid_up {Qmax K : ℕ} (hK : 2 ≤ K) (lam f : ℝ)
    {i j : Fin (Qmax + 1)} (hiK : K ≤ (i : ℕ)) (hiQ : (i : ℕ) < Qmax)
    (heq : (j : ℕ) = (i : ℕ) + 1) :
    queueTransitionMatrix Qmax K lam f i j = lam * (1 - f) := by
  rw [qtm_mid_apply lam f hiK hiQ]
  have hn1 : (j : ℕ) ≠ (i : ℕ) - K := by omega
  have hn2 : (j : ℕ) ≠ (i : ℕ) - K + 1 := by omega
  have hn3 : (j : ℕ) ≠ (i : ℕ) := by omega
  rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_left heq,
    zero_add, zero_add, zero_add]

private lemma qtm_mid_k1_diag {Qmax : ℕ} (lam f : ℝ)
    {i : Fin (Qmax + 1)} (hi1 : 1 ≤ (i : ℕ)) (hiQ : (i : ℕ) < Qmax) :
    queueTransitionMatrix Qmax 1 lam f i i = lam * f + (1 - lam) * (1 - f) := by
  rw [qtm_mid_apply lam f hi1 hiQ]
  have hn1 : (i : ℕ) ≠ (i : ℕ) - 1 := by omega
  have he2 : (i : ℕ) = (i : ℕ) - 1 + 1 := by omega
  have hn4 : (i : ℕ) ≠ (i : ℕ) + 1 := by omega
  rw [ite_eq_right hn1, ite_eq_left he2, ite_eq_left rfl, ite_eq_right hn4,
    zero_add, add_zero]

private lemma qtm_mid_k1_up {Qmax : ℕ} (lam f : ℝ)
    {i j : Fin (Qmax + 1)} (hi1 : 1 ≤ (i : ℕ)) (hiQ : (i : ℕ) < Qmax)
    (heq : (j : ℕ) = (i : ℕ) + 1) :
    queueTransitionMatrix Qmax 1 lam f i j = lam * (1 - f) := by
  rw [qtm_mid_apply lam f hi1 hiQ]
  have hn1 : (j : ℕ) ≠ (i : ℕ) - 1 := by omega
  have hn2 : (j : ℕ) ≠ (i : ℕ) - 1 + 1 := by omega
  have hn3 : (j : ℕ) ≠ (i : ℕ) := by omega
  rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_left heq,
    zero_add, zero_add, zero_add]

private lemma qtm_top_down {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax) (lam f : ℝ)
    {i j : Fin (Qmax + 1)} (hiQ : (i : ℕ) = Qmax) (heq : (j : ℕ) = Qmax - K) :
    queueTransitionMatrix Qmax K lam f i j = (1 - lam) * f := by
  rw [qtm_top_apply hKQ lam f hiQ]
  have hn2 : (j : ℕ) ≠ Qmax - K + 1 := by omega
  have hn3 : (j : ℕ) ≠ Qmax := by omega
  rw [ite_eq_left heq, ite_eq_right hn2, ite_eq_right hn3, add_zero, add_zero]

private lemma qtm_top_down1 {Qmax K : ℕ} (hK : 2 ≤ K) (hKQ : K ≤ Qmax) (lam f : ℝ)
    {i j : Fin (Qmax + 1)} (hiQ : (i : ℕ) = Qmax) (heq : (j : ℕ) = Qmax - K + 1) :
    queueTransitionMatrix Qmax K lam f i j = lam * f := by
  rw [qtm_top_apply hKQ lam f hiQ]
  have hn1 : (j : ℕ) ≠ Qmax - K := by omega
  have hn3 : (j : ℕ) ≠ Qmax := by omega
  rw [ite_eq_right hn1, ite_eq_left heq, ite_eq_right hn3, zero_add, add_zero]

private lemma qtm_top_diag {Qmax K : ℕ} (hK : 2 ≤ K) (hKQ : K ≤ Qmax) (lam f : ℝ)
    {i : Fin (Qmax + 1)} (hiQ : (i : ℕ) = Qmax) :
    queueTransitionMatrix Qmax K lam f i i = 1 - f := by
  rw [qtm_top_apply hKQ lam f hiQ]
  have hn1 : (i : ℕ) ≠ Qmax - K := by omega
  have hn2 : (i : ℕ) ≠ Qmax - K + 1 := by omega
  rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_left hiQ, zero_add, zero_add]

/-- The exact finite-buffer secret-key queue transition matrix $\mathbf{P}_T$ is row-stochastic
whenever $1 \le K \le Q_{\max}$ and $\lambda, f \in [0, 1]$ (`IsStochasticMatrix`). -/
theorem isStochasticMatrix_queueTransitionMatrix {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    {lam f : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    ProbabilityTheory.IsStochasticMatrix (queueTransitionMatrix Qmax K lam f) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [queueTransitionMatrix_apply]
    split_ifs <;> nlinarith
  · simp_rw [queueTransitionMatrix_apply]
    by_cases hiK : (i : ℕ) < K
    · have hi1 : (i : ℕ) + 1 ≤ Qmax := le_trans (Nat.succ_le_of_lt hiK) hKQ
      have h1 : (i : ℕ) + 1 < Qmax + 1 := Nat.lt_succ_of_le hi1
      simp only [hiK, ↓reduceIte, hi1, Finset.sum_add_distrib,
        sum_ite_fin_eq_of_lt h1, sum_ite_fin_eq_of_lt i.isLt]
      ring
    · have hKi : K ≤ (i : ℕ) := not_lt.mp hiK
      by_cases hiQ : (i : ℕ) < Qmax
      · have h1 : (i : ℕ) - K < Qmax + 1 := lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
        have h2 : (i : ℕ) - K + 1 < Qmax + 1 := by
          have : (i : ℕ) - K + 1 ≤ (i : ℕ) := by omega
          exact lt_of_le_of_lt this i.isLt
        have h3 : (i : ℕ) + 1 < Qmax + 1 := Nat.succ_lt_succ hiQ
        simp only [hiK, ↓reduceIte, hiQ, Finset.sum_add_distrib,
          sum_ite_fin_eq_of_lt h1, sum_ite_fin_eq_of_lt h2,
          sum_ite_fin_eq_of_lt i.isLt, sum_ite_fin_eq_of_lt h3]
        ring
      · have h1 : Qmax - K < Qmax + 1 := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_self _)
        have h2 : Qmax - K + 1 < Qmax + 1 := by omega
        have h3 : Qmax < Qmax + 1 := Nat.lt_succ_self _
        simp only [hiK, ↓reduceIte, hiQ, Finset.sum_add_distrib,
          sum_ite_fin_eq_of_lt h1, sum_ite_fin_eq_of_lt h2, sum_ite_fin_eq_of_lt h3]
        ring

/-- Stationary distribution condition $\pi \mathbf{P}_T = \pi$ at state `0` (Eq. (34)):
$$\pi_K = \pi_0 \frac{\lambda}{(1 - \lambda) f}$$
when $1 \le K \le Q_{\max}$, $\lambda \ne 1$, and $f \ne 0$. -/
theorem queueBalance_zero {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    {lam f : ℝ} (hlam : lam ≠ 1) (hf : f ≠ 0) {π : Fin (Qmax + 1) → ℝ}
    (hstat : IsStationaryMeasure (queueTransitionMatrix Qmax K lam f) π) :
    π ⟨K, Nat.lt_succ_of_le hKQ⟩ =
      π 0 * (lam / ((1 - lam) * f)) := by
  have h0 := congrFun hstat 0
  rw [Matrix.vecMul, dotProduct] at h0
  have hK0 : K ≠ 0 := Nat.ne_of_gt hK
  let i₀ : Fin (Qmax + 1) := 0
  let iK : Fin (Qmax + 1) := ⟨K, Nat.lt_succ_of_le hKQ⟩
  have hterm :
      (∑ i : Fin (Qmax + 1), π i * queueTransitionMatrix Qmax K lam f i 0) =
        π i₀ * (1 - lam) + π iK * ((1 - lam) * f) := by
    refine fin_sum_ite_two (j₀ := i₀) (j₁ := iK) (fun h ↦ hK0 (congrArg Fin.val h).symm)
      _ _ _ ?_ ?_ ?_
    · have h0K : (i₀ : ℕ) < K := by dsimp [i₀]; exact hK
      rw [show (0 : Fin (Qmax + 1)) = i₀ from rfl, qtm_lower_diag hKQ lam f h0K]
    · by_cases hKQ_lt : K < Qmax
      · rw [qtm_mid_down hK lam f (by simp [iK]) hKQ_lt (by simp [iK])]
      · have hKQ_eq : K = Qmax := Nat.le_antisymm hKQ (not_lt.mp hKQ_lt)
        rw [qtm_top_down hK hKQ lam f (by simp [iK, hKQ_eq]) (by simp [hKQ_eq])]
    · intro i hi0 hiK_eq
      have hiv0 : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have hivK : (i : ℕ) ≠ K := fun h ↦ hiK_eq (Fin.ext h)
      rw [qtm_eq_zero_of_ne hKQ lam f (j := 0) (by simpa using hiv0.symm) (by simp)
        (fun hKi ↦ by simp; omega) (fun _ ↦ by simp), mul_zero]
  rw [hterm] at h0
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have heq : π ⟨K, Nat.lt_succ_of_le hKQ⟩ * ((1 - lam) * f) = π 0 * lam := by linarith
  rw [← mul_div_assoc, eq_div_iff (mul_ne_zero h1lam hf), heq]

/-- Stationary balance equation for states $\ell \in \{1, \dots, K - 1\}$ when
$K + \ell \le Q_{\max}$ (Eq. (35)):
$$\pi_\ell \lambda = \pi_{\ell - 1} \lambda + \pi_{K + \ell - 1} \lambda f +
\pi_{K + \ell} (1 - \lambda) f.$$ -/
theorem queueBalance_low {Qmax K l : ℕ} (hKl : K + l ≤ Qmax) (hl1 : 1 ≤ l) (hlK : l < K)
    {lam f : ℝ} {π : Fin (Qmax + 1) → ℝ}
    (hstat : IsStationaryMeasure (queueTransitionMatrix Qmax K lam f) π) :
    π ⟨l, by omega⟩ * lam =
      π ⟨l - 1, by omega⟩ * lam +
        π ⟨K + l - 1, by omega⟩ * (lam * f) +
        π ⟨K + l, by omega⟩ * ((1 - lam) * f) := by
  have hl := congrFun hstat ⟨l, by omega⟩
  rw [Matrix.vecMul, dotProduct] at hl
  have hKQ : K ≤ Qmax := by omega
  have hK2 : 2 ≤ K := by omega
  have hsum :
      (∑ i : Fin (Qmax + 1), π i * queueTransitionMatrix Qmax K lam f i ⟨l, by omega⟩) =
        π ⟨l, by omega⟩ * (1 - lam) + π ⟨l - 1, by omega⟩ * lam +
          π ⟨K + l - 1, by omega⟩ * (lam * f) + π ⟨K + l, by omega⟩ * ((1 - lam) * f) := by
    refine fin_sum_ite_four_mk l (l - 1) (K + l - 1) (K + l)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
    · rw [qtm_lower_diag hKQ lam f hlK]
    · rw [qtm_lower_step hKQ lam f (by simp; omega) (by simp; omega)]
    · rw [qtm_mid_down1 hK2 lam f (by simp; omega) (by simp; omega) (by simp; omega)]
    · by_cases hKlQ : K + l < Qmax
      · rw [qtm_mid_down (by omega : 1 ≤ K) lam f (by simp) hKlQ (by simp)]
      · have hQ_eq : Qmax = K + l := by omega
        rw [qtm_top_down (by omega : 1 ≤ K) hKQ lam f (by simp [hQ_eq]) (by simp [hQ_eq])]
    · intro i hi0 hi1 hi2 hi3
      rw [qtm_eq_zero_of_ne hKQ lam f (j := ⟨l, by omega⟩) hi0.symm
        (by simp; omega) (fun hKi ↦ by simp; omega) (fun hKi ↦ by simp; omega), mul_zero]
  rw [hsum] at hl
  linarith

/-- Corrected stationary balance equation at state $K$ when $1 \le K$ and $2 K \le Q_{\max}$
(correcting Eq. (35) last line's $+1$ index shift on the incoming downward transitions):
$$\pi_K (1 - (1 - \lambda) \overline{f}) =
\pi_{K - 1} \lambda + \pi_{2K - 1} \lambda f + \pi_{2K} (1 - \lambda) f.$$ -/
theorem queueBalance_at_K {Qmax K : ℕ} (hK : 1 ≤ K) (h2K : 2 * K ≤ Qmax)
    {lam f : ℝ} {π : Fin (Qmax + 1) → ℝ}
    (hstat : IsStationaryMeasure (queueTransitionMatrix Qmax K lam f) π) :
    π ⟨K, by omega⟩ * (1 - (1 - lam) * (1 - f)) =
      π ⟨K - 1, by omega⟩ * lam +
        π ⟨2 * K - 1, by omega⟩ * (lam * f) +
        π ⟨2 * K, by omega⟩ * ((1 - lam) * f) := by
  have hKe := congrFun hstat ⟨K, by omega⟩
  rw [Matrix.vecMul, dotProduct] at hKe
  have hKQ : K ≤ Qmax := by omega
  by_cases hK1 : K = 1
  · subst hK1
    have h1Q : 1 < Qmax := by omega
    have hsum :
        (∑ i : Fin (Qmax + 1), π i * queueTransitionMatrix Qmax 1 lam f i ⟨1, by omega⟩) =
          π ⟨1, by omega⟩ * (lam * f + (1 - lam) * (1 - f)) +
            π ⟨0, by omega⟩ * lam + π ⟨2, by omega⟩ * ((1 - lam) * f) := by
      refine fin_sum_ite_three_mk 1 0 2 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) _ _ _ _ ?_ ?_ ?_ ?_
      · rw [qtm_mid_k1_diag lam f (by simp) h1Q]
      · rw [qtm_lower_step hKQ lam f (by simp) rfl]
      · by_cases hQ2 : 2 < Qmax
        · rw [qtm_mid_down hK lam f (by simp) hQ2 rfl]
        · have hQ_eq : Qmax = 2 := by omega
          rw [qtm_top_down le_rfl hKQ lam f (by simp [hQ_eq]) (by simp [hQ_eq])]
      · intro i hi1 hi0 hi2
        have hn2 : (1 : ℕ) ≠ (i : ℕ) + 1 := by omega
        have hn3 : 1 ≤ (i : ℕ) → (1 : ℕ) ≠ (i : ℕ) - 1 := fun hKi ↦ by omega
        have hn4 : 1 ≤ (i : ℕ) → (1 : ℕ) ≠ (i : ℕ) - 1 + 1 := fun hKi ↦ by omega
        rw [qtm_eq_zero_of_ne hKQ lam f (j := ⟨1, by omega⟩) hi1.symm hn2 hn3 hn4, mul_zero]
    rw [hsum] at hKe
    have h1eq : (⟨2 * 1 - 1, by omega⟩ : Fin (Qmax + 1)) = ⟨1, by omega⟩ := Fin.ext rfl
    have h0eq : (⟨1 - 1, by omega⟩ : Fin (Qmax + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
    have h2eq : (⟨2 * 1, by omega⟩ : Fin (Qmax + 1)) = ⟨2, by omega⟩ := Fin.ext rfl
    rw [h1eq, h0eq, h2eq]
    linarith
  · have hK2 : 2 ≤ K := by omega
    have hKQ_lt : K < Qmax := by omega
    have hsum :
        (∑ i : Fin (Qmax + 1), π i * queueTransitionMatrix Qmax K lam f i ⟨K, by omega⟩) =
          π ⟨K, by omega⟩ * ((1 - lam) * (1 - f)) + π ⟨K - 1, by omega⟩ * lam +
            π ⟨2 * K - 1, by omega⟩ * (lam * f) + π ⟨2 * K, by omega⟩ * ((1 - lam) * f) := by
      refine fin_sum_ite_four_mk K (K - 1) (2 * K - 1) (2 * K)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
      · rw [qtm_mid_diag hK2 lam f le_rfl hKQ_lt]
      · rw [qtm_lower_step hKQ lam f (by simp; omega) (by simp; omega)]
      · rw [qtm_mid_down1 hK2 lam f (by simp; omega) (by simp; omega) (by simp; omega)]
      · by_cases h2KQ : 2 * K < Qmax
        · rw [qtm_mid_down hK lam f (by simp; omega) h2KQ (by simp; omega)]
        · have hQ_eq : Qmax = 2 * K := by omega
          rw [qtm_top_down hK hKQ lam f (by simp [hQ_eq]) (by simp [hQ_eq]; omega)]
      · intro i hi0 hi1 hi2 hi3
        rw [qtm_eq_zero_of_ne hKQ lam f (j := ⟨K, by omega⟩) hi0.symm
          (by simp; omega) (fun hKi ↦ by simp; omega) (fun hKi ↦ by simp; omega), mul_zero]
    rw [hsum] at hKe
    linarith

/-- Stationary balance equation in the middle range $K + 1 \le j \le Q_{\max} - K$ when
$2 K + 1 \le Q_{\max}$ (corrected Eq. (36) and Eq. (37)):
$$\pi_j (1 - (1 - \lambda) \overline{f}) =
\pi_{j - 1} \lambda \overline{f} + \pi_{j + K} (1 - \lambda) f + \pi_{j + K - 1} \lambda f.$$ -/
theorem queueBalance_mid {Qmax K j : ℕ} (hK : 1 ≤ K) (h2K1 : 2 * K + 1 ≤ Qmax)
    (hj1 : K + 1 ≤ j) (hj2 : j ≤ Qmax - K)
    {lam f : ℝ} {π : Fin (Qmax + 1) → ℝ}
    (hstat : IsStationaryMeasure (queueTransitionMatrix Qmax K lam f) π) :
    π ⟨j, by omega⟩ * (1 - (1 - lam) * (1 - f)) =
      π ⟨j - 1, by omega⟩ * (lam * (1 - f)) +
        π ⟨j + K, by omega⟩ * ((1 - lam) * f) +
        π ⟨j + K - 1, by omega⟩ * (lam * f) := by
  have hj := congrFun hstat ⟨j, by omega⟩
  rw [Matrix.vecMul, dotProduct] at hj
  have hKQ : K ≤ Qmax := by omega
  by_cases hK1 : K = 1
  · subst hK1
    have hsum :
        (∑ i : Fin (Qmax + 1), π i * queueTransitionMatrix Qmax 1 lam f i ⟨j, by omega⟩) =
          π ⟨j, by omega⟩ * (lam * f + (1 - lam) * (1 - f)) +
            π ⟨j - 1, by omega⟩ * (lam * (1 - f)) + π ⟨j + 1, by omega⟩ * ((1 - lam) * f) := by
      refine fin_sum_ite_three_mk j (j - 1) (j + 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) _ _ _ _ ?_ ?_ ?_ ?_
      · rw [qtm_mid_k1_diag lam f (by simp; omega) (by simp; omega)]
      · rw [qtm_mid_k1_up lam f (by simp; omega) (by simp; omega) (by simp; omega)]
      · by_cases hjTop : j + 1 < Qmax
        · rw [qtm_mid_down hK lam f (by simp) hjTop rfl]
        · have hQ_eq : Qmax = j + 1 := by omega
          rw [qtm_top_down le_rfl hKQ lam f (by simp [hQ_eq]) (by simp [hQ_eq])]
      · intro i hi0 hi1 hi2
        rw [qtm_eq_zero_of_ne hKQ lam f (j := ⟨j, by omega⟩) hi0.symm
          (by simp; omega) (fun hKi ↦ by simp; omega) (fun hKi ↦ by simp; omega), mul_zero]
    rw [hsum] at hj
    have heq : (⟨j + 1 - 1, by omega⟩ : Fin (Qmax + 1)) = ⟨j, by omega⟩ := Fin.ext rfl
    rw [heq]
    linarith
  · have hK2 : 2 ≤ K := by omega
    have hsum :
        (∑ i : Fin (Qmax + 1), π i * queueTransitionMatrix Qmax K lam f i ⟨j, by omega⟩) =
          π ⟨j, by omega⟩ * ((1 - lam) * (1 - f)) +
            π ⟨j - 1, by omega⟩ * (lam * (1 - f)) +
            π ⟨j + K, by omega⟩ * ((1 - lam) * f) +
            π ⟨j + K - 1, by omega⟩ * (lam * f) := by
      refine fin_sum_ite_four_mk j (j - 1) (j + K) (j + K - 1)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
      · rw [qtm_mid_diag hK2 lam f (by simp; omega) (by simp; omega)]
      · rw [qtm_mid_up hK2 lam f (by simp; omega) (by simp; omega) (by simp; omega)]
      · by_cases hjTop : j = Qmax - K
        · have hQ_eq : j + K = Qmax := by omega
          rw [qtm_top_down hK hKQ lam f (by simp [hQ_eq]) (by simp [← hQ_eq])]
        · have hiQ : j + K < Qmax := by omega
          rw [qtm_mid_down hK lam f (by simp) hiQ (by simp)]
      · rw [qtm_mid_down1 hK2 lam f (by simp; omega) (by simp; omega) (by simp; omega)]
      · intro i hi0 hi1 hi2 hi3
        rw [qtm_eq_zero_of_ne hKQ lam f (j := ⟨j, by omega⟩) hi0.symm
          (by simp; omega) (fun hKi ↦ by simp; omega) (fun hKi ↦ by simp; omega), mul_zero]
    rw [hsum] at hj
    linarith

/-- Stationary balance equation at state $Q_{\max} - K + 1$ when $2 K \le Q_{\max}$ (Eq. (38)):
$$\pi_{Q_{\max} - K + 1} (1 - (1 - \lambda) \overline{f}) =
\pi_{Q_{\max} - K} \lambda \overline{f} + \pi_{Q_{\max}} \lambda f.$$ -/
theorem queueBalance_top_minus_K_succ {Qmax K : ℕ} (hK : 2 ≤ K) (h2K : 2 * K ≤ Qmax)
    {lam f : ℝ} {π : Fin (Qmax + 1) → ℝ}
    (hstat : IsStationaryMeasure (queueTransitionMatrix Qmax K lam f) π) :
    π ⟨Qmax - K + 1, by omega⟩ * (1 - (1 - lam) * (1 - f)) =
      π ⟨Qmax - K, by omega⟩ * (lam * (1 - f)) +
        π ⟨Qmax, Nat.lt_succ_self Qmax⟩ * (lam * f) := by
  have hj := congrFun hstat ⟨Qmax - K + 1, by omega⟩
  rw [Matrix.vecMul, dotProduct] at hj
  have hKQ : K ≤ Qmax := by omega
  have hsum :
      (∑ i : Fin (Qmax + 1),
          π i * queueTransitionMatrix Qmax K lam f i ⟨Qmax - K + 1, by omega⟩) =
        π ⟨Qmax - K + 1, by omega⟩ * ((1 - lam) * (1 - f)) +
          π ⟨Qmax - K, by omega⟩ * (lam * (1 - f)) +
          π ⟨Qmax, Nat.lt_succ_self Qmax⟩ * (lam * f) := by
    refine fin_sum_ite_three_mk (Qmax - K + 1) (Qmax - K) Qmax
      (by omega) (by omega) (Nat.lt_succ_self Qmax)
      (by omega) (by omega) (by omega) _ _ _ _ ?_ ?_ ?_ ?_
    · rw [qtm_mid_diag hK lam f (by simp; omega) (by simp; omega)]
    · rw [qtm_mid_up hK lam f (by simp; omega) (by simp; omega) rfl]
    · rw [qtm_top_down1 hK hKQ lam f rfl rfl]
    · intro i hi0 hi1 hi2
      rw [qtm_eq_zero_of_ne hKQ lam f (j := ⟨Qmax - K + 1, by omega⟩) hi0.symm
        (by simp; omega) (fun hKi ↦ by simp; omega) (fun hKi ↦ by simp; omega), mul_zero]
  rw [hsum] at hj
  linarith

/-- Stationary balance equation in the upper tail $Q_{\max} - K + 2 \le j < Q_{\max}$
when $K \ge 2$ and $2 K \le Q_{\max} + 1$ (Eq. (39), and corrected Eq. (40) / Eq. (42)):
$$\pi_j \left(1 - (1 - \lambda) (1 - f)\right) = \pi_{j - 1} \lambda (1 - f).$$ -/
theorem queueBalance_upper_tail {Qmax K j : ℕ} (hK : 2 ≤ K) (h2K : 2 * K ≤ Qmax + 1)
    (hj1 : Qmax - K + 2 ≤ j) (hj2 : j < Qmax) {lam f : ℝ} {π : Fin (Qmax + 1) → ℝ}
    (hstat : IsStationaryMeasure (queueTransitionMatrix Qmax K lam f) π) :
    π ⟨j, Nat.lt_succ_of_le hj2.le⟩ * (1 - (1 - lam) * (1 - f)) =
      π ⟨j - 1, by omega⟩ * (lam * (1 - f)) := by
  have hj := congrFun hstat ⟨j, Nat.lt_succ_of_le hj2.le⟩
  rw [Matrix.vecMul, dotProduct] at hj
  have hKQ : K ≤ Qmax := by omega
  let i₀ : Fin (Qmax + 1) := ⟨j, Nat.lt_succ_of_le hj2.le⟩
  let i₁ : Fin (Qmax + 1) := ⟨j - 1, by omega⟩
  have hsum :
      (∑ i : Fin (Qmax + 1), π i * queueTransitionMatrix Qmax K lam f i i₀) =
        π i₀ * ((1 - lam) * (1 - f)) + π i₁ * (lam * (1 - f)) := by
    refine fin_sum_ite_two (j₀ := i₀) (j₁ := i₁)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega) _ _ _ ?_ ?_ ?_
    · rw [qtm_mid_diag hK lam f (by dsimp [i₀]; omega) hj2]
    · rw [qtm_mid_up hK lam f (by dsimp [i₁]; omega) (by dsimp [i₁]; omega)
        (by dsimp [i₀, i₁]; omega)]
    · intro i hi0 hi1
      have hiv0 : (i : ℕ) ≠ j := fun h ↦ hi0 (Fin.ext h)
      have hiv1 : (i : ℕ) ≠ j - 1 := fun h ↦ hi1 (Fin.ext h)
      rw [qtm_eq_zero_of_ne hKQ lam f (j := i₀) (by dsimp [i₀]; exact hiv0.symm)
        (by dsimp [i₀]; omega) (fun hKi ↦ by dsimp [i₀]; omega)
        (fun hKi ↦ by dsimp [i₀]; omega), mul_zero]
  rw [hsum] at hj
  linarith

/-- Stationary balance equation at the top state $Q_{\max}$ (Eq. (41)):
$$\pi_{Q_{\max} - 1} = \pi_{Q_{\max}} \frac{f}{\lambda (1 - f)}$$
when $2 \le K < Q_{\max}$, $\lambda \ne 0$, and $f \ne 1$ (note: at $K = 1$ with $1 < Q_{\max}$,
$Q_{\max} - K + 1 = Q_{\max}$, creating a self-transition of probability $\lambda f$, and when
$K = Q_{\max}$, state $Q_{\max} - 1 < K$ has transition $\lambda$ rather than $\lambda(1 - f)$). -/
theorem queueBalance_top {Qmax K : ℕ} (hK : 2 ≤ K) (hKQ : K < Qmax)
    {lam f : ℝ} (hlam : lam ≠ 0) (hf1 : f ≠ 1) {π : Fin (Qmax + 1) → ℝ}
    (hstat : IsStationaryMeasure (queueTransitionMatrix Qmax K lam f) π) :
    π ⟨Qmax - 1, by omega⟩ =
      π ⟨Qmax, Nat.lt_succ_self Qmax⟩ * (f / (lam * (1 - f))) := by
  have hQ := congrFun hstat ⟨Qmax, Nat.lt_succ_self Qmax⟩
  rw [Matrix.vecMul, dotProduct] at hQ
  let i₀ : Fin (Qmax + 1) := ⟨Qmax, Nat.lt_succ_self Qmax⟩
  let i₁ : Fin (Qmax + 1) := ⟨Qmax - 1, by omega⟩
  have hsum :
      (∑ i : Fin (Qmax + 1), π i * queueTransitionMatrix Qmax K lam f i i₀) =
        π i₀ * (1 - f) + π i₁ * (lam * (1 - f)) := by
    refine fin_sum_ite_two (j₀ := i₀) (j₁ := i₁)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega) _ _ _ ?_ ?_ ?_
    · rw [qtm_top_diag hK hKQ.le lam f rfl]
    · rw [qtm_mid_up hK lam f (by dsimp [i₁]; omega) (by dsimp [i₁]; omega)
        (by dsimp [i₀, i₁]; omega)]
    · intro i hiQ hiQm1
      have hiv0 : (i : ℕ) ≠ Qmax := fun h ↦ hiQ (Fin.ext h)
      have hiv1 : (i : ℕ) ≠ Qmax - 1 := fun h ↦ hiQm1 (Fin.ext h)
      rw [qtm_eq_zero_of_ne hKQ.le lam f (j := i₀) (by dsimp [i₀]; exact hiv0.symm)
        (by dsimp [i₀]; omega) (fun hKi ↦ by dsimp [i₀]; omega)
        (fun hKi ↦ by dsimp [i₀]; omega), mul_zero]
  rw [hsum] at hQ
  have h1f : 1 - f ≠ 0 := sub_ne_zero.mpr hf1.symm
  have heq : π ⟨Qmax - 1, by omega⟩ * (lam * (1 - f)) = π ⟨Qmax, Nat.lt_succ_self Qmax⟩ * f := by
    linarith
  rw [← mul_div_assoc, eq_div_iff (mul_ne_zero hlam h1f), heq]

/-- Exact geometric-tail formula relating $\pi_{Q_{\max}}$ to $\pi_{Q_{\max} - k}$ for
$1 \le k \le K - 1$ (corrected Eq. (43)) when $2 \le K$ and $2 K \le Q_{\max} + 1$:
$$\pi_{Q_{\max}} = \pi_{Q_{\max} - k} \frac{(\lambda (1 - f))^k}{f \left(1 - (1 - \lambda)
(1 - f)\right)^{k - 1}}.$$ -/
theorem queueBalance_top_tail_pow {Qmax K : ℕ} (hK : 2 ≤ K) (h2K : 2 * K ≤ Qmax + 1)
    {lam f : ℝ} (hlam0 : lam ≠ 0) (hf0 : f ≠ 0) (hf1 : f ≠ 1)
    (hden : 1 - (1 - lam) * (1 - f) ≠ 0) {π : Fin (Qmax + 1) → ℝ}
    (hstat : IsStationaryMeasure (queueTransitionMatrix Qmax K lam f) π)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K - 1) :
    π ⟨Qmax, Nat.lt_succ_self Qmax⟩ =
      π ⟨Qmax - k, by omega⟩ *
        ((lam * (1 - f)) ^ k / (f * (1 - (1 - lam) * (1 - f)) ^ (k - 1))) := by
  have hKQ : K < Qmax := by omega
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have htop := queueBalance_top hK hKQ hlam0 hf1 hstat
      have h1f : 1 - f ≠ 0 := sub_ne_zero.mpr hf1.symm
      rw [htop]
      simp only [Nat.sub_self, pow_zero, mul_one]
      field_simp [hlam0, hf0, h1f]
      ring
    · have ihm := ih hm (le_trans (Nat.le_succ m) hkK)
      have hstep := queueBalance_upper_tail hK h2K (j := Qmax - m) (by omega) (by omega) hstat
      have hsub : Qmax - m - 1 = Qmax - (m + 1) := by omega
      have heq_step :
          π ⟨Qmax - m, by omega⟩ =
            π ⟨Qmax - (m + 1), by omega⟩ * ((lam * (1 - f)) / (1 - (1 - lam) * (1 - f))) := by
        have hstep' :
            π ⟨Qmax - m, by omega⟩ * (1 - (1 - lam) * (1 - f)) =
              π ⟨Qmax - (m + 1), by omega⟩ * (lam * (1 - f)) := by
          simpa [hsub] using hstep
        rw [← mul_div_assoc, eq_div_iff hden, hstep']
      rw [ihm, heq_step]
      have hm1 : m + 1 - 1 = m := by omega
      have hpow_m : (1 - (1 - lam) * (1 - f)) ^ m =
          (1 - (1 - lam) * (1 - f)) ^ (m - 1) * (1 - (1 - lam) * (1 - f)) := by
        conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ]
      rw [hm1, pow_succ, hpow_m]
      field_simp [hf0, hden]

/-!
### Approximated ($f = 1$) Markov chain on `Fin (K + 1)` (Appendix C, Eq. (26), Eqs. (45)--(49))
-/

/-- Approximated transition matrix on `Fin (K + 1)` assuming $f = 1$ (queue immediately
consumes $K$ packets whenever state $K$ is reached, Appendix C, Eqs. (45)--(46)):
- from $0$: $0 \to 0$ with prob $1 - \lambda$, $0 \to 1$ with prob $\lambda$ (for $K \ge 1$),
- from $i \in \{1, \dots, K - 1\}$: $i \to i$ with prob $1 - \lambda$, $i \to i + 1$ with
  prob $\lambda$,
- from $K$: $K \to 0$ with prob $1 - \lambda$, $K \to 1$ with prob $\lambda$ (when $K \ge 1$). -/
def approxQueueTransitionMatrix (K : ℕ) (lam : ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) < K then
      (if (j : ℕ) = (i : ℕ) + 1 then lam else 0) +
        (if (j : ℕ) = (i : ℕ) then 1 - lam else 0)
    else
      if 1 ≤ K then
        (if (j : ℕ) = 1 then lam else 0) +
          (if (j : ℕ) = 0 then 1 - lam else 0)
      else
        if (j : ℕ) = 0 then 1 else 0

/-- Entrywise evaluation of `approxQueueTransitionMatrix`. -/
theorem approxQueueTransitionMatrix_apply (K : ℕ) (lam : ℝ) (i j : Fin (K + 1)) :
    approxQueueTransitionMatrix K lam i j =
      if (i : ℕ) < K then
        (if (j : ℕ) = (i : ℕ) + 1 then lam else 0) +
          (if (j : ℕ) = (i : ℕ) then 1 - lam else 0)
      else
        if 1 ≤ K then
          (if (j : ℕ) = 1 then lam else 0) +
            (if (j : ℕ) = 0 then 1 - lam else 0)
        else
          if (j : ℕ) = 0 then 1 else 0 :=
  rfl

/-- `approxQueueTransitionMatrix K lam` is row-stochastic for any $K$ and $\lambda \in [0, 1]$. -/
theorem isStochasticMatrix_approxQueueTransitionMatrix (K : ℕ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ProbabilityTheory.IsStochasticMatrix (approxQueueTransitionMatrix K lam) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [approxQueueTransitionMatrix_apply]
    split_ifs <;> linarith
  · simp_rw [approxQueueTransitionMatrix_apply]
    by_cases hiK : (i : ℕ) < K
    · have hi1 : (i : ℕ) + 1 < K + 1 := Nat.succ_lt_succ hiK
      simp only [hiK, ↓reduceIte, Finset.sum_add_distrib,
        sum_ite_fin_eq_of_lt hi1, sum_ite_fin_eq_of_lt i.isLt]
      ring
    · by_cases hK : 1 ≤ K
      · have h1 : 1 < K + 1 := Nat.succ_le_succ hK
        have h0 : 0 < K + 1 := Nat.succ_pos K
        simp only [hiK, ↓reduceIte, hK, Finset.sum_add_distrib,
          sum_ite_fin_eq_of_lt h1, sum_ite_fin_eq_of_lt h0]
        ring
      · have h0 : 0 < K + 1 := Nat.succ_pos K
        simp only [hiK, ↓reduceIte, hK, sum_ite_fin_eq_of_lt h0]

/-- Closed-form steady-state distribution of the approximated Markov chain (Eq. (26), Eq. (49)):
$$\pi_0 = \frac{1 - \lambda}{K}, \qquad \pi_K = \frac{\lambda}{K}, \qquad
\pi_\ell = \frac{1}{K} \;\; (1 \le \ell < K).$$ -/
def approxQueueStationary (K : ℕ) (lam : ℝ) (j : Fin (K + 1)) : ℝ :=
  if (j : ℕ) = 0 then (1 - lam) / (K : ℝ)
  else if (j : ℕ) = K then lam / (K : ℝ)
  else 1 / (K : ℝ)

/-- Entrywise evaluation of `approxQueueStationary`. -/
theorem approxQueueStationary_apply (K : ℕ) (lam : ℝ) (j : Fin (K + 1)) :
    approxQueueStationary K lam j =
      if (j : ℕ) = 0 then (1 - lam) / (K : ℝ)
      else if (j : ℕ) = K then lam / (K : ℝ)
      else 1 / (K : ℝ) :=
  rfl

/-- `approxQueueStationary K lam` is a probability distribution (`IsProbDist`) for $K \ge 1$
and $\lambda \in [0, 1]$ (Eq. (48)). -/
theorem isProbDist_approxQueueStationary {K : ℕ} (hK : 1 ≤ K) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ProbabilityTheory.IsProbDist (approxQueueStationary K lam) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  refine ⟨fun j ↦ ?_, ?_⟩
  · dsimp only [approxQueueStationary]
    split_ifs <;> positivity [sub_nonneg.mpr hlam1]
  · rw [Fin.sum_univ_succ]
    have h0 : approxQueueStationary K lam 0 = (1 - lam) / (K : ℝ) := by
      simp [approxQueueStationary]
    rw [h0]
    have hKmem : (⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin K) ∈ Finset.univ := Finset.mem_univ _
    have hsplit_tail :
        (∑ j : Fin K, approxQueueStationary K lam (Fin.succ j)) =
          lam / (K : ℝ) + ((K - 1 : ℕ) : ℝ) * (1 / (K : ℝ)) := by
      rw [← Finset.add_sum_erase Finset.univ _ hKmem]
      have hlast : approxQueueStationary K lam (Fin.succ ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩) =
          lam / (K : ℝ) := by
        have hK0 : K ≠ 0 := by omega
        have hsucc : (Fin.succ ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin (K + 1)).val = K := by
          simp; omega
        rw [approxQueueStationary, ite_eq_right (by rw [hsucc]; exact hK0),
          ite_eq_left hsucc]
      have hmid :
          ∑ x ∈ Finset.univ.erase ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩,
              approxQueueStationary K lam (Fin.succ x) =
            ((K - 1 : ℕ) : ℝ) * (1 / (K : ℝ)) := by
        have hconst :
            ∀ x ∈ Finset.univ.erase (⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin K),
              approxQueueStationary K lam (Fin.succ x) = 1 / (K : ℝ) := by
          intro x hx
          have hx_ne := Finset.ne_of_mem_erase hx
          have hx_val : (x : ℕ) ≠ K - 1 := fun h ↦ hx_ne (Fin.ext h)
          have h1 : (Fin.succ x : Fin (K + 1)).val ≠ 0 := Nat.succ_ne_zero (x : ℕ)
          have h2 : (Fin.succ x : Fin (K + 1)).val ≠ K := by
            simp only [Fin.val_succ]
            omega
          rw [approxQueueStationary, ite_eq_right h1, ite_eq_right h2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hKmem,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hlast, hmid]
    rw [hsplit_tail]
    have hKcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub hK, Nat.cast_one]
    rw [hKcast]
    field_simp [hKpos.ne']
    ring

/-- `approxQueueStationary K lam` satisfies the stationary balance equation
$\pi \mathbf{P}_T = \pi$ for `approxQueueTransitionMatrix K lam` whenever $K \ge 1$
(Eqs. (45)--(49)). -/
theorem isStationaryMeasure_approxQueueStationary {K : ℕ} (hK : 1 ≤ K) (lam : ℝ) :
    IsStationaryMeasure (approxQueueTransitionMatrix K lam) (approxQueueStationary K lam) := by
  rw [isStationaryMeasure_iff]
  ext j
  rw [Matrix.vecMul, dotProduct]
  by_cases hj0 : (j : ℕ) = 0
  · have hj_eq0 : j = 0 := Fin.ext hj0
    subst hj_eq0
    let i₀ : Fin (K + 1) := 0
    let iK : Fin (K + 1) := ⟨K, Nat.lt_succ_self K⟩
    have hK0 : K ≠ 0 := by omega
    have hsum :
        (∑ i : Fin (K + 1),
            approxQueueStationary K lam i * approxQueueTransitionMatrix K lam i 0) =
          approxQueueStationary K lam i₀ * (1 - lam) +
            approxQueueStationary K lam iK * (1 - lam) := by
      refine fin_sum_ite_two (j₀ := i₀) (j₁ := iK)
        (fun h ↦ hK0 (congrArg Fin.val h).symm) _ _ _ ?_ ?_ ?_
      · rw [approxQueueTransitionMatrix_apply]
        have h0K : (0 : ℕ) < K := hK
        have hn1 : (0 : ℕ) ≠ 0 + 1 := by omega
        change approxQueueStationary K lam i₀ *
            (if (0 : ℕ) < K then (if (0 : ℕ) = 0 + 1 then lam else 0) +
              (if (0 : ℕ) = 0 then 1 - lam else 0) else _) = _
        rw [ite_eq_left h0K, ite_eq_right hn1, ite_eq_left rfl, zero_add]
      · rw [approxQueueTransitionMatrix_apply]
        have hKK : ¬ (iK : ℕ) < K := by simp [iK]
        have h01 : (0 : ℕ) ≠ 1 := by omega
        rw [Fin.val_zero, ite_eq_right hKK, ite_eq_left hK, ite_eq_right h01, ite_eq_left rfl,
          zero_add]
      · intro i hi0 hiK
        have hi0v : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hiKv : (i : ℕ) ≠ K := fun h ↦ hiK (Fin.ext h)
        have hi_lt : (i : ℕ) < K := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hiKv
        rw [approxQueueTransitionMatrix_apply, ite_eq_left hi_lt]
        have hn1 : (0 : ℕ) ≠ (i : ℕ) + 1 := by omega
        have hn2 : (0 : ℕ) ≠ (i : ℕ) := hi0v.symm
        rw [Fin.val_zero, ite_eq_right hn1, ite_eq_right hn2, add_zero, mul_zero]
    rw [hsum]
    simp only [approxQueueStationary, i₀, iK, Fin.val_zero, ↓reduceIte, hK0]
    ring
  · by_cases hj1 : (j : ℕ) = 1
    · by_cases hK1 : K = 1
      · subst hK1
        have hj_eq1 : j = 1 := Fin.ext hj1
        subst hj_eq1
        rw [Fin.sum_univ_two]
        simp only [approxQueueTransitionMatrix_apply, approxQueueStationary,
          Fin.val_zero, Fin.val_one, zero_lt_one, ↓reduceIte, le_refl, lt_self_iff_false,
          one_ne_zero]
        ring
      · have hK2 : 2 ≤ K := by omega
        let i₀ : Fin (K + 1) := 0
        let i₁ : Fin (K + 1) := ⟨1, Nat.succ_lt_succ (by omega)⟩
        let iK : Fin (K + 1) := ⟨K, Nat.lt_succ_self K⟩
        have hsum :
            (∑ i : Fin (K + 1),
                approxQueueStationary K lam i * approxQueueTransitionMatrix K lam i j) =
              approxQueueStationary K lam i₀ * lam +
                approxQueueStationary K lam i₁ * (1 - lam) +
                approxQueueStationary K lam iK * lam := by
          refine fin_sum_ite_three (j₀ := i₀) (j₁ := i₁) (j₂ := iK)
            (fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega)
            (fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, iK] at this; omega)
            (fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, iK] at this; omega)
            _ _ _ _ ?_ ?_ ?_ ?_
          · rw [approxQueueTransitionMatrix_apply, ite_eq_left (by dsimp [i₀]; exact hK)]
            have he1 : (j : ℕ) = (i₀ : ℕ) + 1 := by dsimp [i₀]; omega
            have hn2 : (j : ℕ) ≠ (i₀ : ℕ) := by dsimp [i₀]; omega
            rw [ite_eq_left he1, ite_eq_right hn2, add_zero]
          · have h1K : (i₁ : ℕ) < K := by dsimp [i₁]; omega
            rw [approxQueueTransitionMatrix_apply, ite_eq_left h1K]
            have hn1 : (j : ℕ) ≠ (i₁ : ℕ) + 1 := by dsimp [i₁]; omega
            have he2 : (j : ℕ) = (i₁ : ℕ) := by dsimp [i₁]; omega
            rw [ite_eq_right hn1, ite_eq_left he2, zero_add]
          · rw [approxQueueTransitionMatrix_apply, ite_eq_right (by dsimp [iK]; exact lt_irrefl K),
              ite_eq_left hK, ite_eq_left hj1, ite_eq_right hj0, add_zero]
          · intro i hi0 hi1 hiK
            have hiv0 : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
            have hiv1 : (i : ℕ) ≠ 1 := fun h ↦ hi1 (Fin.ext h)
            have hivK : (i : ℕ) ≠ K := fun h ↦ hiK (Fin.ext h)
            have hlt : (i : ℕ) < K := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hivK
            have hn1 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
            have hn2 : (j : ℕ) ≠ (i : ℕ) := by omega
            rw [approxQueueTransitionMatrix_apply, ite_eq_left hlt, ite_eq_right hn1,
              ite_eq_right hn2, add_zero, mul_zero]
        rw [hsum]
        have hK0 : K ≠ 0 := by omega
        have h1K : (1 : ℕ) ≠ K := by omega
        simp only [approxQueueStationary, i₀, i₁, iK, Fin.val_zero, ↓reduceIte, one_ne_zero,
          h1K, hK0, hj1]
        ring
    · have hj2 : 2 ≤ (j : ℕ) := by omega
      have hjm1 : (j : ℕ) - 1 < K := by omega
      let i₁ : Fin (K + 1) := ⟨(j : ℕ) - 1, Nat.lt_succ_of_le hjm1.le⟩
      have hsum :
          (∑ i : Fin (K + 1),
              approxQueueStationary K lam i * approxQueueTransitionMatrix K lam i j) =
            approxQueueStationary K lam i₁ * lam +
              (if (j : ℕ) < K then approxQueueStationary K lam j * (1 - lam) else 0) := by
        refine fin_sum_ite_two (j₀ := i₁) (j₁ := j)
          (fun h ↦ by have := congrArg Fin.val h; dsimp [i₁] at this; omega) _ _ _ ?_ ?_ ?_
        · rw [approxQueueTransitionMatrix_apply, ite_eq_left (by dsimp [i₁]; exact hjm1)]
          have heq : (j : ℕ) = (i₁ : ℕ) + 1 := by dsimp [i₁]; omega
          have hne' : (j : ℕ) ≠ (i₁ : ℕ) := by dsimp [i₁]; omega
          rw [ite_eq_left heq, ite_eq_right hne', add_zero]
        · rw [approxQueueTransitionMatrix_apply]
          by_cases hjK : (j : ℕ) < K
          · have hne : (j : ℕ) ≠ (j : ℕ) + 1 := by omega
            rw [ite_eq_left hjK, ite_eq_right hne, ite_eq_left rfl, zero_add, ite_eq_left hjK]
          · rw [ite_eq_right hjK, ite_eq_left hK, ite_eq_right hj1, ite_eq_right hj0,
              add_zero, mul_zero, ite_eq_right hjK]
        · intro i him1 hij
          have hiv2 : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
          have hiv1 : (i : ℕ) ≠ (j : ℕ) - 1 := fun h ↦ him1 (Fin.ext h)
          rw [approxQueueTransitionMatrix_apply]
          by_cases hiK : (i : ℕ) < K
          · have hn1 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
            have hn2 : (j : ℕ) ≠ (i : ℕ) := hiv2.symm
            rw [ite_eq_left hiK, ite_eq_right hn1, ite_eq_right hn2, add_zero, mul_zero]
          · rw [ite_eq_right hiK, ite_eq_left hK, ite_eq_right hj1, ite_eq_right hj0,
              add_zero, mul_zero]
      rw [hsum]
      by_cases hjK : (j : ℕ) < K
      · have hK0 : K ≠ 0 := by omega
        have hm1_0 : (j : ℕ) - 1 ≠ 0 := by omega
        have hm1_K : (j : ℕ) - 1 ≠ K := by omega
        rw [ite_eq_left hjK, approxQueueStationary, ite_eq_right hm1_0,
          ite_eq_right hm1_K, approxQueueStationary, ite_eq_right hj0,
          ite_eq_right hjK.ne]
        ring
      · have hj_eq : (j : ℕ) = K := by have := j.isLt; omega
        have hK0 : K ≠ 0 := by omega
        have hm1_0 : (j : ℕ) - 1 ≠ 0 := by omega
        have hm1_K : (j : ℕ) - 1 ≠ K := by omega
        rw [ite_eq_right hjK, add_zero, approxQueueStationary, ite_eq_right hm1_0,
          ite_eq_right hm1_K, approxQueueStationary, ite_eq_right hj0,
          ite_eq_left hj_eq]
        ring

private lemma approxQueueTransitionMatrix_pow_reach_zero {K : ℕ} (hK : 1 ≤ K) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (x : Fin (K + 1)) :
    ∃ n : ℕ, 0 < (approxQueueTransitionMatrix K lam ^ n) x 0 := by
  have hStoch := isStochasticMatrix_approxQueueTransitionMatrix K hlam0.le hlam1.le
  have hnonneg : ∀ (m : ℕ) (a b : Fin (K + 1)),
      0 ≤ (approxQueueTransitionMatrix K lam ^ m) a b := by
    intro m a b
    induction m generalizing a b with
    | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih a k) (hStoch.nonneg k b)
  have hstep : ∀ (a : Fin (K + 1)) (ha : (a : ℕ) < K),
      0 < approxQueueTransitionMatrix K lam a ⟨(a : ℕ) + 1, Nat.succ_lt_succ ha⟩ := by
    intro a ha
    rw [approxQueueTransitionMatrix_apply]
    have hne : (a : ℕ) + 1 ≠ (a : ℕ) := by omega
    simp [ha, hlam0]
  have hreach_top : ∀ d : ℕ, ∀ a : Fin (K + 1), (a : ℕ) + d = K →
      0 < (approxQueueTransitionMatrix K lam ^ d) a ⟨K, Nat.lt_succ_self K⟩ := by
    intro d
    induction d with
    | zero =>
      intro a ha
      have ha_eq : a = ⟨K, Nat.lt_succ_self K⟩ := Fin.ext ha
      subst ha_eq
      rw [pow_zero, Matrix.one_apply_eq]
      exact zero_lt_one
    | succ d ih =>
      intro a ha
      have haK : (a : ℕ) < K := by omega
      let a' : Fin (K + 1) := ⟨(a : ℕ) + 1, Nat.succ_lt_succ haK⟩
      have ha' : (a' : ℕ) + d = K := by simp [a']; omega
      rw [pow_succ', Matrix.mul_apply]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k ↦
        approxQueueTransitionMatrix K lam a k *
          (approxQueueTransitionMatrix K lam ^ d) k ⟨K, Nat.lt_succ_self K⟩)
        (fun k _ ↦ mul_nonneg (hStoch.nonneg a k) (hnonneg d k _)) (Finset.mem_univ a'))
      exact mul_pos (hstep a haK) (ih a' ha')
  have htop_zero : 0 < approxQueueTransitionMatrix K lam ⟨K, Nat.lt_succ_self K⟩ 0 := by
    rw [approxQueueTransitionMatrix_apply]
    have h01 : (0 : ℕ) ≠ 1 := by omega
    simp [hK, sub_pos.mpr hlam1]
  refine ⟨K - (x : ℕ) + 1, ?_⟩
  rw [pow_succ, Matrix.mul_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k ↦
    (approxQueueTransitionMatrix K lam ^ (K - (x : ℕ))) x k *
      approxQueueTransitionMatrix K lam k 0)
    (fun k _ ↦ mul_nonneg (hnonneg _ x k) (hStoch.nonneg k 0))
    (Finset.mem_univ ⟨K, Nat.lt_succ_self K⟩))
  exact mul_pos (hreach_top (K - (x : ℕ)) x (by have := x.isLt; omega)) htop_zero

/-- For $K \ge 1$ and $0 < \lambda < 1$, `approxQueueTransitionMatrix K lam` is unichain
(`Matrix.IsUnichain`), so `approxQueueStationary K lam` is its unique stationary probability
distribution and attracts every initial distribution in Cesàro mean (and pointwise when aperiodic)
(Eqs. (44), (49)). -/
theorem isUnichain_approxQueueTransitionMatrix {K : ℕ} (hK : 1 ≤ K) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (approxQueueTransitionMatrix K lam).IsUnichain := by
  have hStoch := isStochasticMatrix_approxQueueTransitionMatrix K hlam0.le hlam1.le
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  exact ⟨0, approxQueueTransitionMatrix_pow_reach_zero hK hlam0 hlam1⟩

/-- Uniqueness and Cesàro power convergence $\frac{1}{n} \sum_{m < n} \mathbf{\Pi}^{(0)}
\mathbf{P}_T^m \to \mathbf{\Pi}$ of the closed-form stationary distribution
`approxQueueStationary K lam` (Eqs. (26), (44), (49)). -/
theorem approxQueueStationary_unique {K : ℕ} (hK : 1 ≤ K) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (isUnichain_approxQueueTransitionMatrix hK hlam0 hlam1).stationary =
      approxQueueStationary K lam ∧
    (∀ μ : Fin (K + 1) → ℝ, ProbabilityTheory.IsProbDist μ →
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) • ∑ m ∈ Finset.range n,
        μ ᵥ* (approxQueueTransitionMatrix K lam ^ m)) atTop
        (𝓝 (approxQueueStationary K lam))) := by
  have hU := isUnichain_approxQueueTransitionMatrix hK hlam0 hlam1
  have hstat_eq : hU.stationary = approxQueueStationary K lam :=
    (hU.eq_stationary (isProbDist_approxQueueStationary hK hlam0.le hlam1.le)
      (isStationaryMeasure_approxQueueStationary hK lam)).symm
  refine ⟨hstat_eq, fun μ hμ ↦ ?_⟩
  rw [← hstat_eq]
  exact hU.tendsto_cesaro_vecMul_pow_of_isProbDist hμ

/-- Explicit verification of the Appendix C balance identities Eqs. (45)--(47) for
`approxQueueStationary K lam` when $2 \le K$ and $\lambda \ne 1$:
- Eq. (45): $\pi_K = \pi_0 \frac{\lambda}{1 - \lambda}$;
- Eq. (46): $\pi_1 = \pi_0 + \pi_K = \frac{\pi_0}{1 - \lambda}$, $\pi_k = \pi_{k - 1}$ for
  $2 \le k \le K - 1$, and $\pi_K = \pi_{K - 1} \lambda$;
- Eq. (47): $\pi_\ell = \pi_K / \lambda$ for $1 \le \ell \le K - 1$ (when $\lambda \ne 0$). -/
theorem approxQueueStationary_balance_eqs {K : ℕ} (hK : 2 ≤ K) {lam : ℝ} (hlam1 : lam ≠ 1) :
    let π := approxQueueStationary K lam
    π ⟨K, Nat.lt_succ_self K⟩ = π 0 * (lam / (1 - lam)) ∧
      π ⟨1, by omega⟩ = π 0 + π ⟨K, Nat.lt_succ_self K⟩ ∧
      π ⟨1, by omega⟩ = π 0 / (1 - lam) ∧
      (∀ k : ℕ, 2 ≤ k → (hk : k < K) →
        π ⟨k, Nat.lt_succ_of_le hk.le⟩ = π ⟨k - 1, by omega⟩) ∧
      π ⟨K, Nat.lt_succ_self K⟩ = π ⟨K - 1, by omega⟩ * lam ∧
      (lam ≠ 0 → ∀ l : ℕ, 1 ≤ l → (hl : l < K) →
        π ⟨l, Nat.lt_succ_of_le hl.le⟩ = π ⟨K, Nat.lt_succ_self K⟩ / lam) := by
  dsimp only
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.symm
  have hK0 : K ≠ 0 := by omega
  have h1K : (1 : ℕ) ≠ K := by omega
  have hKm1_0 : K - 1 ≠ 0 := by omega
  have hKm1_K : K - 1 ≠ K := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [approxQueueStationary_apply, approxQueueStationary_apply]
    simp only [hK0, ↓reduceIte, Fin.val_zero]
    field_simp [h1lam]
  · rw [approxQueueStationary_apply, approxQueueStationary_apply, approxQueueStationary_apply]
    simp only [one_ne_zero, h1K, ↓reduceIte, Fin.val_zero, hK0]
    ring
  · rw [approxQueueStationary_apply, approxQueueStationary_apply]
    simp only [one_ne_zero, h1K, ↓reduceIte, Fin.val_zero]
    field_simp [h1lam]
  · intro k hk2 hkK
    have hk0 : k ≠ 0 := by omega
    have hkm0 : k - 1 ≠ 0 := by omega
    have hkmK : k - 1 ≠ K := by omega
    rw [approxQueueStationary_apply, approxQueueStationary_apply]
    simp only [hk0, hkK.ne, hkm0, hkmK, ↓reduceIte]
  · rw [approxQueueStationary_apply, approxQueueStationary_apply]
    simp only [hK0, ↓reduceIte, hKm1_0, hKm1_K]
    ring
  · intro hlam0 l hl1 hlK
    have hl0 : l ≠ 0 := by omega
    rw [approxQueueStationary_apply, approxQueueStationary_apply]
    simp only [hl0, hlK.ne, hK0, ↓reduceIte]
    field_simp [hlam0]

end Papers.arxiv_2110_08707
