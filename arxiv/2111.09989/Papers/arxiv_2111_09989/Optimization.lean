module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Optimization Structure and KL Budgets for Sequential Anomaly Detection

This module formalizes the Kullback-Leibler information summaries, effective sampling budgets,
optimal asymptotic sampling proportions $(x_A, y_A)$ and $c_i^*(A)$, and full-sampling threshold
$Q_A$ from Sections 5.1–5.2 and Proposition 5.2 of `arxiv.tex`.

## Main declarations

- **KL summaries and effective budgets**: `minAnomKL`, `harmAnomKL`, `anomBudget`, `minNullKL`,
  `harmNullKL`, `nullBudget`, `klRatio`, with `anomBudget_eq_card_mul_div`, `one_le_anomBudget`,
  `anomBudget_le_card`, `one_le_nullBudget`, `nullBudget_le_card_compl`, and `klRatio_pos`.
- **Optimal sampling proportions and full-sampling threshold**: `xOpt`, `yOpt`, `cStar`,
  `fullSamplingThreshold`, `asympDenom`, with `_def` and all nine branch equations, `[0, 1]`
  bounds (`xOpt_mem_Icc`, `yOpt_mem_Icc`, `cStar_mem_Icc`), positivity (`xOpt_pos_or_yOpt_pos`,
  `xOpt_pos_of_l_lt_card`, `yOpt_pos_of_card_lt_u`, `cStar_pos_iff_mem`), monotonicity
  (`xOpt_mono_K`, `yOpt_mono_K`), `sum_cStar_eq`, `one_le_fullSamplingThreshold`,
  `fullSamplingThreshold_le_M`, `fullSamplingThreshold_eq_sInf`,
  `xOpt_mul_add_yOpt_mul_eq_K_iff`, and `asympDenom_eq_M_iff`.

## Source correspondence

Covers `arxiv.tex` Section 5.1 (`\label{KL_A}`, equations `(26)`–`(28)`, lines 443–460), Theorem
5.1 formulas
(`\label{LB_gap}`–`\label{LB_gap_int_12}`, equations `(30)`–`(39)`, lines 479–598), Remarks
(equations `(40)`–`(44)`, lines 608–678), Section 5.3 (`\label{Q_equiv}`–`\label{Q2}`, equations
`(48)`–`(50)`, lines 766–779), and Proposition 5.2 (`\label{propo:prob_ao2}`, lines 795–812).

## Formalization Notes

In `arxiv.tex` (arXiv:2111.09989), the formulas `(35)`–`(36)`
(`\label{LB_gap_int_1}`, $|A| = \ell > 0, r > 1$) and `(38)`–`(39)`
(`\label{LB_gap_int_11}`, $|A| = u < M, r < 1$) match the
Appendix C max-min optimization problem under the slope conditions
$\hat{K}_A \le \theta_A \check{K}_A$ (or $z_A \ge 1$ and $K \ge \check{K}_A + \hat{K}_A / z_A$)
and $\theta_A \check{K}_A \le \hat{K}_A$ (or $w_A \ge 1$ and $K \ge \hat{K}_A + \check{K}_A / w_A$),
respectively. All algebraic and threshold identities in Sections 5.1–5.2 and Proposition 5.2
hold unconditionally for `xOpt` and `yOpt` as written here.
-/

@[expose] public section

namespace Papers.arxiv_2111_09989

section KLSummaries

variable {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))

/-- Minimum anomalous KL divergence $I_A^* = \min_{i \in A} I_i$ (`0` when `A = ∅`). -/
noncomputable def minAnomKL : ℝ :=
  if h : A.Nonempty then A.inf' h I else 0

theorem minAnomKL_def : minAnomKL I A = if h : A.Nonempty then A.inf' h I else 0 := rfl

@[simp]
theorem minAnomKL_empty : minAnomKL I ∅ = 0 := by simp [minAnomKL_def]

theorem minAnomKL_of_nonempty (h : A.Nonempty) : minAnomKL I A = A.inf' h I := by
  simp [minAnomKL_def, h]

/-- Harmonic mean of anomalous KL divergences $I_A = |A| / \sum_{i \in A} I_i^{-1}$. -/
noncomputable def harmAnomKL : ℝ :=
  (A.card : ℝ) / ∑ i ∈ A, (I i)⁻¹

theorem harmAnomKL_def : harmAnomKL I A = (A.card : ℝ) / ∑ i ∈ A, (I i)⁻¹ := rfl

@[simp]
theorem harmAnomKL_empty : harmAnomKL I ∅ = 0 := by simp [harmAnomKL_def]

/-- Effective anomalous sampling budget $\hat{K}_A = \sum_{i \in A} I_A^* / I_i$. -/
noncomputable def anomBudget : ℝ :=
  ∑ i ∈ A, minAnomKL I A / I i

theorem anomBudget_def : anomBudget I A = ∑ i ∈ A, minAnomKL I A / I i := rfl

@[simp]
theorem anomBudget_empty : anomBudget I ∅ = 0 := by simp [anomBudget_def]

/-- Minimum null KL divergence $J_A^* = \min_{j \notin A} J_j$ (`0` when `A = Finset.univ`). -/
noncomputable def minNullKL : ℝ := minAnomKL J Aᶜ

theorem minNullKL_def : minNullKL J A = minAnomKL J Aᶜ := rfl

@[simp]
theorem minNullKL_univ : minNullKL J Finset.univ = 0 := by simp [minNullKL_def]

/-- Harmonic mean of null KL divergences $J_A = |A^c| / \sum_{j \notin A} J_j^{-1}$. -/
noncomputable def harmNullKL : ℝ := harmAnomKL J Aᶜ

theorem harmNullKL_def : harmNullKL J A = harmAnomKL J Aᶜ := rfl

@[simp]
theorem harmNullKL_univ : harmNullKL J Finset.univ = 0 := by simp [harmNullKL_def]

/-- Effective null sampling budget $\check{K}_A = \sum_{j \notin A} J_A^* / J_j$. -/
noncomputable def nullBudget : ℝ := anomBudget J Aᶜ

theorem nullBudget_def : nullBudget J A = anomBudget J Aᶜ := rfl

@[simp]
theorem nullBudget_univ : nullBudget J Finset.univ = 0 := by simp [nullBudget_def]

/-- Ratio $\theta_A = I_A^* / J_A^*$ of minimum anomalous to minimum null KL divergence. -/
noncomputable def klRatio : ℝ := minAnomKL I A / minNullKL J A

theorem klRatio_def : klRatio I J A = minAnomKL I A / minNullKL J A := rfl

variable {I J A}

theorem minAnomKL_le {i : Fin M} (hi : i ∈ A) : minAnomKL I A ≤ I i := by
  rw [minAnomKL_of_nonempty I A ⟨i, hi⟩]
  exact Finset.inf'_le I hi

theorem exists_mem_minAnomKL (hA : A.Nonempty) : ∃ i ∈ A, I i = minAnomKL I A := by
  rw [minAnomKL_of_nonempty I A hA]
  rcases Finset.exists_mem_eq_inf' hA I with ⟨i, hi, heq⟩
  exact ⟨i, hi, heq.symm⟩

theorem minAnomKL_pos (hA : A.Nonempty) (hI : ∀ i, 0 < I i) : 0 < minAnomKL I A := by
  rw [minAnomKL_of_nonempty I A hA, Finset.lt_inf'_iff]; exact fun i _ ↦ hI i

theorem minAnomKL_nonneg (hI : ∀ i, 0 ≤ I i) : 0 ≤ minAnomKL I A := by
  by_cases hA : A.Nonempty
  · rw [minAnomKL_of_nonempty I A hA, Finset.le_inf'_iff]; exact fun i _ ↦ hI i
  · simp [minAnomKL_def, hA]

theorem harmAnomKL_pos (hA : A.Nonempty) (hI : ∀ i, 0 < I i) : 0 < harmAnomKL I A := by
  rw [harmAnomKL_def]
  exact div_pos (Nat.cast_pos.2 hA.card_pos) (Finset.sum_pos (fun i _ ↦ inv_pos.2 (hI i)) hA)

theorem anomBudget_eq_card_mul_div (hA : A.Nonempty) (hI : ∀ i, 0 < I i) :
    anomBudget I A = (A.card : ℝ) * (minAnomKL I A / harmAnomKL I A) := by
  rw [anomBudget_def, harmAnomKL_def]
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hA.card_pos.ne'
  have hsum : ∑ i ∈ A, (I i)⁻¹ ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ inv_pos.2 (hI i)) hA).ne'
  simp_rw [div_eq_mul_inv]
  rw [← Finset.mul_sum]
  field_simp [hcard, hsum]

theorem one_le_anomBudget (hA : A.Nonempty) (hI : ∀ i, 0 < I i) : 1 ≤ anomBudget I A := by
  rcases exists_mem_minAnomKL hA with ⟨i₀, hi₀, hmin⟩
  rw [anomBudget_def]
  calc 1 = minAnomKL I A / I i₀ := by rw [← hmin, div_self (hI i₀).ne']
    _ ≤ ∑ i ∈ A, minAnomKL I A / I i :=
      Finset.single_le_sum
        (fun i _ ↦ div_nonneg (minAnomKL_nonneg fun k ↦ (hI k).le) (hI i).le) hi₀

theorem anomBudget_pos (hA : A.Nonempty) (hI : ∀ i, 0 < I i) : 0 < anomBudget I A :=
  lt_of_lt_of_le zero_lt_one (one_le_anomBudget hA hI)

theorem anomBudget_nonneg (hI : ∀ i, 0 < I i) : 0 ≤ anomBudget I A := by
  rw [anomBudget_def]
  exact Finset.sum_nonneg fun i _ ↦ div_nonneg (minAnomKL_nonneg fun k ↦ (hI k).le) (hI i).le

theorem anomBudget_le_card (hI : ∀ i, 0 < I i) : anomBudget I A ≤ (A.card : ℝ) := by
  rw [anomBudget_def]
  calc ∑ i ∈ A, minAnomKL I A / I i ≤ ∑ _i ∈ A, (1 : ℝ) :=
        Finset.sum_le_sum fun i hi ↦ (div_le_one (hI i)).2 (minAnomKL_le hi)
    _ = (A.card : ℝ) := by simp

theorem minNullKL_le {j : Fin M} (hj : j ∉ A) : minNullKL J A ≤ J j :=
  minAnomKL_le (Finset.mem_compl.2 hj)

theorem exists_mem_compl_minNullKL (hAc : Aᶜ.Nonempty) : ∃ j ∉ A, J j = minNullKL J A := by
  rcases exists_mem_minAnomKL (I := J) hAc with ⟨j, hj, hmin⟩
  exact ⟨j, Finset.mem_compl.1 hj, hmin⟩

theorem minNullKL_pos (hAc : Aᶜ.Nonempty) (hJ : ∀ i, 0 < J i) : 0 < minNullKL J A :=
  minAnomKL_pos hAc hJ

theorem minNullKL_nonneg (hJ : ∀ i, 0 ≤ J i) : 0 ≤ minNullKL J A := minAnomKL_nonneg hJ

theorem harmNullKL_pos (hAc : Aᶜ.Nonempty) (hJ : ∀ i, 0 < J i) : 0 < harmNullKL J A :=
  harmAnomKL_pos hAc hJ

theorem one_le_nullBudget (hAc : Aᶜ.Nonempty) (hJ : ∀ i, 0 < J i) : 1 ≤ nullBudget J A :=
  one_le_anomBudget hAc hJ

theorem nullBudget_pos (hAc : Aᶜ.Nonempty) (hJ : ∀ i, 0 < J i) : 0 < nullBudget J A :=
  anomBudget_pos hAc hJ

theorem nullBudget_nonneg (hJ : ∀ i, 0 < J i) : 0 ≤ nullBudget J A := anomBudget_nonneg hJ

theorem nullBudget_le_card_compl (hJ : ∀ i, 0 < J i) : nullBudget J A ≤ (Aᶜ.card : ℝ) :=
  anomBudget_le_card hJ

theorem anomBudget_add_nullBudget_le (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) :
    anomBudget I A + nullBudget J A ≤ (M : ℝ) := by
  have h1 := anomBudget_le_card (A := A) hI
  have h2 := nullBudget_le_card_compl (A := A) hJ
  have hcard : (A.card : ℝ) + (Aᶜ.card : ℝ) = (M : ℝ) := by
    exact_mod_cast (by
      rw [Finset.card_compl, Fintype.card_fin, Nat.add_sub_cancel' (by
        simpa using Finset.card_le_univ A)] : A.card + Aᶜ.card = M)
  linarith

theorem klRatio_pos (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) : 0 < klRatio I J A :=
  div_pos (minAnomKL_pos hA hI) (minNullKL_pos hAc hJ)

end KLSummaries

section OptimalParameters

/-- Optimal anomalous sampling scaling parameter $x_A(r, \ell, u, K)$ matching equations
`(31)`–`(39)` (`\label{xy_gap1}`–`\label{LB_gap_int_12}`) of the source paper (`Theorem 5.1`). -/
noncomputable def xOpt (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r K : ℝ) : ℝ :=
  let Ka := anomBudget I A
  let Kc := nullBudget J A
  let θ := klRatio I J A
  if l = u then
    if Ka ≤ θ * Kc then min (K / Ka) 1 else min (max (K - Kc) 0 / Ka) 1
  else if l < A.card ∧ A.card < u then
    min (min (K / (Ka + (θ / r) * Kc)) (r / θ)) 1
  else if A.card = l then
    if l = 0 ∨ r ≤ 1 then 0
    else
      let z := θ / (r - 1)
      if 1 ≤ z ∨ K ≤ Ka + z * Kc then min (min (K / (Ka + z * Kc)) (1 / z)) 1 else 1
  else if A.card = u then
    if u = M ∨ 1 ≤ r then min (K / Ka) 1
    else
      let w := (1 / θ) / (1 / r - 1)
      if 1 ≤ w ∨ K ≤ Kc + w * Ka then min (min (K / (Ka + (1 / w) * Kc)) w) 1
      else min ((K - Kc) / Ka) 1
  else 0

/-- Optimal null sampling scaling parameter $y_A(r, \ell, u, K)$ matching equations
`(31)`–`(39)` (`\label{xy_gap1}`–`\label{LB_gap_int_12}`) of the source paper (`Theorem 5.1`). -/
noncomputable def yOpt (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r K : ℝ) : ℝ :=
  let Ka := anomBudget I A
  let Kc := nullBudget J A
  let θ := klRatio I J A
  if l = u then
    if Ka ≤ θ * Kc then min (max (K - Ka) 0 / Kc) 1 else min (K / Kc) 1
  else if l < A.card ∧ A.card < u then
    min (min (K / (Kc + (r / θ) * Ka)) (θ / r)) 1
  else if A.card = l then
    if l = 0 ∨ r ≤ 1 then min (K / Kc) 1
    else
      let z := θ / (r - 1)
      if 1 ≤ z ∨ K ≤ Ka + z * Kc then min (min (K / (Kc + (1 / z) * Ka)) z) 1
      else min ((K - Ka) / Kc) 1
  else if A.card = u then
    if u = M ∨ 1 ≤ r then 0
    else
      let w := (1 / θ) / (1 / r - 1)
      if 1 ≤ w ∨ K ≤ Kc + w * Ka then min (min (K / (Kc + w * Ka)) (1 / w)) 1 else 1
  else 0

theorem xOpt_def (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M)) (r K : ℝ) :
    xOpt l u I J A r K =
      let Ka := anomBudget I A
      let Kc := nullBudget J A
      let θ := klRatio I J A
      if l = u then
        if Ka ≤ θ * Kc then min (K / Ka) 1 else min (max (K - Kc) 0 / Ka) 1
      else if l < A.card ∧ A.card < u then
        min (min (K / (Ka + (θ / r) * Kc)) (r / θ)) 1
      else if A.card = l then
        if l = 0 ∨ r ≤ 1 then 0
        else
          let z := θ / (r - 1)
          if 1 ≤ z ∨ K ≤ Ka + z * Kc then min (min (K / (Ka + z * Kc)) (1 / z)) 1 else 1
      else if A.card = u then
        if u = M ∨ 1 ≤ r then min (K / Ka) 1
        else
          let w := (1 / θ) / (1 / r - 1)
          if 1 ≤ w ∨ K ≤ Kc + w * Ka then min (min (K / (Ka + (1 / w) * Kc)) w) 1
          else min ((K - Kc) / Ka) 1
      else 0 := rfl

theorem yOpt_def (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M)) (r K : ℝ) :
    yOpt l u I J A r K =
      let Ka := anomBudget I A
      let Kc := nullBudget J A
      let θ := klRatio I J A
      if l = u then
        if Ka ≤ θ * Kc then min (max (K - Ka) 0 / Kc) 1 else min (K / Kc) 1
      else if l < A.card ∧ A.card < u then
        min (min (K / (Kc + (r / θ) * Ka)) (θ / r)) 1
      else if A.card = l then
        if l = 0 ∨ r ≤ 1 then min (K / Kc) 1
        else
          let z := θ / (r - 1)
          if 1 ≤ z ∨ K ≤ Ka + z * Kc then min (min (K / (Kc + (1 / z) * Ka)) z) 1
          else min ((K - Ka) / Kc) 1
      else if A.card = u then
        if u = M ∨ 1 ≤ r then 0
        else
          let w := (1 / θ) / (1 / r - 1)
          if 1 ≤ w ∨ K ≤ Kc + w * Ka then min (min (K / (Kc + w * Ka)) (1 / w)) 1 else 1
      else 0 := rfl

section BranchEquations

variable {l u M : ℕ} {I J : Fin M → ℝ} {A : Finset (Fin M)} {r K : ℝ}

theorem xOpt_eq_of_eq_le (hlu : l = u) (h : anomBudget I A ≤ klRatio I J A * nullBudget J A) :
    xOpt l u I J A r K = min (K / anomBudget I A) 1 := by
  rw [xOpt_def, ite_eq_left hlu, ite_eq_left h]

theorem xOpt_eq_of_eq_gt (hlu : l = u) (h : klRatio I J A * nullBudget J A < anomBudget I A) :
    xOpt l u I J A r K = min (max (K - nullBudget J A) 0 / anomBudget I A) 1 := by
  rw [xOpt_def, ite_eq_left hlu, ite_eq_right (not_le.2 h)]

theorem xOpt_eq_of_lt_lt (hlu : l < u) (hlA : l < A.card) (hAu : A.card < u) :
    xOpt l u I J A r K =
      min (min (K / (anomBudget I A + (klRatio I J A / r) * nullBudget J A)) (r / klRatio I J A))
        1 := by
  rw [xOpt_def, ite_eq_right hlu.ne, ite_eq_left ⟨hlA, hAu⟩]

theorem xOpt_eq_of_card_eq_l_le (hlu : l < u) (hAl : A.card = l) (h : l = 0 ∨ r ≤ 1) :
    xOpt l u I J A r K = 0 := by
  rw [xOpt_def, ite_eq_right hlu.ne, ite_eq_right (by omega), ite_eq_left hAl, ite_eq_left h]

theorem xOpt_eq_of_card_eq_l_gt_le (hlu : l < u) (hAl : A.card = l) (hl0 : 0 < l) (hr : 1 < r)
    (h : 1 ≤ klRatio I J A / (r - 1) ∨
      K ≤ anomBudget I A + (klRatio I J A / (r - 1)) * nullBudget J A) :
    xOpt l u I J A r K =
      min (min (K / (anomBudget I A + (klRatio I J A / (r - 1)) * nullBudget J A))
        (1 / (klRatio I J A / (r - 1)))) 1 := by
  rw [xOpt_def, ite_eq_right hlu.ne, ite_eq_right (by omega), ite_eq_left hAl,
    ite_eq_right (not_or.2 ⟨hl0.ne', not_le.2 hr⟩), ite_eq_left h]

theorem xOpt_eq_of_card_eq_l_gt_gt (hlu : l < u) (hAl : A.card = l) (hl0 : 0 < l) (hr : 1 < r)
    (hz : klRatio I J A / (r - 1) < 1)
    (hK : anomBudget I A + (klRatio I J A / (r - 1)) * nullBudget J A < K) :
    xOpt l u I J A r K = 1 := by
  rw [xOpt_def, ite_eq_right hlu.ne, ite_eq_right (by omega), ite_eq_left hAl,
    ite_eq_right (not_or.2 ⟨hl0.ne', not_le.2 hr⟩),
    ite_eq_right (not_or.2 ⟨not_le.2 hz, not_le.2 hK⟩)]

theorem xOpt_eq_of_card_eq_u_ge (hlu : l < u) (hAu : A.card = u) (h : u = M ∨ 1 ≤ r) :
    xOpt l u I J A r K = min (K / anomBudget I A) 1 := by
  rw [xOpt_def, ite_eq_right hlu.ne, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left hAu, ite_eq_left h]

theorem xOpt_eq_of_card_eq_u_lt_ge (hlu : l < u) (hAu : A.card = u) (huM : u < M) (hr : r < 1)
    (h : 1 ≤ (1 / klRatio I J A) / (1 / r - 1) ∨
      K ≤ nullBudget J A + ((1 / klRatio I J A) / (1 / r - 1)) * anomBudget I A) :
    xOpt l u I J A r K =
      min (min (K / (anomBudget I A + (1 / ((1 / klRatio I J A) / (1 / r - 1))) *
        nullBudget J A)) ((1 / klRatio I J A) / (1 / r - 1))) 1 := by
  rw [xOpt_def, ite_eq_right hlu.ne, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left hAu, ite_eq_right (not_or.2 ⟨huM.ne, not_le.2 hr⟩), ite_eq_left h]

theorem xOpt_eq_of_card_eq_u_lt_lt (hlu : l < u) (hAu : A.card = u) (huM : u < M) (hr : r < 1)
    (hw : (1 / klRatio I J A) / (1 / r - 1) < 1)
    (hK : nullBudget J A + ((1 / klRatio I J A) / (1 / r - 1)) * anomBudget I A < K) :
    xOpt l u I J A r K = min ((K - nullBudget J A) / anomBudget I A) 1 := by
  rw [xOpt_def, ite_eq_right hlu.ne, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left hAu, ite_eq_right (not_or.2 ⟨huM.ne, not_le.2 hr⟩),
    ite_eq_right (not_or.2 ⟨not_le.2 hw, not_le.2 hK⟩)]

theorem yOpt_eq_of_eq_le (hlu : l = u) (h : anomBudget I A ≤ klRatio I J A * nullBudget J A) :
    yOpt l u I J A r K = min (max (K - anomBudget I A) 0 / nullBudget J A) 1 := by
  rw [yOpt_def, ite_eq_left hlu, ite_eq_left h]

theorem yOpt_eq_of_eq_gt (hlu : l = u) (h : klRatio I J A * nullBudget J A < anomBudget I A) :
    yOpt l u I J A r K = min (K / nullBudget J A) 1 := by
  rw [yOpt_def, ite_eq_left hlu, ite_eq_right (not_le.2 h)]

theorem yOpt_eq_of_lt_lt (hlu : l < u) (hlA : l < A.card) (hAu : A.card < u) :
    yOpt l u I J A r K =
      min (min (K / (nullBudget J A + (r / klRatio I J A) * anomBudget I A)) (klRatio I J A / r))
        1 := by
  rw [yOpt_def, ite_eq_right hlu.ne, ite_eq_left ⟨hlA, hAu⟩]

theorem yOpt_eq_of_card_eq_l_le (hlu : l < u) (hAl : A.card = l) (h : l = 0 ∨ r ≤ 1) :
    yOpt l u I J A r K = min (K / nullBudget J A) 1 := by
  rw [yOpt_def, ite_eq_right hlu.ne, ite_eq_right (by omega), ite_eq_left hAl, ite_eq_left h]

theorem yOpt_eq_of_card_eq_l_gt_le (hlu : l < u) (hAl : A.card = l) (hl0 : 0 < l) (hr : 1 < r)
    (h : 1 ≤ klRatio I J A / (r - 1) ∨
      K ≤ anomBudget I A + (klRatio I J A / (r - 1)) * nullBudget J A) :
    yOpt l u I J A r K =
      min (min (K / (nullBudget J A + (1 / (klRatio I J A / (r - 1))) * anomBudget I A))
        (klRatio I J A / (r - 1))) 1 := by
  rw [yOpt_def, ite_eq_right hlu.ne, ite_eq_right (by omega), ite_eq_left hAl,
    ite_eq_right (not_or.2 ⟨hl0.ne', not_le.2 hr⟩), ite_eq_left h]

theorem yOpt_eq_of_card_eq_l_gt_gt (hlu : l < u) (hAl : A.card = l) (hl0 : 0 < l) (hr : 1 < r)
    (hz : klRatio I J A / (r - 1) < 1)
    (hK : anomBudget I A + (klRatio I J A / (r - 1)) * nullBudget J A < K) :
    yOpt l u I J A r K = min ((K - anomBudget I A) / nullBudget J A) 1 := by
  rw [yOpt_def, ite_eq_right hlu.ne, ite_eq_right (by omega), ite_eq_left hAl,
    ite_eq_right (not_or.2 ⟨hl0.ne', not_le.2 hr⟩),
    ite_eq_right (not_or.2 ⟨not_le.2 hz, not_le.2 hK⟩)]

theorem yOpt_eq_of_card_eq_u_ge (hlu : l < u) (hAu : A.card = u) (h : u = M ∨ 1 ≤ r) :
    yOpt l u I J A r K = 0 := by
  rw [yOpt_def, ite_eq_right hlu.ne, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left hAu, ite_eq_left h]

theorem yOpt_eq_of_card_eq_u_lt_ge (hlu : l < u) (hAu : A.card = u) (huM : u < M) (hr : r < 1)
    (h : 1 ≤ (1 / klRatio I J A) / (1 / r - 1) ∨
      K ≤ nullBudget J A + ((1 / klRatio I J A) / (1 / r - 1)) * anomBudget I A) :
    yOpt l u I J A r K =
      min (min (K / (nullBudget J A + ((1 / klRatio I J A) / (1 / r - 1)) * anomBudget I A))
        (1 / ((1 / klRatio I J A) / (1 / r - 1)))) 1 := by
  rw [yOpt_def, ite_eq_right hlu.ne, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left hAu, ite_eq_right (not_or.2 ⟨huM.ne, not_le.2 hr⟩), ite_eq_left h]

theorem yOpt_eq_of_card_eq_u_lt_lt (hlu : l < u) (hAu : A.card = u) (huM : u < M) (hr : r < 1)
    (hw : (1 / klRatio I J A) / (1 / r - 1) < 1)
    (hK : nullBudget J A + ((1 / klRatio I J A) / (1 / r - 1)) * anomBudget I A < K) :
    yOpt l u I J A r K = 1 := by
  rw [yOpt_def, ite_eq_right hlu.ne, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left hAu, ite_eq_right (not_or.2 ⟨huM.ne, not_le.2 hr⟩),
    ite_eq_right (not_or.2 ⟨not_le.2 hw, not_le.2 hK⟩)]

end BranchEquations

/-- Minimal asymptotically optimal long-run sampling frequency $c_i^*(A)$ from `(40)`. -/
noncomputable def cStar (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r K : ℝ) (i : Fin M) : ℝ :=
  if i ∈ A then xOpt l u I J A r K * minAnomKL I A / I i
  else yOpt l u I J A r K * minNullKL J A / J i

theorem cStar_def (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r K : ℝ) (i : Fin M) :
    cStar l u I J A r K i =
      if i ∈ A then xOpt l u I J A r K * minAnomKL I A / I i
      else yOpt l u I J A r K * minNullKL J A / J i := rfl

@[simp]
theorem cStar_of_mem (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) {A : Finset (Fin M)}
    {r K : ℝ} {i : Fin M} (hi : i ∈ A) :
    cStar l u I J A r K i = xOpt l u I J A r K * minAnomKL I A / I i := by
  simp [cStar_def, hi]

@[simp]
theorem cStar_of_notMem (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) {A : Finset (Fin M)}
    {r K : ℝ} {i : Fin M} (hi : i ∉ A) :
    cStar l u I J A r K i = yOpt l u I J A r K * minNullKL J A / J i := by
  simp [cStar_def, hi]

/-- Full-sampling asymptotic threshold $Q_A = x_A(M)\hat{K}_A + y_A(M)\check{K}_A$ (`(49)`
`\label{Q1}`). -/
noncomputable def fullSamplingThreshold (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ)
    (A : Finset (Fin M)) (r : ℝ) : ℝ :=
  xOpt l u I J A r M * anomBudget I A + yOpt l u I J A r M * nullBudget J A

theorem fullSamplingThreshold_def (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r : ℝ) :
    fullSamplingThreshold l u I J A r =
      xOpt l u I J A r M * anomBudget I A + yOpt l u I J A r M * nullBudget J A := rfl

/-- Normalized asymptotic optimality denominator from Theorem 5.1 (normalized to
$|\log(\alpha \wedge \beta)|$ when $\ell = u$ and $|\log \beta|$ when $\ell < u$). -/
noncomputable def asympDenom (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r K : ℝ) : ℝ :=
  let x := xOpt l u I J A r K
  let y := yOpt l u I J A r K
  if l = u then x * minAnomKL I A + y * minNullKL J A
  else if l < A.card ∧ A.card < u then y * minNullKL J A
  else if A.card = l then
    if l = 0 ∨ r ≤ 1 then y * minNullKL J A
    else (x * minAnomKL I A + y * minNullKL J A) / r
  else if A.card = u then
    if u = M ∨ 1 ≤ r then (x * minAnomKL I A) / r
    else x * minAnomKL I A + y * minNullKL J A
  else 0

theorem asympDenom_def (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r K : ℝ) :
    asympDenom l u I J A r K =
      let x := xOpt l u I J A r K
      let y := yOpt l u I J A r K
      if l = u then x * minAnomKL I A + y * minNullKL J A
      else if l < A.card ∧ A.card < u then y * minNullKL J A
      else if A.card = l then
        if l = 0 ∨ r ≤ 1 then y * minNullKL J A
        else (x * minAnomKL I A + y * minNullKL J A) / r
      else if A.card = u then
        if u = M ∨ 1 ≤ r then (x * minAnomKL I A) / r
        else x * minAnomKL I A + y * minNullKL J A
      else 0 := rfl

end OptimalParameters

section ReducedHelpers

private noncomputable def linPair (Ka Kc θ K : ℝ) : ℝ × ℝ :=
  if Ka ≤ θ * Kc then (min (K / Ka) 1, min (max (K - Ka) 0 / Kc) 1)
  else (min (max (K - Kc) 0 / Ka) 1, min (K / Kc) 1)

private noncomputable def intPair (Ka Kc α K : ℝ) : ℝ × ℝ :=
  (min (min (K / (Ka + α⁻¹ * Kc)) α) 1, min (min (K / (Kc + α * Ka)) α⁻¹) 1)

private noncomputable def lowerBdryPair (Ka Kc z K : ℝ) : ℝ × ℝ :=
  if 1 ≤ z ∨ K ≤ Ka + z * Kc then intPair Ka Kc z⁻¹ K else (1, min ((K - Ka) / Kc) 1)

private lemma ratio_mul_eq_y_of_lt_lt {Ka Kc α K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hα : 0 < α) : α⁻¹ * (intPair Ka Kc α K).1 = (intPair Ka Kc α K).2 := by
  simp only [intPair]
  have hαi : 0 < α⁻¹ := inv_pos.2 hα
  rw [mul_min_of_nonneg _ _ hαi.le, mul_min_of_nonneg _ _ hαi.le, mul_one, inv_mul_cancel₀ hα.ne']
  have hden : 0 < Ka + α⁻¹ * Kc := by positivity
  have hden2 : 0 < Kc + α * Ka := by positivity
  have hdiv : α⁻¹ * (K / (Ka + α⁻¹ * Kc)) = K / (Kc + α * Ka) := by
    field_simp [hα.ne', hden.ne', hden2.ne']; ring
  rw [hdiv]
  rcases le_or_gt α 1 with hle | hgt
  · have hge : 1 ≤ α⁻¹ := (one_le_inv₀ hα).2 hle
    rw [min_assoc, min_eq_left hge, min_assoc, min_eq_right hge]
  · have hle1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt.le
    rw [min_assoc, min_eq_right hle1]
    symm
    rw [min_assoc, min_eq_left hle1]

private lemma intPair_mem_Icc {Ka Kc α K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hα : 0 < α)
    (hK : 0 ≤ K) :
    (intPair Ka Kc α K).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (intPair Ka Kc α K).2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hαi : 0 < α⁻¹ := inv_pos.2 hα
  exact ⟨⟨le_min (le_min (div_nonneg hK (by positivity)) hα.le) zero_le_one, min_le_right _ _⟩,
    ⟨le_min (le_min (div_nonneg hK (by positivity)) hαi.le) zero_le_one, min_le_right _ _⟩⟩

private lemma intPair_pos {Ka Kc α K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hα : 0 < α)
    (hK : 0 < K) : 0 < (intPair Ka Kc α K).1 ∧ 0 < (intPair Ka Kc α K).2 := by
  have hαi : 0 < α⁻¹ := inv_pos.2 hα
  exact ⟨by dsimp [intPair]; positivity, by dsimp [intPair]; positivity⟩

private lemma intPair_mono {Ka Kc α K₁ K₂ : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hα : 0 < α)
    (hK : K₁ ≤ K₂) :
    (intPair Ka Kc α K₁).1 ≤ (intPair Ka Kc α K₂).1 ∧
      (intPair Ka Kc α K₁).2 ≤ (intPair Ka Kc α K₂).2 := by
  have hαi : 0 < α⁻¹ := inv_pos.2 hα
  have hd1 : 0 < Ka + α⁻¹ * Kc := by positivity
  have hd2 : 0 < Kc + α * Ka := by positivity
  exact ⟨by dsimp [intPair]; gcongr, by dsimp [intPair]; gcongr⟩

private lemma intPair_at_M {Ka Kc α M : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hα : 0 < α)
    (hsum : Ka + Kc ≤ M) : (intPair Ka Kc α M).1 = 1 ∨ (intPair Ka Kc α M).2 = 1 := by
  rcases le_or_gt 1 α with hge | hlt
  · left
    have hinv : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    have hd : 0 < Ka + α⁻¹ * Kc := by positivity
    simp only [intPair, min_assoc, min_eq_right hge, min_eq_right_iff, one_le_div hd]
    nlinarith
  · right
    have hge : 1 ≤ α⁻¹ := (one_le_inv₀ hα).2 hlt.le
    have hd : 0 < Kc + α * Ka := by positivity
    simp only [intPair, min_assoc, min_eq_right hge, min_eq_right_iff, one_le_div hd]
    nlinarith

private lemma intPair_budget {Ka Kc α K M : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hα : 0 < α)
    (hsum : Ka + Kc ≤ M) :
    (intPair Ka Kc α K).1 * Ka + (intPair Ka Kc α K).2 * Kc =
      min K ((intPair Ka Kc α M).1 * Ka + (intPair Ka Kc α M).2 * Kc) := by
  have hαi : 0 < α⁻¹ := inv_pos.2 hα
  rcases le_or_gt 1 α with h1α | hα1
  · have hden : 0 < Ka + α⁻¹ * Kc := by positivity
    have hleM : Ka + α⁻¹ * Kc ≤ M := by
      have hinv : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1α; nlinarith
    have hx : ∀ t, (intPair Ka Kc α t).1 = min (t / (Ka + α⁻¹ * Kc)) 1 := fun t ↦ by
      simp [intPair, min_assoc, min_eq_right h1α]
    have hcalc : ∀ t, (intPair Ka Kc α t).1 * Ka + (intPair Ka Kc α t).2 * Kc =
        min t (Ka + α⁻¹ * Kc) := fun t ↦ by
      rw [← ratio_mul_eq_y_of_lt_lt hKa hKc hα, hx]
      calc min (t / (Ka + α⁻¹ * Kc)) 1 * Ka + α⁻¹ * min (t / (Ka + α⁻¹ * Kc)) 1 * Kc
            = min (t / (Ka + α⁻¹ * Kc)) 1 * (Ka + α⁻¹ * Kc) := by ring
        _ = min t (Ka + α⁻¹ * Kc) := by
          rw [min_mul_of_nonneg _ _ hden.le, div_mul_cancel₀ _ hden.ne', one_mul]
    rw [hcalc K, hcalc M, min_eq_right hleM]
  · have h1αi : 1 ≤ α⁻¹ := (one_le_inv₀ hα).2 hα1.le
    have hden : 0 < Kc + α * Ka := by positivity
    have hleM : Kc + α * Ka ≤ M := by nlinarith
    have hy : ∀ t, (intPair Ka Kc α t).2 = min (t / (Kc + α * Ka)) 1 := fun t ↦ by
      simp [intPair, min_assoc, min_eq_right h1αi]
    have hx : ∀ t, (intPair Ka Kc α t).1 = α * min (t / (Kc + α * Ka)) 1 := fun t ↦ by
      have h1 := ratio_mul_eq_y_of_lt_lt hKa hKc hα (K := t)
      rw [hy] at h1
      calc (intPair Ka Kc α t).1 = α * (α⁻¹ * (intPair Ka Kc α t).1) := by
            rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
        _ = α * min (t / (Kc + α * Ka)) 1 := by rw [h1]
    have hcalc : ∀ t, (intPair Ka Kc α t).1 * Ka + (intPair Ka Kc α t).2 * Kc =
        min t (Kc + α * Ka) := fun t ↦ by
      rw [hx, hy]
      calc α * min (t / (Kc + α * Ka)) 1 * Ka + min (t / (Kc + α * Ka)) 1 * Kc
            = min (t / (Kc + α * Ka)) 1 * (Kc + α * Ka) := by ring
        _ = min t (Kc + α * Ka) := by
          rw [min_mul_of_nonneg _ _ hden.le, div_mul_cancel₀ _ hden.ne', one_mul]
    rw [hcalc K, hcalc M, min_eq_right hleM]

private lemma min_div_one_mul_add_max_sub {a b K : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min (K / a) 1 * a + min (max (K - a) 0 / b) 1 * b = min K (a + b) := by
  have h1 : min (K / a) 1 * a = min K a := by
    rw [min_mul_of_nonneg _ _ ha.le, div_mul_cancel₀ _ ha.ne', one_mul]
  have h2 : min (max (K - a) 0 / b) 1 * b = min (max (K - a) 0) b := by
    rw [min_mul_of_nonneg _ _ hb.le, div_mul_cancel₀ _ hb.ne', one_mul]
  rw [h1, h2]
  rcases le_or_gt K a with hKa | haK
  · rw [max_eq_right (sub_nonpos.2 hKa), min_eq_left hb.le, add_zero, min_eq_left hKa,
      min_eq_left (by linarith)]
  · rw [max_eq_left (sub_nonneg.2 haK.le), min_eq_right haK.le]
    rcases le_or_gt (K - a) b with hKb | hbK
    · rw [min_eq_left hKb, min_eq_left (by linarith)]; ring
    · rw [min_eq_right hbK.le, min_eq_right (by linarith)]

private lemma lowerBdryPair_mem_Icc {Ka Kc z K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hz : 0 < z)
    (hK : 0 ≤ K) :
    (lowerBdryPair Ka Kc z K).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (lowerBdryPair Ka Kc z K).2 ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hsub : 1 ≤ z ∨ K ≤ Ka + z * Kc
  · simp only [lowerBdryPair, hsub, ↓reduceIte]; exact intPair_mem_Icc hKa hKc (inv_pos.2 hz) hK
  · push Not at hsub
    simp only [lowerBdryPair, not_or.2 ⟨not_le.2 hsub.1, not_le.2 hsub.2⟩, ↓reduceIte]
    exact ⟨⟨zero_le_one, le_rfl⟩,
      ⟨le_min (div_nonneg (by nlinarith) hKc.le) zero_le_one, min_le_right _ _⟩⟩

private lemma lowerBdryPair_pos_snd {Ka Kc z K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hz : 0 < z)
    (hK : 0 < K) : 0 < (lowerBdryPair Ka Kc z K).2 := by
  by_cases hsub : 1 ≤ z ∨ K ≤ Ka + z * Kc
  · simp only [lowerBdryPair, hsub, ↓reduceIte]; exact (intPair_pos hKa hKc (inv_pos.2 hz) hK).2
  · push Not at hsub
    simp only [lowerBdryPair, not_or.2 ⟨not_le.2 hsub.1, not_le.2 hsub.2⟩, ↓reduceIte]
    exact lt_min (div_pos (by nlinarith) hKc) zero_lt_one

private lemma lowerBdryPair_mono {Ka Kc z K₁ K₂ : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hz : 0 < z)
    (hK : K₁ ≤ K₂) :
    (lowerBdryPair Ka Kc z K₁).1 ≤ (lowerBdryPair Ka Kc z K₂).1 ∧
      (lowerBdryPair Ka Kc z K₁).2 ≤ (lowerBdryPair Ka Kc z K₂).2 := by
  by_cases h1 : 1 ≤ z ∨ K₁ ≤ Ka + z * Kc <;> by_cases h2 : 1 ≤ z ∨ K₂ ≤ Ka + z * Kc
  · simp only [lowerBdryPair, h1, h2, ↓reduceIte]; exact intPair_mono hKa hKc (inv_pos.2 hz) hK
  · push Not at h2
    simp only [lowerBdryPair, h1, not_or.2 ⟨not_le.2 h2.1, not_le.2 h2.2⟩, ↓reduceIte]
    rcases h1 with h1z | h1K
    · exact (h2.1.not_ge h1z).elim
    · refine ⟨min_le_right _ _, ?_⟩
      have hden : 0 < Kc + z⁻¹ * Ka := by positivity
      have hden2 : Kc + z⁻¹ * Ka = z⁻¹ * (Ka + z * Kc) := by field_simp [hz.ne']; ring
      have hs1 : K₁ / (Kc + z⁻¹ * Ka) ≤ z := by
        rw [div_le_iff₀ hden, hden2]
        calc K₁ ≤ Ka + z * Kc := h1K
          _ = z * (z⁻¹ * (Ka + z * Kc)) := by field_simp [hz.ne']
      have hs2 : z < (K₂ - Ka) / Kc := by rw [lt_div_iff₀ hKc]; linarith [h2.2]
      exact min_le_min (min_le_of_left_le (hs1.trans hs2.le)) le_rfl
  · push Not at h1
    exfalso; rcases h2 with h2z | h2K
    · exact h1.1.not_ge h2z
    · linarith [h1.2]
  · push Not at h1 h2
    simp only [lowerBdryPair, not_or.2 ⟨not_le.2 h1.1, not_le.2 h1.2⟩,
      not_or.2 ⟨not_le.2 h2.1, not_le.2 h2.2⟩, ↓reduceIte]
    exact ⟨le_rfl, by gcongr⟩

private lemma lowerBdryPair_at_M {Ka Kc z M : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hz : 0 < z)
    (hsum : Ka + Kc ≤ M) :
    (lowerBdryPair Ka Kc z M).1 = 1 ∨ (lowerBdryPair Ka Kc z M).2 = 1 := by
  rcases le_or_gt 1 z with h1z | hz1
  · simp only [lowerBdryPair, Or.inl h1z, ↓reduceIte]
    exact intPair_at_M hKa hKc (inv_pos.2 hz) hsum
  · have hM : ¬ (1 ≤ z ∨ M ≤ Ka + z * Kc) := by push Not; exact ⟨hz1, by nlinarith⟩
    simp only [lowerBdryPair, hM, ↓reduceIte]
    exact Or.inl trivial

private lemma lowerBdryPair_budget {Ka Kc z K M : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hz : 0 < z)
    (hsum : Ka + Kc ≤ M) :
    (lowerBdryPair Ka Kc z K).1 * Ka + (lowerBdryPair Ka Kc z K).2 * Kc =
      min K ((lowerBdryPair Ka Kc z M).1 * Ka + (lowerBdryPair Ka Kc z M).2 * Kc) := by
  rcases le_or_gt 1 z with h1z | hz1
  · simp only [lowerBdryPair, Or.inl h1z, ↓reduceIte]
    exact intPair_budget hKa hKc (inv_pos.2 hz) hsum
  · have hM : ¬ (1 ≤ z ∨ M ≤ Ka + z * Kc) := by push Not; exact ⟨hz1, by nlinarith⟩
    have hMval : (lowerBdryPair Ka Kc z M).1 * Ka + (lowerBdryPair Ka Kc z M).2 * Kc =
        Ka + Kc := by
      simp only [lowerBdryPair, hM, ↓reduceIte, one_mul]
      rw [min_mul_of_nonneg _ _ hKc.le, div_mul_cancel₀ _ hKc.ne', one_mul,
        min_eq_right (by linarith)]
    rw [hMval]
    by_cases hsub : K ≤ Ka + z * Kc
    · simp only [lowerBdryPair, Or.inr hsub, ↓reduceIte]
      have h1zi : 1 ≤ z⁻¹ := (one_le_inv₀ hz).2 hz1.le
      have hden : 0 < Ka + z * Kc := by positivity
      have hx : (intPair Ka Kc z⁻¹ K).1 = K / (Ka + z * Kc) := by
        simp [intPair, min_assoc, min_eq_right h1zi, min_eq_left ((div_le_one hden).2 hsub)]
      have hy : (intPair Ka Kc z⁻¹ K).2 = z * (K / (Ka + z * Kc)) := by
        have h1 := ratio_mul_eq_y_of_lt_lt hKa hKc (inv_pos.2 hz) (K := K)
        rw [inv_inv, hx] at h1; exact h1.symm
      rw [hx, hy, min_eq_left (by nlinarith)]
      field_simp [hden.ne']
    · push Not at hsub
      simp only [lowerBdryPair, not_or.2 ⟨not_le.2 hz1, not_le.2 hsub⟩, ↓reduceIte, one_mul]
      rw [min_mul_of_nonneg _ _ hKc.le, div_mul_cancel₀ _ hKc.ne', one_mul]
      rcases le_or_gt (K - Ka) Kc with hle | hgt
      · rw [min_eq_left hle, min_eq_left (by linarith)]; ring
      · rw [min_eq_right hgt.le, min_eq_right (by linarith)]

private lemma linPair_mem_Icc {Ka Kc θ K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hK : 0 ≤ K) :
    (linPair Ka Kc θ K).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (linPair Ka Kc θ K).2 ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : Ka ≤ θ * Kc <;> simp only [linPair, h, ↓reduceIte]
  · exact ⟨⟨le_min (div_nonneg hK hKa.le) zero_le_one, min_le_right _ _⟩,
      ⟨le_min (div_nonneg (le_max_right _ _) hKc.le) zero_le_one, min_le_right _ _⟩⟩
  · exact ⟨⟨le_min (div_nonneg (le_max_right _ _) hKa.le) zero_le_one, min_le_right _ _⟩,
      ⟨le_min (div_nonneg hK hKc.le) zero_le_one, min_le_right _ _⟩⟩

private lemma linPair_mono {Ka Kc θ K₁ K₂ : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hK : K₁ ≤ K₂) :
    (linPair Ka Kc θ K₁).1 ≤ (linPair Ka Kc θ K₂).1 ∧
      (linPair Ka Kc θ K₁).2 ≤ (linPair Ka Kc θ K₂).2 := by
  by_cases h : Ka ≤ θ * Kc <;> simp only [linPair, h, ↓reduceIte] <;> exact ⟨by gcongr, by gcongr⟩

private lemma linPair_budget {Ka Kc θ K M : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hsum : Ka + Kc ≤ M) :
    (linPair Ka Kc θ K).1 * Ka + (linPair Ka Kc θ K).2 * Kc =
      min K ((linPair Ka Kc θ M).1 * Ka + (linPair Ka Kc θ M).2 * Kc) := by
  by_cases h : Ka ≤ θ * Kc
  · simp only [linPair, h, ↓reduceIte]
    rw [min_div_one_mul_add_max_sub hKa hKc, min_div_one_mul_add_max_sub hKa hKc,
      min_eq_right hsum]
  · have hsum' : Kc + Ka ≤ M := by linarith
    have hMval : (linPair Ka Kc θ M).1 * Ka + (linPair Ka Kc θ M).2 * Kc = Kc + Ka := by
      simp only [linPair, h, ↓reduceIte]
      rw [add_comm, min_div_one_mul_add_max_sub hKc hKa, min_eq_right hsum']
    rw [hMval]
    simp only [linPair, h, ↓reduceIte]
    rw [add_comm, min_div_one_mul_add_max_sub hKc hKa]

end ReducedHelpers

section ParameterProperties

variable {l u M : ℕ} {I J : Fin M → ℝ} {A : Finset (Fin M)} {r K : ℝ}

private lemma card_compl_add {M : ℕ} (A : Finset (Fin M)) : A.card + Aᶜ.card = M := by
  rw [Finset.card_compl, Fintype.card_fin,
    Nat.add_sub_cancel' (by simpa using Finset.card_le_univ A)]

private lemma nonempty_and_compl_of_eq (hlu : l = u) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) : A.Nonempty ∧ Aᶜ.Nonempty := by
  obtain ⟨hl0, hlM⟩ := hl_eq hlu; have hc := card_compl_add A
  exact ⟨Finset.card_pos.1 (by omega), Finset.card_pos.1 (by omega)⟩

private lemma nonempty_and_compl_of_lt_lt (huM : u ≤ M) (hlA : l < A.card) (hAu : A.card < u) :
    A.Nonempty ∧ Aᶜ.Nonempty := by
  have hc := card_compl_add A
  exact ⟨Finset.card_pos.1 (by omega), Finset.card_pos.1 (by omega)⟩

private lemma lower_bdry_ctx (hlu : l < u) (huM : u ≤ M) (hAl : A.card = l) (hl0 : 0 < l)
    (hr : 1 < r) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) :
    0 < anomBudget I A ∧ 0 < nullBudget J A ∧ 0 < klRatio I J A / (r - 1) := by
  have hc := card_compl_add A
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.1 (by omega)
  exact ⟨anomBudget_pos hAne hI, nullBudget_pos hAc hJ,
    div_pos (klRatio_pos hAne hAc hI hJ) (sub_pos.2 hr)⟩

private lemma upper_bdry_ctx (hlu : l < u) (hAu : A.card = u) (huM : u < M) (hr0 : 0 < r)
    (hr1 : r < 1) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) :
    0 < nullBudget J A ∧ 0 < anomBudget I A ∧ 0 < (1 / klRatio I J A) / (1 / r - 1) := by
  have hc := card_compl_add A
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.1 (by omega)
  exact ⟨nullBudget_pos hAc hJ, anomBudget_pos hAne hI,
    div_pos (one_div_pos.2 (klRatio_pos hAne hAc hI hJ))
      (sub_pos.2 (one_lt_one_div hr0 hr1))⟩

private lemma compl_ne_of_card_eq_l (hlu : l < u) (huM : u ≤ M) (hAl : A.card = l) :
    Aᶜ.Nonempty := by
  have hc := card_compl_add A; exact Finset.card_pos.1 (by omega)

private lemma ne_of_card_eq_u (hlu : l < u) (hAu : A.card = u) : A.Nonempty :=
  Finset.card_pos.1 (Nat.lt_of_le_of_lt (Nat.zero_le l) (hAu ▸ hlu))

private lemma eq_fst_of_pair_eq {a b : ℝ} {p : ℝ × ℝ} (h : (a, b) = p) : a = p.1 :=
  congrArg Prod.fst h

private lemma eq_snd_of_pair_eq {a b : ℝ} {p : ℝ × ℝ} (h : (a, b) = p) : b = p.2 :=
  congrArg Prod.snd h

private lemma eq_fst_of_eq_swap {a b : ℝ} {p : ℝ × ℝ} (h : (a, b) = p.swap) : a = p.2 :=
  congrArg Prod.fst h

private lemma eq_snd_of_eq_swap {a b : ℝ} {p : ℝ × ℝ} (h : (a, b) = p.swap) : b = p.1 :=
  congrArg Prod.snd h

private lemma xyOpt_eq_linPair (hlu : l = u) :
    (xOpt l u I J A r K, yOpt l u I J A r K) =
      linPair (anomBudget I A) (nullBudget J A) (klRatio I J A) K := by
  by_cases h : anomBudget I A ≤ klRatio I J A * nullBudget J A <;>
    simp [xOpt_def, yOpt_def, linPair, hlu, h]

private lemma xyOpt_eq_intPair (hlu : l < u) (hlA : l < A.card) (hAu : A.card < u) :
    (xOpt l u I J A r K, yOpt l u I J A r K) =
      intPair (anomBudget I A) (nullBudget J A) (r / klRatio I J A) K := by
  ext <;> simp [xOpt_def, yOpt_def, intPair, hlu.ne, hlA, hAu]

private lemma xyOpt_eq_lowerBdryPair (hlu : l < u) (hAl : A.card = l) (hl0 : 0 < l)
    (hr : 1 < r) :
    (xOpt l u I J A r K, yOpt l u I J A r K) =
      lowerBdryPair (anomBudget I A) (nullBudget J A) (klRatio I J A / (r - 1)) K := by
  by_cases h : 1 ≤ klRatio I J A / (r - 1) ∨
      K ≤ anomBudget I A + (klRatio I J A / (r - 1)) * nullBudget J A
  · rw [xOpt_eq_of_card_eq_l_gt_le hlu hAl hl0 hr h,
      yOpt_eq_of_card_eq_l_gt_le hlu hAl hl0 hr h]
    simp [lowerBdryPair, intPair, h]
  · push Not at h
    rw [xOpt_eq_of_card_eq_l_gt_gt hlu hAl hl0 hr h.1 h.2,
      yOpt_eq_of_card_eq_l_gt_gt hlu hAl hl0 hr h.1 h.2]
    simp [lowerBdryPair, not_or.2 ⟨not_le.2 h.1, not_le.2 h.2⟩]

private lemma xyOpt_eq_upperBdryPair (hlu : l < u) (hAu : A.card = u) (huM : u < M)
    (hr : r < 1) :
    (xOpt l u I J A r K, yOpt l u I J A r K) =
      (lowerBdryPair (nullBudget J A) (anomBudget I A)
        ((1 / klRatio I J A) / (1 / r - 1)) K).swap := by
  by_cases h : 1 ≤ (1 / klRatio I J A) / (1 / r - 1) ∨
      K ≤ nullBudget J A + ((1 / klRatio I J A) / (1 / r - 1)) * anomBudget I A
  · rw [xOpt_eq_of_card_eq_u_lt_ge hlu hAu huM hr h,
      yOpt_eq_of_card_eq_u_lt_ge hlu hAu huM hr h, lowerBdryPair, ite_eq_left h]
    simp [intPair, div_eq_mul_inv]
  · push Not at h
    rw [xOpt_eq_of_card_eq_u_lt_lt hlu hAu huM hr h.1 h.2,
      yOpt_eq_of_card_eq_u_lt_lt hlu hAu huM hr h.1 h.2, lowerBdryPair,
      ite_eq_right (not_or.2 ⟨not_le.2 h.1, not_le.2 h.2⟩)]
    simp

private lemma xyOpt_mem_Icc_pair (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) (hK : 0 ≤ K) :
    xOpt l u I J A r K ∈ Set.Icc (0 : ℝ) 1 ∧ yOpt l u I J A r K ∈ Set.Icc (0 : ℝ) 1 := by
  have hxy : ∀ p : ℝ × ℝ, p = (xOpt l u I J A r K, yOpt l u I J A r K) →
      (p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1) →
      xOpt l u I J A r K ∈ Set.Icc 0 1 ∧ yOpt l u I J A r K ∈ Set.Icc 0 1 := by
    rintro p rfl h; exact h
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · obtain ⟨hAne, hAc⟩ := nonempty_and_compl_of_eq hlu hl_eq hA
    exact hxy _ (xyOpt_eq_linPair hlu).symm
      (linPair_mem_Icc (anomBudget_pos hAne hI) (nullBudget_pos hAc hJ) hK)
  · by_cases hmid : l < A.card ∧ A.card < u
    · obtain ⟨hAne, hAc⟩ := nonempty_and_compl_of_lt_lt hu_le hmid.1 hmid.2
      exact hxy _ (xyOpt_eq_intPair hlu hmid.1 hmid.2).symm
        (intPair_mem_Icc (anomBudget_pos hAne hI) (nullBudget_pos hAc hJ)
          (div_pos hr (klRatio_pos hAne hAc hI hJ)) hK)
    · rcases (by omega : A.card = l ∨ A.card = u) with hAl | hAu
      · by_cases h0r : l = 0 ∨ r ≤ 1
        · have hKc := nullBudget_pos (compl_ne_of_card_eq_l hlu hu_le hAl) hJ
          rw [xOpt_eq_of_card_eq_l_le hlu hAl h0r, yOpt_eq_of_card_eq_l_le hlu hAl h0r]
          exact ⟨⟨le_rfl, zero_le_one⟩,
            ⟨le_min (div_nonneg hK hKc.le) zero_le_one, min_le_right _ _⟩⟩
        · push Not at h0r
          have hl0 : 0 < l := Nat.pos_of_ne_zero h0r.1
          obtain ⟨hKa, hKc, hz⟩ := lower_bdry_ctx hlu hu_le hAl hl0 h0r.2 hI hJ
          exact hxy _ (xyOpt_eq_lowerBdryPair hlu hAl hl0 h0r.2).symm
            (lowerBdryPair_mem_Icc hKa hKc hz hK)
      · by_cases huMr : u = M ∨ 1 ≤ r
        · have hKa := anomBudget_pos (ne_of_card_eq_u hlu hAu) hI
          rw [xOpt_eq_of_card_eq_u_ge hlu hAu huMr, yOpt_eq_of_card_eq_u_ge hlu hAu huMr]
          exact ⟨⟨le_min (div_nonneg hK hKa.le) zero_le_one, min_le_right _ _⟩,
            ⟨le_rfl, zero_le_one⟩⟩
        · push Not at huMr
          have huM : u < M := lt_of_le_of_ne hu_le huMr.1
          obtain ⟨hKc, hKa, hw⟩ := upper_bdry_ctx hlu hAu huM hr huMr.2 hI hJ
          have hp := lowerBdryPair_mem_Icc hKc hKa hw hK
          exact hxy _ (xyOpt_eq_upperBdryPair hlu hAu huM huMr.2).symm ⟨hp.2, hp.1⟩

theorem xOpt_mem_Icc (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hr : 0 < r) (hK : 0 ≤ K) : xOpt l u I J A r K ∈ Set.Icc (0 : ℝ) 1 :=
  (xyOpt_mem_Icc_pair hl_le hu_le hl_eq hA hI hJ hr hK).1

theorem yOpt_mem_Icc (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hr : 0 < r) (hK : 0 ≤ K) : yOpt l u I J A r K ∈ Set.Icc (0 : ℝ) 1 :=
  (xyOpt_mem_Icc_pair hl_le hu_le hl_eq hA hI hJ hr hK).2

theorem xOpt_pos_of_l_lt_card (hu_le : u ≤ M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) (hK : 0 < K)
    (hlA : l < A.card) : 0 < xOpt l u I J A r K := by
  have hlu : l < u := lt_of_lt_of_le hlA hA.2
  by_cases hAu : A.card < u
  · obtain ⟨hAne, hAc⟩ := nonempty_and_compl_of_lt_lt hu_le hlA hAu
    rw [eq_fst_of_pair_eq (xyOpt_eq_intPair hlu hlA hAu)]
    exact (intPair_pos (anomBudget_pos hAne hI) (nullBudget_pos hAc hJ)
      (div_pos hr (klRatio_pos hAne hAc hI hJ)) hK).1
  · have hcard : A.card = u := by omega
    by_cases huMr : u = M ∨ 1 ≤ r
    · have hKa := anomBudget_pos (ne_of_card_eq_u hlu hcard) hI
      rw [xOpt_eq_of_card_eq_u_ge hlu hcard huMr]; positivity
    · push Not at huMr
      have huM : u < M := lt_of_le_of_ne hu_le huMr.1
      obtain ⟨hKc, hKa, hw⟩ := upper_bdry_ctx hlu hcard huM hr huMr.2 hI hJ
      rw [eq_fst_of_eq_swap (xyOpt_eq_upperBdryPair hlu hcard huM huMr.2)]
      exact lowerBdryPair_pos_snd hKc hKa hw hK

theorem yOpt_pos_of_card_lt_u (hu_le : u ≤ M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) (hK : 0 < K)
    (hAu : A.card < u) : 0 < yOpt l u I J A r K := by
  have hlu : l < u := lt_of_le_of_lt hA.1 hAu
  by_cases hlA : l < A.card
  · obtain ⟨hAne, hAc⟩ := nonempty_and_compl_of_lt_lt hu_le hlA hAu
    rw [eq_snd_of_pair_eq (xyOpt_eq_intPair hlu hlA hAu)]
    exact (intPair_pos (anomBudget_pos hAne hI) (nullBudget_pos hAc hJ)
      (div_pos hr (klRatio_pos hAne hAc hI hJ)) hK).2
  · have hAl : A.card = l := by omega
    by_cases h0r : l = 0 ∨ r ≤ 1
    · have hKc := nullBudget_pos (compl_ne_of_card_eq_l hlu hu_le hAl) hJ
      rw [yOpt_eq_of_card_eq_l_le hlu hAl h0r]; positivity
    · push Not at h0r
      have hl0 : 0 < l := Nat.pos_of_ne_zero h0r.1
      obtain ⟨hKa, hKc, hz⟩ := lower_bdry_ctx hlu hu_le hAl hl0 h0r.2 hI hJ
      rw [eq_snd_of_pair_eq (xyOpt_eq_lowerBdryPair hlu hAl hl0 h0r.2)]
      exact lowerBdryPair_pos_snd hKa hKc hz hK

theorem xOpt_pos_or_yOpt_pos (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hr : 0 < r) (hK : 0 < K) : 0 < xOpt l u I J A r K ∨ 0 < yOpt l u I J A r K := by
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · obtain ⟨hAne, hAc⟩ := nonempty_and_compl_of_eq hlu hl_eq hA
    have hKa := anomBudget_pos hAne hI
    have hKc := nullBudget_pos hAc hJ
    by_cases hcmp : anomBudget I A ≤ klRatio I J A * nullBudget J A
    · left; rw [xOpt_eq_of_eq_le hlu hcmp]; positivity
    · right; rw [yOpt_eq_of_eq_gt hlu (lt_of_not_ge hcmp)]; positivity
  · rcases lt_or_eq_of_le hA.1 with hlA | hAl
    · exact Or.inl (xOpt_pos_of_l_lt_card hu_le hA hI hJ hr hK hlA)
    · exact Or.inr (yOpt_pos_of_card_lt_u hu_le hA hI hJ hr hK (by omega))

theorem card_eq_l_of_xOpt_eq_zero (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hr : 0 < r) (hK : 0 < K) (hx : xOpt l u I J A r K = 0) : A.card = l := by
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · omega
  · by_contra hne
    exact (xOpt_pos_of_l_lt_card hu_le hA hI hJ hr hK
      (lt_of_le_of_ne hA.1 (Ne.symm hne))).ne' hx

theorem card_eq_u_of_yOpt_eq_zero (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hr : 0 < r) (hK : 0 < K) (hy : yOpt l u I J A r K = 0) : A.card = u := by
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · omega
  · by_contra hne
    exact (yOpt_pos_of_card_lt_u hu_le hA hI hJ hr hK
      (lt_of_le_of_ne hA.2 hne)).ne' hy

private lemma xyOpt_mono_K_pair (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    xOpt l u I J A r K₁ ≤ xOpt l u I J A r K₂ ∧ yOpt l u I J A r K₁ ≤ yOpt l u I J A r K₂ := by
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · obtain ⟨hAne, hAc⟩ := nonempty_and_compl_of_eq hlu hl_eq hA
    have h1 := xyOpt_eq_linPair hlu (I := I) (J := J) (A := A) (r := r) (K := K₁)
    have h2 := xyOpt_eq_linPair hlu (I := I) (J := J) (A := A) (r := r) (K := K₂)
    have hm := linPair_mono (θ := klRatio I J A) (anomBudget_pos hAne hI)
      (nullBudget_pos hAc hJ) hK
    rw [eq_fst_of_pair_eq h1, eq_fst_of_pair_eq h2, eq_snd_of_pair_eq h1, eq_snd_of_pair_eq h2]
    exact hm
  · by_cases hmid : l < A.card ∧ A.card < u
    · obtain ⟨hAne, hAc⟩ := nonempty_and_compl_of_lt_lt hu_le hmid.1 hmid.2
      have h1 := xyOpt_eq_intPair hlu hmid.1 hmid.2 (I := I) (J := J) (r := r) (K := K₁)
      have h2 := xyOpt_eq_intPair hlu hmid.1 hmid.2 (I := I) (J := J) (r := r) (K := K₂)
      have hm := intPair_mono (anomBudget_pos hAne hI) (nullBudget_pos hAc hJ)
        (div_pos hr (klRatio_pos hAne hAc hI hJ)) hK
      rw [eq_fst_of_pair_eq h1, eq_fst_of_pair_eq h2, eq_snd_of_pair_eq h1, eq_snd_of_pair_eq h2]
      exact hm
    · rcases (by omega : A.card = l ∨ A.card = u) with hAl | hAu
      · by_cases h0r : l = 0 ∨ r ≤ 1
        · have hKc := nullBudget_pos (compl_ne_of_card_eq_l hlu hu_le hAl) hJ
          rw [xOpt_eq_of_card_eq_l_le hlu hAl h0r, xOpt_eq_of_card_eq_l_le hlu hAl h0r,
            yOpt_eq_of_card_eq_l_le hlu hAl h0r, yOpt_eq_of_card_eq_l_le hlu hAl h0r]
          exact ⟨le_rfl, by gcongr⟩
        · push Not at h0r
          have hl0 : 0 < l := Nat.pos_of_ne_zero h0r.1
          obtain ⟨hKa, hKc, hz⟩ := lower_bdry_ctx hlu hu_le hAl hl0 h0r.2 hI hJ
          have h1 := xyOpt_eq_lowerBdryPair hlu hAl hl0 h0r.2 (I := I) (J := J) (K := K₁)
          have h2 := xyOpt_eq_lowerBdryPair hlu hAl hl0 h0r.2 (I := I) (J := J) (K := K₂)
          have hm := lowerBdryPair_mono hKa hKc hz hK
          rw [eq_fst_of_pair_eq h1, eq_fst_of_pair_eq h2,
            eq_snd_of_pair_eq h1, eq_snd_of_pair_eq h2]
          exact hm
      · by_cases huMr : u = M ∨ 1 ≤ r
        · have hKa := anomBudget_pos (ne_of_card_eq_u hlu hAu) hI
          rw [xOpt_eq_of_card_eq_u_ge hlu hAu huMr, xOpt_eq_of_card_eq_u_ge hlu hAu huMr,
            yOpt_eq_of_card_eq_u_ge hlu hAu huMr, yOpt_eq_of_card_eq_u_ge hlu hAu huMr]
          exact ⟨by gcongr, le_rfl⟩
        · push Not at huMr
          have huM : u < M := lt_of_le_of_ne hu_le huMr.1
          obtain ⟨hKc, hKa, hw⟩ := upper_bdry_ctx hlu hAu huM hr huMr.2 hI hJ
          have h1 := xyOpt_eq_upperBdryPair hlu hAu huM huMr.2 (I := I) (J := J) (K := K₁)
          have h2 := xyOpt_eq_upperBdryPair hlu hAu huM huMr.2 (I := I) (J := J) (K := K₂)
          have hm := lowerBdryPair_mono hKc hKa hw hK
          rw [eq_fst_of_eq_swap h1, eq_fst_of_eq_swap h2,
            eq_snd_of_eq_swap h1, eq_snd_of_eq_swap h2]
          exact ⟨hm.2, hm.1⟩

theorem xOpt_mono_K (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hr : 0 < r) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) : xOpt l u I J A r K₁ ≤ xOpt l u I J A r K₂ :=
  (xyOpt_mono_K_pair hl_le hu_le hl_eq hA hI hJ hr hK).1

theorem yOpt_mono_K (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hr : 0 < r) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) : yOpt l u I J A r K₁ ≤ yOpt l u I J A r K₂ :=
  (xyOpt_mono_K_pair hl_le hu_le hl_eq hA hI hJ hr hK).2

theorem xOpt_M_eq_one_or_yOpt_M_eq_one (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    xOpt l u I J A r M = 1 ∨ yOpt l u I J A r M = 1 := by
  have hsum := anomBudget_add_nullBudget_le (A := A) hI hJ
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · obtain ⟨hAne, hAc⟩ := nonempty_and_compl_of_eq hlu hl_eq hA
    have hKa := anomBudget_pos hAne hI; have hKc := nullBudget_pos hAc hJ
    by_cases hcmp : anomBudget I A ≤ klRatio I J A * nullBudget J A
    · left; rw [xOpt_eq_of_eq_le hlu hcmp, min_eq_right_iff, one_le_div hKa]; linarith
    · right; rw [yOpt_eq_of_eq_gt hlu (lt_of_not_ge hcmp), min_eq_right_iff, one_le_div hKc]
      linarith
  · by_cases hmid : l < A.card ∧ A.card < u
    · obtain ⟨hAne, hAc⟩ := nonempty_and_compl_of_lt_lt hu_le hmid.1 hmid.2
      have h1 := xyOpt_eq_intPair hlu hmid.1 hmid.2 (I := I) (J := J) (r := r) (K := M)
      rw [eq_fst_of_pair_eq h1, eq_snd_of_pair_eq h1]
      exact intPair_at_M (anomBudget_pos hAne hI) (nullBudget_pos hAc hJ)
        (div_pos hr (klRatio_pos hAne hAc hI hJ)) hsum
    · rcases (by omega : A.card = l ∨ A.card = u) with hAl | hAu
      · by_cases h0r : l = 0 ∨ r ≤ 1
        · have hKc := nullBudget_pos (compl_ne_of_card_eq_l hlu hu_le hAl) hJ
          right; rw [yOpt_eq_of_card_eq_l_le hlu hAl h0r, min_eq_right_iff, one_le_div hKc]
          linarith [anomBudget_nonneg (A := A) hI]
        · push Not at h0r
          have hl0 : 0 < l := Nat.pos_of_ne_zero h0r.1
          obtain ⟨hKa, hKc, hz⟩ := lower_bdry_ctx hlu hu_le hAl hl0 h0r.2 hI hJ
          have h1 := xyOpt_eq_lowerBdryPair hlu hAl hl0 h0r.2 (I := I) (J := J) (K := M)
          rw [eq_fst_of_pair_eq h1, eq_snd_of_pair_eq h1]
          exact lowerBdryPair_at_M hKa hKc hz hsum
      · by_cases huMr : u = M ∨ 1 ≤ r
        · have hKa := anomBudget_pos (ne_of_card_eq_u hlu hAu) hI
          left; rw [xOpt_eq_of_card_eq_u_ge hlu hAu huMr, min_eq_right_iff, one_le_div hKa]
          linarith [nullBudget_nonneg (A := A) hJ]
        · push Not at huMr
          have huM : u < M := lt_of_le_of_ne hu_le huMr.1
          obtain ⟨hKc, hKa, hw⟩ := upper_bdry_ctx hlu hAu huM hr huMr.2 hI hJ
          have h1 := xyOpt_eq_upperBdryPair hlu hAu huM huMr.2 (I := I) (J := J) (K := M)
          rw [eq_fst_of_eq_swap h1, eq_snd_of_eq_swap h1]
          exact (lowerBdryPair_at_M hKc hKa hw (by linarith)).symm

theorem cStar_mem_Icc (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hr : 0 < r) (hK : 0 ≤ K) (i : Fin M) : cStar l u I J A r K i ∈ Set.Icc (0 : ℝ) 1 := by
  have hxy := xyOpt_mem_Icc_pair hl_le hu_le hl_eq hA hI hJ hr hK
  by_cases hi : i ∈ A
  · rw [cStar_of_mem l u I J hi]
    refine ⟨div_nonneg (mul_nonneg hxy.1.1 (minAnomKL_nonneg fun k ↦ (hI k).le)) (hI i).le, ?_⟩
    rw [div_le_one (hI i)]
    calc xOpt l u I J A r K * minAnomKL I A ≤ 1 * I i :=
        mul_le_mul hxy.1.2 (minAnomKL_le hi) (minAnomKL_nonneg fun k ↦ (hI k).le) zero_le_one
      _ = I i := one_mul _
  · rw [cStar_of_notMem l u I J hi]
    refine ⟨div_nonneg (mul_nonneg hxy.2.1 (minNullKL_nonneg fun k ↦ (hJ k).le)) (hJ i).le, ?_⟩
    rw [div_le_one (hJ i)]
    calc yOpt l u I J A r K * minNullKL J A ≤ 1 * J i :=
        mul_le_mul hxy.2.2 (minNullKL_le hi) (minNullKL_nonneg fun k ↦ (hJ k).le) zero_le_one
      _ = J i := one_mul _

theorem cStar_pos_iff_mem (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (i : Fin M) :
    (i ∈ A → (0 < cStar l u I J A r K i ↔ 0 < xOpt l u I J A r K)) ∧
      (i ∉ A → (0 < cStar l u I J A r K i ↔ 0 < yOpt l u I J A r K)) := by
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · rw [cStar_of_mem l u I J hi, div_pos_iff_of_pos_right (hI i),
      mul_pos_iff_of_pos_right (minAnomKL_pos ⟨i, hi⟩ hI)]
  · rw [cStar_of_notMem l u I J hi, div_pos_iff_of_pos_right (hJ i),
      mul_pos_iff_of_pos_right (minNullKL_pos ⟨i, Finset.mem_compl.2 hi⟩ hJ)]

theorem xOpt_eq_avg_cStar (hA : A.Nonempty) (hI : ∀ i, 0 < I i) :
    xOpt l u I J A r K =
      ((harmAnomKL I A / minAnomKL I A) / (A.card : ℝ)) * ∑ i ∈ A, cStar l u I J A r K i := by
  have hsum : ∑ i ∈ A, cStar l u I J A r K i = xOpt l u I J A r K * anomBudget I A := by
    calc ∑ i ∈ A, cStar l u I J A r K i = ∑ i ∈ A, xOpt l u I J A r K * (minAnomKL I A / I i) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [cStar_of_mem l u I J hi, mul_div_assoc]
      _ = xOpt l u I J A r K * anomBudget I A := by rw [← Finset.mul_sum, anomBudget_def]
  rw [hsum, anomBudget_eq_card_mul_div hA hI]
  field_simp [Nat.cast_ne_zero.2 hA.card_pos.ne', (minAnomKL_pos hA hI).ne',
    (harmAnomKL_pos hA hI).ne']

theorem yOpt_eq_avg_cStar (hAc : Aᶜ.Nonempty) (hJ : ∀ i, 0 < J i) :
    yOpt l u I J A r K =
      ((harmNullKL J A / minNullKL J A) / (Aᶜ.card : ℝ)) *
        ∑ i ∈ Aᶜ, cStar l u I J A r K i := by
  have hsum : ∑ i ∈ Aᶜ, cStar l u I J A r K i = yOpt l u I J A r K * nullBudget J A := by
    calc ∑ i ∈ Aᶜ, cStar l u I J A r K i =
          ∑ i ∈ Aᶜ, yOpt l u I J A r K * (minNullKL J A / J i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [cStar_of_notMem l u I J (Finset.mem_compl.1 hi), mul_div_assoc]
      _ = yOpt l u I J A r K * nullBudget J A := by
          rw [← Finset.mul_sum, nullBudget_def, anomBudget_def, minNullKL_def]
  rw [hsum, nullBudget_def, anomBudget_eq_card_mul_div hAc hJ, ← minNullKL_def, ← harmNullKL_def]
  field_simp [Nat.cast_ne_zero.2 hAc.card_pos.ne', (minNullKL_pos hAc hJ).ne',
    (harmNullKL_pos hAc hJ).ne']

theorem sum_cStar_eq :
    ∑ i, cStar l u I J A r K i =
      xOpt l u I J A r K * anomBudget I A + yOpt l u I J A r K * nullBudget J A := by
  rw [← Finset.sum_add_sum_compl A]
  have h1 : ∑ i ∈ A, cStar l u I J A r K i = xOpt l u I J A r K * anomBudget I A := by
    calc ∑ i ∈ A, cStar l u I J A r K i = ∑ i ∈ A, xOpt l u I J A r K * (minAnomKL I A / I i) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [cStar_of_mem l u I J hi, mul_div_assoc]
      _ = xOpt l u I J A r K * anomBudget I A := by rw [← Finset.mul_sum, anomBudget_def]
  have h2 : ∑ i ∈ Aᶜ, cStar l u I J A r K i = yOpt l u I J A r K * nullBudget J A := by
    calc ∑ i ∈ Aᶜ, cStar l u I J A r K i =
          ∑ i ∈ Aᶜ, yOpt l u I J A r K * (minNullKL J A / J i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [cStar_of_notMem l u I J (Finset.mem_compl.1 hi), mul_div_assoc]
      _ = yOpt l u I J A r K * nullBudget J A := by
          rw [← Finset.mul_sum, nullBudget_def, anomBudget_def, minNullKL_def]
  rw [h1, h2]

theorem xOpt_mul_add_yOpt_mul_eq_min_threshold (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    xOpt l u I J A r K * anomBudget I A + yOpt l u I J A r K * nullBudget J A =
      min K (fullSamplingThreshold l u I J A r) := by
  have hsum := anomBudget_add_nullBudget_le (A := A) hI hJ
  rw [fullSamplingThreshold_def]
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · obtain ⟨hAne, hAc⟩ := nonempty_and_compl_of_eq hlu hl_eq hA
    have hK1 := xyOpt_eq_linPair hlu (I := I) (J := J) (A := A) (r := r) (K := K)
    have hM1 := xyOpt_eq_linPair hlu (I := I) (J := J) (A := A) (r := r) (K := M)
    rw [eq_fst_of_pair_eq hK1, eq_snd_of_pair_eq hK1,
      eq_fst_of_pair_eq hM1, eq_snd_of_pair_eq hM1]
    exact linPair_budget (anomBudget_pos hAne hI) (nullBudget_pos hAc hJ) hsum
  · by_cases hmid : l < A.card ∧ A.card < u
    · obtain ⟨hAne, hAc⟩ := nonempty_and_compl_of_lt_lt hu_le hmid.1 hmid.2
      have hK1 := xyOpt_eq_intPair hlu hmid.1 hmid.2 (I := I) (J := J) (r := r) (K := K)
      have hM1 := xyOpt_eq_intPair hlu hmid.1 hmid.2 (I := I) (J := J) (r := r) (K := M)
      rw [eq_fst_of_pair_eq hK1, eq_snd_of_pair_eq hK1,
        eq_fst_of_pair_eq hM1, eq_snd_of_pair_eq hM1]
      exact intPair_budget (anomBudget_pos hAne hI) (nullBudget_pos hAc hJ)
        (div_pos hr (klRatio_pos hAne hAc hI hJ)) hsum
    · rcases (by omega : A.card = l ∨ A.card = u) with hAl | hAu
      · by_cases h0r : l = 0 ∨ r ≤ 1
        · have hKc := nullBudget_pos (compl_ne_of_card_eq_l hlu hu_le hAl) hJ
          rw [xOpt_eq_of_card_eq_l_le hlu hAl h0r, yOpt_eq_of_card_eq_l_le hlu hAl h0r,
            xOpt_eq_of_card_eq_l_le hlu hAl h0r, yOpt_eq_of_card_eq_l_le hlu hAl h0r]
          have hKcM : nullBudget J A ≤ M := by linarith [anomBudget_nonneg (A := A) hI]
          simp_rw [zero_mul, zero_add, min_mul_of_nonneg _ _ hKc.le, div_mul_cancel₀ _ hKc.ne',
            one_mul, min_eq_right hKcM]
        · push Not at h0r
          have hl0 : 0 < l := Nat.pos_of_ne_zero h0r.1
          obtain ⟨hKa, hKc, hz⟩ := lower_bdry_ctx hlu hu_le hAl hl0 h0r.2 hI hJ
          have hK1 := xyOpt_eq_lowerBdryPair hlu hAl hl0 h0r.2 (I := I) (J := J) (K := K)
          have hM1 := xyOpt_eq_lowerBdryPair hlu hAl hl0 h0r.2 (I := I) (J := J) (K := M)
          rw [eq_fst_of_pair_eq hK1, eq_snd_of_pair_eq hK1,
            eq_fst_of_pair_eq hM1, eq_snd_of_pair_eq hM1]
          exact lowerBdryPair_budget hKa hKc hz hsum
      · by_cases huMr : u = M ∨ 1 ≤ r
        · have hKa := anomBudget_pos (ne_of_card_eq_u hlu hAu) hI
          rw [xOpt_eq_of_card_eq_u_ge hlu hAu huMr, yOpt_eq_of_card_eq_u_ge hlu hAu huMr,
            xOpt_eq_of_card_eq_u_ge hlu hAu huMr, yOpt_eq_of_card_eq_u_ge hlu hAu huMr]
          have hKaM : anomBudget I A ≤ M := by linarith [nullBudget_nonneg (A := A) hJ]
          simp_rw [zero_mul, add_zero, min_mul_of_nonneg _ _ hKa.le, div_mul_cancel₀ _ hKa.ne',
            one_mul, min_eq_right hKaM]
        · push Not at huMr
          have huM : u < M := lt_of_le_of_ne hu_le huMr.1
          obtain ⟨hKc, hKa, hw⟩ := upper_bdry_ctx hlu hAu huM hr huMr.2 hI hJ
          have hK1 := xyOpt_eq_upperBdryPair hlu hAu huM huMr.2 (I := I) (J := J) (K := K)
          have hM1 := xyOpt_eq_upperBdryPair hlu hAu huM huMr.2 (I := I) (J := J) (K := M)
          rw [eq_fst_of_eq_swap hK1, eq_snd_of_eq_swap hK1,
            eq_fst_of_eq_swap hM1, eq_snd_of_eq_swap hM1]
          have hb := lowerBdryPair_budget hKc hKa hw (M := (M : ℝ)) (by linarith) (K := K)
          have hcomm : ∀ p : ℝ × ℝ,
              p.2 * anomBudget I A + p.1 * nullBudget J A =
                p.1 * nullBudget J A + p.2 * anomBudget I A := fun p ↦ add_comm _ _
          rw [hcomm, hcomm, hb]

theorem xOpt_mul_add_yOpt_mul_le_K (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    xOpt l u I J A r K * anomBudget I A + yOpt l u I J A r K * nullBudget J A ≤ K := by
  rw [xOpt_mul_add_yOpt_mul_eq_min_threshold hl_le hu_le hl_eq hA hI hJ hr]; exact min_le_left _ _

theorem sum_cStar_le_K (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    ∑ i, cStar l u I J A r K i ≤ K := by
  rw [sum_cStar_eq]; exact xOpt_mul_add_yOpt_mul_le_K hl_le hu_le hl_eq hA hI hJ hr

theorem one_le_fullSamplingThreshold (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    1 ≤ fullSamplingThreshold l u I J A r := by
  rw [fullSamplingThreshold_def]
  have hxy := xyOpt_mem_Icc_pair hl_le hu_le hl_eq hA hI hJ hr (Nat.cast_nonneg M) (K := M)
  rcases xOpt_M_eq_one_or_yOpt_M_eq_one hl_le hu_le hl_eq hA hI hJ hr with hx1 | hy1
  · have hAne : A.Nonempty := by
      by_contra hAe
      have hc0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hAe)
      have hlu : l < u := by
        rcases eq_or_lt_of_le hl_le with h | h
        · exact ((hl_eq h).1.ne' (by omega)).elim
        · exact h
      rw [xOpt_eq_of_card_eq_l_le hlu (by omega) (Or.inl (by omega))] at hx1; norm_num at hx1
    rw [hx1, one_mul]
    linarith [one_le_anomBudget hAne hI, mul_nonneg hxy.2.1 (nullBudget_nonneg (A := A) hJ)]
  · have hAc : Aᶜ.Nonempty := by
      by_contra hAce
      have hc0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hAce)
      have hc := card_compl_add A
      have hlu : l < u := by
        rcases eq_or_lt_of_le hl_le with h | h
        · exact ((hl_eq h).2.ne (by omega)).elim
        · exact h
      rw [yOpt_eq_of_card_eq_u_ge hlu (by omega) (Or.inl (by omega))] at hy1; norm_num at hy1
    rw [hy1, one_mul]
    linarith [one_le_nullBudget hAc hJ, mul_nonneg hxy.1.1 (anomBudget_nonneg (A := A) hI)]

theorem fullSamplingThreshold_le_M (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    fullSamplingThreshold l u I J A r ≤ M := by
  rw [fullSamplingThreshold_def]
  exact xOpt_mul_add_yOpt_mul_le_K hl_le hu_le hl_eq hA hI hJ hr

theorem xOpt_mul_add_yOpt_mul_eq_K_iff (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    xOpt l u I J A r K * anomBudget I A + yOpt l u I J A r K * nullBudget J A = K ↔
      K ≤ fullSamplingThreshold l u I J A r := by
  rw [xOpt_mul_add_yOpt_mul_eq_min_threshold hl_le hu_le hl_eq hA hI hJ hr, min_eq_left_iff]

theorem xOpt_eq_M_and_yOpt_eq_M_iff (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) (hKM : K ≤ M) :
    (xOpt l u I J A r K = xOpt l u I J A r M ∧ yOpt l u I J A r K = yOpt l u I J A r M) ↔
      fullSamplingThreshold l u I J A r ≤ K := by
  have hm := xyOpt_mono_K_pair hl_le hu_le hl_eq hA hI hJ hr hKM
  have hcomb := xOpt_mul_add_yOpt_mul_eq_min_threshold hl_le hu_le hl_eq hA hI hJ hr (K := K)
  constructor
  · rintro ⟨hx, hy⟩; rw [hx, hy, ← fullSamplingThreshold_def] at hcomb
    exact min_eq_right_iff.1 hcomb.symm
  · intro hQK
    have heq : xOpt l u I J A r K * anomBudget I A + yOpt l u I J A r K * nullBudget J A =
        xOpt l u I J A r M * anomBudget I A + yOpt l u I J A r M * nullBudget J A := by
      rw [hcomb, min_eq_right hQK, fullSamplingThreshold_def]
    have h1pos : 0 ≤ (xOpt l u I J A r M - xOpt l u I J A r K) * anomBudget I A :=
      mul_nonneg (sub_nonneg.2 hm.1) (anomBudget_nonneg (A := A) hI)
    have h2pos : 0 ≤ (yOpt l u I J A r M - yOpt l u I J A r K) * nullBudget J A :=
      mul_nonneg (sub_nonneg.2 hm.2) (nullBudget_nonneg (A := A) hJ)
    have hexp :
        (xOpt l u I J A r M - xOpt l u I J A r K) * anomBudget I A +
          (yOpt l u I J A r M - yOpt l u I J A r K) * nullBudget J A =
        (xOpt l u I J A r M * anomBudget I A + yOpt l u I J A r M * nullBudget J A) -
          (xOpt l u I J A r K * anomBudget I A + yOpt l u I J A r K * nullBudget J A) := by ring
    have h1 : (xOpt l u I J A r M - xOpt l u I J A r K) * anomBudget I A = 0 := by linarith
    have h2 : (yOpt l u I J A r M - yOpt l u I J A r K) * nullBudget J A = 0 := by linarith
    constructor
    · by_cases hKa : anomBudget I A = 0
      · have hAe : ¬ A.Nonempty := fun hne ↦ (anomBudget_pos hne hI).ne' hKa
        have hc0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hAe)
        have hlu : l < u := by
          rcases eq_or_lt_of_le hl_le with h | h
          · exact ((hl_eq h).1.ne' (by omega)).elim
          · exact h
        rw [xOpt_eq_of_card_eq_l_le hlu (by omega) (Or.inl (by omega)),
          xOpt_eq_of_card_eq_l_le hlu (by omega) (Or.inl (by omega))]
      · exact (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hKa)).symm
    · by_cases hKc : nullBudget J A = 0
      · have hAc : ¬ Aᶜ.Nonempty := fun hne ↦ (nullBudget_pos hne hJ).ne' hKc
        have hc0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hAc)
        have hc := card_compl_add A
        have hlu : l < u := by
          rcases eq_or_lt_of_le hl_le with h | h
          · exact ((hl_eq h).2.ne (by omega)).elim
          · exact h
        rw [yOpt_eq_of_card_eq_u_ge hlu (by omega) (Or.inl (by omega)),
          yOpt_eq_of_card_eq_u_ge hlu (by omega) (Or.inl (by omega))]
      · exact (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hKc)).symm

theorem fullSamplingThreshold_eq_sInf (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    fullSamplingThreshold l u I J A r =
      sInf { K ∈ Set.Ioc (0 : ℝ) M |
        xOpt l u I J A r K = xOpt l u I J A r M ∧ yOpt l u I J A r K = yOpt l u I J A r M } := by
  symm; apply IsLeast.csInf_eq
  have h1Q := one_le_fullSamplingThreshold hl_le hu_le hl_eq hA hI hJ hr
  have hQM := fullSamplingThreshold_le_M hl_le hu_le hl_eq hA hI hJ hr
  refine ⟨⟨⟨by linarith, hQM⟩,
    (xOpt_eq_M_and_yOpt_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hQM).2 le_rfl⟩, ?_⟩
  rintro K ⟨⟨_, hKM⟩, hEq⟩
  exact (xOpt_eq_M_and_yOpt_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hKM).1 hEq

theorem xOpt_mul_add_yOpt_mul_minKL_eq_M_iff (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) (hKM : K ≤ M) :
    xOpt l u I J A r K * minAnomKL I A + yOpt l u I J A r K * minNullKL J A =
        xOpt l u I J A r M * minAnomKL I A + yOpt l u I J A r M * minNullKL J A ↔
      fullSamplingThreshold l u I J A r ≤ K := by
  rw [← xOpt_eq_M_and_yOpt_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hKM]
  have hm := xyOpt_mono_K_pair hl_le hu_le hl_eq hA hI hJ hr hKM
  constructor
  · intro heq
    have h1pos : 0 ≤ (xOpt l u I J A r M - xOpt l u I J A r K) * minAnomKL I A :=
      mul_nonneg (sub_nonneg.2 hm.1) (minAnomKL_nonneg (A := A) fun k ↦ (hI k).le)
    have h2pos : 0 ≤ (yOpt l u I J A r M - yOpt l u I J A r K) * minNullKL J A :=
      mul_nonneg (sub_nonneg.2 hm.2) (minNullKL_nonneg (A := A) fun k ↦ (hJ k).le)
    have hexp :
        (xOpt l u I J A r M - xOpt l u I J A r K) * minAnomKL I A +
          (yOpt l u I J A r M - yOpt l u I J A r K) * minNullKL J A =
        (xOpt l u I J A r M * minAnomKL I A + yOpt l u I J A r M * minNullKL J A) -
          (xOpt l u I J A r K * minAnomKL I A + yOpt l u I J A r K * minNullKL J A) := by ring
    have h1 : (xOpt l u I J A r M - xOpt l u I J A r K) * minAnomKL I A = 0 := by linarith
    have h2 : (yOpt l u I J A r M - yOpt l u I J A r K) * minNullKL J A = 0 := by linarith
    constructor
    · by_cases hAne : A.Nonempty
      · exact (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (minAnomKL_pos hAne hI).ne')).symm
      · have hc0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hAne)
        have hlu : l < u := by
          rcases eq_or_lt_of_le hl_le with h | h
          · exact ((hl_eq h).1.ne' (by omega)).elim
          · exact h
        rw [xOpt_eq_of_card_eq_l_le hlu (by omega) (Or.inl (by omega)),
          xOpt_eq_of_card_eq_l_le hlu (by omega) (Or.inl (by omega))]
    · by_cases hAc : Aᶜ.Nonempty
      · exact (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (minNullKL_pos hAc hJ).ne')).symm
      · have hc0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hAc)
        have hc := card_compl_add A
        have hlu : l < u := by
          rcases eq_or_lt_of_le hl_le with h | h
          · exact ((hl_eq h).2.ne (by omega)).elim
          · exact h
        rw [yOpt_eq_of_card_eq_u_ge hlu (by omega) (Or.inl (by omega)),
          yOpt_eq_of_card_eq_u_ge hlu (by omega) (Or.inl (by omega))]
  · rintro ⟨hx, hy⟩; rw [hx, hy]

theorem asympDenom_eq_M_iff (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) (hKM : K ≤ M) :
    asympDenom l u I J A r K = asympDenom l u I J A r M ↔
      fullSamplingThreshold l u I J A r ≤ K := by
  rw [← xOpt_eq_M_and_yOpt_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hKM]
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · rw [asympDenom_def, asympDenom_def, ite_eq_left hlu, ite_eq_left hlu,
      xOpt_eq_M_and_yOpt_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hKM,
      ← xOpt_mul_add_yOpt_mul_minKL_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hKM]
  · by_cases hmid : l < A.card ∧ A.card < u
    · obtain ⟨hAne, hAc⟩ := nonempty_and_compl_of_lt_lt hu_le hmid.1 hmid.2
      have hJpos := minNullKL_pos hAc hJ
      have hθ := klRatio_pos hAne hAc hI hJ
      rw [asympDenom_def, asympDenom_def, ite_eq_right hlu.ne, ite_eq_right hlu.ne,
        ite_eq_left hmid, ite_eq_left hmid]
      have hrel : ∀ t, yOpt l u I J A r t = (klRatio I J A / r) * xOpt l u I J A r t := fun t ↦ by
        have ht := xyOpt_eq_intPair hlu hmid.1 hmid.2 (I := I) (J := J) (r := r) (K := t)
        have hrat := ratio_mul_eq_y_of_lt_lt (anomBudget_pos hAne hI) (nullBudget_pos hAc hJ)
          (div_pos hr hθ) (K := t)
        rw [← eq_fst_of_pair_eq ht, ← eq_snd_of_pair_eq ht] at hrat
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hrat.symm
      constructor
      · intro hyEq
        have hy := mul_right_cancel₀ hJpos.ne' hyEq
        have hx : xOpt l u I J A r K = xOpt l u I J A r M := by
          rw [hrel K, hrel M] at hy; exact mul_left_cancel₀ (div_pos hθ hr).ne' hy
        exact ⟨hx, hy⟩
      · rintro ⟨_, hy⟩; rw [hy]
    · rcases (by omega : A.card = l ∨ A.card = u) with hAl | hAu
      · have hnot : ¬ (l < A.card ∧ A.card < u) := by omega
        rw [asympDenom_def, asympDenom_def, ite_eq_right hlu.ne, ite_eq_right hlu.ne,
          ite_eq_right hnot, ite_eq_right hnot, ite_eq_left hAl, ite_eq_left hAl]
        by_cases h0r : l = 0 ∨ r ≤ 1
        · have hJpos := minNullKL_pos (compl_ne_of_card_eq_l hlu hu_le hAl) hJ
          rw [ite_eq_left h0r, ite_eq_left h0r,
            xOpt_eq_of_card_eq_l_le hlu hAl h0r, xOpt_eq_of_card_eq_l_le hlu hAl h0r]
          exact ⟨fun hyEq ↦ ⟨rfl, mul_right_cancel₀ hJpos.ne' hyEq⟩, fun h ↦ by rw [h.2]⟩
        · push Not at h0r
          have hnot0r : ¬ (l = 0 ∨ r ≤ 1) := not_or.2 ⟨h0r.1, not_le.2 h0r.2⟩
          rw [ite_eq_right hnot0r, ite_eq_right hnot0r, div_left_inj₀ hr.ne',
            xOpt_eq_M_and_yOpt_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hKM,
            ← xOpt_mul_add_yOpt_mul_minKL_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hKM]
      · have hnot1 : ¬ (l < A.card ∧ A.card < u) := by omega
        have hnot2 : A.card ≠ l := by omega
        rw [asympDenom_def, asympDenom_def, ite_eq_right hlu.ne, ite_eq_right hlu.ne,
          ite_eq_right hnot1, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot2,
          ite_eq_left hAu, ite_eq_left hAu]
        by_cases huMr : u = M ∨ 1 ≤ r
        · have hIpos := minAnomKL_pos (ne_of_card_eq_u hlu hAu) hI
          rw [ite_eq_left huMr, ite_eq_left huMr, div_left_inj₀ hr.ne',
            yOpt_eq_of_card_eq_u_ge hlu hAu huMr, yOpt_eq_of_card_eq_u_ge hlu hAu huMr]
          exact ⟨fun hxEq ↦ ⟨mul_right_cancel₀ hIpos.ne' hxEq, rfl⟩, fun h ↦ by rw [h.1]⟩
        · push Not at huMr
          have hnotuMr : ¬ (u = M ∨ 1 ≤ r) := not_or.2 ⟨huMr.1, not_le.2 huMr.2⟩
          rw [ite_eq_right hnotuMr, ite_eq_right hnotuMr,
            xOpt_eq_M_and_yOpt_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hKM,
            ← xOpt_mul_add_yOpt_mul_minKL_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hKM]

end ParameterProperties

end Papers.arxiv_2111_09989
