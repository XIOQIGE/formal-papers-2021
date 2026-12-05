module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Fedor V. Fomin, Petr
   A. Golovach, Nidhi Purohit, Kirill Simonov, "FPT Approximation for Fair Minimum-Load
   Clustering", arXiv:2107.09481, https://arxiv.org/abs/2107.09481. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09481.FlowRounding

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FPT Approximation for Fair Assignment

Formalizes the budgeted $(\alpha, \beta)$-fair assignment algorithm (Lemma 4,
`main.tex:682–687`), the budgeted-to-unbudgeted search reduction (Lemma 1,
`main.tex:544–552`), and the $(1 + \epsilon)$-approximation theorem for
$(\alpha, \beta)$-fair assignment (Theorem `thm:fairassgn`, `main.tex:556–558`)
from Section 3 of `arXiv:2107.09481`.

## Main definitions

* `scaledEps`: rescaled accuracy parameter $\epsilon_1 = \min(\epsilon, 1/2) / (\ell + 1)$.
* `budgetedFairAssign`: MILP + Edmonds–Karp flow-rounding procedure for budgeted
  $(\alpha, \beta)$-fair assignment.
* `budgetSearchLow`, `budgetSearchHigh`, `numBudgetProbes`, `firstFeasibleBudget`,
  `fairAssignReduction`: the geometric-grid search reduction of Lemma 1.
* `fairAssignApprox`: the combined $(1 + \epsilon)$-approximation algorithm for
  $(\alpha, \beta)$-fair assignment.

## Main results

* `budgetedFairAssign_spec` (Lemma 4, `main.tex:685–687`): returns a fair assignment of
  cost $\le (1 + \epsilon) B$ or certifies no fair assignment of cost $\le B$ exists.
* `card_scaled_costlyProfile_le` (`main.tex:682–683`): the number of costly-profile
  MILP instances is at most $(2 \ell / \epsilon)^{64(k\ell^2/\epsilon)\log(2\ell/\epsilon)}$.
* `numBudgetProbes_le` and `fairAssignReduction_spec` (Lemma 1, `main.tex:544–552`):
  reduces $(\alpha, \beta)$-fair assignment to $O_\epsilon(\log k)$ budgeted calls.
* `fairAssignApprox_spec` (Theorem `thm:fairassgn`, `main.tex:556–558`): unconditional
  $(1 + \epsilon)$-approximation for $(\alpha, \beta)$-fair assignment for all $\epsilon > 0$,
  together with `one_add_div_three_sq_le`, `one_add_min_div_three_sq_le`, and
  `one_add_div_three_sq_gt_at_six` analyzing the $\epsilon' = \epsilon / 3$ parameter choice.
-/

public section

namespace Papers.arxiv_2107_09481

section ScaledParameter

/-- Rescaled accuracy parameter $\epsilon_1 = \min(\epsilon, 1/2) / (\ell + 1)$ used to absorb
the additive $\ell \epsilon B$ rounding loss across $\ell$ groups (`main.tex:682`). -/
noncomputable def scaledEps (ℓ : ℕ) (ε : ℝ) : ℝ :=
  min ε (1 / 2) / ((ℓ : ℝ) + 1)

/-- `scaledEps ℓ ε` is strictly positive whenever `0 < ε`. -/
theorem scaledEps_pos (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < scaledEps ℓ ε := by
  unfold scaledEps
  have hm : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  positivity

/-- `scaledEps ℓ ε ≤ 1 / 2` for all `ℓ` and `ε`. -/
theorem scaledEps_le_half (ℓ : ℕ) (ε : ℝ) : scaledEps ℓ ε ≤ 1 / 2 := by
  unfold scaledEps
  have hden : (1 : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hm : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
  calc min ε (1 / 2) / ((ℓ : ℝ) + 1)
      ≤ (1 / 2) / ((ℓ : ℝ) + 1) := div_le_div_of_nonneg_right hm (by positivity)
    _ ≤ (1 / 2) / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    _ = 1 / 2 := div_one _

/-- Scaling cancels the $(\ell + 1)$ factor in Lemma 3:
$1 + (\ell + 1) \cdot \mathrm{scaledEps}(\ell, \epsilon) \le 1 + \epsilon$. -/
theorem one_add_mul_scaledEps_le (ℓ : ℕ) (ε : ℝ) :
    1 + ((ℓ : ℝ) + 1) * scaledEps ℓ ε ≤ 1 + ε := by
  unfold scaledEps
  have hden : ((ℓ : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hden]
  linarith [min_le_left ε (1 / 2)]

/-- **Profile count under scaled accuracy (`main.tex:682–683`)**: for `0 < ε ≤ 1 / 2` and
`1 ≤ ℓ`, the number of costly-point profiles probed by the budgeted fair assignment algorithm is
at most $(2 \ell / \epsilon)^{64 (k \ell^2 / \epsilon) \log(2 \ell / \epsilon)} =
(\ell / \epsilon)^{O((k \ell^2 / \epsilon) \log(\ell / \epsilon))}$. -/
theorem card_scaled_costlyProfile_le {X : Type*} [DecidableEq X] (C : Finset X) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (Fintype.card (CostlyProfile C ℓ (scaledEps ℓ ε)) : ℝ) ≤
      (2 * (ℓ : ℝ) / ε) ^ (64 * ((C.card : ℝ) * (ℓ : ℝ) ^ 2 / ε) * Real.log (2 * (ℓ : ℝ) / ε)) := by
  have hse_pos : 0 < scaledEps ℓ ε := scaledEps_pos ℓ hε
  have hse_half : scaledEps ℓ ε ≤ 1 / 2 := scaledEps_le_half ℓ ε
  have hbase := card_costlyProfile_le_rpow C ℓ hse_pos hse_half
  have hse_eq : scaledEps ℓ ε = ε / ((ℓ : ℝ) + 1) := by
    unfold scaledEps
    rw [min_eq_left hε2]
  have hinv_eq : 1 / scaledEps ℓ ε = ((ℓ : ℝ) + 1) / ε := by
    rw [hse_eq, one_div_div]
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have hℓle : ((ℓ : ℝ) + 1) ≤ 2 * (ℓ : ℝ) := by linarith
  have hratio_le : 1 / scaledEps ℓ ε ≤ 2 * (ℓ : ℝ) / ε := by
    rw [hinv_eq]
    exact div_le_div_of_nonneg_right hℓle hε.le
  have hratio_pos : 0 < 1 / scaledEps ℓ ε := by positivity
  have hratio_ge1 : (1 : ℝ) ≤ 1 / scaledEps ℓ ε := by
    rw [le_div_iff₀ hse_pos]
    linarith
  have h2l_ge1 : (1 : ℝ) ≤ 2 * (ℓ : ℝ) / ε := le_trans hratio_ge1 hratio_le
  have hlog_le : Real.log (1 / scaledEps ℓ ε) ≤ Real.log (2 * (ℓ : ℝ) / ε) :=
    Real.log_le_log hratio_pos hratio_le
  have hlog_nn : 0 ≤ Real.log (1 / scaledEps ℓ ε) := Real.log_nonneg hratio_ge1
  have hexp_le :
      32 * ((C.card : ℝ) * (ℓ : ℝ) / scaledEps ℓ ε) * Real.log (1 / scaledEps ℓ ε) ≤
      64 * ((C.card : ℝ) * (ℓ : ℝ) ^ 2 / ε) * Real.log (2 * (ℓ : ℝ) / ε) := by
    have hcoeff :
        32 * ((C.card : ℝ) * (ℓ : ℝ) / scaledEps ℓ ε) ≤
        64 * ((C.card : ℝ) * (ℓ : ℝ) ^ 2 / ε) := by
      rw [hse_eq, div_div_eq_mul_div]
      have hmul : (C.card : ℝ) * (ℓ : ℝ) * ((ℓ : ℝ) + 1) ≤
          (C.card : ℝ) * (ℓ : ℝ) * (2 * (ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_left hℓle (by positivity)
      have hdiv := div_le_div_of_nonneg_right hmul hε.le
      have hrew : (C.card : ℝ) * (ℓ : ℝ) * (2 * (ℓ : ℝ)) / ε =
          2 * ((C.card : ℝ) * (ℓ : ℝ) ^ 2 / ε) := by ring
      linarith
    have hcoeff_nn : 0 ≤ 32 * ((C.card : ℝ) * (ℓ : ℝ) / scaledEps ℓ ε) := by positivity
    calc 32 * ((C.card : ℝ) * (ℓ : ℝ) / scaledEps ℓ ε) * Real.log (1 / scaledEps ℓ ε)
        ≤ 64 * ((C.card : ℝ) * (ℓ : ℝ) ^ 2 / ε) * Real.log (1 / scaledEps ℓ ε) :=
          mul_le_mul_of_nonneg_right hcoeff hlog_nn
      _ ≤ 64 * ((C.card : ℝ) * (ℓ : ℝ) ^ 2 / ε) * Real.log (2 * (ℓ : ℝ) / ε) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hexp_nn :
      0 ≤ 32 * ((C.card : ℝ) * (ℓ : ℝ) / scaledEps ℓ ε) * Real.log (1 / scaledEps ℓ ε) := by
    positivity
  calc (Fintype.card (CostlyProfile C ℓ (scaledEps ℓ ε)) : ℝ)
      ≤ (1 / scaledEps ℓ ε) ^
          (32 * ((C.card : ℝ) * (ℓ : ℝ) / scaledEps ℓ ε) * Real.log (1 / scaledEps ℓ ε)) :=
        hbase
    _ ≤ (2 * (ℓ : ℝ) / ε) ^
          (32 * ((C.card : ℝ) * (ℓ : ℝ) / scaledEps ℓ ε) * Real.log (1 / scaledEps ℓ ε)) :=
        Real.rpow_le_rpow hratio_pos.le hratio_le hexp_nn
    _ ≤ (2 * (ℓ : ℝ) / ε) ^
          (64 * ((C.card : ℝ) * (ℓ : ℝ) ^ 2 / ε) * Real.log (2 * (ℓ : ℝ) / ε)) :=
        Real.rpow_le_rpow_of_exponent_le h2l_ge1 hexp_le

end ScaledParameter

section BudgetedFairAssignment

variable {X : Type*} [PseudoMetricSpace X] [DecidableEq X]

/-- **Budgeted $(\alpha, \beta)$-fair assignment algorithm (Lemma 4, `main.tex:685–687`)**:
for budget `B > 0`, probes costly profiles `z : CostlyProfile C ℓ (scaledEps ℓ ε)` for a feasible
`Fair-LP` solution `(x*, y*)` and rounds it via Edmonds–Karp flow (`combinedAssignOfFairLP`).
For `B ≤ 0`, directly checks zero-cost fair feasibility. -/
noncomputable def budgetedFairAssign {ℓ : ℕ} (P C : Finset X) (group : X → Fin ℓ)
    (α β : Fin ℓ → ℝ) (B ε : ℝ) : Option (X → X) := by
  classical
  exact if 0 < B then
    if hex : ∃ z : CostlyProfile C ℓ (scaledEps ℓ ε),
        Nonempty (FairLPSol P C group α β (scaledEps ℓ ε) B z) then
      some (combinedAssignOfFairLP (Classical.choice (Classical.choose_spec hex)))
    else none
  else
    if hex0 : ∃ φ : X → X, IsFairAssignment P C group α β φ ∧ assignCost P C φ ≤ B then
      some (Classical.choose hex0)
    else none

/-- **Lemma 4 (`main.tex:685–687`)**: for any budget `B ≥ 0` and accuracy `ε > 0`,
`budgetedFairAssign` either returns a fair assignment of cost at most `(1 + ε) B`, or returns
`none` certifying that no fair assignment of cost at most `B` exists. -/
theorem budgetedFairAssign_spec {ℓ : ℕ} (P C : Finset X) (group : X → Fin ℓ)
    (α β : Fin ℓ → ℝ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    (∀ φ, budgetedFairAssign P C group α β B ε = some φ →
      IsFairAssignment P C group α β φ ∧ assignCost P C φ ≤ (1 + ε) * B) ∧
    (budgetedFairAssign P C group α β B ε = none →
      ∀ φ, IsFairAssignment P C group α β φ → B < assignCost P C φ) := by
  classical
  unfold budgetedFairAssign
  by_cases hBpos : 0 < B
  · simp only [hBpos, ↓reduceIte]
    by_cases hex : ∃ z : CostlyProfile C ℓ (scaledEps ℓ ε),
        Nonempty (FairLPSol P C group α β (scaledEps ℓ ε) B z)
    · simp only [hex, ↓reduceDIte]
      refine ⟨fun φ hφ ↦ ?_, fun h ↦ (by cases h)⟩
      have hEq := Option.some.inj hφ
      subst hEq
      set sol := Classical.choice (Classical.choose_spec hex)
      refine ⟨combinedAssignOfFairLP_isFair sol, ?_⟩
      have hcost := combinedAssignOfFairLP_assignCost_le (scaledEps_pos ℓ hε) hBpos sol
      have hmul : (1 + ((ℓ : ℝ) + 1) * scaledEps ℓ ε) * B ≤ (1 + ε) * B :=
        mul_le_mul_of_nonneg_right (one_add_mul_scaledEps_le ℓ ε) hBpos.le
      exact le_trans hcost hmul
    · simp only [hex, ↓reduceDIte]
      refine ⟨fun φ h ↦ (by cases h), fun _ φ hfair ↦ ?_⟩
      by_contra hle
      have hcost : assignCost P C φ ≤ B := not_lt.mp hle
      exact hex (exists_fairLPSol_of_assignCost_le (scaledEps_pos ℓ hε) hBpos hfair hcost)
  · simp only [hBpos, ↓reduceIte]
    by_cases hex0 : ∃ φ : X → X, IsFairAssignment P C group α β φ ∧ assignCost P C φ ≤ B
    · simp only [hex0, ↓reduceDIte]
      refine ⟨fun φ hφ ↦ ?_, fun h ↦ (by cases h)⟩
      have hEq := Option.some.inj hφ
      subst hEq
      obtain ⟨hfair, hcost⟩ := Classical.choose_spec hex0
      refine ⟨hfair, ?_⟩
      have hB0 : B = 0 := le_antisymm (not_lt.mp hBpos) hB
      nlinarith
    · simp only [hex0, ↓reduceDIte]
      refine ⟨fun φ h ↦ (by cases h), fun _ φ hfair ↦ ?_⟩
      by_contra hle
      exact hex0 ⟨φ, hfair, not_lt.mp hle⟩

end BudgetedFairAssignment

section BudgetSearchGrid

variable {X : Type*}

/-- Lower integer exponent $m = \lfloor \log_{1+\epsilon'}(D / k) \rfloor$ (`main.tex:551`). -/
noncomputable def budgetSearchLow (k : ℕ) (ε' D : ℝ) : ℤ :=
  ⌊Real.log (D / (k : ℝ)) / Real.log (1 + ε')⌋

/-- Upper integer exponent $M = \lceil \log_{1+\epsilon'}(D) \rceil$ (`main.tex:551`). -/
noncomputable def budgetSearchHigh (ε' D : ℝ) : ℤ :=
  ⌈Real.log D / Real.log (1 + ε')⌉

/-- Number of geometric-grid budget values $m \le i \le M$ probed by Lemma 1. -/
noncomputable def numBudgetProbes (k : ℕ) (ε' D : ℝ) : ℕ :=
  (budgetSearchHigh ε' D - budgetSearchLow k ε' D).toNat + 1

private theorem zpow_budgetSearchLow_le {k : ℕ} (hk : 1 ≤ k) {ε' D : ℝ} (hε' : 0 < ε')
    (hD : 0 < D) :
    (1 + ε') ^ budgetSearchLow k ε' D ≤ D / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1pos : 0 < 1 + ε' := by linarith
  have hlog : 0 < Real.log (1 + ε') := Real.log_pos (by linarith)
  have hq : 0 < D / (k : ℝ) := div_pos hD hkpos
  have hfl : (budgetSearchLow k ε' D : ℝ) ≤ Real.log (D / (k : ℝ)) / Real.log (1 + ε') :=
    Int.floor_le _
  have hmul : (budgetSearchLow k ε' D : ℝ) * Real.log (1 + ε') ≤ Real.log (D / (k : ℝ)) :=
    (le_div_iff₀ hlog).mp hfl
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log hq, mul_comm, ← Real.rpow_def_of_pos h1pos, Real.rpow_intCast] at hexp
  exact hexp

private theorem le_zpow_budgetSearchHigh {ε' D : ℝ} (hε' : 0 < ε') (hD : 0 < D) :
    D ≤ (1 + ε') ^ budgetSearchHigh ε' D := by
  have h1pos : 0 < 1 + ε' := by linarith
  have hlog : 0 < Real.log (1 + ε') := Real.log_pos (by linarith)
  have hce : Real.log D / Real.log (1 + ε') ≤ (budgetSearchHigh ε' D : ℝ) := Int.le_ceil _
  have hmul : Real.log D ≤ (budgetSearchHigh ε' D : ℝ) * Real.log (1 + ε') :=
    (div_le_iff₀ hlog).mp hce
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log hD, mul_comm, ← Real.rpow_def_of_pos h1pos, Real.rpow_intCast] at hexp
  exact hexp

/-- For `1 ≤ k`, `0 < ε'`, and `0 < D`, `budgetSearchLow k ε' D ≤ budgetSearchHigh ε' D`. -/
theorem budgetSearchLow_le_budgetSearchHigh {k : ℕ} (hk : 1 ≤ k) {ε' D : ℝ} (hε' : 0 < ε')
    (hD : 0 < D) :
    budgetSearchLow k ε' D ≤ budgetSearchHigh ε' D := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have h1 : D / (k : ℝ) ≤ D := div_le_self hD.le hk1
  have hle : (1 + ε') ^ budgetSearchLow k ε' D ≤ (1 + ε') ^ budgetSearchHigh ε' D :=
    le_trans (zpow_budgetSearchLow_le hk hε' hD) (le_trans h1 (le_zpow_budgetSearchHigh hε' hD))
  by_contra hgt
  have hlt : budgetSearchHigh ε' D < budgetSearchLow k ε' D := not_le.mp hgt
  have := zpow_lt_zpow_right₀ (by linarith : (1 : ℝ) < 1 + ε') hlt
  linarith

/-- **Lemma 1 call-count bound (`main.tex:551`)**: the number of budgets probed is at most
$\log(k) / \log(1 + \epsilon') + 3 = O_{\epsilon'}(\log k)$. -/
theorem numBudgetProbes_le {k : ℕ} (hk : 1 ≤ k) {ε' D : ℝ} (hε' : 0 < ε') (hD : 0 < D) :
    (numBudgetProbes k ε' D : ℝ) ≤ Real.log (k : ℝ) / Real.log (1 + ε') + 3 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log (1 + ε') := Real.log_pos (by linarith)
  have hle : budgetSearchLow k ε' D ≤ budgetSearchHigh ε' D :=
    budgetSearchLow_le_budgetSearchHigh hk hε' hD
  have hdiff : (numBudgetProbes k ε' D : ℝ) =
      (budgetSearchHigh ε' D : ℝ) - (budgetSearchLow k ε' D : ℝ) + 1 := by
    unfold numBudgetProbes
    have hnn : 0 ≤ budgetSearchHigh ε' D - budgetSearchLow k ε' D := sub_nonneg.mpr hle
    have hcast : (((budgetSearchHigh ε' D - budgetSearchLow k ε' D).toNat : ℕ) : ℝ) =
        (budgetSearchHigh ε' D : ℝ) - (budgetSearchLow k ε' D : ℝ) := by
      have h1 : ((budgetSearchHigh ε' D - budgetSearchLow k ε' D).toNat : ℤ) =
          budgetSearchHigh ε' D - budgetSearchLow k ε' D := Int.toNat_of_nonneg hnn
      exact_mod_cast h1
    push_cast
    linarith
  have hm_gt : Real.log (D / (k : ℝ)) / Real.log (1 + ε') - 1 < (budgetSearchLow k ε' D : ℝ) :=
    Int.sub_one_lt_floor _
  have hM_lt : (budgetSearchHigh ε' D : ℝ) < Real.log D / Real.log (1 + ε') + 1 :=
    Int.ceil_lt_add_one _
  have hsub : Real.log D / Real.log (1 + ε') - Real.log (D / (k : ℝ)) / Real.log (1 + ε') =
      Real.log (k : ℝ) / Real.log (1 + ε') := by
    rw [Real.log_div hD.ne' hkpos.ne']
    ring
  linarith

/-- For `0 < ε' ≤ 1`, `numBudgetProbes k ε' D ≤ (2 / ε') * Real.log k + 3`. -/
theorem numBudgetProbes_le_inv_eps {k : ℕ} (hk : 1 ≤ k) {ε' D : ℝ} (hε' : 0 < ε')
    (hε'1 : ε' ≤ 1) (hD : 0 < D) :
    (numBudgetProbes k ε' D : ℝ) ≤ (2 / ε') * Real.log (k : ℝ) + 3 := by
  have h1 := numBudgetProbes_le hk hε' hD
  have hpos : 0 < 1 + ε' := by linarith
  have hlog_ge : ε' / 2 ≤ Real.log (1 + ε') := by
    have ha := Real.one_sub_inv_le_log_of_pos hpos
    have hsub : 1 - (1 + ε')⁻¹ = ε' / (1 + ε') := by field_simp; ring
    have hb : ε' / 2 ≤ ε' / (1 + ε') := by
      rw [div_le_div_iff₀ (by norm_num) hpos]
      nlinarith
    linarith
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hk)
  have hdiv : Real.log (k : ℝ) / Real.log (1 + ε') ≤ (2 / ε') * Real.log (k : ℝ) := by
    rw [div_le_iff₀ (Real.log_pos (by linarith))]
    calc Real.log (k : ℝ) = (2 / ε') * Real.log (k : ℝ) * (ε' / 2) := by field_simp
      _ ≤ (2 / ε') * Real.log (k : ℝ) * Real.log (1 + ε') :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  linarith

/-- Linear scan over `i = 0, 1, ..., len - 1`, calling budgeted solver `A ((1 + ε') ^ (m + i)) ε'`
and returning the first feasible assignment together with the index `i` at which it succeeded. -/
noncomputable def firstFeasibleBudget (A : ℝ → ℝ → Option (X → X)) (ε' : ℝ) (m : ℤ) :
    ℕ → Option (ℕ × (X → X))
  | 0 => none
  | len + 1 =>
    match firstFeasibleBudget A ε' m len with
    | some res => some res
    | none =>
      match A ((1 + ε') ^ (m + (len : ℤ))) ε' with
      | some φ => some (len, φ)
      | none => none

private theorem firstFeasibleBudget_spec (A : ℝ → ℝ → Option (X → X)) (ε' : ℝ) (m : ℤ) :
    ∀ len : ℕ,
      (∀ i φ, firstFeasibleBudget A ε' m len = some (i, φ) →
        i < len ∧
        A ((1 + ε') ^ (m + (i : ℤ))) ε' = some φ ∧
        ∀ j < i, A ((1 + ε') ^ (m + (j : ℤ))) ε' = none) ∧
      (firstFeasibleBudget A ε' m len = none →
        ∀ j < len, A ((1 + ε') ^ (m + (j : ℤ))) ε' = none) := by
  intro len
  induction len with
  | zero =>
    simp [firstFeasibleBudget]
  | succ len ih =>
    unfold firstFeasibleBudget
    cases hrec : firstFeasibleBudget A ε' m len with
    | some res =>
      rcases res with ⟨i₀, φ₀⟩
      obtain ⟨hi₀, hA₀, hprev⟩ := ih.1 i₀ φ₀ hrec
      refine ⟨fun i φ h ↦ ?_, fun h ↦ by cases h⟩
      have hEq : (i₀, φ₀) = (i, φ) := Option.some.inj h
      cases hEq
      exact ⟨Nat.lt_succ_of_lt hi₀, hA₀, hprev⟩
    | none =>
      have hnone := ih.2 hrec
      cases hA : A ((1 + ε') ^ (m + (len : ℤ))) ε' with
      | some φ₀ =>
        refine ⟨fun i φ h ↦ ?_, fun h ↦ (by cases h)⟩
        have hEq : (len, φ₀) = (i, φ) := Option.some.inj h
        cases hEq
        exact ⟨Nat.lt_succ_self len, hA, hnone⟩
      | none =>
        refine ⟨fun i φ h ↦ (by cases h), fun _ j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hnone j hlt
        · exact hA

end BudgetSearchGrid

section BudgetReductionLemma

variable {X : Type*} [PseudoMetricSpace X] [DecidableEq X]

/-- **Lemma 1 reduction (`main.tex:544–552`)**: given a budgeted fair assignment algorithm `A`
and step parameter `ε' > 0`, solves unbudgeted $(\alpha, \beta)$-fair assignment using an optimal
fair $k$-median cost `D` and at most `numBudgetProbes C.card ε' D` calls to `A`. -/
noncomputable def fairAssignReduction {ℓ : ℕ} (A : ℝ → ℝ → Option (X → X))
    (P C : Finset X) (group : X → Fin ℓ) (α β : Fin ℓ → ℝ) (ε' : ℝ) : Option (X → X) := by
  classical
  exact if hex : ∃ φ, IsFairAssignment P C group α β φ then
    let D := optFairMedianCost P C group α β
    if 0 < D then
      let m := budgetSearchLow C.card ε' D
      let nProbes := numBudgetProbes C.card ε' D
      (firstFeasibleBudget A ε' m nProbes).map Prod.snd
    else
      some (Classical.choose (exists_opt_fairMedianAssignment hex))
  else
    none

/-- **Lemma 1 (`main.tex:544–552`)**: if `A` is a valid budgeted $(\alpha, \beta)$-fair
assignment solver and `(1 + ε') ^ 2 ≤ 1 + ε` (in particular, `ε' = ε / 3` whenever
`0 < ε ≤ 3`, or `ε' = min (ε / 3) 1` for arbitrary `ε > 0`), then whenever a fair assignment
exists, `fairAssignReduction A P C group α β ε'` returns a fair assignment of cost at most
`(1 + ε) * optFairAssignCost P C group α β` (using at most `numBudgetProbes C.card ε' D`
budgeted calls). -/
theorem fairAssignReduction_spec {ℓ : ℕ} {A : ℝ → ℝ → Option (X → X)}
    {P C : Finset X} {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} {ε ε' : ℝ}
    (hε' : 0 < ε') (hsq : (1 + ε') ^ 2 ≤ 1 + ε)
    (hA : ∀ B ≥ 0,
      (∀ φ, A B ε' = some φ →
        IsFairAssignment P C group α β φ ∧ assignCost P C φ ≤ (1 + ε') * B) ∧
      (A B ε' = none → ∀ φ, IsFairAssignment P C group α β φ → B < assignCost P C φ)) :
    ((∃ φ, IsFairAssignment P C group α β φ) →
      ∃ φ, fairAssignReduction A P C group α β ε' = some φ ∧
        IsFairAssignment P C group α β φ ∧
        assignCost P C φ ≤ (1 + ε) * optFairAssignCost P C group α β) ∧
    ((¬ ∃ φ, IsFairAssignment P C group α β φ) →
      fairAssignReduction A P C group α β ε' = none) := by
  classical
  refine ⟨fun hex ↦ ?_, fun hno ↦ by simp [fairAssignReduction, hno]⟩
  unfold fairAssignReduction
  simp only [hex, ↓reduceDIte]
  set D := optFairMedianCost P C group α β
  set OPT := optFairAssignCost P C group α β
  have hD_nn : 0 ≤ D := optFairMedianCost_nonneg hex
  have hOPT_nn : 0 ≤ OPT := optFairAssignCost_nonneg hex
  have hOPT_le_D : OPT ≤ D := optFairAssignCost_le_optFairMedianCost hex
  by_cases hD : 0 < D
  · simp only [show 0 < optFairMedianCost P C group α β from hD, ↓reduceIte]
    have hCne : C.Nonempty := by
      rcases C.eq_empty_or_nonempty with rfl | hne
      · obtain ⟨φ₀, _, hcost₀⟩ := exists_opt_fairMedianAssignment hex
        have hle0 := fairMedianCost_le_card_mul_assignCost P ∅ φ₀
        simp only [Finset.card_empty, Nat.cast_zero, zero_mul] at hle0
        have hD0 : D ≤ 0 := by
          change optFairMedianCost P ∅ group α β ≤ 0
          linarith
        linarith
      · exact hne
    have hk : 1 ≤ C.card := hCne.card_pos
    have hD_div_le : D / (C.card : ℝ) ≤ OPT := optFairMedianCost_div_le_optFairAssignCost hCne hex
    set m := budgetSearchLow C.card ε' D
    set M := budgetSearchHigh ε' D
    set nProbes := numBudgetProbes C.card ε' D
    have hm_le_M : m ≤ M := budgetSearchLow_le_budgetSearchHigh hk hε' hD
    have h1pos : 0 < 1 + ε' := by linarith
    have hm_le_OPT : (1 + ε') ^ m ≤ OPT :=
      le_trans (zpow_budgetSearchLow_le hk hε' hD) hD_div_le
    have hOPT_le_M : OPT ≤ (1 + ε') ^ M :=
      le_trans hOPT_le_D (le_zpow_budgetSearchHigh hε' hD)
    have hsearch := firstFeasibleBudget_spec A ε' m nProbes
    cases hres : firstFeasibleBudget A ε' m nProbes with
    | none =>
      exfalso
      have hidx : (M - m).toNat < nProbes := by
        unfold nProbes numBudgetProbes
        omega
      have hM_none := hsearch.2 hres (M - m).toNat hidx
      have hmeq : m + ((M - m).toNat : ℤ) = M := by
        rw [Int.toNat_of_nonneg (sub_nonneg.mpr hm_le_M)]
        omega
      rw [hmeq] at hM_none
      obtain ⟨φopt, hφopt_fair, hφopt_cost⟩ := exists_opt_fairAssignment hex
      have hgt := (hA ((1 + ε') ^ M) (zpow_nonneg h1pos.le M)).2 hM_none φopt hφopt_fair
      rw [hφopt_cost] at hgt
      linarith
    | some res =>
      rcases res with ⟨i, φ⟩
      obtain ⟨_, hAi, hprev⟩ := hsearch.1 i φ hres
      have hBi_nn : 0 ≤ (1 + ε') ^ (m + (i : ℤ)) := zpow_nonneg h1pos.le _
      obtain ⟨hφ_fair, hφ_cost⟩ := (hA _ hBi_nn).1 φ hAi
      have hB'_le : (1 + ε') ^ (m + (i : ℤ)) ≤ (1 + ε') * OPT := by
        cases i with
        | zero =>
          simp only [Nat.cast_zero, add_zero]
          have : (1 + ε') ^ m ≤ 1 * OPT := by simpa using hm_le_OPT
          nlinarith
        | succ j =>
          have hprev_j := hprev j (Nat.lt_succ_self j)
          obtain ⟨φopt, hφopt_fair, hφopt_cost⟩ := exists_opt_fairAssignment hex
          have hlt := (hA ((1 + ε') ^ (m + (j : ℤ))) (zpow_nonneg h1pos.le _)).2 hprev_j
            φopt hφopt_fair
          rw [hφopt_cost] at hlt
          have hpow : (1 + ε') ^ (m + ((j + 1 : ℕ) : ℤ)) =
              (1 + ε') * (1 + ε') ^ (m + (j : ℤ)) := by
            have hexp : m + ((j + 1 : ℕ) : ℤ) = (m + (j : ℤ)) + 1 := by omega
            rw [hexp, zpow_add_one₀ h1pos.ne', mul_comm]
          rw [hpow]
          nlinarith
      refine ⟨φ, by simp, hφ_fair, ?_⟩
      calc assignCost P C φ
          ≤ (1 + ε') * (1 + ε') ^ (m + (i : ℤ)) := hφ_cost
        _ ≤ (1 + ε') * ((1 + ε') * OPT) := mul_le_mul_of_nonneg_left hB'_le h1pos.le
        _ = (1 + ε') ^ 2 * OPT := by ring
        _ ≤ (1 + ε) * OPT := mul_le_mul_of_nonneg_right hsq hOPT_nn
  · simp only [show ¬ 0 < optFairMedianCost P C group α β from hD, ↓reduceIte]
    have hD0 : D = 0 := le_antisymm (not_lt.mp hD) hD_nn
    set φ₀ := Classical.choose (exists_opt_fairMedianAssignment hex)
    obtain ⟨hφ₀_fair, hφ₀_med⟩ := Classical.choose_spec (exists_opt_fairMedianAssignment hex)
    have hcost0 : assignCost P C φ₀ ≤ 0 := by
      have hle := assignCost_le_fairMedianCost P C φ₀
      linarith
    have h1ε_nn : 0 ≤ 1 + ε := by nlinarith
    refine ⟨φ₀, rfl, hφ₀_fair, le_trans hcost0 (mul_nonneg h1ε_nn hOPT_nn)⟩

/-- Verification of `(1 + ε / 3) ^ 2 ≤ 1 + ε` for `0 < ε ≤ 3` (the parameter choice in
`main.tex:551`). -/
theorem one_add_div_three_sq_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε3 : ε ≤ 3) :
    (1 + ε / 3) ^ 2 ≤ 1 + ε := by
  nlinarith

/-- Verification of `(1 + min (ε / 3) 1) ^ 2 ≤ 1 + ε` for all `ε > 0`. -/
theorem one_add_min_div_three_sq_le {ε : ℝ} (hε : 0 < ε) :
    (1 + min (ε / 3) 1) ^ 2 ≤ 1 + ε := by
  by_cases h : ε ≤ 3
  · rw [min_eq_left (by linarith)]
    exact one_add_div_three_sq_le hε.le h
  · rw [min_eq_right (by linarith)]
    nlinarith

/-- Witness for `## Formalization Notes`: at `ε = 6 > 3`, `(1 + ε / 3) ^ 2 > 1 + ε`, showing why
`ε ≤ 3` (or capping `ε' = min (ε / 3) 1`) is necessary in Lemma 1 (`main.tex:551`). -/
theorem one_add_div_three_sq_gt_at_six : (1 + (6 : ℝ) / 3) ^ 2 > 1 + 6 := by
  norm_num

end BudgetReductionLemma

section FairAssignMainTheorem

variable {X : Type*} [PseudoMetricSpace X] [DecidableEq X]

/-- **Theorem `thm:fairassgn` algorithm (`main.tex:556–558`)**: $(1 + \epsilon)$-approximation
algorithm for $(\alpha, \beta)$-fair assignment combining Lemma 1 (`fairAssignReduction`) with
Lemma 4 (`budgetedFairAssign`). -/
noncomputable def fairAssignApprox {ℓ : ℕ} (P C : Finset X) (group : X → Fin ℓ)
    (α β : Fin ℓ → ℝ) (ε : ℝ) : Option (X → X) :=
  fairAssignReduction (budgetedFairAssign P C group α β) P C group α β (min (ε / 3) 1)

/-- **Theorem `thm:fairassgn` (`main.tex:556–558`)**: for every `ε > 0`, `fairAssignApprox`
produces a $(1 + \epsilon)$-approximate $(\alpha, \beta)$-fair assignment whenever one exists,
and returns `none` iff no fair assignment exists. -/
theorem fairAssignApprox_spec {ℓ : ℕ} (P C : Finset X) (group : X → Fin ℓ)
    (α β : Fin ℓ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ((∃ φ, IsFairAssignment P C group α β φ) →
      ∃ φ, fairAssignApprox P C group α β ε = some φ ∧
        IsFairAssignment P C group α β φ ∧
        assignCost P C φ ≤ (1 + ε) * optFairAssignCost P C group α β) ∧
    ((¬ ∃ φ, IsFairAssignment P C group α β φ) →
      fairAssignApprox P C group α β ε = none) := by
  have hε' : 0 < min (ε / 3) 1 := lt_min (by linarith) (by norm_num)
  exact fairAssignReduction_spec hε' (one_add_min_div_three_sq_le hε) fun B hB ↦
    budgetedFairAssign_spec P C group α β hB hε'

end FairAssignMainTheorem

section FairAssignComplexity

/-- Algebraic composition of the `Fair-LP` probe count and the Proposition `proposition:MILP`
time bound ($K^{c_1 K} L^{c_2}$ for $K = k \ell$ integral variables) yielding the total running
time bound of Theorem `thm:fairassgn` (`main.tex:557, 683–687`). -/
theorem fairAssignApprox_milp_calls_bound {X : Type*} [DecidableEq X] {ℓ : ℕ} (C : Finset X)
    (hC : 1 ≤ C.card) (hℓ : 1 ≤ ℓ) {ε D : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hD : 0 < D) :
    (numBudgetProbes C.card (min (ε / 3) 1) D : ℝ) *
      (Fintype.card (CostlyProfile C ℓ (scaledEps ℓ (min (ε / 3) 1))) : ℝ) ≤
      ((6 / ε) * Real.log (C.card : ℝ) + 3) *
        (6 * (ℓ : ℝ) / ε) ^
          (192 * ((C.card : ℝ) * (ℓ : ℝ) ^ 2 / ε) * Real.log (6 * (ℓ : ℝ) / ε)) := by
  have hε'_eq : min (ε / 3) 1 = ε / 3 := min_eq_left (by linarith)
  rw [hε'_eq]
  have hε3_pos : 0 < ε / 3 := by linarith
  have hε3_half : ε / 3 ≤ 1 / 2 := by linarith
  have hprobes : (numBudgetProbes C.card (ε / 3) D : ℝ) ≤ (6 / ε) * Real.log (C.card : ℝ) + 3 := by
    have h := numBudgetProbes_le_inv_eps hC hε3_pos (by linarith) hD
    have heq : (2 : ℝ) / (ε / 3) = 6 / ε := by ring
    rwa [heq] at h
  have hcard := card_scaled_costlyProfile_le C hℓ hε3_pos hε3_half
  have hsimp1 : 2 * (ℓ : ℝ) / (ε / 3) = 6 * (ℓ : ℝ) / ε := by ring
  have hsimp2 : 64 * ((C.card : ℝ) * (ℓ : ℝ) ^ 2 / (ε / 3)) =
      192 * ((C.card : ℝ) * (ℓ : ℝ) ^ 2 / ε) := by ring
  rw [hsimp1, hsimp2] at hcard
  exact mul_le_mul hprobes hcard (Nat.cast_nonneg _)
    (by
      have hlogk : 0 ≤ Real.log (C.card : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hC)
      positivity)

end FairAssignComplexity

end Papers.arxiv_2107_09481
