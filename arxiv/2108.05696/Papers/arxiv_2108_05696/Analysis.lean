module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jafar Jafarov, Sanchit Kalhan, Konstantin
   Makarychev, Yury Makarychev, "Correlation Clustering with Asymmetric Classification Errors",
   arXiv:2108.05696, https://arxiv.org/abs/2108.05696. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05696.Algorithm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of the Approximation Algorithm for Complete Graphs (Section 3 & Theorem `thm:main`)

Formalization of Sections 3.2, 3.3, and 3.4 and Theorem `thm:main` (`main.tex:249-252`, `533-1041`)
of Jafarov, Kalhan, Makarychev, and Makarychev (*Correlation Clustering with Asymmetric
Classification Errors*, `arXiv:2108.05696`).

For `α ∈ (0, 1]`, we set `A = 3 + 2 log (1 / α)` (`approxFactor α`) and define the threshold
function `f_α` (`thresholdFn α`) piecewise across `α ≤ 0.169` (`thresholdFnSmall`) and
`α > 0.169` (`thresholdFnLarge`). We establish the general triangle-slack claims
(`claim_what_t_i_looks_like`, `claim_negative_pays`, `claim_positive_is_enough`,
`claim_positive_pays`, `claim_all_pay`), which are also reused in Section 5 for complete bipartite
graphs, prove Lemma `lem:wr-geq-0` in both regimes `α ≤ 0.169` and `α ≥ 0.169`, and conclude
Theorem `thm:main` via Theorem `thm:L4`.

## Main definitions

- `Papers.arxiv_2108_05696.approxFactor`: `A(α) = 3 + 2 log (1 / α)`.
- `Papers.arxiv_2108_05696.expThresholdFn`, `thresholdFnSmall`, `thresholdFnLarge`,
  `thresholdFn`: rounding functions `f_α` (`main.tex:540-556`).
- `Papers.arxiv_2108_05696.edgeSlack`: slack expression `t_i` (`main.tex:621`, `635-639`).

## Main results

- `Papers.arxiv_2108_05696.claim_what_t_i_looks_like` (`cl:what_t_i_looks_like`),
  `claim_negative_pays` (`cl:negative_pays`), `claim_positive_is_enough` (`positive_is_enough`),
  `claim_positive_pays` (`cl:positive_pays`), `claim_all_pay` (`cl:all_pay`),
  `claim_refined_small_alpha` (`refined_x_2`, `refined_x_3`).
- `Papers.arxiv_2108_05696.lemma_wr_geq_zero` (`lem:wr-geq-0`, `main.tex:626-630`).
- `Papers.arxiv_2108_05696.theorem_main`, `theorem_main_opt` (`thm:main`, `main.tex:249-252`).
-/

public section

namespace Papers.arxiv_2108_05696

/-! ### Approximation Factor and Threshold Functions -/

/-- Approximation factor `A = 3 + 2 log_e (1 / α)` for Theorem `thm:main` (`main.tex:250`, `536`).
-/
noncomputable def approxFactor (α : ℝ) : ℝ :=
  3 + 2 * Real.log (1 / α)

/-- `approxFactor α ≥ 3` whenever `α ∈ (0, 1]`. -/
theorem three_le_approxFactor {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) : 3 ≤ approxFactor α := by
  unfold approxFactor
  have hlog : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα1)
  linarith

/-- Threshold function `f_α` in the small-`α` regime `α ≤ 0.169` (`main.tex:540-545`), generalized
to arbitrary parameter `A > 0` so it can be reused with `A = 5 + 2 log (1 / α)` in Section 5. -/
noncomputable def expThresholdFn (A x : ℝ) : ℝ :=
  if x < 1 / 2 - 1 / (2 * A) then 1 - Real.exp (-A * x) else 1

/-- Threshold function `f_α` for `α ≤ 0.169` (`main.tex:540-545`). -/
noncomputable def thresholdFnSmall (α x : ℝ) : ℝ :=
  expThresholdFn (approxFactor α) x

/-- Threshold function `f_α` for `α ≥ 0.169` (`main.tex:549-555`). -/
noncomputable def thresholdFnLarge (α x : ℝ) : ℝ :=
  if x < 1 / approxFactor α then 0
  else if x < 1 / 2 - 1 / (2 * approxFactor α) then (1 - α) / 3
  else 1

/-- Combined threshold function `f_α` for Theorem `thm:main` (`main.tex:536-556`). -/
noncomputable def thresholdFn (α x : ℝ) : ℝ :=
  if α ≤ 169 / 1000 then thresholdFnSmall α x else thresholdFnLarge α x

/-- Explicit formula for `expThresholdFn` below the cutoff `1/2 - 1/(2A)`. -/
theorem expThresholdFn_of_lt {A x : ℝ} (hx : x < 1 / 2 - 1 / (2 * A)) :
    expThresholdFn A x = 1 - Real.exp (-A * x) := by
  unfold expThresholdFn
  simp only [hx, ↓reduceIte]

/-- `expThresholdFn A 0 = 0` for `A > 1`. -/
theorem expThresholdFn_zero {A : ℝ} (hA : 1 < A) : expThresholdFn A 0 = 0 := by
  have hpos : (0 : ℝ) < 1 / 2 - 1 / (2 * A) := by
    have hA0 : 0 < A := by linarith
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [expThresholdFn_of_lt hpos]
  simp

/-- `expThresholdFn A x ∈ [0, 1]` for `A > 0` and `x ≥ 0`. -/
theorem expThresholdFn_mem_Icc {A x : ℝ} (hA : 0 < A) (hx : 0 ≤ x) :
    expThresholdFn A x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold expThresholdFn
  split_ifs
  · constructor
    · have hle : Real.exp (-A * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    · have hpos : 0 < Real.exp (-A * x) := Real.exp_pos _
      linarith
  · exact ⟨by norm_num, le_rfl⟩

/-- `expThresholdFn A` is monotone on `[0, ∞)` for `A > 0`. -/
theorem expThresholdFn_mono {A : ℝ} (hA : 0 < A) :
    MonotoneOn (expThresholdFn A) (Set.Ici (0 : ℝ)) := by
  intro a ha b hb hab
  unfold expThresholdFn
  by_cases ha' : a < 1 / 2 - 1 / (2 * A)
  · by_cases hb' : b < 1 / 2 - 1 / (2 * A)
    · simp only [ha', hb', ↓reduceIte]
      have hle : Real.exp (-A * b) ≤ Real.exp (-A * a) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
    · simp only [ha', hb', ↓reduceIte]
      have hpos : 0 < Real.exp (-A * a) := Real.exp_pos _
      linarith
  · have hb' : ¬ b < 1 / 2 - 1 / (2 * A) := by linarith
    simp only [ha', hb', ↓reduceIte, le_rfl]

/-- `expThresholdFn A x = 1` for `x ≥ 1/2 - 1/(2A)`. -/
theorem expThresholdFn_eq_one_of_ge {A x : ℝ} (hx : 1 / 2 - 1 / (2 * A) ≤ x) :
    expThresholdFn A x = 1 := by
  unfold expThresholdFn
  have hnot : ¬ x < 1 / 2 - 1 / (2 * A) := not_lt.mpr hx
  simp only [hnot, ↓reduceIte]

/-- `thresholdFnLarge α x = 0` for `x < 1 / approxFactor α`. -/
theorem thresholdFnLarge_of_lt {α x : ℝ} (hx : x < 1 / approxFactor α) :
    thresholdFnLarge α x = 0 := by
  unfold thresholdFnLarge
  simp only [hx, ↓reduceIte]

/-- `thresholdFnLarge α x = (1 - α) / 3` on `[1 / A, 1/2 - 1/(2A))`. -/
theorem thresholdFnLarge_of_mid {α x : ℝ} (hx1 : 1 / approxFactor α ≤ x)
    (hx2 : x < 1 / 2 - 1 / (2 * approxFactor α)) :
    thresholdFnLarge α x = (1 - α) / 3 := by
  unfold thresholdFnLarge
  have h1 : ¬ x < 1 / approxFactor α := not_lt.mpr hx1
  simp only [h1, hx2, ↓reduceIte]

/-- `thresholdFnLarge α 0 = 0` for `α ∈ (0, 1]`. -/
theorem thresholdFnLarge_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    thresholdFnLarge α 0 = 0 := by
  have hA : 3 ≤ approxFactor α := three_le_approxFactor hα0 hα1
  have hpos : (0 : ℝ) < 1 / approxFactor α := by positivity
  exact thresholdFnLarge_of_lt hpos

/-- `thresholdFnLarge α x ∈ [0, 1]` for `α ∈ (0, 1]`. -/
theorem thresholdFnLarge_mem_Icc {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    thresholdFnLarge α x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold thresholdFnLarge
  split_ifs
  · exact ⟨le_rfl, by norm_num⟩
  · constructor <;> linarith
  · exact ⟨by norm_num, le_rfl⟩

/-- `thresholdFnLarge α` is monotone for `α ∈ (0, 1]`. -/
theorem thresholdFnLarge_mono {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Monotone (thresholdFnLarge α) := by
  intro a b hab
  unfold thresholdFnLarge
  split_ifs <;> linarith

/-- `thresholdFnLarge α x = 1` for `x ≥ 1/2 - 1/(2A)`. -/
theorem thresholdFnLarge_eq_one_of_ge {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : 1 / 2 - 1 / (2 * approxFactor α) ≤ x) :
    thresholdFnLarge α x = 1 := by
  unfold thresholdFnLarge
  have hA : 3 ≤ approxFactor α := three_le_approxFactor hα0 hα1
  have hcut : 1 / approxFactor α ≤ 1 / 2 - 1 / (2 * approxFactor α) := by
    have hA0 : 0 < approxFactor α := by linarith
    have : 1 / approxFactor α + 1 / (2 * approxFactor α) ≤ 1 / 2 := by
      rw [div_add_div _ _ hA0.ne' (by positivity),
        div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have h1 : ¬ x < 1 / approxFactor α := not_lt.mpr (hcut.trans hx)
  have h2 : ¬ x < 1 / 2 - 1 / (2 * approxFactor α) := not_lt.mpr hx
  simp only [h1, h2, ↓reduceIte]

/-- `thresholdFn α 0 = 0` for `α ∈ (0, 1]`. -/
theorem thresholdFn_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) : thresholdFn α 0 = 0 := by
  unfold thresholdFn
  split_ifs
  · exact expThresholdFn_zero (by linarith [three_le_approxFactor hα0 hα1])
  · exact thresholdFnLarge_zero hα0 hα1

/-- `thresholdFn α x ∈ [0, 1]` for `α ∈ (0, 1]` and `x ≥ 0`. -/
theorem thresholdFn_mem_Icc {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : 0 ≤ x) :
    thresholdFn α x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold thresholdFn
  split_ifs
  · exact expThresholdFn_mem_Icc (by linarith [three_le_approxFactor hα0 hα1]) hx
  · exact thresholdFnLarge_mem_Icc hα0 hα1

/-- `thresholdFn α` is monotone on `[0, ∞)` for `α ∈ (0, 1]`. -/
theorem thresholdFn_mono {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    MonotoneOn (thresholdFn α) (Set.Ici (0 : ℝ)) := by
  unfold thresholdFn
  split_ifs
  · exact expThresholdFn_mono (by linarith [three_le_approxFactor hα0 hα1])
  · exact (thresholdFnLarge_mono hα0 hα1).monotoneOn _

/-! ### General Triangle-Slack Claims (Section 3.2: Claims 3.3–3.6 & 3.7) -/

/-- Slack expression `t_i = A · lp(u_j, u_k | u_i) - cost(u_j, u_k | u_i)` written in terms of
edge sign `σ`, edge length `xi`, and sorted threshold values `yj ≤ yk` (`main.tex:621`,
`635-639`). -/
def edgeSlack (A : ℝ) (σ : Bool) (xi yj yk : ℝ) : ℝ :=
  if σ then A * (1 - yj) * xi - (yk - yj)
  else A * (1 - yj) * (1 - xi) - (1 - yk)

/-- Explicit formula for `edgeSlack` on a positive edge. -/
@[simp]
theorem edgeSlack_true (A xi yj yk : ℝ) :
    edgeSlack A true xi yj yk = A * (1 - yj) * xi - (yk - yj) := by
  rfl

/-- Explicit formula for `edgeSlack` on a negative edge. -/
@[simp]
theorem edgeSlack_false (A xi yj yk : ℝ) :
    edgeSlack A false xi yj yk = A * (1 - yj) * (1 - xi) - (1 - yk) := by
  rfl

/-- **Claim `cl:what_t_i_looks_like`** (`main.tex:633-641`): when `f` is non-decreasing on `[0, 1]`
and `x u_i u_j ≤ x u_i u_k` (so `y_j ≤ y_k`), the slack
`A · lp(u_j, u_k | u_i) - cost(u_j, u_k | u_i)` equals `edgeSlack A σ x_i y_j y_k` (using the
positive self-loop sign when `u_j = u_k`). -/
theorem claim_what_t_i_looks_like {V : Type*} [DecidableEq V] (G : CCInstance V) {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) 1)) {x : V → V → ℝ} (hx : IsFeasibleLP x)
    (A : ℝ) {u_i u_j u_k : V} (hjk : x u_i u_j ≤ x u_i u_k) :
    let σ := if u_j = u_k then true else G.sign u_j u_k
    A * edgeLP G f x u_j u_k u_i - edgeCost G f x u_j u_k u_i =
      edgeSlack A σ (x u_j u_k) (f (x u_i u_j)) (f (x u_i u_k)) := by
  intro σ
  have hy : f (x u_i u_j) ≤ f (x u_i u_k) :=
    hf_mono ⟨hx.nonneg _ _, hx.le_one _ _⟩ ⟨hx.nonneg _ _, hx.le_one _ _⟩ hjk
  by_cases h : u_j = u_k
  · subst h
    simp [σ, edgeLP_self, edgeCost_self, edgeSlack, hx.diag]
  · have hσ : σ = G.sign u_j u_k := by simp only [σ, h, ↓reduceIte]
    rw [hσ]
    cases hs : G.sign u_j u_k with
    | true =>
      rw [edgeLP_of_pos G f x h hs, edgeCost_of_pos G f x h hs, edgeSlack]
      simp only [↓reduceIte, min_eq_left hy, abs_of_nonpos (sub_nonpos.mpr hy)]
      ring
    | false =>
      rw [edgeLP_of_neg G f x h hs, edgeCost_of_neg G f x h hs, edgeSlack]
      simp only [Bool.false_eq_true, ↓reduceIte, min_eq_left hy, max_eq_right hy]
      ring

/-- **Claim `cl:negative_pays`** (`main.tex:667-669`): every negative edge pays for itself
(`t_i ≥ 0`), assuming `A > 0`, `x_j ≤ x_k`, triangle inequality `x_i ≤ x_j + x_k`, `x_i ≤ 1`,
`y_j ≤ y_k ≤ 1`, and cutoff `x_k ≥ 1/2 - 1/(2A) → y_k = 1`. -/
theorem claim_negative_pays {A xi xj xk yj yk : ℝ} (hA : 0 < A)
    (hjk : xj ≤ xk) (htri : xi ≤ xj + xk) (hxi1 : xi ≤ 1)
    (hyjk : yj ≤ yk) (hyk1 : yk ≤ 1) (hcut : 1 / 2 - 1 / (2 * A) ≤ xk → yk = 1) :
    0 ≤ edgeSlack A false xi yj yk := by
  unfold edgeSlack
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h : 1 / 2 - 1 / (2 * A) ≤ xk
  · rw [hcut h]
    have h1 : 0 ≤ 1 - yj := by linarith [hcut h]
    have h2 : 0 ≤ 1 - xi := by linarith
    have hprod : 0 ≤ A * (1 - yj) * (1 - xi) := mul_nonneg (mul_nonneg hA.le h1) h2
    linarith
  · push Not at h
    have hA_mul : 1 ≤ A * (1 - xi) := by
      have h2x : 2 * xk < 1 - 1 / A := by
        have : 2 * (1 / 2 - 1 / (2 * A)) = 1 - 1 / A := by field_simp
        linarith
      have hxi : xi < 1 - 1 / A := by linarith
      have : 1 / A < 1 - xi := by linarith
      have hmul := mul_lt_mul_of_pos_left this hA
      rw [mul_one_div_cancel hA.ne'] at hmul
      exact hmul.le
    have h1 : 0 ≤ 1 - yk := by linarith
    have h2 : 1 - yk ≤ 1 - yj := by linarith
    nlinarith

/-- **Claim `positive_is_enough`** (`main.tex:685-687`): for any short edge `x_i < 1/2 - 1/(2A)`,
switching its sign from `+` to `-` only increases `t_i`. -/
theorem claim_positive_is_enough {A xi yj yk : ℝ} (hA : 0 < A)
    (hxi : xi < 1 / 2 - 1 / (2 * A)) (hyjk : yj ≤ yk) (hyk1 : yk ≤ 1) :
    edgeSlack A true xi yj yk ≤ edgeSlack A false xi yj yk := by
  unfold edgeSlack
  simp only [↓reduceIte, Bool.false_eq_true]
  have h1 : 1 ≤ A * (1 - 2 * xi) := by
    have h2 : 2 * (1 / 2 - 1 / (2 * A)) = 1 - 1 / A := by field_simp
    have h3 : 1 / A < 1 - 2 * xi := by linarith
    have h4 := mul_lt_mul_of_pos_left h3 hA
    rw [mul_one_div_cancel hA.ne'] at h4
    exact h4.le
  have h2 : 0 ≤ 1 - yj := by linarith
  nlinarith

/-- Weight-compatible reduction combining `claim_negative_pays` and `claim_positive_is_enough`:
if a short edge `e_i` is negative with weight `w_i ≥ α` (possibly `> 1`), capping its weight to
`min w_i 1 ∈ [α, 1]` and flipping its sign to `+` can only decrease `w_i * t_i`. -/
theorem weight_mul_slack_pos_le_neg {A α wi xi xj xk yj yk : ℝ}
    (hA : 0 < A) (hα : 0 ≤ α) (hwi : α ≤ wi)
    (hxi : xi < 1 / 2 - 1 / (2 * A)) (hjk : xj ≤ xk) (htri : xi ≤ xj + xk) (hxi1 : xi ≤ 1)
    (hyjk : yj ≤ yk) (hyk1 : yk ≤ 1) (hcut : 1 / 2 - 1 / (2 * A) ≤ xk → yk = 1) :
    min wi 1 * edgeSlack A true xi yj yk ≤ wi * edgeSlack A false xi yj yk := by
  have hneg : 0 ≤ edgeSlack A false xi yj yk :=
    claim_negative_pays hA hjk htri hxi1 hyjk hyk1 hcut
  have hcmp : edgeSlack A true xi yj yk ≤ edgeSlack A false xi yj yk :=
    claim_positive_is_enough hA hxi hyjk hyk1
  have hmin_nonneg : 0 ≤ min wi 1 := le_min (hα.trans hwi) (by norm_num)
  calc min wi 1 * edgeSlack A true xi yj yk
      ≤ min wi 1 * edgeSlack A false xi yj yk := mul_le_mul_of_nonneg_left hcmp hmin_nonneg
    _ ≤ wi * edgeSlack A false xi yj yk := mul_le_mul_of_nonneg_right (min_le_left _ _) hneg

/-- **Claim `cl:positive_pays`** (`main.tex:705-707`): every positive edge of length `x_i ≥ 1 / A`
pays for itself (`t_i ≥ 0`). -/
theorem claim_positive_pays {A xi yj yk : ℝ} (hA : 0 < A)
    (hxi : 1 / A ≤ xi) (hyj1 : yj ≤ 1) (hyk1 : yk ≤ 1) :
    0 ≤ edgeSlack A true xi yj yk := by
  unfold edgeSlack
  simp only [↓reduceIte]
  have hAxi : 1 ≤ A * xi := by
    have h := mul_le_mul_of_nonneg_left hxi hA.le
    rwa [mul_one_div_cancel hA.ne'] at h
  have h1 : 0 ≤ 1 - yj := by linarith
  have h2 : 0 ≤ 1 - yk := by linarith
  nlinarith

/-- **Claim `cl:all_pay`** (`main.tex:722-724`): for `f(t) = expThresholdFn A t`, if all edge
lengths are strictly below `1/2 - 1/(2A)`, then every edge pays for itself (`t_i ≥ 0`). -/
theorem claim_all_pay {A xi xj xk : ℝ} (hA : 1 < A) (σ : Bool)
    (hxi1 : xi ≤ 1) (hxj0 : 0 ≤ xj) (hjk : xj ≤ xk)
    (htri1 : xi ≤ xj + xk) (htri2 : xk ≤ xj + xi)
    (hxk : xk < 1 / 2 - 1 / (2 * A)) :
    0 ≤ edgeSlack A σ xi (expThresholdFn A xj) (expThresholdFn A xk) := by
  have hA0 : 0 < A := by linarith
  cases σ with
  | false =>
    exact claim_negative_pays hA0 hjk htri1 hxi1
      (expThresholdFn_mono hA0 hxj0 (hxj0.trans hjk) hjk)
      (expThresholdFn_mem_Icc hA0 (hxj0.trans hjk)).2
      (fun h ↦ absurd h (not_le.mpr hxk))
  | true =>
    have hxj : xj < 1 / 2 - 1 / (2 * A) := lt_of_le_of_lt hjk hxk
    have hyj : expThresholdFn A xj = 1 - Real.exp (-A * xj) := expThresholdFn_of_lt hxj
    have hyk : expThresholdFn A xk = 1 - Real.exp (-A * xk) := expThresholdFn_of_lt hxk
    rw [edgeSlack, hyj, hyk]
    simp only [↓reduceIte]
    have hexp_pos : 0 < Real.exp (-A * xj) := Real.exp_pos _
    have h1 : 1 - Real.exp (-A * (xk - xj)) ≤ A * (xk - xj) := by
      have h := Real.add_one_le_exp (-A * (xk - xj))
      linarith
    have h2 : Real.exp (-A * xj) - Real.exp (-A * xk) =
        Real.exp (-A * xj) * (1 - Real.exp (-A * (xk - xj))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    have h3 : Real.exp (-A * xj) - Real.exp (-A * xk) ≤ Real.exp (-A * xj) * (A * (xk - xj)) := by
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 hexp_pos.le
    have h4 : A * (xk - xj) ≤ A * xi := mul_le_mul_of_nonneg_left (by linarith) hA0.le
    have h5 : Real.exp (-A * xj) * (A * (xk - xj)) ≤ Real.exp (-A * xj) * (A * xi) :=
      mul_le_mul_of_nonneg_left h4 hexp_pos.le
    linarith

/-! ### Numerical Constants and Auxiliary Inequalities (Sections 3.3 & 3.4) -/

/-- Tight numerical bound `1.7776 ≤ log (1000 / 169)` proved via 6-term Taylor bound
`Real.exp_bound'` at `1111 / 2500 = 1.7776 / 4`. -/
theorem le_log_div_169 : (17776 : ℝ) / 10000 ≤ Real.log (1000 / 169) := by
  have hu : Real.exp ((1111 : ℝ) / 2500) ≤ (155956 : ℝ) / 100000 := by
    have hb := Real.exp_bound' (x := (1111 : ℝ) / 2500) (by norm_num) (by norm_num)
      (n := 6) (by norm_num)
    have hcalc : (∑ m ∈ Finset.range 6, ((1111 : ℝ) / 2500) ^ m / m.factorial) +
        ((1111 : ℝ) / 2500) ^ 6 * ((6 : ℕ) + 1) / ((6 : ℕ).factorial * (6 : ℕ)) ≤
        (155956 : ℝ) / 100000 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hb.trans hcalc
  have hexp : Real.exp ((17776 : ℝ) / 10000) ≤ (1000 : ℝ) / 169 := by
    have h4 : (17776 : ℝ) / 10000 = ((4 : ℕ) : ℝ) * ((1111 : ℝ) / 2500) := by norm_num
    rw [h4, Real.exp_nat_mul]
    calc Real.exp ((1111 : ℝ) / 2500) ^ 4
        ≤ ((155956 : ℝ) / 100000) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le hu 4
      _ ≤ (1000 : ℝ) / 169 := by norm_num
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
  exact hexp

/-- Inequality (`large_alpha_ineq1`, `main.tex:853`): for all `α ∈ [0.169, 1]`,
`3 + 2 log (1 / α) ≥ (6 α + 3 - (1 - α)²) / (3 α)`. -/
theorem large_alpha_ineq1 {α : ℝ} (hα_lo : 169 / 1000 ≤ α) (hα_hi : α ≤ 1) :
    (6 * α + 3 - (1 - α) ^ 2) / (3 * α) ≤ approxFactor α := by
  let h : ℝ → ℝ := fun t ↦ 1 / 3 - 2 * Real.log t - 2 / (3 * t) + t / 3
  have hh_eq : ∀ t > 0, h t = approxFactor t - (6 * t + 3 - (1 - t) ^ 2) / (3 * t) := by
    intro t ht
    simp only [h, approxFactor, one_div, Real.log_inv]
    field_simp
    ring
  have hderiv : ∀ t > 0, HasDerivAt h ((t ^ 2 - 6 * t + 2) / (3 * t ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 3 : ℝ) - 2 * Real.log x) (0 - 2 * t⁻¹) t :=
      (hasDerivAt_const t (1 / 3 : ℝ)).sub ((Real.hasDerivAt_log ht.ne').const_mul 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 / (3 * x)) (-(2 / 3) * t⁻¹ ^ 2) t := by
      have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
      have hmul := hinv.const_mul (2 / 3 : ℝ)
      convert hmul using 1
      · ext x; ring
      · field_simp
    have h3 : HasDerivAt (fun x : ℝ ↦ x / 3) (1 / 3) t := by
      simpa using (hasDerivAt_id t).div_const (3 : ℝ)
    convert (h1.sub h2).add h3 using 1
    field_simp
    ring
  let r : ℝ := 3 - Real.sqrt 7
  have hr_lo : (169 : ℝ) / 1000 ≤ r := by
    have hsq : Real.sqrt 7 ≤ (2831 : ℝ) / 1000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith [hsq]
  have hr_hi : r ≤ 1 := by
    have hsq : (2 : ℝ) ≤ Real.sqrt 7 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith [hsq]
  have hfactor : ∀ t : ℝ, t ^ 2 - 6 * t + 2 = (t - r) * (t - (3 + Real.sqrt 7)) := by
    intro t
    have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    simp only [r]
    nlinarith
  have hcont : ContinuousOn h (Set.Icc (169 / 1000 : ℝ) 1) := by
    intro t ht
    exact (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hnonneg : 0 ≤ h α := by
    rcases le_total α r with hαr | hrα
    · have hmono : MonotoneOn h (Set.Icc (169 / 1000 : ℝ) r) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact hcont.mono (Set.Icc_subset_Icc_right hr_hi)
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hderiv t (by linarith [ht.1])).deriv, hfactor t]
          have hsq : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
          have hnum : 0 ≤ (t - r) * (t - (3 + Real.sqrt 7)) := by nlinarith [ht.2, hr_hi]
          exact div_nonneg hnum (by positivity)
      have h0 : 0 ≤ h (169 / 1000 : ℝ) := by
        rw [hh_eq (169 / 1000) (by norm_num)]
        unfold approxFactor
        have hinv : (1 : ℝ) / (169 / 1000) = 1000 / 169 := by norm_num
        rw [hinv]
        linarith [le_log_div_169]
      exact h0.trans (hmono ⟨le_rfl, hr_lo⟩ ⟨hα_lo, hαr⟩ hα_lo)
    · have hanti : AntitoneOn h (Set.Icc r 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact hcont.mono (Set.Icc_subset_Icc_left hr_lo)
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv t (by linarith [ht.1, hr_lo])).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hderiv t (by linarith [ht.1, hr_lo])).deriv, hfactor t]
          have hsq : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
          have hnum : (t - r) * (t - (3 + Real.sqrt 7)) ≤ 0 := by nlinarith [ht.1, ht.2]
          exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
      have h1 : h 1 = 0 := by
        rw [hh_eq 1 one_pos]
        simp only [approxFactor, div_one, Real.log_one, mul_zero, add_zero, mul_one, sub_self]
        norm_num
      exact h1.symm.le.trans (hanti ⟨hrα, hα_hi⟩ ⟨hr_hi, le_rfl⟩ hα_hi)
  rw [hh_eq α (by linarith)] at hnonneg
  linarith

/-- Inequality (`large_alpha_ineq2`, `main.tex:857`): for all `α ≥ 0.169`,
`(1 - α) / 3 ≤ 2 α / (1 + α)`. -/
theorem large_alpha_ineq2 {α : ℝ} (hα_lo : 169 / 1000 ≤ α) :
    (1 - α) / 3 ≤ 2 * α / (1 + α) := by
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  nlinarith

/-! ### Section 3.3: Analysis for `α ≤ 0.169` -/

/-- Claim (`refined_x_2`, `refined_x_3`, `main.tex:797-803`): for `α ∈ (0, 0.169]`, `c = 0.224`,
and edge lengths `x₁ < 1/A`, `x₂ < 1/2 - 1/(2A)`, `x₃ ≥ 1/2 - 1/(2A)` satisfying `x₃ ≤ x₁ + x₂`,
we have `(2 - c)(1 - y₁) ≤ A(1 - y₁) x₂` and `y₂ + c(1 - y₁) ≤ A(1 - y₁) x₃`. -/
theorem claim_refined_small_alpha {α x₁ x₂ x₃ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 169 / 1000)
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ < 1 / approxFactor α)
    (hx₂ : x₂ < 1 / 2 - 1 / (2 * approxFactor α))
    (hx₃ : 1 / 2 - 1 / (2 * approxFactor α) ≤ x₃) (htri : x₃ ≤ x₁ + x₂) :
    let A := approxFactor α
    let y₁ := thresholdFnSmall α x₁
    let y₂ := thresholdFnSmall α x₂
    let c : ℝ := 224 / 1000
    (2 - c) * (1 - y₁) ≤ A * (1 - y₁) * x₂ ∧
      y₂ + c * (1 - y₁) ≤ A * (1 - y₁) * x₃ := by
  intro A y₁ y₂ c
  have hα1 : α ≤ 1 := by linarith
  have hA3 : 3 ≤ A := three_le_approxFactor hα0 hα1
  have hA0 : 0 < A := by linarith
  have hx₁' : x₁ < 1 / A := hx₁
  have hx₂' : x₂ < 1 / 2 - 1 / (2 * A) := hx₂
  have hx₃' : 1 / 2 - 1 / (2 * A) ≤ x₃ := hx₃
  have hlog_ge : (17776 : ℝ) / 10000 ≤ Real.log (1 / α) := by
    have hdiv : (1000 : ℝ) / 169 ≤ 1 / α := by
      rw [div_le_div_iff₀ (by norm_num) hα0]
      linarith
    exact le_log_div_169.trans (Real.log_le_log (by norm_num) hdiv)
  have hy₁_mem : y₁ ∈ Set.Icc (0 : ℝ) 1 := expThresholdFn_mem_Icc hA0 hx₁0
  have h1y₁_nonneg : 0 ≤ 1 - y₁ := by linarith [hy₁_mem.2]
  -- Part 1: `(2 - c)(1 - y₁) ≤ A(1 - y₁) x₂` (`refined_x_2`)
  have hAx₂ : Real.log (1 / α) ≤ A * x₂ := by
    have hx₂_lo : 1 / 2 - 3 / (2 * A) ≤ x₂ := by
      have h1 : 1 / 2 - 1 / (2 * A) - 1 / A = 1 / 2 - 3 / (2 * A) := by field_simp; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hx₂_lo hA0.le
    have hsimp : A * (1 / 2 - 3 / (2 * A)) = Real.log (1 / α) := by
      simp only [A, approxFactor]
      field_simp
      ring
    linarith
  have hpart1 : (2 - c) * (1 - y₁) ≤ A * (1 - y₁) * x₂ := by
    have h2c0 : 2 - c ≤ (17776 : ℝ) / 10000 := by norm_num [c]
    have h2c : 2 - c ≤ A * x₂ := h2c0.trans (hlog_ge.trans hAx₂)
    nlinarith
  -- Part 2: `y₂ + c(1 - y₁) ≤ A(1 - y₁) x₃` (`refined_x_3`)
  have hg_ge : (169 : ℝ) / 1000 + Real.log (1000 / 169) ≤ α + Real.log (1 / α) := by
    let g : ℝ → ℝ := fun t ↦ t - Real.log t
    have hg_deriv : ∀ t > 0, HasDerivAt g (1 - t⁻¹) t := fun t ht ↦
      (hasDerivAt_id t).sub (Real.hasDerivAt_log ht.ne')
    have hg_anti : AntitoneOn g (Set.Icc α (169 / 1000)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hα0 ht.1
        exact (hg_deriv t ht0).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : 0 < t := lt_of_lt_of_le hα0 ht.1.le
        exact (hg_deriv t ht0).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : 0 < t := lt_of_lt_of_le hα0 ht.1.le
        rw [(hg_deriv t ht0).deriv]
        have hinv : 1 ≤ t⁻¹ := by
          rw [one_le_inv₀ ht0]
          linarith [ht.2]
        linarith
    have hle := hg_anti ⟨le_rfl, hα⟩ ⟨hα, le_rfl⟩ hα
    simp only [g, one_div, Real.log_inv] at hle ⊢
    have h1000 : Real.log ((1000 : ℝ) / 169) = -Real.log (169 / 1000) := by
      rw [← Real.log_inv]
      congr 1; norm_num
    linarith
  have hc_le : c ≤ α + Real.log (1 / α) + 1 - Real.exp 1 := by
    have he := Real.exp_one_lt_d9
    have hc0 : c ≤ (169 : ℝ) / 1000 + (17776 : ℝ) / 10000 + 1 - 2.7182818286 := by norm_num [c]
    linarith [le_log_div_169, hg_ge]
  have hAx₃_lo : Real.exp 1 - α ≤ A * x₃ - c := by
    have hmul := mul_le_mul_of_nonneg_left hx₃' hA0.le
    have hsimp : A * (1 / 2 - 1 / (2 * A)) = A / 2 - 1 / 2 := by field_simp
    have hA_eq : A / 2 - 1 / 2 = 1 + Real.log (1 / α) := by simp only [A, approxFactor]; ring
    have hAx₃_ge : 1 + Real.log (1 / α) ≤ A * x₃ := by rw [← hA_eq, ← hsimp]; exact hmul
    calc Real.exp 1 - α ≤ 1 + Real.log (1 / α) - c := by linarith only [hc_le]
      _ ≤ A * x₃ - c := sub_le_sub_right hAx₃_ge c
  have h1y₁_ge : Real.exp (-1) ≤ 1 - y₁ := by
    have hx₁_cut : x₁ < 1 / 2 - 1 / (2 * A) := by
      have : 1 / A ≤ 1 / 2 - 1 / (2 * A) := by
        rw [le_sub_iff_add_le, div_add_div _ _ hA0.ne' (by positivity),
          div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hy₁_eq : y₁ = 1 - Real.exp (-A * x₁) := expThresholdFn_of_lt hx₁_cut
    rw [hy₁_eq, sub_sub_cancel]
    apply Real.exp_le_exp.mpr
    have hAx₁ : A * x₁ < 1 := by
      have h := mul_lt_mul_of_pos_left hx₁' hA0
      rwa [mul_one_div_cancel hA0.ne'] at h
    linarith
  have hy₂_le : y₂ ≤ 1 - α * Real.exp (-1) := by
    have hy₂_eq : y₂ = 1 - Real.exp (-A * x₂) := expThresholdFn_of_lt hx₂'
    rw [hy₂_eq]
    have hcut_eq : -A * (1 / 2 - 1 / (2 * A)) = -(Real.log (1 / α)) + (-1) := by
      simp only [A, approxFactor]
      field_simp
      ring
    have hexp_ge : α * Real.exp (-1) ≤ Real.exp (-A * x₂) := by
      have h1 : Real.exp (-A * (1 / 2 - 1 / (2 * A))) ≤ Real.exp (-A * x₂) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [hcut_eq, Real.exp_add, Real.exp_neg, Real.exp_log (one_div_pos.mpr hα0), one_div,
        inv_inv] at h1
      exact h1
    linarith
  have hpart2 : y₂ + c * (1 - y₁) ≤ A * (1 - y₁) * x₃ := by
    have hmid : Real.exp (-1) * (A * x₃ - c) ≥ 1 - α * Real.exp (-1) := by
      have hmul := mul_le_mul_of_nonneg_left hAx₃_lo (Real.exp_pos (-1)).le
      have hsimp : Real.exp (-1) * (Real.exp 1 - α) = 1 - α * Real.exp (-1) := by
        rw [mul_sub, ← Real.exp_add]
        simp [mul_comm]
      linarith
    have hpos_rhs : 0 ≤ A * x₃ - c := by
      have h1 : 0 < Real.exp 1 - α := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      linarith
    have hstep : Real.exp (-1) * (A * x₃ - c) ≤ (1 - y₁) * (A * x₃ - c) :=
      mul_le_mul_of_nonneg_right h1y₁_ge hpos_rhs
    nlinarith
  exact ⟨hpart1, hpart2⟩

/-- **Lemma `lem:wr-geq-0`** for the regime `α ≤ 0.169` (`main.tex:717-848`). -/
theorem lemma_wr_geq_zero_small {α x₁ x₂ x₃ w₁ w₂ w₃ : ℝ} {σ₁ σ₂ σ₃ : Bool}
    (hα0 : 0 < α) (hα : α ≤ 169 / 1000)
    (hx₁0 : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂₃ : x₂ ≤ x₃) (hx₃1 : x₃ ≤ 1)
    (htri : x₃ ≤ x₁ + x₂)
    (hw₁_lo : α ≤ w₁) (hw₁_hi : σ₁ = true → w₁ ≤ 1)
    (hw₂_lo : α ≤ w₂) (hw₂_hi : σ₂ = true → w₂ ≤ 1)
    (hw₃_lo : α ≤ w₃) (hw₃_hi : σ₃ = true → w₃ ≤ 1) :
    let A := approxFactor α
    let y₁ := thresholdFnSmall α x₁
    let y₂ := thresholdFnSmall α x₂
    let y₃ := thresholdFnSmall α x₃
    0 ≤ w₁ * edgeSlack A σ₁ x₁ y₂ y₃ +
      w₂ * edgeSlack A σ₂ x₂ y₁ y₃ +
      w₃ * edgeSlack A σ₃ x₃ y₁ y₂ := by
  intro A y₁ y₂ y₃
  have hα1 : α ≤ 1 := by linarith
  have hA3 : 3 ≤ A := three_le_approxFactor hα0 hα1
  have hA0 : 0 < A := by linarith
  have hw₁0 : 0 ≤ w₁ := hα0.le.trans hw₁_lo
  have hw₂0 : 0 ≤ w₂ := hα0.le.trans hw₂_lo
  have hw₃0 : 0 ≤ w₃ := hα0.le.trans hw₃_lo
  have hx₂0 : 0 ≤ x₂ := hx₁0.trans hx₁₂
  have hx₃0 : 0 ≤ x₃ := hx₂0.trans hx₂₃
  have hy₁_mem : y₁ ∈ Set.Icc (0 : ℝ) 1 := expThresholdFn_mem_Icc hA0 hx₁0
  have hy₂_mem : y₂ ∈ Set.Icc (0 : ℝ) 1 := expThresholdFn_mem_Icc hA0 hx₂0
  have hy₃_mem : y₃ ∈ Set.Icc (0 : ℝ) 1 := expThresholdFn_mem_Icc hA0 hx₃0
  have hy₁₂ : y₁ ≤ y₂ := expThresholdFn_mono hA0 hx₁0 hx₂0 hx₁₂
  have hy₂₃ : y₂ ≤ y₃ := expThresholdFn_mono hA0 hx₂0 hx₃0 hx₂₃
  have hy₁₃ : y₁ ≤ y₃ := hy₁₂.trans hy₂₃
  -- Case 1: `x₃ < 1/2 - 1/(2A)` (`cl:all_pay`)
  by_cases hx₃_lt : x₃ < 1 / 2 - 1 / (2 * A)
  · have ht₁ : 0 ≤ edgeSlack A σ₁ x₁ y₂ y₃ :=
      claim_all_pay (by linarith) σ₁ (by linarith) hx₂0 hx₂₃ (by linarith) (by linarith) hx₃_lt
    have ht₂ : 0 ≤ edgeSlack A σ₂ x₂ y₁ y₃ :=
      claim_all_pay (by linarith) σ₂ (by linarith) hx₁0 (hx₁₂.trans hx₂₃)
        (by linarith) (by linarith) hx₃_lt
    have ht₃ : 0 ≤ edgeSlack A σ₃ x₃ y₁ y₂ :=
      claim_all_pay (by linarith) σ₃ hx₃1 hx₁0 hx₁₂ htri (by linarith)
        (lt_of_le_of_lt hx₂₃ hx₃_lt)
    exact add_nonneg (add_nonneg (mul_nonneg hw₁0 ht₁) (mul_nonneg hw₂0 ht₂)) (mul_nonneg hw₃0 ht₃)
  push Not at hx₃_lt
  have hy₃_eq : y₃ = 1 := expThresholdFn_eq_one_of_ge hx₃_lt
  -- Case 2: `1/A ≤ x₁` (all edges ≥ 1/A pay for themselves)
  by_cases hx₁_ge : 1 / A ≤ x₁
  · have hpay : ∀ (σ : Bool) (xi xj xk yj yk : ℝ), 1 / A ≤ xi → xi ≤ 1 → xj ≤ xk →
        xi ≤ xj + xk → yj ≤ yk → yk ≤ 1 → (1 / 2 - 1 / (2 * A) ≤ xk → yk = 1) →
        0 ≤ edgeSlack A σ xi yj yk := by
      intro σ xi xj xk yj yk hge h1 hjk htr hyjk hyk1 hcut
      cases σ with
      | true => exact claim_positive_pays hA0 hge (hyjk.trans hyk1) hyk1
      | false => exact claim_negative_pays hA0 hjk htr h1 hyjk hyk1 hcut
    have ht₁ := hpay σ₁ x₁ x₂ x₃ y₂ y₃ hx₁_ge (by linarith) hx₂₃ (by linarith) hy₂₃ hy₃_mem.2
      (fun _ ↦ hy₃_eq)
    have ht₂ := hpay σ₂ x₂ x₁ x₃ y₁ y₃ (hx₁_ge.trans hx₁₂) (by linarith) (hx₁₂.trans hx₂₃)
      (by linarith) hy₁₃ hy₃_mem.2 (fun _ ↦ hy₃_eq)
    have ht₃ := hpay σ₃ x₃ x₁ x₂ y₁ y₂ (hx₁_ge.trans (hx₁₂.trans hx₂₃)) hx₃1 hx₁₂ htri hy₁₂
      hy₂_mem.2 (fun h ↦ expThresholdFn_eq_one_of_ge h)
    nlinarith
  push Not at hx₁_ge
  -- Case 3: `1/2 - 1/(2A) ≤ x₂` (`y₂ = y₃ = 1`, so `t₁ = 0` and `t₂, t₃ ≥ 0`)
  by_cases hx₂_ge : 1 / 2 - 1 / (2 * A) ≤ x₂
  · have hy₂_eq : y₂ = 1 := expThresholdFn_eq_one_of_ge hx₂_ge
    have ht₁ : edgeSlack A σ₁ x₁ y₂ y₃ = 0 := by
      cases σ₁ <;> simp [edgeSlack, hy₂_eq, hy₃_eq]
    have hcut_ge : 1 / A ≤ 1 / 2 - 1 / (2 * A) := by
      rw [le_sub_iff_add_le, div_add_div _ _ hA0.ne' (by positivity),
        div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have ht₂ : 0 ≤ edgeSlack A σ₂ x₂ y₁ y₃ := by
      cases σ₂ with
      | true => exact claim_positive_pays hA0 (hcut_ge.trans hx₂_ge) hy₁_mem.2 hy₃_mem.2
      | false =>
        exact claim_negative_pays hA0 (hx₁₂.trans hx₂₃) (by linarith) (by linarith)
          hy₁₃ hy₃_mem.2 (fun _ ↦ hy₃_eq)
    have ht₃ : 0 ≤ edgeSlack A σ₃ x₃ y₁ y₂ := by
      cases σ₃ with
      | true =>
        exact claim_positive_pays hA0 ((hcut_ge.trans hx₂_ge).trans hx₂₃) hy₁_mem.2 hy₂_mem.2
      | false => exact claim_negative_pays hA0 hx₁₂ htri hx₃1 hy₁₂ hy₂_mem.2 (fun _ ↦ hy₂_eq)
    nlinarith
  push Not at hx₂_ge
  -- Remaining regime: `x₁ < 1/A`, `x₂ < 1/2 - 1/(2A)`, `x₃ ≥ 1/2 - 1/(2A)`
  have hlog_ge : (17776 : ℝ) / 10000 ≤ Real.log (1 / α) := by
    have hdiv : (1000 : ℝ) / 169 ≤ 1 / α := by
      rw [div_le_div_iff₀ (by norm_num) hα0]; linarith
    exact le_log_div_169.trans (Real.log_le_log (by norm_num) hdiv)
  have hA5 : 5 < A := by simp only [A, approxFactor]; linarith
  have hx₂_ge_invA : 1 / A ≤ x₂ := by
    have h1 : 1 / 2 - 1 / (2 * A) - 1 / A ≤ x₂ := by linarith
    have h2 : 1 / A ≤ 1 / 2 - 1 / (2 * A) - 1 / A := by
      have : 1 / 2 - 1 / (2 * A) - 1 / A - 1 / A = (A - 5) / (2 * A) := by field_simp; ring
      have : 0 ≤ (A - 5) / (2 * A) := div_nonneg (by linarith) (by positivity)
      linarith
    linarith
  have hx₁_lt_cut : x₁ < 1 / 2 - 1 / (2 * A) := lt_of_le_of_lt hx₁₂ hx₂_ge
  have hw₁_red : min w₁ 1 * edgeSlack A true x₁ y₂ y₃ ≤ w₁ * edgeSlack A σ₁ x₁ y₂ y₃ := by
    cases σ₁ with
    | true => rw [min_eq_left (hw₁_hi rfl)]
    | false =>
      exact weight_mul_slack_pos_le_neg hA0 hα0.le hw₁_lo hx₁_lt_cut hx₂₃ (by linarith)
        (by linarith) hy₂₃ hy₃_mem.2 (fun _ ↦ hy₃_eq)
  have hw₂_red : α * edgeSlack A true x₂ y₁ y₃ ≤ w₂ * edgeSlack A σ₂ x₂ y₁ y₃ := by
    have ht₂_pos : 0 ≤ edgeSlack A true x₂ y₁ y₃ :=
      claim_positive_pays hA0 hx₂_ge_invA hy₁_mem.2 hy₃_mem.2
    cases σ₂ with
    | true => exact mul_le_mul_of_nonneg_right hw₂_lo ht₂_pos
    | false =>
      have hcmp := claim_positive_is_enough hA0 hx₂_ge hy₁₃ hy₃_mem.2
      exact (mul_le_mul_of_nonneg_right hw₂_lo ht₂_pos).trans
        (mul_le_mul_of_nonneg_left hcmp hw₂0)
  have ht₃_nonneg : 0 ≤ edgeSlack A σ₃ x₃ y₁ y₂ := by
    cases σ₃ with
    | true => exact claim_positive_pays hA0 (hx₂_ge_invA.trans hx₂₃) hy₁_mem.2 hy₂_mem.2
    | false =>
      exact claim_negative_pays hA0 hx₁₂ htri hx₃1 hy₁₂ hy₂_mem.2
        (fun h ↦ absurd h (not_le.mpr hx₂_ge))
  have hw₃_red : α * edgeSlack A σ₃ x₃ y₁ y₂ ≤ w₃ * edgeSlack A σ₃ x₃ y₁ y₂ :=
    mul_le_mul_of_nonneg_right hw₃_lo ht₃_nonneg
  by_cases ht₁_nonneg : 0 ≤ edgeSlack A true x₁ y₂ y₃
  · have ht₂_pos : 0 ≤ edgeSlack A true x₂ y₁ y₃ :=
      claim_positive_pays hA0 hx₂_ge_invA hy₁_mem.2 hy₃_mem.2
    have hmin0 : 0 ≤ min w₁ 1 := le_min hw₁0 (by norm_num)
    nlinarith
  push Not at ht₁_nonneg
  have hw₁_one : edgeSlack A true x₁ y₂ y₃ ≤ min w₁ 1 * edgeSlack A true x₁ y₂ y₃ := by
    nlinarith [min_le_right w₁ 1]
  have h1y₂_le : 1 - y₂ ≤ α := by
    have hy₂_eq : y₂ = 1 - Real.exp (-A * x₂) := expThresholdFn_of_lt hx₂_ge
    rw [hy₂_eq, sub_sub_cancel]
    have hx₂_lo : 1 / 2 - 3 / (2 * A) ≤ x₂ := by
      have : 1 / 2 - 1 / (2 * A) - 1 / A = 1 / 2 - 3 / (2 * A) := by field_simp; ring
      linarith
    have hexp_eq : -A * (1 / 2 - 3 / (2 * A)) = -(Real.log (1 / α)) := by
      simp only [A, approxFactor]; field_simp; ring
    calc Real.exp (-A * x₂)
        ≤ Real.exp (-A * (1 / 2 - 3 / (2 * A))) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-(Real.log (1 / α))) := by rw [hexp_eq]
      _ = α := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hα0), one_div, inv_inv]
  have hreweighted : 0 ≤ edgeSlack A true x₁ y₂ y₃ +
      α * (edgeSlack A true x₂ y₁ y₃ + edgeSlack A σ₃ x₃ y₁ y₂) := by
    cases σ₃ with
    | true =>
      obtain ⟨href2, href3⟩ := claim_refined_small_alpha hα0 hα hx₁0 hx₁_ge hx₂_ge hx₃_lt htri
      simp only [edgeSlack, ↓reduceIte, hy₃_eq]
      have hAx₁_nonneg : 0 ≤ A * (1 - y₂) * x₁ :=
        mul_nonneg (mul_nonneg hA0.le (by linarith [hy₂_mem.2])) hx₁0
      have hsum_ref : y₂ + 2 * (1 - y₁) ≤ A * (1 - y₁) * x₂ + A * (1 - y₁) * x₃ := by
        linarith [href2, href3]
      have hmul_ref : α * (y₂ + 2 * (1 - y₁)) ≤
          α * (A * (1 - y₁) * x₂ + A * (1 - y₁) * x₃) :=
        mul_le_mul_of_nonneg_left hsum_ref hα0.le
      linarith [h1y₂_le, hAx₁_nonneg, hmul_ref]
    | false =>
      simp only [edgeSlack, ↓reduceIte, Bool.false_eq_true, hy₃_eq]
      have h1y₁_ge : Real.exp (-1) ≤ 1 - y₁ := by
        have hy₁_eq : y₁ = 1 - Real.exp (-A * x₁) := expThresholdFn_of_lt hx₁_lt_cut
        rw [hy₁_eq, sub_sub_cancel]
        apply Real.exp_le_exp.mpr
        have hAx₁ : A * x₁ < 1 := by
          have h := mul_lt_mul_of_pos_left hx₁_ge hA0
          rwa [mul_one_div_cancel hA0.ne'] at h
        linarith
      have hA3_ge : 1 ≤ (1 - y₁) * (A - 3) := by
        have h2e : 1 ≤ 2 * Real.exp (-1) * Real.log (1 / α) := by
          have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
          have hinv : 1 / 2.7182818286 < Real.exp (-1) := by
            rw [Real.exp_neg, one_div]
            exact inv_strictAnti₀ (Real.exp_pos 1) he
          have h1 : (1 : ℝ) ≤ 2 * (1 / 2.7182818286) * ((17776 : ℝ) / 10000) := by norm_num
          have h2 : 2 * (1 / 2.7182818286) * ((17776 : ℝ) / 10000) ≤
              2 * Real.exp (-1) * Real.log (1 / α) := by
            have h3 : 2 * (1 / 2.7182818286 : ℝ) ≤ 2 * Real.exp (-1) := by linarith
            exact mul_le_mul h3 hlog_ge (by norm_num) (by positivity)
          exact h1.trans h2
        have hAsub : A - 3 = 2 * Real.log (1 / α) := by simp only [A, approxFactor]; ring
        rw [hAsub]
        have hlog0 : 0 ≤ 2 * Real.log (1 / α) := by linarith
        have hstep := mul_le_mul_of_nonneg_right h1y₁_ge hlog0
        linarith
      have hAx₁_nonneg : 0 ≤ A * (1 - y₂) * x₁ :=
        mul_nonneg (mul_nonneg hA0.le (by linarith [hy₂_mem.2])) hx₁0
      have h1_sub_x₁ : 1 - 1 / A ≤ 1 - x₁ := by linarith
      have htri_sub : 1 - x₁ ≤ x₂ + (1 - x₃) := by linarith
      have h1_sub_invA : A * (1 - 1 / A) = A - 1 := by field_simp
      have hrhs : α * (1 - y₁) * (A - 1) ≤ α * (A * (1 - y₁) * x₂ + A * (1 - y₁) * (1 - x₃)) := by
        have hstep : 1 - 1 / A ≤ x₂ + (1 - x₃) := h1_sub_x₁.trans htri_sub
        have hc0 : 0 ≤ α * (1 - y₁) * A :=
          mul_nonneg (mul_nonneg hα0.le (by linarith [hy₁_mem.2])) hA0.le
        have hmul := mul_le_mul_of_nonneg_left hstep hc0
        have hL : α * (1 - y₁) * A * (1 - 1 / A) = α * (1 - y₁) * (A - 1) := by
          rw [mul_assoc, h1_sub_invA]
        have hR : α * (1 - y₁) * A * (x₂ + (1 - x₃)) =
            α * (A * (1 - y₁) * x₂ + A * (1 - y₁) * (1 - x₃)) := by ring
        linarith
      have hα_y : α * (1 - y₂) ≤ α * (1 - y₁) :=
        mul_le_mul_of_nonneg_left (by linarith [hy₁₂]) hα0.le
      have hA3_mul : α ≤ α * ((1 - y₁) * (A - 3)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hA3_ge hα0.le
      have hA1_eq : α * (1 - y₁) * (A - 1) = α * ((1 - y₁) * (A - 3)) + 2 * α * (1 - y₁) := by
        ring
      linarith [h1y₂_le, hα_y, hA3_mul, hA1_eq, hrhs, hAx₁_nonneg]
  linarith

/-! ### Section 3.4: Analysis for `α ≥ 0.169` -/

/-- **Lemma `lem:wr-geq-0`** for the regime `α ≥ 0.169` (`main.tex:850-1041`). -/
theorem lemma_wr_geq_zero_large {α x₁ x₂ x₃ w₁ w₂ w₃ : ℝ} {σ₁ σ₂ σ₃ : Bool}
    (hα_lo : 169 / 1000 ≤ α) (hα1 : α ≤ 1)
    (hx₁0 : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂₃ : x₂ ≤ x₃) (hx₃1 : x₃ ≤ 1)
    (htri : x₃ ≤ x₁ + x₂)
    (hw₁_lo : α ≤ w₁) (hw₁_hi : σ₁ = true → w₁ ≤ 1)
    (hw₂_lo : α ≤ w₂) (hw₂_hi : σ₂ = true → w₂ ≤ 1)
    (hw₃_lo : α ≤ w₃) (hw₃_hi : σ₃ = true → w₃ ≤ 1) :
    let A := approxFactor α
    let y₁ := thresholdFnLarge α x₁
    let y₂ := thresholdFnLarge α x₂
    let y₃ := thresholdFnLarge α x₃
    0 ≤ w₁ * edgeSlack A σ₁ x₁ y₂ y₃ +
      w₂ * edgeSlack A σ₂ x₂ y₁ y₃ +
      w₃ * edgeSlack A σ₃ x₃ y₁ y₂ := by
  intro A y₁ y₂ y₃
  have hα0 : 0 < α := by linarith
  have hA3 : 3 ≤ A := three_le_approxFactor hα0 hα1
  have hA0 : 0 < A := by linarith
  have hw₁0 : 0 ≤ w₁ := hα0.le.trans hw₁_lo
  have hw₂0 : 0 ≤ w₂ := hα0.le.trans hw₂_lo
  have hw₃0 : 0 ≤ w₃ := hα0.le.trans hw₃_lo
  have hy₁_mem : y₁ ∈ Set.Icc (0 : ℝ) 1 := thresholdFnLarge_mem_Icc hα0 hα1
  have hy₂_mem : y₂ ∈ Set.Icc (0 : ℝ) 1 := thresholdFnLarge_mem_Icc hα0 hα1
  have hy₃_mem : y₃ ∈ Set.Icc (0 : ℝ) 1 := thresholdFnLarge_mem_Icc hα0 hα1
  have hy₁₂ : y₁ ≤ y₂ := thresholdFnLarge_mono hα0 hα1 hx₁₂
  have hy₂₃ : y₂ ≤ y₃ := thresholdFnLarge_mono hα0 hα1 hx₂₃
  have hy₁₃ : y₁ ≤ y₃ := hy₁₂.trans hy₂₃
  have hcut_ge : 1 / A ≤ 1 / 2 - 1 / (2 * A) := by
    rw [le_sub_iff_add_le, div_add_div _ _ hA0.ne' (by positivity),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hineq1 : (6 * α + 3 - (1 - α) ^ 2) / (3 * α) ≤ A := large_alpha_ineq1 hα_lo hα1
  have hineq1_mul : 1 + 2 * α ≤ (1 - α) ^ 2 / 3 + α * A := by
    have h := mul_le_mul_of_nonneg_left hineq1 (by positivity : 0 ≤ 3 * α)
    have hcancel : 3 * α * ((6 * α + 3 - (1 - α) ^ 2) / (3 * α)) = 6 * α + 3 - (1 - α) ^ 2 := by
      field_simp
    linarith
  have hineq2 : (1 - α) / 3 ≤ 2 * α / (1 + α) := large_alpha_ineq2 hα_lo
  -- Easy case 1: `1/A ≤ x₁`
  by_cases hx₁_ge : 1 / A ≤ x₁
  · have hpay : ∀ (σ : Bool) (xi xj xk yj yk : ℝ), 1 / A ≤ xi → xi ≤ 1 → xj ≤ xk →
        xi ≤ xj + xk → yj ≤ yk → yk ≤ 1 → (1 / 2 - 1 / (2 * A) ≤ xk → yk = 1) →
        0 ≤ edgeSlack A σ xi yj yk := by
      intro σ xi xj xk yj yk hge h1 hjk htr hyjk hyk1 hcut
      cases σ with
      | true => exact claim_positive_pays hA0 hge (hyjk.trans hyk1) hyk1
      | false => exact claim_negative_pays hA0 hjk htr h1 hyjk hyk1 hcut
    have ht₁ := hpay σ₁ x₁ x₂ x₃ y₂ y₃ hx₁_ge (by linarith) hx₂₃ (by linarith) hy₂₃ hy₃_mem.2
      (thresholdFnLarge_eq_one_of_ge hα0 hα1)
    have ht₂ := hpay σ₂ x₂ x₁ x₃ y₁ y₃ (hx₁_ge.trans hx₁₂) (by linarith) (hx₁₂.trans hx₂₃)
      (by linarith) hy₁₃ hy₃_mem.2 (thresholdFnLarge_eq_one_of_ge hα0 hα1)
    have ht₃ := hpay σ₃ x₃ x₁ x₂ y₁ y₂ (hx₁_ge.trans (hx₁₂.trans hx₂₃)) hx₃1 hx₁₂ htri hy₁₂
      hy₂_mem.2 (thresholdFnLarge_eq_one_of_ge hα0 hα1)
    nlinarith
  push Not at hx₁_ge
  -- Easy case 2: `x₃ < 1/A` (all `y_i = 0`)
  by_cases hx₃_lt_inv : x₃ < 1 / A
  · have hy₁0 : y₁ = 0 := thresholdFnLarge_of_lt hx₁_ge
    have hy₂0 : y₂ = 0 := thresholdFnLarge_of_lt (lt_of_le_of_lt hx₂₃ hx₃_lt_inv)
    have hy₃0 : y₃ = 0 := thresholdFnLarge_of_lt hx₃_lt_inv
    have hpay0 : ∀ (σ : Bool) (xi xj xk : ℝ), 0 ≤ xi → xi ≤ 1 → xj ≤ xk → xi ≤ xj + xk →
        xk < 1 / A → 0 ≤ edgeSlack A σ xi 0 0 := by
      intro σ xi xj xk h0 h1 hjk htr hxk
      cases σ with
      | true => simp only [edgeSlack, ↓reduceIte, sub_zero, sub_self]; nlinarith
      | false =>
        exact claim_negative_pays hA0 hjk htr h1 le_rfl (by norm_num)
          (fun h ↦ absurd (hcut_ge.trans h) (not_le.mpr hxk))
    rw [hy₁0, hy₂0, hy₃0]
    have ht₁ := hpay0 σ₁ x₁ x₂ x₃ hx₁0 (by linarith) hx₂₃ (by linarith) hx₃_lt_inv
    have ht₂ := hpay0 σ₂ x₂ x₁ x₃ (hx₁0.trans hx₁₂) (by linarith) (hx₁₂.trans hx₂₃)
      (by linarith) hx₃_lt_inv
    have ht₃ := hpay0 σ₃ x₃ x₁ x₂ (hx₁0.trans (hx₁₂.trans hx₂₃)) hx₃1 hx₁₂ htri
      (lt_of_le_of_lt hx₂₃ hx₃_lt_inv)
    nlinarith
  push Not at hx₃_lt_inv
  -- Easy case 3: `1/2 - 1/(2A) ≤ x₂` (`y₂ = y₃ = 1`, `t₁ = 0`, `t₂, t₃ ≥ 0`)
  by_cases hx₂_ge_cut : 1 / 2 - 1 / (2 * A) ≤ x₂
  · have hy₂_eq : y₂ = 1 := thresholdFnLarge_eq_one_of_ge hα0 hα1 hx₂_ge_cut
    have hy₃_eq : y₃ = 1 := thresholdFnLarge_eq_one_of_ge hα0 hα1 (hx₂_ge_cut.trans hx₂₃)
    have ht₁ : edgeSlack A σ₁ x₁ y₂ y₃ = 0 := by cases σ₁ <;> simp [edgeSlack, hy₂_eq, hy₃_eq]
    have ht₂ : 0 ≤ edgeSlack A σ₂ x₂ y₁ y₃ := by
      cases σ₂ with
      | true => exact claim_positive_pays hA0 (hcut_ge.trans hx₂_ge_cut) hy₁_mem.2 hy₃_mem.2
      | false =>
        exact claim_negative_pays hA0 (hx₁₂.trans hx₂₃) (by linarith) (by linarith)
          hy₁₃ hy₃_mem.2 (fun _ ↦ hy₃_eq)
    have ht₃ : 0 ≤ edgeSlack A σ₃ x₃ y₁ y₂ := by
      cases σ₃ with
      | true =>
        exact claim_positive_pays hA0 ((hcut_ge.trans hx₂_ge_cut).trans hx₂₃) hy₁_mem.2 hy₂_mem.2
      | false => exact claim_negative_pays hA0 hx₁₂ htri hx₃1 hy₁₂ hy₂_mem.2 (fun _ ↦ hy₂_eq)
    nlinarith
  push Not at hx₂_ge_cut
  -- Now `x₁ < 1/A`, `x₂ < 1/2 - 1/(2A)`, `x₃ ≥ 1/A`; reduce to `σ₁ = true`, `σ₂ = true`
  have hy₁0 : y₁ = 0 := thresholdFnLarge_of_lt hx₁_ge
  have hx₁_lt_cut : x₁ < 1 / 2 - 1 / (2 * A) := lt_of_lt_of_le hx₁_ge hcut_ge
  have hw₁_red : min w₁ 1 * edgeSlack A true x₁ y₂ y₃ ≤ w₁ * edgeSlack A σ₁ x₁ y₂ y₃ := by
    cases σ₁ with
    | true => rw [min_eq_left (hw₁_hi rfl)]
    | false =>
      exact weight_mul_slack_pos_le_neg hA0 hα0.le hw₁_lo hx₁_lt_cut hx₂₃ (by linarith)
        (by linarith) hy₂₃ hy₃_mem.2 (thresholdFnLarge_eq_one_of_ge hα0 hα1)
  have hw₂_red : min w₂ 1 * edgeSlack A true x₂ y₁ y₃ ≤ w₂ * edgeSlack A σ₂ x₂ y₁ y₃ := by
    cases σ₂ with
    | true => rw [min_eq_left (hw₂_hi rfl)]
    | false =>
      exact weight_mul_slack_pos_le_neg hA0 hα0.le hw₂_lo hx₂_ge_cut (hx₁₂.trans hx₂₃)
        (by linarith) (by linarith) hy₁₃ hy₃_mem.2 (thresholdFnLarge_eq_one_of_ge hα0 hα1)
  have hmin₁_lo : α ≤ min w₁ 1 := le_min hw₁_lo hα1
  have hmin₂_lo : α ≤ min w₂ 1 := le_min hw₂_lo hα1
  have hmin₁_hi : min w₁ 1 ≤ 1 := min_le_right _ _
  have hmin₂_hi : min w₂ 1 ≤ 1 := min_le_right _ _
  have ht₃_nonneg : 0 ≤ edgeSlack A σ₃ x₃ y₁ y₂ := by
    cases σ₃ with
    | true => exact claim_positive_pays hA0 hx₃_lt_inv hy₁_mem.2 hy₂_mem.2
    | false =>
      exact claim_negative_pays hA0 hx₁₂ htri hx₃1 hy₁₂ hy₂_mem.2
        (fun h ↦ absurd h (not_le.mpr hx₂_ge_cut))
  have hw₃_red : α * edgeSlack A σ₃ x₃ y₁ y₂ ≤ w₃ * edgeSlack A σ₃ x₃ y₁ y₂ :=
    mul_le_mul_of_nonneg_right hw₃_lo ht₃_nonneg
  -- Four cases on `(x₂ ≥ 1/A ?)` × `(x₃ ≥ 1/2 - 1/(2A) ?)` (`main.tex:873`)
  by_cases hx₂_ge_inv : 1 / A ≤ x₂
  · have hy₂_eq : y₂ = (1 - α) / 3 := thresholdFnLarge_of_mid hx₂_ge_inv hx₂_ge_cut
    have ht₂_nonneg : 0 ≤ edgeSlack A true x₂ y₁ y₃ :=
      claim_positive_pays hA0 hx₂_ge_inv hy₁_mem.2 hy₃_mem.2
    have hw₂_alpha : α * edgeSlack A true x₂ y₁ y₃ ≤ min w₂ 1 * edgeSlack A true x₂ y₁ y₃ :=
      mul_le_mul_of_nonneg_right hmin₂_lo ht₂_nonneg
    by_cases ht₁_nonneg : 0 ≤ edgeSlack A true x₁ y₂ y₃
    · have h1 : 0 ≤ min w₁ 1 * edgeSlack A true x₁ y₂ y₃ :=
        mul_nonneg (hα0.le.trans hmin₁_lo) ht₁_nonneg
      have h2 : 0 ≤ min w₂ 1 * edgeSlack A true x₂ y₁ y₃ :=
        mul_nonneg (hα0.le.trans hmin₂_lo) ht₂_nonneg
      have h3 : 0 ≤ α * edgeSlack A σ₃ x₃ y₁ y₂ := mul_nonneg hα0.le ht₃_nonneg
      linarith only [h1, h2, h3, hw₁_red, hw₂_red, hw₃_red]
    push Not at ht₁_nonneg
    have hw₁_one : edgeSlack A true x₁ y₂ y₃ ≤ min w₁ 1 * edgeSlack A true x₁ y₂ y₃ := by
      have h := mul_le_mul_of_nonpos_right hmin₁_hi ht₁_nonneg.le; linarith only [h]
    by_cases hx₃_ge_cut : 1 / 2 - 1 / (2 * A) ≤ x₃
    · -- Case (i): `x₂ ≥ 1/A`, `x₃ ≥ 1/2 - 1/(2A)` (`main.tex:877-934`)
      have hy₃_eq : y₃ = 1 := thresholdFnLarge_eq_one_of_ge hα0 hα1 hx₃_ge_cut
      have h2Ax₃ : A - 1 ≤ 2 * A * x₃ := by
        have h := mul_le_mul_of_nonneg_left hx₃_ge_cut (by positivity : 0 ≤ 2 * A)
        have hEq : 2 * A * (1 / 2 - 1 / (2 * A)) = A - 1 := by field_simp
        linarith only [h, hEq]
      have hsub : 0 ≤ edgeSlack A true x₁ y₂ y₃ +
          α * edgeSlack A true x₂ y₁ y₃ + α * edgeSlack A σ₃ x₃ y₁ y₂ := by
        have hy₂_le_1sub : y₂ ≤ 1 - α := by rw [hy₂_eq]; linarith only [hα1]
        have hcoeff_x₁ : α * A * x₁ ≤ A * (1 - y₂) * x₁ := by
          have hc : α * A ≤ A * (1 - y₂) := by
            have h1 : α ≤ 1 - y₂ := by linarith only [hy₂_le_1sub]
            calc α * A = A * α := mul_comm _ _
              _ ≤ A * (1 - y₂) := mul_le_mul_of_nonneg_left h1 hA0.le
          exact mul_le_mul_of_nonneg_right hc hx₁0
        have htri_mul : α * A * x₃ ≤ α * A * x₁ + α * A * x₂ := by
          have h := mul_le_mul_of_nonneg_left htri (mul_nonneg hα0.le hA0.le)
          linarith only [h]
        cases σ₃ with
        | true =>
          simp only [edgeSlack, ↓reduceIte, hy₁0, hy₃_eq, sub_zero, mul_one]
          have hα_2Ax₃ : α * (A - 1) ≤ 2 * α * A * x₃ := by
            have h := mul_le_mul_of_nonneg_left h2Ax₃ hα0.le
            linarith only [h]
          have hsq_eq : (1 - α) ^ 2 / 3 = (1 - α) * y₂ := by rw [hy₂_eq]; ring
          linarith only [hineq1_mul, hsq_eq, hα_2Ax₃, htri_mul, hcoeff_x₁]
        | false =>
          simp only [edgeSlack, ↓reduceIte, Bool.false_eq_true, hy₁0, hy₃_eq, sub_zero, mul_one]
          have hsq_le : (1 - α) ^ 2 / 3 ≤ (1 + α) * y₂ := by
            rw [hy₂_eq]
            have h1 : 0 ≤ (1 - α) / 3 := by linarith only [hα1]
            have h2 : 1 - α ≤ 1 + α := by linarith only [hα0]
            have h3 := mul_le_mul_of_nonneg_right h2 h1
            linarith only [h3]
          linarith only [hineq1_mul, hsq_le, htri_mul, hcoeff_x₁]
      linarith only [hsub, hw₁_red, hw₂_red, hw₃_red, hw₁_one, hw₂_alpha]
    · -- Case (iii): `x₂ ≥ 1/A`, `x₃ < 1/2 - 1/(2A)` (`main.tex:966-994`)
      push Not at hx₃_ge_cut
      have hy₃_eq : y₃ = (1 - α) / 3 := thresholdFnLarge_of_mid hx₃_lt_inv hx₃_ge_cut
      have ht₁_ge : 0 ≤ edgeSlack A true x₁ y₂ y₃ := by
        simp only [edgeSlack, ↓reduceIte, hy₂_eq, hy₃_eq, sub_self, sub_zero]
        exact mul_nonneg (mul_nonneg hA0.le (by linarith only [hα0, hα1])) hx₁0
      linarith only [ht₁_nonneg, ht₁_ge]
  · push Not at hx₂_ge_inv
    have hy₂0 : y₂ = 0 := thresholdFnLarge_of_lt hx₂_ge_inv
    by_cases hx₃_ge_cut : 1 / 2 - 1 / (2 * A) ≤ x₃
    · -- Case (ii): `x₂ < 1/A`, `x₃ ≥ 1/2 - 1/(2A)` (`main.tex:936-963`)
      have hy₃_eq : y₃ = 1 := thresholdFnLarge_eq_one_of_ge hα0 hα1 hx₃_ge_cut
      have hAx₁_lt : A * x₁ < 1 := by
        have h := mul_lt_mul_of_pos_left hx₁_ge hA0
        rwa [mul_one_div_cancel hA0.ne'] at h
      have hAx₂_lt : A * x₂ < 1 := by
        have h := mul_lt_mul_of_pos_left hx₂_ge_inv hA0
        rwa [mul_one_div_cancel hA0.ne'] at h
      have ht₁_neg : edgeSlack A true x₁ y₂ y₃ < 0 := by
        simp only [edgeSlack, ↓reduceIte, hy₂0, hy₃_eq, sub_zero, mul_one]; linarith only [hAx₁_lt]
      have ht₂_neg : edgeSlack A true x₂ y₁ y₃ < 0 := by
        simp only [edgeSlack, ↓reduceIte, hy₁0, hy₃_eq, sub_zero, mul_one]; linarith only [hAx₂_lt]
      have h2Ax₃ : A - 1 ≤ 2 * A * x₃ := by
        have h := mul_le_mul_of_nonneg_left hx₃_ge_cut (by positivity : 0 ≤ 2 * A)
        have hEq : 2 * A * (1 / 2 - 1 / (2 * A)) = A - 1 := by field_simp
        linarith only [h, hEq]
      have ht₃_cmp : edgeSlack A false x₃ y₁ y₂ ≤ edgeSlack A σ₃ x₃ y₁ y₂ := by
        cases σ₃ with
        | false => exact le_rfl
        | true =>
          simp only [edgeSlack, ↓reduceIte, Bool.false_eq_true, hy₁0, hy₂0, sub_zero, mul_one]
          linarith only [h2Ax₃]
      have hA_bound : (5 + α) / (α + 1) ≤ A := by
        have hdiff : (5 + α) / (α + 1) ≤ (6 * α + 3 - (1 - α) ^ 2) / (3 * α) := by
          rw [div_le_div_iff₀ (by linarith only [hα0]) (by positivity)]
          have hfac : (6 * α + 3 - (1 - α) ^ 2) * (α + 1) - (5 + α) * (3 * α) =
              (1 - α) ^ 2 * (2 - α) := by ring
          have hnn : 0 ≤ (1 - α) ^ 2 * (2 - α) :=
            mul_nonneg (sq_nonneg _) (by linarith only [hα1])
          linarith only [hfac, hnn]
        exact hdiff.trans hineq1
      have hhelper4 : 2 + α ≤ α * A + (1 - α) * ((A - 1) / 2) := by
        have h := mul_le_mul_of_nonneg_left hA_bound (by linarith only [hα0] : 0 ≤ α + 1)
        have hc : (α + 1) * ((5 + α) / (α + 1)) = 5 + α := by field_simp
        linarith only [h, hc]
      have hsub : 0 ≤ edgeSlack A true x₁ y₂ y₃ + edgeSlack A true x₂ y₁ y₃ +
          α * edgeSlack A false x₃ y₁ y₂ := by
        simp only [edgeSlack, ↓reduceIte, Bool.false_eq_true, hy₁0, hy₂0, hy₃_eq, sub_zero,
          mul_one]
        have hAx₃_ge : (A - 1) / 2 ≤ A * x₃ := by linarith only [h2Ax₃]
        have h1 : (1 - α) * ((A - 1) / 2) ≤ (1 - α) * (A * x₃) :=
          mul_le_mul_of_nonneg_left hAx₃_ge (by linarith only [hα1])
        have h2 : A * x₃ ≤ A * x₁ + A * x₂ := by
          have := mul_le_mul_of_nonneg_left htri hA0.le; linarith only [this]
        linarith only [hhelper4, h1, h2]
      have hw₁_one : edgeSlack A true x₁ y₂ y₃ ≤ min w₁ 1 * edgeSlack A true x₁ y₂ y₃ := by
        have h := mul_le_mul_of_nonpos_right hmin₁_hi ht₁_neg.le; linarith only [h]
      have hw₂_one : edgeSlack A true x₂ y₁ y₃ ≤ min w₂ 1 * edgeSlack A true x₂ y₁ y₃ := by
        have h := mul_le_mul_of_nonpos_right hmin₂_hi ht₂_neg.le; linarith only [h]
      have hα_t₃ := mul_le_mul_of_nonneg_left ht₃_cmp hα0.le
      linarith only [hsub, hw₁_red, hw₂_red, hw₃_red, hw₁_one, hw₂_one, hα_t₃]
    · -- Case (iv): `x₂ < 1/A`, `x₃ < 1/2 - 1/(2A)` (`main.tex:997-1039`)
      push Not at hx₃_ge_cut
      have hy₃_eq : y₃ = (1 - α) / 3 := thresholdFnLarge_of_mid hx₃_lt_inv hx₃_ge_cut
      have ht₃_cmp : edgeSlack A true x₃ y₁ y₂ ≤ edgeSlack A σ₃ x₃ y₁ y₂ := by
        cases σ₃ with
        | true => exact le_rfl
        | false => exact claim_positive_is_enough hA0 hx₃_ge_cut hy₁₂ hy₂_mem.2
      have hAx₃_ge : 1 ≤ A * x₃ := by
        have h := mul_le_mul_of_nonneg_left hx₃_lt_inv hA0.le
        rwa [mul_one_div_cancel hA0.ne'] at h
      have hy₃_mul : (1 + α) * y₃ ≤ 2 * α := by
        rw [hy₃_eq]
        have h := mul_le_mul_of_nonneg_left hineq2 (by linarith only [hα0] : 0 ≤ 1 + α)
        have hc : (1 + α) * (2 * α / (1 + α)) = 2 * α := by field_simp
        linarith only [h, hc]
      have hα_t₃ := mul_le_mul_of_nonneg_left ht₃_cmp hα0.le
      by_cases ht₁_nonneg : 0 ≤ edgeSlack A true x₁ y₂ y₃
      · have ht₂_nonneg : 0 ≤ edgeSlack A true x₂ y₁ y₃ := by
          simp only [edgeSlack, ↓reduceIte, hy₁0, hy₂0, sub_zero, mul_one] at ht₁_nonneg ⊢
          have h := mul_le_mul_of_nonneg_left hx₁₂ hA0.le
          linarith only [ht₁_nonneg, h]
        have h1 : 0 ≤ min w₁ 1 * edgeSlack A true x₁ y₂ y₃ :=
          mul_nonneg (hα0.le.trans hmin₁_lo) ht₁_nonneg
        have h2 : 0 ≤ min w₂ 1 * edgeSlack A true x₂ y₁ y₃ :=
          mul_nonneg (hα0.le.trans hmin₂_lo) ht₂_nonneg
        have h3 : 0 ≤ α * edgeSlack A σ₃ x₃ y₁ y₂ := mul_nonneg hα0.le ht₃_nonneg
        linarith only [h1, h2, h3, hw₁_red, hw₂_red, hw₃_red]
      push Not at ht₁_nonneg
      have hw₁_one : edgeSlack A true x₁ y₂ y₃ ≤ min w₁ 1 * edgeSlack A true x₁ y₂ y₃ := by
        have h := mul_le_mul_of_nonpos_right hmin₁_hi ht₁_nonneg.le; linarith
      by_cases ht₂_nonneg : 0 ≤ edgeSlack A true x₂ y₁ y₃
      · -- Subcase (iv-i): `t₂ ≥ 0` (`main.tex:1004-1020`)
        have hw₂_alpha : α * edgeSlack A true x₂ y₁ y₃ ≤ min w₂ 1 * edgeSlack A true x₂ y₁ y₃ :=
          mul_le_mul_of_nonneg_right hmin₂_lo ht₂_nonneg
        have hsub : 0 ≤ edgeSlack A true x₁ y₂ y₃ + α * edgeSlack A true x₂ y₁ y₃ +
            α * edgeSlack A true x₃ y₁ y₂ := by
          simp only [edgeSlack, ↓reduceIte, hy₁0, hy₂0, sub_zero, mul_one]
          have h1 : 2 * α ≤ 2 * α * (A * x₃) := by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hAx₃_ge (by linarith only [hα0] : 0 ≤ 2 * α)
          have h2 : α * (A * x₃) ≤ α * (A * x₁) + α * (A * x₂) := by
            have := mul_le_mul_of_nonneg_left htri (mul_nonneg hα0.le hA0.le)
            linarith only [this]
          have h3 : α * (A * x₁) ≤ A * x₁ := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hα1 (mul_nonneg hA0.le hx₁0)
          linarith only [hy₃_mul, h1, h2, h3]
        linarith only [hsub, hw₁_red, hw₂_red, hw₃_red, hw₁_one, hw₂_alpha, hα_t₃]
      · -- Subcase (iv-ii): `t₂ < 0` (`main.tex:1024-1038`)
        push Not at ht₂_nonneg
        have hw₂_one : edgeSlack A true x₂ y₁ y₃ ≤ min w₂ 1 * edgeSlack A true x₂ y₁ y₃ := by
          have h := mul_le_mul_of_nonpos_right hmin₂_hi ht₂_nonneg.le; linarith only [h]
        have h2y₃ : 2 * y₃ ≤ 1 + α := by
          have h4a : 4 * α ≤ (1 + α) ^ 2 := by nlinarith only [sq_nonneg (1 - α)]
          have hmul : (1 + α) * (2 * y₃) ≤ (1 + α) * (1 + α) := by linarith only [hy₃_mul, h4a]
          exact le_of_mul_le_mul_left hmul (by linarith only [hα0])
        have hsub : 0 ≤ edgeSlack A true x₁ y₂ y₃ + edgeSlack A true x₂ y₁ y₃ +
            α * edgeSlack A true x₃ y₁ y₂ := by
          simp only [edgeSlack, ↓reduceIte, hy₁0, hy₂0, sub_zero, mul_one]
          have h1 : 1 + α ≤ (1 + α) * (A * x₃) := by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hAx₃_ge (by linarith only [hα0] : 0 ≤ 1 + α)
          have h2 : A * x₃ ≤ A * x₁ + A * x₂ := by
            have := mul_le_mul_of_nonneg_left htri hA0.le; linarith only [this]
          linarith only [h2y₃, h1, h2]
        linarith only [hsub, hw₁_red, hw₂_red, hw₃_red, hw₁_one, hw₂_one, hα_t₃]

/-- **Lemma `lem:wr-geq-0`** (`main.tex:626-630`): for every `α ∈ (0, 1]` and every sorted
triangle with unit-scale asymmetric weights, `w₁ t₁ + w₂ t₂ + w₃ t₃ ≥ 0`. -/
theorem lemma_wr_geq_zero {α x₁ x₂ x₃ w₁ w₂ w₃ : ℝ} {σ₁ σ₂ σ₃ : Bool}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx₁0 : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂₃ : x₂ ≤ x₃) (hx₃1 : x₃ ≤ 1)
    (htri : x₃ ≤ x₁ + x₂)
    (hw₁_lo : α ≤ w₁) (hw₁_hi : σ₁ = true → w₁ ≤ 1)
    (hw₂_lo : α ≤ w₂) (hw₂_hi : σ₂ = true → w₂ ≤ 1)
    (hw₃_lo : α ≤ w₃) (hw₃_hi : σ₃ = true → w₃ ≤ 1) :
    let A := approxFactor α
    let y₁ := thresholdFn α x₁
    let y₂ := thresholdFn α x₂
    let y₃ := thresholdFn α x₃
    0 ≤ w₁ * edgeSlack A σ₁ x₁ y₂ y₃ +
      w₂ * edgeSlack A σ₂ x₂ y₁ y₃ +
      w₃ * edgeSlack A σ₃ x₃ y₁ y₂ := by
  unfold thresholdFn
  split_ifs with h
  · exact lemma_wr_geq_zero_small hα0 h hx₁0 hx₁₂ hx₂₃ hx₃1 htri
      hw₁_lo hw₁_hi hw₂_lo hw₂_hi hw₃_lo hw₃_hi
  · exact lemma_wr_geq_zero_large (le_of_not_ge h) hα1 hx₁0 hx₁₂ hx₂₃ hx₃1 htri
      hw₁_lo hw₁_hi hw₂_lo hw₂_hi hw₃_lo hw₃_hi

/-! ### Theorem `thm:main` (Section 1 & Section 3) -/

/-- Helper reducing an unordered triple `(u, v, w)` to a sorted triple `(u₁, u₂, u₃)` with
`x u₂ u₃ ≤ x u₁ u₃ ≤ x u₁ u₂`. Reused by Section 5 (`Bipartite.lean`). -/
theorem triangleALG_le_of_sorted {V : Type*} (G : CCInstance V) {f : ℝ → ℝ}
    {x : V → V → ℝ} (hx : IsFeasibleLP x) {A : ℝ}
    (hsorted : ∀ u₁ u₂ u₃ : V,
      x u₂ u₃ ≤ x u₁ u₃ → x u₁ u₃ ≤ x u₁ u₂ →
      triangleALG G f x u₁ u₂ u₃ ≤ A * triangleLP G f x u₁ u₂ u₃)
    (u v w : V) :
    triangleALG G f x u v w ≤ A * triangleLP G f x u v w := by
  have hperm : ∀ a b c : V,
      triangleALG G f x a b c = triangleALG G f x a c b ∧
      triangleLP G f x a b c = triangleLP G f x a c b := by
    intro a b c
    constructor
    · rw [triangleALG_eq, triangleALG_eq, edgeCost_symm G f x b c a, G.weight_symm b c]
      ring
    · rw [triangleLP_eq, triangleLP_eq, edgeLP_symm G f hx b c a, G.weight_symm b c]
      ring
  have hperm12 : ∀ a b c : V,
      triangleALG G f x a b c = triangleALG G f x b a c ∧
      triangleLP G f x a b c = triangleLP G f x b a c := by
    intro a b c
    constructor
    · rw [triangleALG_eq, triangleALG_eq, edgeCost_symm G f x a b c, G.weight_symm a b]
      ring
    · rw [triangleLP_eq, triangleLP_eq, edgeLP_symm G f hx a b c, G.weight_symm a b]
      ring
  rcases le_total (x v w) (x u w) with h1 | h1
  · rcases le_total (x u w) (x u v) with h2 | h2
    · exact hsorted u v w h1 h2
    · rcases le_total (x v w) (x u v) with h3 | h3
      · have hp := hperm u v w
        rw [hp.1, hp.2]
        exact hsorted u w v (by rw [hx.symm w v]; exact h3) h2
      · have hp1 := hperm u v w
        have hp2 := hperm12 u w v
        rw [hp1.1, hp1.2, hp2.1, hp2.2]
        exact hsorted w u v (by rw [hx.symm w v]; exact h3)
          (by rw [hx.symm w v, hx.symm w u]; exact h1)
  · rcases le_total (x v w) (x u v) with h2 | h2
    · have hp := hperm12 u v w
      rw [hp.1, hp.2]
      exact hsorted v u w h1 (by rw [hx.symm v u]; exact h2)
    · rcases le_total (x u w) (x u v) with h3 | h3
      · have hp1 := hperm12 u v w
        have hp2 := hperm v u w
        rw [hp1.1, hp1.2, hp2.1, hp2.2]
        exact hsorted v w u (by rw [hx.symm w u, hx.symm v u]; exact h3)
          (by rw [hx.symm v u]; exact h2)
      · have hp1 := hperm u v w
        have hp2 := hperm12 u w v
        have hp3 := hperm w u v
        rw [hp1.1, hp1.2, hp2.1, hp2.2, hp3.1, hp3.2]
        exact hsorted w v u (by rw [hx.symm v u, hx.symm w u]; exact h3)
          (by rw [hx.symm w u, hx.symm w v]; exact h1)

/-- Sorted triangle difference identity connecting `A * LP^σ - ALG^σ` to `w₁ t₁ + w₂ t₂ + w₃ t₃`.
Reused by Section 5 (`Bipartite.lean`). -/
theorem sorted_triangle_slack_identity {V : Type*} [DecidableEq V] (G : CCInstance V)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) 1))
    {x : V → V → ℝ} (hx : IsFeasibleLP x) (A : ℝ)
    {u₁ u₂ u₃ : V} (h12 : x u₂ u₃ ≤ x u₁ u₃) (h23 : x u₁ u₃ ≤ x u₁ u₂) :
    let σ₁ := if u₂ = u₃ then true else G.sign u₂ u₃
    let σ₂ := if u₁ = u₃ then true else G.sign u₁ u₃
    let σ₃ := if u₁ = u₂ then true else G.sign u₁ u₂
    A * triangleLP G f x u₁ u₂ u₃ - triangleALG G f x u₁ u₂ u₃ =
      G.weight u₂ u₃ * edgeSlack A σ₁ (x u₂ u₃) (f (x u₁ u₃)) (f (x u₁ u₂)) +
        G.weight u₁ u₃ * edgeSlack A σ₂ (x u₁ u₃) (f (x u₂ u₃)) (f (x u₁ u₂)) +
        G.weight u₁ u₂ * edgeSlack A σ₃ (x u₁ u₂) (f (x u₂ u₃)) (f (x u₁ u₃)) := by
  intro σ₁ σ₂ σ₃
  have hlhs : A * triangleLP G f x u₁ u₂ u₃ - triangleALG G f x u₁ u₂ u₃ =
      G.weight u₂ u₃ * (A * edgeLP G f x u₂ u₃ u₁ - edgeCost G f x u₂ u₃ u₁) +
      G.weight u₁ u₃ * (A * edgeLP G f x u₁ u₃ u₂ - edgeCost G f x u₁ u₃ u₂) +
      G.weight u₁ u₂ * (A * edgeLP G f x u₁ u₂ u₃ - edgeCost G f x u₁ u₂ u₃) := by
    rw [triangleLP_eq, triangleALG_eq]
    ring
  have h1 : A * edgeLP G f x u₂ u₃ u₁ - edgeCost G f x u₂ u₃ u₁ =
      edgeSlack A σ₁ (x u₂ u₃) (f (x u₁ u₃)) (f (x u₁ u₂)) := by
    have h := claim_what_t_i_looks_like G hf_mono hx A (u_i := u₁) (u_j := u₃) (u_k := u₂) h23
    rw [edgeLP_symm G f hx u₃ u₂ u₁, edgeCost_symm G f x u₃ u₂ u₁, hx.symm u₃ u₂] at h
    have hσeq : (if u₃ = u₂ then true else G.sign u₃ u₂) = σ₁ := by
      by_cases he : u₂ = u₃
      · subst he; simp [σ₁]
      · have he' : u₃ ≠ u₂ := Ne.symm he
        simp only [σ₁, he, he', ↓reduceIte, G.sign_symm u₃ u₂]
    rwa [hσeq] at h
  have h2 : A * edgeLP G f x u₁ u₃ u₂ - edgeCost G f x u₁ u₃ u₂ =
      edgeSlack A σ₂ (x u₁ u₃) (f (x u₂ u₃)) (f (x u₁ u₂)) := by
    have h := claim_what_t_i_looks_like G hf_mono hx A (u_i := u₂) (u_j := u₃) (u_k := u₁)
      (by rw [hx.symm u₂ u₁]; exact h12.trans h23)
    rw [edgeLP_symm G f hx u₃ u₁ u₂, edgeCost_symm G f x u₃ u₁ u₂,
      hx.symm u₃ u₁, hx.symm u₂ u₁] at h
    have hσeq : (if u₃ = u₁ then true else G.sign u₃ u₁) = σ₂ := by
      by_cases he : u₁ = u₃
      · subst he; simp [σ₂]
      · have he' : u₃ ≠ u₁ := Ne.symm he
        simp only [σ₂, he, he', ↓reduceIte, G.sign_symm u₃ u₁]
    rwa [hσeq] at h
  have h3 : A * edgeLP G f x u₁ u₂ u₃ - edgeCost G f x u₁ u₂ u₃ =
      edgeSlack A σ₃ (x u₁ u₂) (f (x u₂ u₃)) (f (x u₁ u₃)) := by
    have h := claim_what_t_i_looks_like G hf_mono hx A (u_i := u₃) (u_j := u₂) (u_k := u₁)
      (by rw [hx.symm u₃ u₂, hx.symm u₃ u₁]; exact h12)
    rw [edgeLP_symm G f hx u₂ u₁ u₃, edgeCost_symm G f x u₂ u₁ u₃,
      hx.symm u₂ u₁, hx.symm u₃ u₂, hx.symm u₃ u₁] at h
    have hσeq : (if u₂ = u₁ then true else G.sign u₂ u₁) = σ₃ := by
      by_cases he : u₁ = u₂
      · subst he; simp [σ₃]
      · have he' : u₂ ≠ u₁ := Ne.symm he
        simp only [σ₃, he, he', ↓reduceIte, G.sign_symm u₂ u₁]
    rwa [hσeq] at h
  rw [hlhs, h1, h2, h3]

/-- Triple-based charging inequality (`eq:analysis-main`, `main.tex:615`) for any complete
asymmetric instance `G.IsAsymmetric α w`. -/
theorem triangleALG_le_approxFactor_mul_triangleLP {V : Type*} (G : CCInstance V)
    {α w : ℝ} (hG : G.IsAsymmetric α w) {x : V → V → ℝ} (hx : IsFeasibleLP x)
    (u v w₀ : V) :
    triangleALG G (thresholdFn α) x u v w₀ ≤
      approxFactor α * triangleLP G (thresholdFn α) x u v w₀ := by
  classical
  let G₁ := G.scale w⁻¹ (inv_nonneg.mpr hG.scale_pos.le)
  have hG₁ : G₁.IsAsymmetric α 1 := hG.scale_inv
  have hmain : triangleALG G₁ (thresholdFn α) x u v w₀ ≤
      approxFactor α * triangleLP G₁ (thresholdFn α) x u v w₀ := by
    apply triangleALG_le_of_sorted G₁ hx
    intro u₁ u₂ u₃ h12 h23
    have hf_mono : MonotoneOn (thresholdFn α) (Set.Icc (0 : ℝ) 1) :=
      (thresholdFn_mono hG.alpha_pos hG.alpha_le_one).mono (fun _ h ↦ h.1)
    have hdiff := sorted_triangle_slack_identity G₁ hf_mono hx (approxFactor α) h12 h23
    dsimp only at hdiff
    have hself : ∀ a b : V, ∀ yj yk : ℝ,
        (a = b → yj = yk) →
        G₁.weight a b * edgeSlack (approxFactor α) (if a = b then true else G₁.sign a b)
            (x a b) yj yk =
          (if a = b then (1 : ℝ) else G₁.weight a b) *
            edgeSlack (approxFactor α) (if a = b then true else G₁.sign a b) (x a b) yj yk := by
      intro a b yj yk heq
      by_cases hab : a = b
      · have hy := heq hab
        subst hab
        simp [edgeSlack, hx.diag, hy]
      · simp [hab]
    rw [hself u₂ u₃ _ _ (fun h ↦ by subst h; rfl),
      hself u₁ u₃ _ _ (fun h ↦ by subst h; rw [hx.symm u₂ u₁]),
      hself u₁ u₂ _ _ (fun h ↦ by subst h; rfl)] at hdiff
    have hwb : ∀ a b : V,
        α ≤ (if a = b then (1 : ℝ) else G₁.weight a b) ∧
        ((if a = b then true else G₁.sign a b) = true →
          (if a = b then (1 : ℝ) else G₁.weight a b) ≤ 1) := by
      intro a b
      by_cases hab : a = b
      · simp [hab, hG.alpha_le_one]
      · simp only [hab, ↓reduceIte]
        constructor
        · cases hs : G₁.sign a b with
          | true => simpa using hG₁.pos_weight_ge hab hs
          | false => simpa using hG₁.neg_weight_ge hab hs
        · intro hs
          exact hG₁.pos_weight_le hab hs
    have hge := lemma_wr_geq_zero hG.alpha_pos hG.alpha_le_one
      (hx.nonneg u₂ u₃) h12 h23 (hx.le_one u₁ u₂)
      (by calc x u₁ u₂ ≤ x u₁ u₃ + x u₃ u₂ := hx.triangle u₁ u₃ u₂
            _ = x u₂ u₃ + x u₁ u₃ := by rw [hx.symm u₃ u₂, add_comm])
      (hwb u₂ u₃).1 (hwb u₂ u₃).2 (hwb u₁ u₃).1 (hwb u₁ u₃).2 (hwb u₁ u₂).1 (hwb u₁ u₂).2
    linarith
  rw [triangleALG_scale, triangleLP_scale] at hmain
  have hmul := mul_le_mul_of_nonneg_left hmain hG.scale_pos.le
  have hw : w ≠ 0 := hG.scale_pos.ne'
  have h1 : w * (w⁻¹ * triangleALG G (thresholdFn α) x u v w₀) =
      triangleALG G (thresholdFn α) x u v w₀ := by field_simp
  have h2 : w * (approxFactor α * (w⁻¹ * triangleLP G (thresholdFn α) x u v w₀)) =
      approxFactor α * triangleLP G (thresholdFn α) x u v w₀ := by field_simp
  linarith

/-- **Theorem `thm:main`** (`main.tex:249-252`): for every Correlation Clustering instance with
Asymmetric Classification Errors (`α ∈ (0, 1]`, `w > 0`) and every feasible LP solution `x`,
Algorithm 1 with `thresholdFn α` produces a random clustering (in at most `|V|` iterations) whose
expected MinDisagree cost is at most `(3 + 2 log (1 / α)) * LP(G, x)`. -/
theorem theorem_main {V : Type*} [Fintype V] [DecidableEq V]
    (G : CCInstance V) {α w : ℝ} (hG : G.IsAsymmetric α w)
    {x : V → V → ℝ} (hx : IsFeasibleLP x) :
    expectedAlgCost G (thresholdFn α) x ≤ (3 + 2 * Real.log (1 / α)) * G.lpCost x :=
  theorem_L4 G (thresholdFn_zero hG.alpha_pos hG.alpha_le_one)
    (fun _ ht ↦ thresholdFn_mem_Icc hG.alpha_pos hG.alpha_le_one ht.1) hx
    (triangleALG_le_approxFactor_mul_triangleLP G hG hx)

/-- **Theorem `thm:main` (optimal LP and `OPT` comparison)** (`main.tex:249-252`): using an
optimal LP solution `x₀` for `G`, Algorithm 1 achieves expected cost at most
`(3 + 2 log (1 / α)) * LP*(G) ≤ (3 + 2 log (1 / α)) * OPT(G)`, which also upper-bounds the LP
integrality gap by `3 + 2 log (1 / α)`. -/
theorem theorem_main_opt {V : Type*} [Fintype V] [DecidableEq V]
    (G : CCInstance V) {α w : ℝ} (hG : G.IsAsymmetric α w) :
    ∃ x : V → V → ℝ, IsFeasibleLP x ∧
      expectedAlgCost G (thresholdFn α) x ≤ (3 + 2 * Real.log (1 / α)) * G.lpOpt ∧
      expectedAlgCost G (thresholdFn α) x ≤ (3 + 2 * Real.log (1 / α)) * G.optCost ∧
      G.optCost ≤ (3 + 2 * Real.log (1 / α)) * G.lpOpt := by
  obtain ⟨x₀, hx₀, hval, _⟩ := G.exists_optimal_lp
  have h1 := theorem_main G hG hx₀
  rw [hval] at h1
  have hA3 : 3 ≤ approxFactor α := three_le_approxFactor hG.alpha_pos hG.alpha_le_one
  have hA0 : 0 ≤ 3 + 2 * Real.log (1 / α) := by unfold approxFactor at hA3; linarith
  refine ⟨x₀, hx₀, h1, h1.trans (mul_le_mul_of_nonneg_left G.lpOpt_le_optCost hA0),
    (optCost_le_expectedAlgCost G (thresholdFn α) x₀).trans h1⟩

end Papers.arxiv_2108_05696
