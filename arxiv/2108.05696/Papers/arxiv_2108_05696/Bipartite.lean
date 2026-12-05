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

public import Papers.arxiv_2108_05696.Analysis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of the Algorithm for Complete Bipartite Graphs (Section 5 & Theorem `thm:mainBipartite`)

Formalization of Section 5 and Theorem `thm:mainBipartite` (`main.tex:256-259`, `1116-1198`) of
Jafarov, Kalhan, Makarychev, and Makarychev (*Correlation Clustering with Asymmetric Classification
Errors*, `arXiv:2108.05696`).

For complete bipartite instances `G : CCInstance (L ⊕ R)` with asymmetric classification errors
(`α ∈ (0, 1]`, `w > 0`), edges inside `L` or inside `R` carry weight `0` ("missing edges"). Using
`A = 5 + 2 log (1 / α)` (`bipartiteApproxFactor α`) and the single threshold function
`f(x) = expThresholdFn A x` (`bipartiteThresholdFn α`), we verify the triple-based inequality
across all bipartite triangle patterns (`(+, +, ∘)`, `(+, ∘, +)`, `(+, ∘, -)`) by reusing
Claims `cl:what_t_i_looks_like`, `cl:negative_pays`, `positive_is_enough`, `cl:positive_pays`,
and `cl:all_pay`, and conclude Theorem `thm:mainBipartite` via Theorem `thm:L4`.

## Main definitions

- `Papers.arxiv_2108_05696.bipartiteApproxFactor`: `A(α) = 5 + 2 log (1 / α)`.
- `Papers.arxiv_2108_05696.bipartiteThresholdFn`: `expThresholdFn (bipartiteApproxFactor α)`.

## Main results

- `Papers.arxiv_2108_05696.lemma_bipartite_wr_geq_zero`: sorted bipartite triangle inequality
  (`eq:analysis-main-alt-Bipartite`, `main.tex:1137`).
- `Papers.arxiv_2108_05696.theorem_main_bipartite`, `theorem_main_bipartite_opt`:
  Theorem `thm:mainBipartite` (`main.tex:256-259`).
-/

public section

namespace Papers.arxiv_2108_05696

/-- Approximation factor `A = 5 + 2 log_e (1 / α)` for complete bipartite graphs
(`main.tex:257`, `1128`). -/
noncomputable def bipartiteApproxFactor (α : ℝ) : ℝ :=
  5 + 2 * Real.log (1 / α)

/-- `bipartiteApproxFactor α ≥ 5` whenever `α ∈ (0, 1]`. -/
theorem five_le_bipartiteApproxFactor {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    5 ≤ bipartiteApproxFactor α := by
  unfold bipartiteApproxFactor
  have hlog : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα1)
  linarith

/-- Threshold function `f(x)` for complete bipartite graphs (`main.tex:1120-1127`):
`1 - exp(-A x)` for `x < 1/2 - 1/(2A)` and `1` otherwise, where `A = 5 + 2 log (1 / α)`. -/
noncomputable def bipartiteThresholdFn (α x : ℝ) : ℝ :=
  expThresholdFn (bipartiteApproxFactor α) x

/-- `bipartiteThresholdFn α 0 = 0` for `α ∈ (0, 1]`. -/
theorem bipartiteThresholdFn_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    bipartiteThresholdFn α 0 = 0 :=
  expThresholdFn_zero (by linarith [five_le_bipartiteApproxFactor hα0 hα1])

/-- `bipartiteThresholdFn α x ∈ [0, 1]` for `α ∈ (0, 1]` and `x ≥ 0`. -/
theorem bipartiteThresholdFn_mem_Icc {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : 0 ≤ x) :
    bipartiteThresholdFn α x ∈ Set.Icc (0 : ℝ) 1 :=
  expThresholdFn_mem_Icc (by linarith [five_le_bipartiteApproxFactor hα0 hα1]) hx

/-- `bipartiteThresholdFn α` is monotone on `[0, ∞)` for `α ∈ (0, 1]`. -/
theorem bipartiteThresholdFn_mono {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    MonotoneOn (bipartiteThresholdFn α) (Set.Ici (0 : ℝ)) :=
  expThresholdFn_mono (by linarith [five_le_bipartiteApproxFactor hα0 hα1])

/-- Unit-scale bipartite edge weight constraint on an edge that is either present (crossing
`L` and `R`) or missing (same side, weight `0`). -/
def IsBipartiteEdgeWeight (α w : ℝ) (σ : Bool) (present : Bool) : Prop :=
  if present then α ≤ w ∧ (σ = true → w ≤ 1) else w = 0

/-- Derivative-based lower bound for the auxiliary function `F(x₁, x₂)` in the
`(+, ∘, -)` case of Section 5 (`main.tex:1182-1195`). -/
private theorem bipartite_case_pos_miss_neg {α A x₁ x₂ x₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hA_def : A = 5 + 2 * Real.log (1 / α))
    (hA5 : 5 ≤ A) (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ < 1 / A)
    (hx₂_lo : (A - 1) / (2 * A) - x₁ ≤ x₂) (hx₂_hi : x₂ < (A - 1) / (2 * A))
    (htri : x₃ ≤ x₁ + x₂) :
    0 ≤ α * (A * Real.exp (A * (x₂ - x₁)) * (1 - x₃) - 1) - (1 - A * x₁) := by
  have hA0 : 0 < A := by linarith
  let F : ℝ → ℝ := fun t ↦ α * (A * Real.exp (A * (t - x₁)) * (1 - x₁ - t) - 1) - (1 - A * x₁)
  have hF_le : F x₂ ≤ α * (A * Real.exp (A * (x₂ - x₁)) * (1 - x₃) - 1) - (1 - A * x₁) := by
    have h1 : 1 - x₁ - x₂ ≤ 1 - x₃ := by linarith
    have hc : 0 ≤ α * (A * Real.exp (A * (x₂ - x₁))) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 hc
    simp only [F]
    linarith only [hmul]
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F (α * A * Real.exp (A * (t - x₁)) * (A * (1 - x₁ - t) - 1)) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ A * (s - x₁)) A t := by
      simpa using ((hasDerivAt_id t).sub_const x₁).const_mul A
    have h2 : HasDerivAt (fun s ↦ Real.exp (A * (s - x₁))) (Real.exp (A * (t - x₁)) * A) t :=
      h1.exp
    have h3 : HasDerivAt (fun s : ℝ ↦ 1 - x₁ - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 - x₁)
    have h4 : HasDerivAt (fun s ↦ Real.exp (A * (s - x₁)) * (1 - x₁ - s))
        ((Real.exp (A * (t - x₁)) * A) * (1 - x₁ - t) + Real.exp (A * (t - x₁)) * (-1)) t :=
      h2.mul h3
    have h5 := ((h4.const_mul A).sub_const 1).const_mul α |>.sub_const (1 - A * x₁)
    convert h5 using 1
    · ext s; simp only [F]; ring
    · ring
  have hF_mono : MonotoneOn F (Set.Icc ((A - 1) / (2 * A) - x₁) ((A - 1) / (2 * A))) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ ↦ (hF_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hF_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hF_deriv t).deriv]
      have hAx₁ : A * x₁ < 1 := by
        have h := mul_lt_mul_of_pos_left hx₁ hA0
        rwa [mul_one_div_cancel hA0.ne'] at h
      have hAt : A * t < (A - 1) / 2 := by
        have h := mul_lt_mul_of_pos_left ht.2 hA0
        have hEq : A * ((A - 1) / (2 * A)) = (A - 1) / 2 := by field_simp
        linarith only [h, hEq]
      have hpos_factor : 0 ≤ A * (1 - x₁ - t) - 1 := by linarith only [hA5, hAx₁, hAt]
      exact mul_nonneg (by positivity) hpos_factor
  have hF_at_left : 0 ≤ F ((A - 1) / (2 * A) - x₁) := by
    set t₀ := (A - 1) / (2 * A) - x₁
    have hAx₁ : A * x₁ < 1 := by
      have h := mul_lt_mul_of_pos_left hx₁ hA0
      rwa [mul_one_div_cancel hA0.ne'] at h
    have hexp_ge : 1 / α ≤ Real.exp (A * (t₀ - x₁)) := by
      have hexp_eq : A * (t₀ - x₁) = Real.log (1 / α) + 2 * (1 - A * x₁) := by
        simp only [t₀]
        have h1 : A * ((A - 1) / (2 * A) - x₁ - x₁) = (A - 1) / 2 - 2 * A * x₁ := by
          field_simp; ring
        rw [h1, hA_def]
        ring
      rw [hexp_eq, Real.exp_add, Real.exp_log (one_div_pos.mpr hα0)]
      have h2 : (1 : ℝ) ≤ Real.exp (2 * (1 - A * x₁)) :=
        Real.one_le_exp (by linarith only [hAx₁])
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hα0).le
    have h1_sub : 1 - x₁ - t₀ = (A + 1) / (2 * A) := by
      simp only [t₀]
      field_simp
      ring
    have hF_eq : F t₀ = α * A * Real.exp (A * (t₀ - x₁)) *
        ((A + 1) / (2 * A)) - α - (1 - A * x₁) := by
      simp only [F, h1_sub]
      ring
    rw [hF_eq]
    have hterm : (A + 1) / 2 ≤ α * A * Real.exp (A * (t₀ - x₁)) * ((A + 1) / (2 * A)) := by
      have h1 : A ≤ α * A * Real.exp (A * (t₀ - x₁)) := by
        have hm := mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg hα0.le hA0.le)
        have hcancel : α * A * (1 / α) = A := by field_simp
        linarith only [hm, hcancel]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (A + 1) / (2 * A))
      have hcancel : A * ((A + 1) / (2 * A)) = (A + 1) / 2 := by field_simp
      linarith only [h2, hcancel]
    have hAx₁_nonneg : 0 ≤ A * x₁ := mul_nonneg hA0.le hx₁0
    linarith only [hterm, hA5, hα1, hAx₁_nonneg]
  have hmono_apply : F ((A - 1) / (2 * A) - x₁) ≤ F x₂ :=
    hF_mono ⟨le_rfl, by linarith only [hx₁0]⟩ ⟨hx₂_lo, hx₂_hi.le⟩ hx₂_lo
  linarith only [hF_at_left, hmono_apply, hF_le]

/-- **Sorted Bipartite Triangle Inequality** (`eq:analysis-main-alt-Bipartite`, `main.tex:1137`):
for any sorted triangle `(x₁ ≤ x₂ ≤ x₃)` from a complete bipartite instance with bipartition sides
`(b₁, b₂, b₃ : Bool)` (so edge `e_i` is present iff its two endpoints lie on opposite sides),
`w₁ t₁ + w₂ t₂ + w₃ t₃ ≥ 0`. -/
theorem lemma_bipartite_wr_geq_zero {α x₁ x₂ x₃ w₁ w₂ w₃ : ℝ} {σ₁ σ₂ σ₃ b₁ b₂ b₃ : Bool}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx₁0 : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂₃ : x₂ ≤ x₃) (hx₃1 : x₃ ≤ 1)
    (htri : x₃ ≤ x₁ + x₂)
    (hw₁ : IsBipartiteEdgeWeight α w₁ σ₁ (b₂ != b₃))
    (hw₂ : IsBipartiteEdgeWeight α w₂ σ₂ (b₁ != b₃))
    (hw₃ : IsBipartiteEdgeWeight α w₃ σ₃ (b₁ != b₂)) :
    let A := bipartiteApproxFactor α
    let y₁ := bipartiteThresholdFn α x₁
    let y₂ := bipartiteThresholdFn α x₂
    let y₃ := bipartiteThresholdFn α x₃
    0 ≤ w₁ * edgeSlack A σ₁ x₁ y₂ y₃ +
      w₂ * edgeSlack A σ₂ x₂ y₁ y₃ +
      w₃ * edgeSlack A σ₃ x₃ y₁ y₂ := by
  intro A y₁ y₂ y₃
  have hA5 : 5 ≤ A := five_le_bipartiteApproxFactor hα0 hα1
  have hA0 : 0 < A := by linarith
  have hw_nonneg : ∀ {w : ℝ} {σ p : Bool}, IsBipartiteEdgeWeight α w σ p → 0 ≤ w := by
    intro w σ p hw
    unfold IsBipartiteEdgeWeight at hw
    cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw
    · linarith
    · exact hα0.le.trans hw.1
  have hw₁0 : 0 ≤ w₁ := hw_nonneg hw₁
  have hw₂0 : 0 ≤ w₂ := hw_nonneg hw₂
  have hw₃0 : 0 ≤ w₃ := hw_nonneg hw₃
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
  -- Case 2: `1/A ≤ x₁`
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
    exact add_nonneg (add_nonneg (mul_nonneg hw₁0 ht₁) (mul_nonneg hw₂0 ht₂)) (mul_nonneg hw₃0 ht₃)
  push Not at hx₁_ge
  -- Case 3: `1/2 - 1/(2A) ≤ x₂` (`y₂ = y₃ = 1`, `t₁ = 0`, `t₂, t₃ ≥ 0`)
  by_cases hx₂_ge : 1 / 2 - 1 / (2 * A) ≤ x₂
  · have hy₂_eq : y₂ = 1 := expThresholdFn_eq_one_of_ge hx₂_ge
    have ht₁ : edgeSlack A σ₁ x₁ y₂ y₃ = 0 := by
      cases σ₁ <;> simp [hy₂_eq, hy₃_eq]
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
    rw [ht₁, mul_zero, zero_add]
    exact add_nonneg (mul_nonneg hw₂0 ht₂) (mul_nonneg hw₃0 ht₃)
  push Not at hx₂_ge
  -- Remaining regime: `x₁ < 1/A`, `x₂ < 1/2 - 1/(2A)`, `x₃ ≥ 1/2 - 1/(2A)`
  have hcut_eq : 1 / 2 - 1 / (2 * A) = (A - 1) / (2 * A) := by field_simp
  have hx₂_lo : (A - 1) / (2 * A) - x₁ ≤ x₂ := by linarith only [hx₃_lt, htri, hcut_eq]
  have hx₂_ge_invA : 1 / A ≤ x₂ := by
    have h1 : 1 / A ≤ (A - 1) / (2 * A) - 1 / A := by
      have hEq : (A - 1) / (2 * A) - 1 / A - 1 / A = (A - 5) / (2 * A) := by field_simp; ring
      have hnn : 0 ≤ (A - 5) / (2 * A) := div_nonneg (by linarith only [hA5]) (by positivity)
      linarith only [hEq, hnn]
    linarith only [h1, hx₁_ge, hx₂_lo]
  have hx₁_lt_cut : x₁ < 1 / 2 - 1 / (2 * A) := lt_of_le_of_lt hx₁₂ hx₂_ge
  have hy₁_eq : y₁ = 1 - Real.exp (-A * x₁) := expThresholdFn_of_lt hx₁_lt_cut
  have hy₂_eq : y₂ = 1 - Real.exp (-A * x₂) := expThresholdFn_of_lt hx₂_ge
  have ht₂_nonneg : 0 ≤ edgeSlack A σ₂ x₂ y₁ y₃ := by
    cases σ₂ with
    | true => exact claim_positive_pays hA0 hx₂_ge_invA hy₁_mem.2 hy₃_mem.2
    | false =>
      exact claim_negative_pays hA0 (hx₁₂.trans hx₂₃) (by linarith) (by linarith)
        hy₁₃ hy₃_mem.2 (fun _ ↦ hy₃_eq)
  have ht₃_nonneg : 0 ≤ edgeSlack A σ₃ x₃ y₁ y₂ := by
    cases σ₃ with
    | true => exact claim_positive_pays hA0 (hx₂_ge_invA.trans hx₂₃) hy₁_mem.2 hy₂_mem.2
    | false =>
      exact claim_negative_pays hA0 hx₁₂ htri hx₃1 hy₁₂ hy₂_mem.2
        (fun h ↦ absurd h (not_le.mpr hx₂_ge))
  -- Key exponential bound (`main.tex:1153`): `exp(A (x₂ - x₁)) ≥ 1 / α`
  have hAx₁_lt : A * x₁ < 1 := by
    have h := mul_lt_mul_of_pos_left hx₁_ge hA0
    rwa [mul_one_div_cancel hA0.ne'] at h
  have hexp_diff : 1 / α ≤ Real.exp (A * (x₂ - x₁)) := by
    have h1 : (A - 1) / (2 * A) - 2 * x₁ ≤ x₂ - x₁ := by linarith only [hx₂_lo]
    have h2 : A * ((A - 1) / (2 * A) - 2 * x₁) = Real.log (1 / α) + 2 * (1 - A * x₁) := by
      have ha : A * ((A - 1) / (2 * A) - 2 * x₁) = (A - 1) / 2 - 2 * A * x₁ := by field_simp
      rw [ha]
      simp only [A, bipartiteApproxFactor]
      ring
    have h3 : 1 / α ≤ Real.exp (A * ((A - 1) / (2 * A) - 2 * x₁)) := by
      rw [h2, Real.exp_add, Real.exp_log (one_div_pos.mpr hα0)]
      have hge1 : (1 : ℝ) ≤ Real.exp (2 * (1 - A * x₁)) :=
        Real.one_le_exp (by linarith only [hAx₁_lt])
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hge1 (one_div_pos.mpr hα0).le
    exact h3.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 hA0.le))
  -- If `e₁` is missing (`b₂ = b₃`), then `w₁ = 0` and we are done immediately
  by_cases h1_miss : (b₂ != b₃) = false
  · have hw₁0' : w₁ = 0 := by simpa [IsBipartiteEdgeWeight, h1_miss] using hw₁
    rw [hw₁0', zero_mul, zero_add]
    exact add_nonneg (mul_nonneg hw₂0 ht₂_nonneg) (mul_nonneg hw₃0 ht₃_nonneg)
  have h1_pres : (b₂ != b₃) = true := Bool.eq_true_of_not_eq_false h1_miss
  have hw₁_p : α ≤ w₁ ∧ (σ₁ = true → w₁ ≤ 1) := by simpa [IsBipartiteEdgeWeight, h1_pres] using hw₁
  -- Reduce `σ₁` to `true` with weight `min w₁ 1`
  have hw₁_red : min w₁ 1 * edgeSlack A true x₁ y₂ y₃ ≤ w₁ * edgeSlack A σ₁ x₁ y₂ y₃ := by
    cases σ₁ with
    | true => rw [min_eq_left (hw₁_p.2 rfl)]
    | false =>
      exact weight_mul_slack_pos_le_neg hA0 hα0.le hw₁_p.1 hx₁_lt_cut hx₂₃ (by linarith)
        (by linarith) hy₂₃ hy₃_mem.2 (fun _ ↦ hy₃_eq)
  by_cases ht₁_nonneg : 0 ≤ edgeSlack A true x₁ y₂ y₃
  · have h1 : 0 ≤ min w₁ 1 * edgeSlack A true x₁ y₂ y₃ :=
      mul_nonneg (le_min hw₁0 (by norm_num)) ht₁_nonneg
    have h2 : 0 ≤ w₂ * edgeSlack A σ₂ x₂ y₁ y₃ := mul_nonneg hw₂0 ht₂_nonneg
    have h3 : 0 ≤ w₃ * edgeSlack A σ₃ x₃ y₁ y₂ := mul_nonneg hw₃0 ht₃_nonneg
    linarith only [h1, h2, h3, hw₁_red]
  push Not at ht₁_nonneg
  have hw₁_one : edgeSlack A true x₁ y₂ y₃ ≤ min w₁ 1 * edgeSlack A true x₁ y₂ y₃ := by
    have h := mul_le_mul_of_nonpos_right (min_le_right w₁ 1) ht₁_nonneg.le
    linarith only [h]
  -- Since `b₂ != b₃`, `b₁` matches either `b₂` (so `e₃` is missing, `e₂` present)
  -- or `b₃` (so `e₂` is missing, `e₃` present)
  have hexp_pos : 0 < Real.exp (A * x₂) := Real.exp_pos _
  have ht₁_eq : Real.exp (A * x₂) * edgeSlack A true x₁ y₂ y₃ = -(1 - A * x₁) := by
    rw [edgeSlack_true, hy₂_eq, hy₃_eq, sub_sub_cancel]
    have hcancel : Real.exp (A * x₂) * Real.exp (-A * x₂) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (A * x₂) * (A * Real.exp (-A * x₂) * x₁ - Real.exp (-A * x₂))
        = (Real.exp (A * x₂) * Real.exp (-A * x₂)) * (A * x₁ - 1) := by ring
      _ = -(1 - A * x₁) := by rw [hcancel]; ring
  have hexp_ratio : Real.exp (A * x₂) * Real.exp (-A * x₁) = Real.exp (A * (x₂ - x₁)) := by
    rw [← Real.exp_add]; congr 1; ring
  cases hb : (b₁ != b₃) with
  | true =>
    -- Case `(+, +, ∘)`: `e₂` present (`w₂ ≥ α`), `e₃` missing (`w₃ = 0`) (`main.tex:1159-1165`)
    have hw₂_p : α ≤ w₂ ∧ (σ₂ = true → w₂ ≤ 1) := by simpa [IsBipartiteEdgeWeight, hb] using hw₂
    have ht₂_pos : 0 ≤ edgeSlack A true x₂ y₁ y₃ :=
      claim_positive_pays hA0 hx₂_ge_invA hy₁_mem.2 hy₃_mem.2
    have hw₂_red : α * edgeSlack A true x₂ y₁ y₃ ≤ w₂ * edgeSlack A σ₂ x₂ y₁ y₃ := by
      cases σ₂ with
      | true => exact mul_le_mul_of_nonneg_right hw₂_p.1 ht₂_pos
      | false =>
        have hcmp := claim_positive_is_enough hA0 hx₂_ge hy₁₃ hy₃_mem.2
        exact (mul_le_mul_of_nonneg_right hw₂_p.1 ht₂_pos).trans
          (mul_le_mul_of_nonneg_left hcmp hw₂0)
    have hmul_pos : 0 ≤ Real.exp (A * x₂) * (α * edgeSlack A true x₂ y₁ y₃ +
        edgeSlack A true x₁ y₂ y₃) := by
      have ht₂_eq : Real.exp (A * x₂) * edgeSlack A true x₂ y₁ y₃ =
          Real.exp (A * (x₂ - x₁)) * (A * x₂ - 1) := by
        rw [edgeSlack_true, hy₁_eq, hy₃_eq, sub_sub_cancel]
        calc Real.exp (A * x₂) * (A * Real.exp (-A * x₁) * x₂ - Real.exp (-A * x₁))
            = (Real.exp (A * x₂) * Real.exp (-A * x₁)) * (A * x₂ - 1) := by ring
          _ = Real.exp (A * (x₂ - x₁)) * (A * x₂ - 1) := by rw [hexp_ratio]
      rw [mul_add, ← mul_assoc, mul_comm (Real.exp (A * x₂)) α, mul_assoc, ht₂_eq, ht₁_eq]
      have hAx₂_lo : (A - 1) / 2 - A * x₁ ≤ A * x₂ := by
        have h := mul_le_mul_of_nonneg_left hx₂_lo hA0.le
        have hEq : A * ((A - 1) / (2 * A) - x₁) = (A - 1) / 2 - A * x₁ := by field_simp
        linarith only [h, hEq]
      have hAx₂_ge1 : 0 ≤ A * x₂ - 1 := by
        have h := mul_le_mul_of_nonneg_left hx₂_ge_invA hA0.le
        rw [mul_one_div_cancel hA0.ne'] at h
        linarith only [h]
      have hstep : A * x₂ - 1 ≤ α * (Real.exp (A * (x₂ - x₁)) * (A * x₂ - 1)) := by
        have hm := mul_le_mul_of_nonneg_left hexp_diff hα0.le
        have hc : α * (1 / α) = 1 := by field_simp
        have h1le : 1 ≤ α * Real.exp (A * (x₂ - x₁)) := by linarith only [hm, hc]
        have hm2 := mul_le_mul_of_nonneg_right h1le hAx₂_ge1
        linarith only [hm2]
      linarith only [hstep, hAx₂_lo, hA5]
    have hsum_pos : 0 ≤ α * edgeSlack A true x₂ y₁ y₃ + edgeSlack A true x₁ y₂ y₃ :=
      nonneg_of_mul_nonneg_right hmul_pos hexp_pos
    have h3 : 0 ≤ w₃ * edgeSlack A σ₃ x₃ y₁ y₂ := mul_nonneg hw₃0 ht₃_nonneg
    linarith only [hsum_pos, hw₁_red, hw₁_one, hw₂_red, h3]
  | false =>
    -- `b₁ = b₃`, so `b₁ != b₂` is true (`e₃` is present, `w₃ ≥ α`)
    have h3_pres : (b₁ != b₂) = true := by
      cases b₁ <;> cases b₂ <;> cases b₃ <;> simp_all
    have hw₃_p : α ≤ w₃ ∧ (σ₃ = true → w₃ ≤ 1) := by
      simpa [IsBipartiteEdgeWeight, h3_pres] using hw₃
    have hw₃_red : α * edgeSlack A σ₃ x₃ y₁ y₂ ≤ w₃ * edgeSlack A σ₃ x₃ y₁ y₂ :=
      mul_le_mul_of_nonneg_right hw₃_p.1 ht₃_nonneg
    have hmul_pos : 0 ≤ Real.exp (A * x₂) * (α * edgeSlack A σ₃ x₃ y₁ y₂ +
        edgeSlack A true x₁ y₂ y₃) := by
      rw [mul_add, ← mul_assoc, mul_comm (Real.exp (A * x₂)) α, mul_assoc, ht₁_eq]
      cases σ₃ with
      | true =>
        -- Case `(+, ∘, +)` (`main.tex:1167-1176`)
        have ht₃_eq : Real.exp (A * x₂) * edgeSlack A true x₃ y₁ y₂ =
            Real.exp (A * (x₂ - x₁)) * (A * x₃ - 1) + 1 := by
          rw [edgeSlack_true, hy₁_eq, hy₂_eq, sub_sub_cancel]
          have hcancel : Real.exp (A * x₂) * Real.exp (-A * x₂) = 1 := by
            rw [← Real.exp_add]; simp
          calc Real.exp (A * x₂) * (A * Real.exp (-A * x₁) * x₃ -
                ((1 - Real.exp (-A * x₂)) - (1 - Real.exp (-A * x₁))))
              = (Real.exp (A * x₂) * Real.exp (-A * x₁)) * (A * x₃ - 1) +
                  Real.exp (A * x₂) * Real.exp (-A * x₂) := by ring
            _ = Real.exp (A * (x₂ - x₁)) * (A * x₃ - 1) + 1 := by rw [hexp_ratio, hcancel]
        rw [ht₃_eq]
        have hAx₃_lo : (A - 1) / 2 ≤ A * x₃ := by
          have h := mul_le_mul_of_nonneg_left hx₃_lt hA0.le
          have hEq : A * (1 / 2 - 1 / (2 * A)) = (A - 1) / 2 := by field_simp
          linarith only [h, hEq]
        have hAx₃_ge1 : 0 ≤ A * x₃ - 1 := by linarith only [hAx₃_lo, hA5]
        have hstep : A * x₃ - 1 ≤ α * (Real.exp (A * (x₂ - x₁)) * (A * x₃ - 1)) := by
          have hm := mul_le_mul_of_nonneg_left hexp_diff hα0.le
          have hc : α * (1 / α) = 1 := by field_simp
          have hm2 := mul_le_mul_of_nonneg_right
            (by linarith only [hm, hc] : 1 ≤ α * Real.exp (A * (x₂ - x₁))) hAx₃_ge1
          linarith only [hm2]
        have hAx₁_nonneg : 0 ≤ A * x₁ := mul_nonneg hA0.le hx₁0
        linarith only [hstep, hAx₃_lo, hA5, hα0, hAx₁_nonneg]
      | false =>
        -- Case `(+, ∘, -)` (`main.tex:1178-1195`)
        have ht₃_eq : Real.exp (A * x₂) * edgeSlack A false x₃ y₁ y₂ =
            A * Real.exp (A * (x₂ - x₁)) * (1 - x₃) - 1 := by
          rw [edgeSlack_false, hy₁_eq, hy₂_eq, sub_sub_cancel, sub_sub_cancel]
          have hcancel : Real.exp (A * x₂) * Real.exp (-A * x₂) = 1 := by
            rw [← Real.exp_add]; simp
          calc Real.exp (A * x₂) * (A * Real.exp (-A * x₁) * (1 - x₃) - Real.exp (-A * x₂))
              = A * (Real.exp (A * x₂) * Real.exp (-A * x₁)) * (1 - x₃) -
                  Real.exp (A * x₂) * Real.exp (-A * x₂) := by ring
            _ = A * Real.exp (A * (x₂ - x₁)) * (1 - x₃) - 1 := by rw [hexp_ratio, hcancel]
        rw [ht₃_eq]
        have hx₂_hi' : x₂ < (A - 1) / (2 * A) := by linarith only [hx₂_ge, hcut_eq]
        have hkey := bipartite_case_pos_miss_neg (A := A) hα0 hα1 rfl hA5 hx₁0 hx₁_ge
          hx₂_lo hx₂_hi' htri
        linarith only [hkey]
    have hsum_pos : 0 ≤ α * edgeSlack A σ₃ x₃ y₁ y₂ + edgeSlack A true x₁ y₂ y₃ :=
      nonneg_of_mul_nonneg_right hmul_pos hexp_pos
    have h2 : 0 ≤ w₂ * edgeSlack A σ₂ x₂ y₁ y₃ := mul_nonneg hw₂0 ht₂_nonneg
    linarith only [hsum_pos, hw₁_red, hw₁_one, hw₃_red, h2]

/-- Triple-based charging inequality (`eq:analysis-main-Bipartite`, `main.tex:1133`) for any
complete bipartite asymmetric instance `G.IsAsymmetricBipartite α w`. -/
theorem triangleALG_le_bipartiteApproxFactor_mul_triangleLP {L R : Type*}
    (G : CCInstance (L ⊕ R)) {α w : ℝ} (hG : G.IsAsymmetricBipartite α w)
    {x : L ⊕ R → L ⊕ R → ℝ} (hx : IsFeasibleLP x) (u v w₀ : L ⊕ R) :
    triangleALG G (bipartiteThresholdFn α) x u v w₀ ≤
      bipartiteApproxFactor α * triangleLP G (bipartiteThresholdFn α) x u v w₀ := by
  classical
  let G₁ := G.scale w⁻¹ (inv_nonneg.mpr hG.scale_pos.le)
  have hG₁ : G₁.IsAsymmetricBipartite α 1 := hG.scale_inv
  have hmain : triangleALG G₁ (bipartiteThresholdFn α) x u v w₀ ≤
      bipartiteApproxFactor α * triangleLP G₁ (bipartiteThresholdFn α) x u v w₀ := by
    apply triangleALG_le_of_sorted G₁ hx
    intro u₁ u₂ u₃ h12 h23
    have hf_mono : MonotoneOn (bipartiteThresholdFn α) (Set.Icc (0 : ℝ) 1) :=
      (bipartiteThresholdFn_mono hG.alpha_pos hG.alpha_le_one).mono (fun _ h ↦ h.1)
    have hdiff := sorted_triangle_slack_identity G₁ hf_mono hx (bipartiteApproxFactor α) h12 h23
    dsimp only at hdiff
    have hwb : ∀ a b : L ⊕ R,
        IsBipartiteEdgeWeight α (G₁.weight a b) (if a = b then true else G₁.sign a b)
          (a.isLeft != b.isLeft) := by
      intro a b
      cases a with
      | inl al =>
        cases b with
        | inl bl =>
          simp only [Sum.isLeft_inl, bne_self_eq_false, IsBipartiteEdgeWeight, Bool.false_eq_true,
            ↓reduceIte]
          exact hG₁.same_left_zero al bl
        | inr br =>
          have hne : (Sum.inl al : L ⊕ R) ≠ Sum.inr br := Sum.inl_ne_inr
          simp only [Sum.isLeft_inl, Sum.isLeft_inr, bne_iff_ne, ne_eq, Bool.true_eq_false,
            not_false_eq_true, IsBipartiteEdgeWeight, ↓reduceIte, hne]
          constructor
          · cases hs : G₁.sign (.inl al) (.inr br) with
            | true => simpa using hG₁.cross_pos_ge al br hs
            | false => simpa using hG₁.cross_neg_ge al br hs
          · intro hs
            exact hG₁.cross_pos_le al br hs
      | inr ar =>
        cases b with
        | inl bl =>
          have hne : (Sum.inr ar : L ⊕ R) ≠ Sum.inl bl := Sum.inr_ne_inl
          simp only [Sum.isLeft_inr, Sum.isLeft_inl, bne_iff_ne, ne_eq, Bool.false_eq_true,
            not_false_eq_true, IsBipartiteEdgeWeight, ↓reduceIte, hne]
          rw [G₁.weight_symm, G₁.sign_symm]
          constructor
          · cases hs : G₁.sign (.inl bl) (.inr ar) with
            | true => simpa using hG₁.cross_pos_ge bl ar hs
            | false => simpa using hG₁.cross_neg_ge bl ar hs
          · intro hs
            exact hG₁.cross_pos_le bl ar hs
        | inr br =>
          simp only [Sum.isLeft_inr, bne_self_eq_false, IsBipartiteEdgeWeight, Bool.false_eq_true,
            ↓reduceIte]
          exact hG₁.same_right_zero ar br
    have hge := lemma_bipartite_wr_geq_zero hG.alpha_pos hG.alpha_le_one
      (hx.nonneg u₂ u₃) h12 h23 (hx.le_one u₁ u₂)
      (by calc x u₁ u₂ ≤ x u₁ u₃ + x u₃ u₂ := hx.triangle u₁ u₃ u₂
            _ = x u₂ u₃ + x u₁ u₃ := by rw [hx.symm u₃ u₂, add_comm])
      (hwb u₂ u₃) (hwb u₁ u₃) (hwb u₁ u₂)
    linarith only [hdiff, hge]
  rw [triangleALG_scale, triangleLP_scale] at hmain
  have hmul := mul_le_mul_of_nonneg_left hmain hG.scale_pos.le
  have hw : w ≠ 0 := hG.scale_pos.ne'
  have h1 : w * (w⁻¹ * triangleALG G (bipartiteThresholdFn α) x u v w₀) =
      triangleALG G (bipartiteThresholdFn α) x u v w₀ := by field_simp
  have h2 : w * (bipartiteApproxFactor α * (w⁻¹ * triangleLP G (bipartiteThresholdFn α) x u v w₀)) =
      bipartiteApproxFactor α * triangleLP G (bipartiteThresholdFn α) x u v w₀ := by field_simp
  linarith only [hmul, h1, h2]

/-- **Theorem `thm:mainBipartite`** (`main.tex:256-259`): for every complete bipartite Correlation
Clustering instance with Asymmetric Classification Errors (`α ∈ (0, 1]`, `w > 0`) and every
feasible LP solution `x`, Algorithm 1 with `bipartiteThresholdFn α` produces a random clustering
(in at most `|L| + |R|` iterations) whose expected MinDisagree cost is at most
`(5 + 2 log (1 / α)) * LP(G, x)`. -/
theorem theorem_main_bipartite {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (G : CCInstance (L ⊕ R)) {α w : ℝ} (hG : G.IsAsymmetricBipartite α w)
    {x : L ⊕ R → L ⊕ R → ℝ} (hx : IsFeasibleLP x) :
    expectedAlgCost G (bipartiteThresholdFn α) x ≤
      (5 + 2 * Real.log (1 / α)) * G.lpCost x :=
  theorem_L4 G (bipartiteThresholdFn_zero hG.alpha_pos hG.alpha_le_one)
    (fun _ ht ↦ bipartiteThresholdFn_mem_Icc hG.alpha_pos hG.alpha_le_one ht.1) hx
    (triangleALG_le_bipartiteApproxFactor_mul_triangleLP G hG hx)

/-- **Theorem `thm:mainBipartite` (optimal LP and `OPT` comparison)** (`main.tex:256-259`): using
an optimal LP solution `x₀` for `G`, Algorithm 1 achieves expected cost at most
`(5 + 2 log (1 / α)) * LP*(G) ≤ (5 + 2 log (1 / α)) * OPT(G)`, which also upper-bounds the
bipartite LP integrality gap by `5 + 2 log (1 / α)`. -/
theorem theorem_main_bipartite_opt {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (G : CCInstance (L ⊕ R)) {α w : ℝ} (hG : G.IsAsymmetricBipartite α w) :
    ∃ x : L ⊕ R → L ⊕ R → ℝ, IsFeasibleLP x ∧
      expectedAlgCost G (bipartiteThresholdFn α) x ≤ (5 + 2 * Real.log (1 / α)) * G.lpOpt ∧
      expectedAlgCost G (bipartiteThresholdFn α) x ≤ (5 + 2 * Real.log (1 / α)) * G.optCost ∧
      G.optCost ≤ (5 + 2 * Real.log (1 / α)) * G.lpOpt := by
  obtain ⟨x₀, hx₀, hval, _⟩ := G.exists_optimal_lp
  have h1 := theorem_main_bipartite G hG hx₀
  rw [hval] at h1
  have hA5 : 5 ≤ bipartiteApproxFactor α :=
    five_le_bipartiteApproxFactor hG.alpha_pos hG.alpha_le_one
  have hA0 : 0 ≤ 5 + 2 * Real.log (1 / α) := by unfold bipartiteApproxFactor at hA5; linarith
  refine ⟨x₀, hx₀, h1, h1.trans (mul_le_mul_of_nonneg_left G.lpOpt_le_optCost hA0),
    (optCost_le_expectedAlgCost G (bipartiteThresholdFn α) x₀).trans h1⟩

end Papers.arxiv_2108_05696
