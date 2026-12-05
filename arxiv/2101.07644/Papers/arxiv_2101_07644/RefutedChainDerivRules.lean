module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dagnachew Jenber, Mollalign Haile, "Type of
   Leibniz Rule on Riemann-Liouville Variable-Order Fractional Integral and Derivative
   Operator", arXiv:2101.07644 (v1), https://arxiv.org/abs/2101.07644. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07644.Definitions

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Formal Refutations of Claimed Chain Rules and RL-Derivative Product Rule

Constructs `0`-`sorry`, standard-Lean-axioms counterexamples refuting the claimed variable-order
chain rules (Theorem 3 / `\label{4.15}` and Corollaries 5–7 / `\label{c1.0}`–`\label{c1.2}`)
and the variable-order Riemann–Liouville derivative product rule (Theorem 6 / `\label{4.28}`,
equation `\label{4.29}`, both as literally stated and with its third-term copy-paste typo
repaired).

## Main declarations

- `Papers.«arxiv-2101.07644».theorem3_chainRuleI_false`: refutation of Theorem 3 (`\label{4.15}`,
  eq. `\label{4.12}`, Chain Rule Type-I).
- `Papers.«arxiv-2101.07644».corollary5_chainRuleII_false`: refutation of Corollary 5
  (`\label{c1.0}`, eq. `\label{4.17}`, Chain Rule Type-II).
- `Papers.«arxiv-2101.07644».corollary6_chainRuleIII_false`: refutation of Corollary 6
  (`\label{c1.1}`, eq. `\label{4.17}`, Chain Rule Type-III).
- `Papers.«arxiv-2101.07644».corollary7_chainRuleIV_false`: refutation of Corollary 7
  (`\label{c1.2}`, eq. `\label{4.18}`, Chain Rule Type-IV).
- `Papers.«arxiv-2101.07644».theorem6_rlDerivProductRule_false`,
  `Papers.«arxiv-2101.07644».theorem6_rlDerivProductRule_corrected_false`: refutations of Theorem 6
  (`\label{4.28}`, eq. `\label{4.29}`) in both its literal and typo-corrected forms.

## Source correspondence

* `main.tex` (`arXiv:2101.07644v1`):
  - Theorem 3 (`\label{4.15}`, eq. `\label{4.12}`, `main.tex:546-656`):
    `Papers.«arxiv-2101.07644».theorem3_chainRuleI_false`.
  - Corollary 5 (`\label{c1.0}`, eq. `\label{4.17}`, `main.tex:660-672`):
    `Papers.«arxiv-2101.07644».corollary5_chainRuleII_false`.
  - Corollary 6 (`\label{c1.1}`, eq. `\label{4.17}`, `main.tex:674-686`):
    `Papers.«arxiv-2101.07644».corollary6_chainRuleIII_false`.
  - Corollary 7 (`\label{c1.2}`, eq. `\label{4.18}`, `main.tex:688-700`):
    `Papers.«arxiv-2101.07644».corollary7_chainRuleIV_false`.
  - Theorem 6 (`\label{4.28}`, eq. `\label{4.29}`, `main.tex:847-893`):
    `Papers.«arxiv-2101.07644».theorem6_rlDerivProductRule_false`,
    `Papers.«arxiv-2101.07644».theorem6_rlDerivProductRule_corrected_false`.

## Formalization notes

All five claims refuted here are mathematically false even on smooth monotone functions and
constant orders (`\alpha = 1` for the chain rules; `\alpha = 1/2` for Theorem 6); see
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2101_07644

private lemma rlOne_integrable_of_cont {a t : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    VariableOrderRLIntegrable (fun _ _ ↦ (1 : ℝ)) a f t :=
  ContinuousOn.variableOrderRLIntegrable hf.continuousOn continuousOn_const fun _ _ ↦ zero_lt_one

private lemma rlHalf_integrable_of_cont {a t : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    VariableOrderRLIntegrable (fun _ _ ↦ (1 / 2 : ℝ)) a f t :=
  ContinuousOn.variableOrderRLIntegrable hf.continuousOn continuousOn_const fun _ _ ↦ by norm_num

private lemma contDiff_const_one : ContDiff ℝ ⊤ (Function.uncurry fun _ _ : ℝ ↦ (1 : ℝ)) := by
  change ContDiff ℝ ⊤ fun _ : ℝ × ℝ ↦ (1 : ℝ)
  exact contDiff_const

private lemma contDiff_const_half :
    ContDiff ℝ ⊤ (Function.uncurry fun _ _ : ℝ ↦ (1 / 2 : ℝ)) := by
  change ContDiff ℝ ⊤ fun _ : ℝ × ℝ ↦ (1 / 2 : ℝ)
  exact contDiff_const

private lemma sq_add_id_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ x ^ 2 + x) (Icc 0 2) := by
  intro x hx y hy hxy
  nlinarith [hx.1, hy.1]

private lemma sq_add_id_deriv_pos :
    ∀ x ∈ Icc (0 : ℝ) 2, 0 < deriv (fun y : ℝ ↦ y ^ 2 + y) x := by
  intro x hx
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 + y) (2 * x + 1) x := by
    simpa using (hasDerivAt_pow 2 x).fun_add (hasDerivAt_id' x)
  rw [hd.deriv]
  linarith [hx.1]

private lemma differentiableAt_const_mul_rpow_one (c p : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ c * t ^ p) 1 := by
  have hr : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * (1 : ℝ) ^ (p - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  exact (hr.const_mul c).differentiableAt

/-! ### 1. Theorem 3 (`\label{4.15}`) and Corollaries 5–7 (`\label{c1.0}`–`\label{c1.2}`) -/

/-- Formal refutation of Corollary 6 (`\label{c1.1}`, eq. `\label{4.17}`, Chain Rule Type-III),
retaining $C^\infty$ orders and functions, strict monotonicity with strictly positive derivative on
$[a, b]$, $f(a) = a < f(t)$, integrability, and nonvanishing unit integrals. Counterexample:
$a = 0$, $b = 2$, $t = 1$, $\alpha \equiv 1$, $f(x) = x^2 + x$, $g(u) = u$, yielding
$5/6 \ne 1$. -/
theorem corollary6_chainRuleIII_false :
    ¬ ∀ (a b : ℝ) (_ : a < b)
      (α : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (t : ℝ) (_ : t ∈ Ioo a b)
      (f g : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ContDiff ℝ ⊤ g)
      (_ : StrictMonoOn f (Icc a b)) (_ : ∀ x ∈ Icc a b, 0 < deriv f x)
      (_ : f a = a) (_ : a < f t)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable α a (g ∘ f) t)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) (f t))
      (_ : VariableOrderRLIntegrable α a g (f t))
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0)
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) (f t) ≠ 0),
      variableOrderRLIntegral α a (g ∘ f) t =
        variableOrderRLIntegral α a g (f t) *
          (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t /
            variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) (f t)) := by
  intro H
  let f : ℝ → ℝ := fun x ↦ x ^ 2 + x
  have hf_sm : ContDiff ℝ ⊤ f := by dsimp [f]; fun_prop
  have heq := H 0 2 (by norm_num) (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one) contDiff_const_one
    1 ⟨by norm_num, by norm_num⟩ f id hf_sm contDiff_id sq_add_id_strictMonoOn
    sq_add_id_deriv_pos (by norm_num [f]) (by norm_num [f])
    (rlOne_integrable_of_cont continuous_const)
    (rlOne_integrable_of_cont (continuous_id.comp hf_sm.continuous))
    (rlOne_integrable_of_cont continuous_const)
    (rlOne_integrable_of_cont continuous_id)
    (by rw [rlOne_const_one]; norm_num)
    (by
      have hf1 : f 1 = 2 := by norm_num [f]
      rw [hf1, rlOne_const_one_at_two]; norm_num)
  have hf1 : f 1 = 2 := by norm_num [f]
  have hcomp : (id ∘ f) = fun x ↦ x ^ 2 + x := rfl
  rw [hcomp, hf1, rlOne_sq_add_id, rlOne_id_at_two, rlOne_const_one, rlOne_const_one_at_two]
    at heq
  norm_num at heq

/-- Formal refutation of Corollary 5 (`\label{c1.0}`, eq. `\label{4.17}`, Chain Rule Type-II).
Immediate by specializing $c = a$ to refute `corollary6_chainRuleIII_false`. -/
theorem corollary5_chainRuleII_false :
    ¬ ∀ (a b c : ℝ) (_ : a < b)
      (α : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (t : ℝ) (_ : t ∈ Ioo a b)
      (f g : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ContDiff ℝ ⊤ g)
      (_ : StrictMonoOn f (Icc a b)) (_ : ∀ x ∈ Icc a b, 0 < deriv f x)
      (_ : f a = c) (_ : c < f t)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable α a (g ∘ f) t)
      (_ : VariableOrderRLIntegrable α c (fun _ ↦ (1 : ℝ)) (f t))
      (_ : VariableOrderRLIntegrable α c g (f t))
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0)
      (_ : variableOrderRLIntegral α c (fun _ ↦ (1 : ℝ)) (f t) ≠ 0),
      variableOrderRLIntegral α a (g ∘ f) t =
        variableOrderRLIntegral α c g (f t) *
          (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t /
            variableOrderRLIntegral α c (fun _ ↦ (1 : ℝ)) (f t)) := by
  intro H
  exact corollary6_chainRuleIII_false fun a b hab α hα hα_sm t ht f g hf hg hm hd hfa hft
    h1 hgf h1f hgf_int hI1 hIf ↦
    H a b a hab α hα hα_sm t ht f g hf hg hm hd hfa hft h1 hgf h1f hgf_int hI1 hIf

/-- Formal refutation of Theorem 3 (`\label{4.15}`, eq. `\label{4.12}`, Chain Rule Type-I),
retaining $C^\infty$ orders and functions, strict monotonicity with strictly positive derivative on
$[a, b]$, $f(a) = c < f(t)$, integrability, and nonvanishing unit integrals. Counterexample:
$a = c = 0$, $b = 2$, $t = 1$, $\alpha \equiv \beta \equiv 1$, $f(x) = x^2 + x$, $g(u) = u$,
yielding $5/6 \ne 1$. -/
theorem theorem3_chainRuleI_false :
    ¬ ∀ (a b c : ℝ) (_ : a < b)
      (α β : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y) (_ : ∀ x y, 0 < β x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (_ : ContDiff ℝ ⊤ (Function.uncurry β))
      (t : ℝ) (_ : t ∈ Ioo a b)
      (f g : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ContDiff ℝ ⊤ g)
      (_ : StrictMonoOn f (Icc a b)) (_ : ∀ x ∈ Icc a b, 0 < deriv f x)
      (_ : f a = c) (_ : c < f t)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable α a (g ∘ f) t)
      (_ : VariableOrderRLIntegrable β c (fun _ ↦ (1 : ℝ)) (f t))
      (_ : VariableOrderRLIntegrable β c g (f t))
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0)
      (_ : variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) (f t) ≠ 0),
      variableOrderRLIntegral α a (g ∘ f) t =
        variableOrderRLIntegral β c g (f t) *
          (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t /
            variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) (f t)) := by
  intro H
  exact corollary5_chainRuleII_false fun a b c hab α hα hα_sm t ht f g hf hg hm hd hfa hft
    h1 hgf h1f hgf_int hI1 hIf ↦
    H a b c hab α α hα hα hα_sm hα_sm t ht f g hf hg hm hd hfa hft h1 hgf h1f hgf_int hI1 hIf

/-- Formal refutation of Corollary 7 (`\label{c1.2}`, eq. `\label{4.18}`, Chain Rule Type-IV).
Counterexample: $a = 0$, $b = 2$, $t = 1$, $\alpha \equiv 1$, $f(x) = x^2 + x$, yielding
$28/15 \ne 7/3$. -/
theorem corollary7_chainRuleIV_false :
    ¬ ∀ (a b : ℝ) (_ : a < b)
      (α : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (t : ℝ) (_ : t ∈ Ioo a b)
      (f : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f)
      (_ : StrictMonoOn f (Icc a b)) (_ : ∀ x ∈ Icc a b, 0 < deriv f x)
      (_ : f a = a) (_ : a < f t)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable α a (f ∘ f) t)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) (f t))
      (_ : VariableOrderRLIntegrable α a f (f t))
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0)
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) (f t) ≠ 0),
      variableOrderRLIntegral α a (f ∘ f) t =
        variableOrderRLIntegral α a f (f t) *
          (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t /
            variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) (f t)) := by
  intro H
  let f : ℝ → ℝ := fun x ↦ x ^ 2 + x
  have hf_sm : ContDiff ℝ ⊤ f := by dsimp [f]; fun_prop
  have heq := H 0 2 (by norm_num) (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one) contDiff_const_one
    1 ⟨by norm_num, by norm_num⟩ f hf_sm sq_add_id_strictMonoOn sq_add_id_deriv_pos
    (by norm_num [f]) (by norm_num [f])
    (rlOne_integrable_of_cont continuous_const)
    (rlOne_integrable_of_cont (hf_sm.continuous.comp hf_sm.continuous))
    (rlOne_integrable_of_cont continuous_const)
    (rlOne_integrable_of_cont hf_sm.continuous)
    (by rw [rlOne_const_one]; norm_num)
    (by
      have hf1 : f 1 = 2 := by norm_num [f]
      rw [hf1, rlOne_const_one_at_two]; norm_num)
  have hf1 : f 1 = 2 := by norm_num [f]
  have hcomp : (f ∘ f) = fun x ↦ (x ^ 2 + x) ^ 2 + (x ^ 2 + x) := rfl
  rw [hcomp, hf1, rlOne_comp_sq_add_id, rlOne_sq_add_id_at_two, rlOne_const_one,
    rlOne_const_one_at_two] at heq
  norm_num at heq

/-! ### 2. Theorem 6 (`\label{4.28}`, eq. `\label{4.29}`): Refuted RL-Derivative Product Rule -/

private lemma theorem6_diag_witness_false :
    ¬ ∀ (a b : ℝ) (_ : a < b)
      (α : ℝ → ℝ → ℝ)
      (_ : ∀ x y, α x y ∈ Ioo 0 1)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (t : ℝ) (_ : t ∈ Ioo a b)
      (f : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f)
      (_ : VariableOrderRLIntegrable (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable (fun u s ↦ 1 - α u s) a f t)
      (_ : VariableOrderRLIntegrable (fun u s ↦ 1 - α u s) a (fun x ↦ f x * f x) t)
      (_ : DifferentiableAt ℝ
        (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ))) t)
      (_ : DifferentiableAt ℝ (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a f) t)
      (_ : DifferentiableAt ℝ
        (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun x ↦ f x * f x)) t)
      (_ : variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t ≠ 0),
      variableOrderRLDeriv α a (fun x ↦ f x * f x) t =
        -(variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t) ^ (-2 : ℤ) *
            variableOrderRLIntegral (fun u s ↦ 1 - α u s) a f t *
            variableOrderRLIntegral (fun u s ↦ 1 - α u s) a f t *
            variableOrderRLDeriv α a (fun _ ↦ (1 : ℝ)) t +
          (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
            variableOrderRLIntegral (fun u s ↦ 1 - α u s) a f t *
            variableOrderRLDeriv α a f t +
          (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
            variableOrderRLIntegral (fun u s ↦ 1 - α u s) a f t *
            variableOrderRLDeriv α a f t := by
  intro H
  have h1α : (fun _ _ : ℝ ↦ 1 - (1 / 2 : ℝ)) = fun _ _ ↦ (1 / 2 : ℝ) := by ext; norm_num
  have hdiff_1 : DifferentiableAt ℝ
      (variableOrderRLIntegral (fun u s ↦ 1 - (1 / 2 : ℝ)) 0 (fun _ ↦ (1 : ℝ))) 1 := by
    refine (differentiableAt_const_mul_rpow_one (2 / Real.Gamma (1 / 2))
      (1 / 2)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [h1α]
    exact rlHalf_const_one_eq (mem_Ioi.mp ht)
  have hdiff_id : DifferentiableAt ℝ
      (variableOrderRLIntegral (fun u s ↦ 1 - (1 / 2 : ℝ)) 0 id) 1 := by
    refine (differentiableAt_const_mul_rpow_one (4 / (3 * Real.Gamma (1 / 2)))
      (3 / 2)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [h1α]
    exact rlHalf_id_eq (mem_Ioi.mp ht)
  have hdiff_sq : DifferentiableAt ℝ
      (variableOrderRLIntegral (fun u s ↦ 1 - (1 / 2 : ℝ)) 0 (fun x ↦ id x * id x)) 1 := by
    refine (differentiableAt_const_mul_rpow_one (16 / (15 * Real.Gamma (1 / 2)))
      (5 / 2)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    have hsq : (fun x : ℝ ↦ id x * id x) = fun x ↦ x ^ 2 := by ext x; simp [sq]
    rw [h1α, hsq]
    exact rlHalf_sq_eq (mem_Ioi.mp ht)
  have hG_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hG_ne : Real.Gamma (1 / 2) ≠ 0 := hG_pos.ne'
  have hI1_ne : variableOrderRLIntegral (fun u s ↦ 1 - (1 / 2 : ℝ)) 0 (fun _ ↦ (1 : ℝ)) 1 ≠
      0 := by
    rw [h1α, rlHalf_const_one_eq one_pos]
    positivity
  have heq := H 0 2 (by norm_num) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
    contDiff_const_half 1 ⟨by norm_num, by norm_num⟩ id contDiff_id
    (by rw [h1α]; exact rlHalf_integrable_of_cont continuous_const)
    (by rw [h1α]; exact rlHalf_integrable_of_cont continuous_id)
    (by rw [h1α]; exact rlHalf_integrable_of_cont (continuous_id.mul continuous_id))
    hdiff_1 hdiff_id hdiff_sq hI1_ne
  have hsq : (fun x : ℝ ↦ id x * id x) = fun x ↦ x ^ 2 := by ext x; simp [sq]
  rw [hsq, h1α, rlHalfDeriv_sq_at_one, rlHalf_const_one_eq one_pos, rlHalf_id_eq one_pos,
    rlHalfDeriv_const_one_at_one, rlHalfDeriv_id_at_one] at heq
  simp only [Real.one_rpow, mul_one] at heq
  have hmul : 8 / (3 * Real.Gamma (1 / 2)) * (9 * Real.Gamma (1 / 2)) =
      (-(2 / Real.Gamma (1 / 2)) ^ (-2 : ℤ) * (4 / (3 * Real.Gamma (1 / 2))) *
          (4 / (3 * Real.Gamma (1 / 2))) * (1 / Real.Gamma (1 / 2)) +
        (2 / Real.Gamma (1 / 2))⁻¹ * (4 / (3 * Real.Gamma (1 / 2))) * (2 / Real.Gamma (1 / 2)) +
        (2 / Real.Gamma (1 / 2))⁻¹ * (4 / (3 * Real.Gamma (1 / 2))) *
          (2 / Real.Gamma (1 / 2))) * (9 * Real.Gamma (1 / 2)) :=
    congrArg (· * (9 * Real.Gamma (1 / 2))) heq
  field_simp [hG_ne] at hmul
  norm_num at hmul

/-- Formal refutation of Theorem 6 (`\label{4.28}`, eq. `\label{4.29}`) as literally stated in
`main.tex:853-860` (even retaining all regularity, $(0, 1)$-order, differentiability, and
nonvanishing hypotheses). Counterexample: $a = 0$, $b = 2$, $t = 1$, $\alpha \equiv 1/2$,
$f(x) = g(x) = x$, yielding $8 / (3\Gamma(1/2)) \ne 20 / (9\Gamma(1/2))$. -/
theorem theorem6_rlDerivProductRule_false :
    ¬ ∀ (a b : ℝ) (_ : a < b)
      (α : ℝ → ℝ → ℝ)
      (_ : ∀ x y, α x y ∈ Ioo 0 1)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (t : ℝ) (_ : t ∈ Ioo a b)
      (f g : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ContDiff ℝ ⊤ g)
      (_ : VariableOrderRLIntegrable (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable (fun u s ↦ 1 - α u s) a f t)
      (_ : VariableOrderRLIntegrable (fun u s ↦ 1 - α u s) a g t)
      (_ : VariableOrderRLIntegrable (fun u s ↦ 1 - α u s) a (fun x ↦ f x * g x) t)
      (_ : DifferentiableAt ℝ
        (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ))) t)
      (_ : DifferentiableAt ℝ (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a f) t)
      (_ : DifferentiableAt ℝ (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a g) t)
      (_ : DifferentiableAt ℝ
        (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun x ↦ f x * g x)) t)
      (_ : variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t ≠ 0),
      variableOrderRLDeriv α a (fun x ↦ f x * g x) t =
        -(variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t) ^ (-2 : ℤ) *
            variableOrderRLIntegral (fun u s ↦ 1 - α u s) a g t *
            variableOrderRLIntegral (fun u s ↦ 1 - α u s) a f t *
            variableOrderRLDeriv α a (fun _ ↦ (1 : ℝ)) t +
          (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
            variableOrderRLIntegral (fun u s ↦ 1 - α u s) a g t *
            variableOrderRLDeriv α a f t +
          (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
            variableOrderRLIntegral (fun u s ↦ 1 - α u s) a g t *
            variableOrderRLDeriv α a f t := by
  intro H
  exact theorem6_diag_witness_false fun a b hab α hα hα_sm t ht f hf h1 hf_int hff hd1 hdf hdff
    hI1 ↦ H a b hab α hα hα_sm t ht f f hf hf h1 hf_int hf_int hff hd1 hdf hdf hdff hI1

/-- Formal refutation of Theorem 6 (`\label{4.28}`, eq. `\label{4.29}`) even after correcting the
copy-paste typo in the third term (`main.tex:858-860`), replacing the duplicated
${}_a^{RL} I_t^{1-\alpha} g(t)\,{}_a^{RL} D_t^\alpha f(t)$ by
${}_a^{RL} I_t^{1-\alpha} f(t)\,{}_a^{RL} D_t^\alpha g(t)$ (matching `main.tex:884`).
Counterexample: $a = 0$, $b = 2$, $t = 1$, $\alpha \equiv 1/2$, $f(x) = g(x) = x$, yielding
$8 / (3\Gamma(1/2)) \ne 20 / (9\Gamma(1/2))$. -/
theorem theorem6_rlDerivProductRule_corrected_false :
    ¬ ∀ (a b : ℝ) (_ : a < b)
      (α : ℝ → ℝ → ℝ)
      (_ : ∀ x y, α x y ∈ Ioo 0 1)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (t : ℝ) (_ : t ∈ Ioo a b)
      (f g : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ContDiff ℝ ⊤ g)
      (_ : VariableOrderRLIntegrable (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable (fun u s ↦ 1 - α u s) a f t)
      (_ : VariableOrderRLIntegrable (fun u s ↦ 1 - α u s) a g t)
      (_ : VariableOrderRLIntegrable (fun u s ↦ 1 - α u s) a (fun x ↦ f x * g x) t)
      (_ : DifferentiableAt ℝ
        (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ))) t)
      (_ : DifferentiableAt ℝ (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a f) t)
      (_ : DifferentiableAt ℝ (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a g) t)
      (_ : DifferentiableAt ℝ
        (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun x ↦ f x * g x)) t)
      (_ : variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t ≠ 0),
      variableOrderRLDeriv α a (fun x ↦ f x * g x) t =
        -(variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t) ^ (-2 : ℤ) *
            variableOrderRLIntegral (fun u s ↦ 1 - α u s) a g t *
            variableOrderRLIntegral (fun u s ↦ 1 - α u s) a f t *
            variableOrderRLDeriv α a (fun _ ↦ (1 : ℝ)) t +
          (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
            variableOrderRLIntegral (fun u s ↦ 1 - α u s) a g t *
            variableOrderRLDeriv α a f t +
          (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
            variableOrderRLIntegral (fun u s ↦ 1 - α u s) a f t *
            variableOrderRLDeriv α a g t := by
  intro H
  exact theorem6_diag_witness_false fun a b hab α hα hα_sm t ht f hf h1 hf_int hff hd1 hdf hdff
    hI1 ↦ H a b hab α hα hα_sm t ht f f hf hf h1 hf_int hf_int hff hd1 hdf hdf hdff hI1

end Papers.arxiv_2101_07644
