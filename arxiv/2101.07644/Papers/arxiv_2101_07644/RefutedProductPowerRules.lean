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

/-!
# Formal Refutations of Claimed Product, Quotient, Power, and Two-Variable Integral Rules

Constructs `0`-`sorry`, standard-Lean-axioms counterexamples refuting the claimed variable-order
fractional integral product, quotient, power, and two-variable product rules in Section 3
(`\label{S:4}`) of Jenber and Haile (`arXiv:2101.07644v1`). All standing hypotheses—including
$C^\infty$ regularity of orders and integrands, strict interior evaluation points, integrability,
and nonvanishing unit integrals—are retained intact.

## Main declarations

- `Papers.«arxiv-2101.07644».corollary1_productRuleI_false`: refutation of Corollary 1
  (`\label{c2}`, eq. `\label{4.8}`).
- `Papers.«arxiv-2101.07644».corollary2_productRuleII_false`: refutation of Corollary 2
  (`\label{c3}`, eq. `\label{4.9}`).
- `Papers.«arxiv-2101.07644».corollary3_productRuleIII_false`: refutation of Corollary 3
  (`\label{c4}`, eq. `\label{4.10}`).
- `Papers.«arxiv-2101.07644».corollary4_productRuleIV_false`: refutation of Corollary 4
  (`\label{c5}`, eq. `\label{4.11}`).
- `Papers.«arxiv-2101.07644».remark1_quotientRuleI_false`,
  `Papers.«arxiv-2101.07644».remark1_quotientRuleII_false`,
  `Papers.«arxiv-2101.07644».remark1_quotientRuleIII_false`,
  `Papers.«arxiv-2101.07644».remark1_quotientRuleIV_false`: refutations of Remark 1's four
  quotient specializations $g = 1 / h$ (`main.tex:497-499`).
- `Papers.«arxiv-2101.07644».theorem2_powerRule_false`,
  `Papers.«arxiv-2101.07644».theorem2_powerRule_holds_of_le_one`: refutation of Theorem 2
  (`\label{i}`, eq. `\label{i.0}`) for general $n \in \mathbb{N}$ (at $n = 3$) and boundary
  verification for $n \le 1$.
- `Papers.«arxiv-2101.07644».corollary9_false`: refutation of Corollary 9 (`\label{4.25}`).
- `Papers.«arxiv-2101.07644».theorem5_twoVarProductRule_false`: refutation of Theorem 5
  (`\label{4.26}`, eq. `\label{4.27}`).

## Source correspondence

* `main.tex` (`arXiv:2101.07644v1`):
  - Corollary 1 (`\label{c2}`, eq. `\label{4.8}`, `main.tex:436-451`):
    `Papers.«arxiv-2101.07644».corollary1_productRuleI_false`.
  - Corollary 2 (`\label{c3}`, eq. `\label{4.9}`, `main.tex:453-468`):
    `Papers.«arxiv-2101.07644».corollary2_productRuleII_false`.
  - Corollary 3 (`\label{c4}`, eq. `\label{4.10}`, `main.tex:470-482`):
    `Papers.«arxiv-2101.07644».corollary3_productRuleIII_false`.
  - Corollary 4 (`\label{c5}`, eq. `\label{4.11}`, `main.tex:484-496`):
    `Papers.«arxiv-2101.07644».corollary4_productRuleIV_false`.
  - Remark 1 (`main.tex:497-499`):
    `Papers.«arxiv-2101.07644».remark1_quotientRuleI_false`,
    `Papers.«arxiv-2101.07644».remark1_quotientRuleII_false`,
    `Papers.«arxiv-2101.07644».remark1_quotientRuleIII_false`,
    `Papers.«arxiv-2101.07644».remark1_quotientRuleIV_false`.
  - Theorem 2 (`\label{i}`, eq. `\label{i.0}`, `main.tex:502-543`):
    `Papers.«arxiv-2101.07644».theorem2_powerRule_false`,
    `Papers.«arxiv-2101.07644».theorem2_powerRule_holds_of_le_one`.
  - Corollary 9 (`\label{4.25}`, `main.tex:789-804`): `Papers.«arxiv-2101.07644».corollary9_false`.
  - Theorem 5 (`\label{4.26}`, eq. `\label{4.27}`, `main.tex:807-838`):
    `Papers.«arxiv-2101.07644».theorem5_twoVarProductRule_false`.

## Formalization notes

All eight claims refuted in this module are mathematically false on smooth functions and positive
constant orders (`\alpha = \beta = 1`); see `README.md#formalization-notes`.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace Papers.arxiv_2101_07644

private lemma rlOne_integrable_of_continuous {a t : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    VariableOrderRLIntegrable (fun _ _ ↦ (1 : ℝ)) a f t :=
  ContinuousOn.variableOrderRLIntegrable hf.continuousOn continuousOn_const fun _ _ ↦ zero_lt_one

private lemma contDiff_const_one : ContDiff ℝ ⊤ (Function.uncurry fun _ _ : ℝ ↦ (1 : ℝ)) := by
  change ContDiff ℝ ⊤ fun _ : ℝ × ℝ ↦ (1 : ℝ)
  exact contDiff_const

/-! ### 1. Corollaries 1–4 (`\label{c2}`–`\label{c5}`): Refuted Product Rules I–IV -/

/-- Formal refutation of Corollary 3 (`\label{c4}`, eq. `\label{4.10}`, Product Rule Type-III).
Counterexample: $a = 0$, $b = 2$, $t = 1$, $\alpha \equiv 1$, $f(x) = g(x) = x$, yielding
$1/3 \ne 1/4$. -/
theorem corollary3_productRuleIII_false :
    ¬ ∀ (a b : ℝ) (_ : a < b)
      (α : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (t : ℝ) (_ : t ∈ Ioo a b)
      (f g : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ContDiff ℝ ⊤ g)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable α a f t)
      (_ : VariableOrderRLIntegrable α a g t)
      (_ : VariableOrderRLIntegrable α a (fun x ↦ f x * g x) t)
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0),
      variableOrderRLIntegral α a (fun x ↦ f x * g x) t =
        (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
          variableOrderRLIntegral α a g t * variableOrderRLIntegral α a f t := by
  intro h
  have heq := h 0 2 (by norm_num) (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one) contDiff_const_one
    1 ⟨by norm_num, by norm_num⟩ id id contDiff_id contDiff_id
    (rlOne_integrable_of_continuous continuous_const)
    (rlOne_integrable_of_continuous continuous_id)
    (rlOne_integrable_of_continuous continuous_id)
    (rlOne_integrable_of_continuous (continuous_id.mul continuous_id))
    (by rw [rlOne_const_one]; norm_num)
  have hsq : (fun x : ℝ ↦ id x * id x) = fun x ↦ x ^ 2 := by ext x; simp [sq]
  rw [hsq, rlOne_sq, rlOne_const_one, rlOne_id] at heq
  norm_num at heq

/-- Formal refutation of Corollary 2 (`\label{c3}`, eq. `\label{4.9}`, Product Rule Type-II).
Specializing $\beta = \alpha$ immediately reduces to `corollary3_productRuleIII_false`
($2/3 \ne 1/2$). -/
theorem corollary2_productRuleII_false :
    ¬ ∀ (a b : ℝ) (_ : a < b)
      (α β : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y) (_ : ∀ x y, 0 < β x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (_ : ContDiff ℝ ⊤ (Function.uncurry β))
      (t : ℝ) (_ : t ∈ Ioo a b)
      (f g : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ContDiff ℝ ⊤ g)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable α a f t)
      (_ : VariableOrderRLIntegrable α a g t)
      (_ : VariableOrderRLIntegrable α a (fun x ↦ f x * g x) t)
      (_ : VariableOrderRLIntegrable β a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable β a f t)
      (_ : VariableOrderRLIntegrable β a g t)
      (_ : VariableOrderRLIntegrable β a (fun x ↦ f x * g x) t)
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0)
      (_ : variableOrderRLIntegral β a (fun _ ↦ (1 : ℝ)) t ≠ 0),
      variableOrderRLIntegral α a (fun x ↦ f x * g x) t *
          variableOrderRLIntegral β a (fun _ ↦ (1 : ℝ)) t +
        variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t *
          variableOrderRLIntegral β a (fun x ↦ f x * g x) t =
        variableOrderRLIntegral α a g t * variableOrderRLIntegral β a f t +
          variableOrderRLIntegral α a f t * variableOrderRLIntegral β a g t := by
  intro H
  refine corollary3_productRuleIII_false fun a b hab α hα hα_sm t ht f g hf hg h1 hf_int hg_int
    hfg hI1 ↦ ?_
  have heq := H a b hab α α hα hα hα_sm hα_sm t ht f g hf hg h1 hf_int hg_int hfg
    h1 hf_int hg_int hfg hI1 hI1
  have hcancel : variableOrderRLIntegral α a (fun x ↦ f x * g x) t *
      variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t =
      variableOrderRLIntegral α a g t * variableOrderRLIntegral α a f t := by
    linarith
  exact eq_inv_mul_iff_mul_eq₀ hI1 |>.mpr (by rw [mul_comm, hcancel]) |>.trans (by ring)

/-- Formal refutation of Corollary 1 (`\label{c2}`, eq. `\label{4.8}`, Product Rule Type-I)
with all standing smoothness, positivity, interior-point, integrability, and nonvanishing
hypotheses retained. Specializing $c = a$ reduces to `corollary2_productRuleII_false`
($2/3 \ne 1/2$). -/
theorem corollary1_productRuleI_false :
    ¬ ∀ (a b c d : ℝ) (_ : a < b) (_ : c < d)
      (α β : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y) (_ : ∀ x y, 0 < β x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (_ : ContDiff ℝ ⊤ (Function.uncurry β))
      (t : ℝ) (_ : t ∈ Ioo a b) (_ : t ∈ Ioo c d)
      (f g : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ContDiff ℝ ⊤ g)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable α a f t)
      (_ : VariableOrderRLIntegrable α a g t)
      (_ : VariableOrderRLIntegrable α a (fun x ↦ f x * g x) t)
      (_ : VariableOrderRLIntegrable β c (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable β c f t)
      (_ : VariableOrderRLIntegrable β c g t)
      (_ : VariableOrderRLIntegrable β c (fun x ↦ f x * g x) t)
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0)
      (_ : variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) t ≠ 0),
      variableOrderRLIntegral α a (fun x ↦ f x * g x) t *
          variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) t +
        variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t *
          variableOrderRLIntegral β c (fun x ↦ f x * g x) t =
        variableOrderRLIntegral α a g t * variableOrderRLIntegral β c f t +
          variableOrderRLIntegral α a f t * variableOrderRLIntegral β c g t := by
  intro H
  exact corollary2_productRuleII_false fun a b hab α β hα hβ hα_sm hβ_sm t ht f g hf hg
    h1α hfα hgα hfgα h1β hfβ hgβ hfgβ hI1α hI1β ↦
    H a b a b hab hab α β hα hβ hα_sm hβ_sm t ht ht f g hf hg
      h1α hfα hgα hfgα h1β hfβ hgβ hfgβ hI1α hI1β

/-- Formal refutation of Corollary 4 (`\label{c5}`, eq. `\label{4.11}`, Product Rule Type-IV).
Counterexample: $a = 0$, $b = 2$, $t = 1$, $\alpha \equiv 1$, $f(x) = x$, yielding
$1/3 \ne 1/4$. -/
theorem corollary4_productRuleIV_false :
    ¬ ∀ (a b : ℝ) (_ : a < b)
      (α : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (t : ℝ) (_ : t ∈ Ioo a b)
      (f : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable α a f t)
      (_ : VariableOrderRLIntegrable α a (fun x ↦ f x ^ 2) t)
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0),
      variableOrderRLIntegral α a (fun x ↦ f x ^ 2) t =
        (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
          (variableOrderRLIntegral α a f t) ^ 2 := by
  intro h
  have heq := h 0 2 (by norm_num) (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one) contDiff_const_one
    1 ⟨by norm_num, by norm_num⟩ id contDiff_id
    (rlOne_integrable_of_continuous continuous_const)
    (rlOne_integrable_of_continuous continuous_id)
    (rlOne_integrable_of_continuous (continuous_id.pow 2))
    (by rw [rlOne_const_one]; norm_num)
  have hsq : (fun x : ℝ ↦ id x ^ 2) = fun x ↦ x ^ 2 := rfl
  rw [hsq, rlOne_sq, rlOne_const_one, rlOne_id] at heq
  norm_num at heq

/-- Formal refutation of Remark 1's Quotient Rule Type-III specialization (`main.tex:497-499`,
setting $g = 1 / h$ with $h$ strictly positive and smooth everywhere). Counterexample: $a = 0$,
$b = 2$, $t = 1$, $\alpha \equiv 1$, $f(x) = x$, $h(x) = (1 + x^2)^{-1}$, yielding
$3/4 \ne 2/3$. -/
theorem remark1_quotientRuleIII_false :
    ¬ ∀ (a b : ℝ) (_ : a < b)
      (α : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (t : ℝ) (_ : t ∈ Ioo a b)
      (f h : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ContDiff ℝ ⊤ h)
      (_ : ∀ x, h x ≠ 0)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable α a f t)
      (_ : VariableOrderRLIntegrable α a (fun x ↦ (h x)⁻¹) t)
      (_ : VariableOrderRLIntegrable α a (fun x ↦ f x / h x) t)
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0),
      variableOrderRLIntegral α a (fun x ↦ f x / h x) t =
        (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
          variableOrderRLIntegral α a (fun x ↦ (h x)⁻¹) t *
          variableOrderRLIntegral α a f t := by
  intro H
  let h : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹
  have hh_ne : ∀ x : ℝ, h x ≠ 0 := fun x ↦ inv_ne_zero (by positivity)
  have hh_sm : ContDiff ℝ ⊤ h :=
    ContDiff.inv (by fun_prop) fun x ↦ by positivity
  have heq := H 0 2 (by norm_num) (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one) contDiff_const_one
    1 ⟨by norm_num, by norm_num⟩ id h contDiff_id hh_sm hh_ne
    (rlOne_integrable_of_continuous continuous_const)
    (rlOne_integrable_of_continuous continuous_id)
    (rlOne_integrable_of_continuous (hh_sm.continuous.inv₀ hh_ne))
    (rlOne_integrable_of_continuous (continuous_id.div hh_sm.continuous hh_ne))
    (by rw [rlOne_const_one]; norm_num)
  have hinv_eq : (fun x : ℝ ↦ (h x)⁻¹) = fun x ↦ 1 + x ^ 2 := by
    ext x
    simp [h]
  have hdiv_eq : (fun x : ℝ ↦ id x / h x) = fun x ↦ x + x ^ 3 := by
    ext x
    simp [h, div_inv_eq_mul]
    ring
  have hint_inv : variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun x ↦ 1 + x ^ 2) 1 =
      4 / 3 := by
    have hadd : (fun x : ℝ ↦ 1 + x ^ 2) = (fun _ ↦ (1 : ℝ)) + fun x ↦ x ^ 2 := rfl
    rw [hadd, variableOrderRLIntegral_add (rlOne_integrable_of_continuous continuous_const)
      (rlOne_integrable_of_continuous (continuous_pow 2)), rlOne_const_one, rlOne_sq]
    norm_num
  have hint_div : variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun x ↦ x + x ^ 3) 1 =
      3 / 4 := by
    have hadd : (fun x : ℝ ↦ x + x ^ 3) = id + fun x ↦ x ^ 3 := rfl
    rw [hadd, variableOrderRLIntegral_add (rlOne_integrable_of_continuous continuous_id)
      (rlOne_integrable_of_continuous (continuous_pow 3)), rlOne_id, rlOne_cube]
    norm_num
  rw [hdiv_eq, hinv_eq, hint_div, hint_inv, rlOne_const_one, rlOne_id] at heq
  norm_num at heq

/-- Formal refutation of Remark 1's Quotient Rule Type-I specialization (`main.tex:497-499`,
setting $g = 1/h$ in `\label{4.8}` with $h$ strictly positive and smooth everywhere).
Counterexample: $a = c = 0$, $b = d = 2$, $t = 1$, $\alpha \equiv \beta \equiv 1$,
$f(x) = x$, $h(x) = (1 + x^2)^{-1}$, yielding $3/2 \ne 4/3$. -/
theorem remark1_quotientRuleI_false :
    ¬ ∀ (a b c d : ℝ) (_ : a < b) (_ : c < d)
      (α β : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y) (_ : ∀ x y, 0 < β x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (_ : ContDiff ℝ ⊤ (Function.uncurry β))
      (t : ℝ) (_ : t ∈ Ioo a b) (_ : t ∈ Ioo c d)
      (f h : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ContDiff ℝ ⊤ h)
      (_ : ∀ x, h x ≠ 0)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable α a f t)
      (_ : VariableOrderRLIntegrable α a (fun x ↦ (h x)⁻¹) t)
      (_ : VariableOrderRLIntegrable α a (fun x ↦ f x / h x) t)
      (_ : VariableOrderRLIntegrable β c (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable β c f t)
      (_ : VariableOrderRLIntegrable β c (fun x ↦ (h x)⁻¹) t)
      (_ : VariableOrderRLIntegrable β c (fun x ↦ f x / h x) t)
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0)
      (_ : variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) t ≠ 0),
      variableOrderRLIntegral α a (fun x ↦ f x / h x) t *
          variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) t +
        variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t *
          variableOrderRLIntegral β c (fun x ↦ f x / h x) t =
        variableOrderRLIntegral α a (fun x ↦ (h x)⁻¹) t * variableOrderRLIntegral β c f t +
          variableOrderRLIntegral α a f t * variableOrderRLIntegral β c (fun x ↦ (h x)⁻¹) t := by
  intro H
  refine remark1_quotientRuleIII_false fun a b hab α hα hα_sm t ht f h hf hh hh_ne h1 hf_int
    hinv hdiv hI1 ↦ ?_
  have heq := H a b a b hab hab α α hα hα hα_sm hα_sm t ht ht f h hf hh hh_ne h1 hf_int hinv hdiv
    h1 hf_int hinv hdiv hI1 hI1
  have hcancel : variableOrderRLIntegral α a (fun x ↦ f x / h x) t *
      variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t =
      variableOrderRLIntegral α a (fun x ↦ (h x)⁻¹) t * variableOrderRLIntegral α a f t :=
    mul_left_cancel₀ two_ne_zero (by linarith)
  exact eq_inv_mul_iff_mul_eq₀ hI1 |>.mpr (by rw [mul_comm, hcancel]) |>.trans (by ring)

/-- Formal refutation of Remark 1's Quotient Rule Type-II specialization (`main.tex:497-499`,
setting $g = 1/h$ in `\label{4.9}`). Follows immediately from Quotient Rule Type-III. -/
theorem remark1_quotientRuleII_false :
    ¬ ∀ (a b : ℝ) (_ : a < b)
      (α β : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y) (_ : ∀ x y, 0 < β x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (_ : ContDiff ℝ ⊤ (Function.uncurry β))
      (t : ℝ) (_ : t ∈ Ioo a b)
      (f h : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ContDiff ℝ ⊤ h)
      (_ : ∀ x, h x ≠ 0)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable α a f t)
      (_ : VariableOrderRLIntegrable α a (fun x ↦ (h x)⁻¹) t)
      (_ : VariableOrderRLIntegrable α a (fun x ↦ f x / h x) t)
      (_ : VariableOrderRLIntegrable β a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable β a f t)
      (_ : VariableOrderRLIntegrable β a (fun x ↦ (h x)⁻¹) t)
      (_ : VariableOrderRLIntegrable β a (fun x ↦ f x / h x) t)
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0)
      (_ : variableOrderRLIntegral β a (fun _ ↦ (1 : ℝ)) t ≠ 0),
      variableOrderRLIntegral α a (fun x ↦ f x / h x) t *
          variableOrderRLIntegral β a (fun _ ↦ (1 : ℝ)) t +
        variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t *
          variableOrderRLIntegral β a (fun x ↦ f x / h x) t =
        variableOrderRLIntegral α a (fun x ↦ (h x)⁻¹) t * variableOrderRLIntegral β a f t +
          variableOrderRLIntegral α a f t * variableOrderRLIntegral β a (fun x ↦ (h x)⁻¹) t := by
  intro H
  refine remark1_quotientRuleIII_false fun a b hab α hα hα_sm t ht f h hf hh hh_ne h1 hf_int
    hinv hdiv hI1 ↦ ?_
  have heq := H a b hab α α hα hα hα_sm hα_sm t ht f h hf hh hh_ne h1 hf_int hinv hdiv
    h1 hf_int hinv hdiv hI1 hI1
  have hcancel : variableOrderRLIntegral α a (fun x ↦ f x / h x) t *
      variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t =
      variableOrderRLIntegral α a (fun x ↦ (h x)⁻¹) t * variableOrderRLIntegral α a f t := by
    linarith
  calc variableOrderRLIntegral α a (fun x ↦ f x / h x) t
      = (variableOrderRLIntegral α a (fun x ↦ f x / h x) t *
          variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t) *
          (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t)⁻¹ := by
        field_simp [hI1]
    _ = (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
          variableOrderRLIntegral α a (fun x ↦ (h x)⁻¹) t *
          variableOrderRLIntegral α a f t := by
        rw [hcancel]
        ring

/-- Formal refutation of Remark 1's Quotient Rule Type-IV specialization (`main.tex:497-499`,
setting $f = g = 1/h$ in `\label{4.11}` with $h$ strictly positive and smooth everywhere).
Counterexample: $a = 0$, $b = 2$, $t = 1$, $\alpha \equiv 1$, $h(x) = (1 + x^2)^{-1}$,
yielding $28/15 \ne 16/9$. -/
theorem remark1_quotientRuleIV_false :
    ¬ ∀ (a b : ℝ) (_ : a < b)
      (α : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (t : ℝ) (_ : t ∈ Ioo a b)
      (h : ℝ → ℝ) (_ : ContDiff ℝ ⊤ h) (_ : ∀ x, h x ≠ 0)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable α a (fun x ↦ (h x)⁻¹) t)
      (_ : VariableOrderRLIntegrable α a (fun x ↦ ((h x)⁻¹) ^ 2) t)
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0),
      variableOrderRLIntegral α a (fun x ↦ ((h x)⁻¹) ^ 2) t =
        (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
          (variableOrderRLIntegral α a (fun x ↦ (h x)⁻¹) t) ^ 2 := by
  intro H
  let h : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹
  have hh_ne : ∀ x : ℝ, h x ≠ 0 := fun x ↦ inv_ne_zero (by positivity)
  have hh_sm : ContDiff ℝ ⊤ h := ContDiff.inv (by fun_prop) fun x ↦ by positivity
  have heq := H 0 2 (by norm_num) (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one) contDiff_const_one
    1 ⟨by norm_num, by norm_num⟩ h hh_sm hh_ne
    (rlOne_integrable_of_continuous continuous_const)
    (rlOne_integrable_of_continuous (hh_sm.continuous.inv₀ hh_ne))
    (rlOne_integrable_of_continuous ((hh_sm.continuous.inv₀ hh_ne).pow 2))
    (by rw [rlOne_const_one]; norm_num)
  have hinv_eq : (fun x : ℝ ↦ (h x)⁻¹) = fun x ↦ 1 + x ^ 2 := by ext x; simp [h]
  have hsq_eq : (fun x : ℝ ↦ ((h x)⁻¹) ^ 2) = fun x ↦ 1 + 2 * x ^ 2 + x ^ 4 := by
    ext x; simp [h]; ring
  rw [hinv_eq, hsq_eq, rlOne_const_one] at heq
  have hint1 : variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun x ↦ 1 + x ^ 2) 1 = 4 / 3 := by
    have hadd : (fun x : ℝ ↦ 1 + x ^ 2) = (fun _ ↦ (1 : ℝ)) + fun x ↦ x ^ 2 := rfl
    rw [hadd, variableOrderRLIntegral_add (rlOne_integrable_of_continuous continuous_const)
      (rlOne_integrable_of_continuous (continuous_pow 2)), rlOne_const_one, rlOne_sq]
    norm_num
  have hint2 : variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0
      (fun x ↦ 1 + 2 * x ^ 2 + x ^ 4) 1 = 28 / 15 := by
    rw [variableOrderRLIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_const_mul]
    norm_num
  rw [hint1, hint2] at heq
  norm_num at heq

/-! ### 2. Theorem 2 (`\label{i}`, eq. `\label{i.0}`): Refuted Power Rule -/

/-- Formal refutation of Theorem 2 (`\label{i}`, eq. `\label{i.0}`), the claimed fractional
power rule for $n \in \mathbb{N}$ (disproved even under the restriction $n \ge 2$).
Counterexample: $n = 3$, $a = 0$, $b = 2$, $t = 1$, $\alpha \equiv 1$, $f(x) = x$, yielding
$1/4 \ne 1/8$. -/
theorem theorem2_powerRule_false :
    ¬ ∀ (n : ℕ) (_ : 2 ≤ n) (a b : ℝ) (_ : a < b)
      (α : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (t : ℝ) (_ : t ∈ Ioo a b)
      (f : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable α a f t)
      (_ : VariableOrderRLIntegrable α a (fun x ↦ f x ^ n) t)
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0),
      variableOrderRLIntegral α a (fun x ↦ f x ^ n) t =
        (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t) ^ (-((n : ℤ) - 1)) *
          (variableOrderRLIntegral α a f t) ^ n := by
  intro h
  have heq := h 3 (by omega) 0 2 (by norm_num) (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    contDiff_const_one 1 ⟨by norm_num, by norm_num⟩ id contDiff_id
    (rlOne_integrable_of_continuous continuous_const)
    (rlOne_integrable_of_continuous continuous_id)
    (rlOne_integrable_of_continuous (continuous_id.pow 3))
    (by rw [rlOne_const_one]; norm_num)
  have hcube : (fun x : ℝ ↦ id x ^ 3) = fun x ↦ x ^ 3 := rfl
  rw [hcube, rlOne_cube, rlOne_const_one, rlOne_id] at heq
  norm_num at heq

/-- Boundary case of Theorem 2 (`\label{i}`): for $n = 0$ or $n = 1$, equation `\label{i.0}`
holds identically (even without nonvanishing of the unit integral). -/
theorem theorem2_powerRule_holds_of_le_one {n : ℕ} (hn : n ≤ 1)
    {α : ℝ → ℝ → ℝ} {a t : ℝ} {f : ℝ → ℝ} :
    variableOrderRLIntegral α a (fun x ↦ f x ^ n) t =
      (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t) ^ (-((n : ℤ) - 1)) *
        (variableOrderRLIntegral α a f t) ^ n := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · simp
  · simp

/-! ### 3. Corollary 9 (`\label{4.25}`) and Theorem 5 (`\label{4.26}`) -/

/-- Formal refutation of Corollary 9 (`\label{4.25}`), the claimed vanishing at $s = t$ of the
polarization right-hand side. Counterexample: $a = c = 0$, $b = d = 2$, $t = 1$,
$\alpha \equiv \beta \equiv 1$, $f(x) = g(x) = x$, giving $1/6 \ne 0$. -/
theorem corollary9_false :
    ¬ ∀ (a b c d : ℝ) (_ : a < b) (_ : c < d)
      (α β : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y) (_ : ∀ x y, 0 < β x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (_ : ContDiff ℝ ⊤ (Function.uncurry β))
      (t : ℝ) (_ : t ∈ Ioo a b) (_ : t ∈ Ioo c d)
      (f g : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ContDiff ℝ ⊤ g)
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable α a f t)
      (_ : VariableOrderRLIntegrable α a g t)
      (_ : VariableOrderRLIntegrable α a (fun x ↦ f x * g x) t)
      (_ : VariableOrderRLIntegrable β c (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable β c f t)
      (_ : VariableOrderRLIntegrable β c g t)
      (_ : VariableOrderRLIntegrable β c (fun x ↦ f x * g x) t)
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0)
      (_ : variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) t ≠ 0),
      variableOrderRLIntegral α a (fun x ↦ f x * g x) t *
          variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) t +
        variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t *
          variableOrderRLIntegral β c (fun x ↦ f x * g x) t +
        (1 / 2 : ℝ) *
          (variableOrderRLIntegral α a (f - g) t * variableOrderRLIntegral β c (f - g) t -
            variableOrderRLIntegral α a (f + g) t * variableOrderRLIntegral β c (f + g) t) =
        0 := by
  intro h
  have heq := h 0 2 0 2 (by norm_num) (by norm_num)
    (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
    contDiff_const_one contDiff_const_one 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    id id contDiff_id contDiff_id
    (rlOne_integrable_of_continuous continuous_const)
    (rlOne_integrable_of_continuous continuous_id)
    (rlOne_integrable_of_continuous continuous_id)
    (rlOne_integrable_of_continuous (continuous_id.mul continuous_id))
    (rlOne_integrable_of_continuous continuous_const)
    (rlOne_integrable_of_continuous continuous_id)
    (rlOne_integrable_of_continuous continuous_id)
    (rlOne_integrable_of_continuous (continuous_id.mul continuous_id))
    (by rw [rlOne_const_one]; norm_num)
    (by rw [rlOne_const_one]; norm_num)
  have hsq : (fun x : ℝ ↦ id x * id x) = fun x ↦ x ^ 2 := by ext x; simp [sq]
  have hsub : (id - id : ℝ → ℝ) = 0 := sub_self id
  have hadd : (id + id : ℝ → ℝ) = (2 : ℝ) • id := by ext x; simp [two_mul]
  rw [hsq, hsub, hadd, rlOne_sq, rlOne_const_one, variableOrderRLIntegral_zero,
    variableOrderRLIntegral_const_smul, smul_eq_mul, rlOne_id] at heq
  norm_num at heq

/-- Formal refutation of Theorem 5 (`\label{4.26}`, eq. `\label{4.27}`), the claimed
two-variable product rule. Counterexample: $a = c = 0$, $b = d = 2$, $t = s = 1$,
$\alpha \equiv \beta \equiv 1$, $F(x, y) = G(x, y) = xy$, yielding $1/9 \ne 1/16$. -/
theorem theorem5_twoVarProductRule_false :
    ¬ ∀ (a b c d : ℝ) (_ : a < b) (_ : c < d)
      (α β : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y) (_ : ∀ x y, 0 < β x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (_ : ContDiff ℝ ⊤ (Function.uncurry β))
      (t s : ℝ) (_ : t ∈ Ioo a b) (_ : s ∈ Ioo c d)
      (F G : ℝ → ℝ → ℝ)
      (_ : ContDiff ℝ ⊤ (Function.uncurry F))
      (_ : ContDiff ℝ ⊤ (Function.uncurry G))
      (_ : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
      (_ : VariableOrderRLIntegrable β c (fun _ ↦ (1 : ℝ)) s)
      (_ : ∀ x, VariableOrderRLIntegrable β c (fun y ↦ F x y) s)
      (_ : ∀ x, VariableOrderRLIntegrable β c (fun y ↦ G x y) s)
      (_ : ∀ x, VariableOrderRLIntegrable β c (fun y ↦ F x y * G x y) s)
      (_ : VariableOrderRLIntegrable α a
        (fun x ↦ variableOrderRLIntegral β c (fun y ↦ F x y) s) t)
      (_ : VariableOrderRLIntegrable α a
        (fun x ↦ variableOrderRLIntegral β c (fun y ↦ G x y) s) t)
      (_ : VariableOrderRLIntegrable α a
        (fun x ↦ variableOrderRLIntegral β c (fun y ↦ F x y * G x y) s) t)
      (_ : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0)
      (_ : variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s ≠ 0),
      variableOrderRLIntegral α a
          (fun x ↦ variableOrderRLIntegral β c (fun y ↦ F x y * G x y) s) t =
        (variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s)⁻¹ *
          (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
          variableOrderRLIntegral α a (fun x ↦ variableOrderRLIntegral β c (fun y ↦ F x y) s) t *
          variableOrderRLIntegral α a (fun x ↦ variableOrderRLIntegral β c (fun y ↦ G x y) s)
            t := by
  intro H
  let F : ℝ → ℝ → ℝ := fun x y ↦ x * y
  have hF_sm : ContDiff ℝ ⊤ (Function.uncurry F) := by
    change ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ p.1 * p.2
    fun_prop
  have hinner_F (x : ℝ) :
      variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun y ↦ F x y) 1 = x * (1 / 2) := by
    rw [show (fun y ↦ F x y) = fun y ↦ x * id y by rfl,
      variableOrderRLIntegral_const_mul, rlOne_id]
  have hinner_FG (x : ℝ) :
      variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun y ↦ F x y * F x y) 1 =
        x ^ 2 * (1 / 3) := by
    have heq : (fun y ↦ F x y * F x y) = fun y ↦ x ^ 2 * y ^ 2 := by ext y; simp [F]; ring
    rw [heq, variableOrderRLIntegral_const_mul, rlOne_sq]
  have houter_F : variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0
      (fun x ↦ variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun y ↦ F x y) 1) 1 = 1 / 4 := by
    have heq : (fun x ↦ variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun y ↦ F x y) 1) =
        fun x ↦ (1 / 2 : ℝ) * id x := by
      ext x
      rw [hinner_F x]
      simp [mul_comm]
    rw [heq, variableOrderRLIntegral_const_mul, rlOne_id]
    norm_num
  have houter_FG : variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0
      (fun x ↦ variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun y ↦ F x y * F x y) 1) 1 =
      1 / 9 := by
    have heq : (fun x ↦ variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0
          (fun y ↦ F x y * F x y) 1) = fun x ↦ (1 / 3 : ℝ) * x ^ 2 := by
      ext x
      rw [hinner_FG x]
      ring
    rw [heq, variableOrderRLIntegral_const_mul, rlOne_sq]
    norm_num
  have heq := H 0 2 0 2 (by norm_num) (by norm_num)
    (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
    contDiff_const_one contDiff_const_one 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    F F hF_sm hF_sm
    (rlOne_integrable_of_continuous continuous_const)
    (rlOne_integrable_of_continuous continuous_const)
    (fun x ↦ rlOne_integrable_of_continuous (continuous_const.mul continuous_id))
    (fun x ↦ rlOne_integrable_of_continuous (continuous_const.mul continuous_id))
    (fun x ↦ rlOne_integrable_of_continuous
      ((continuous_const.mul continuous_id).mul (continuous_const.mul continuous_id)))
    (by
      rw [show (fun x ↦ variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun y ↦ F x y) 1) =
        fun x ↦ x * (1 / 2) from funext hinner_F]
      exact rlOne_integrable_of_continuous (continuous_id.mul continuous_const))
    (by
      rw [show (fun x ↦ variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun y ↦ F x y) 1) =
        fun x ↦ x * (1 / 2) from funext hinner_F]
      exact rlOne_integrable_of_continuous (continuous_id.mul continuous_const))
    (by
      rw [show (fun x ↦ variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0
            (fun y ↦ F x y * F x y) 1) = fun x ↦ x ^ 2 * (1 / 3) from funext hinner_FG]
      exact rlOne_integrable_of_continuous ((continuous_pow 2).mul continuous_const))
    (by rw [rlOne_const_one]; norm_num)
    (by rw [rlOne_const_one]; norm_num)
  rw [houter_FG, houter_F, rlOne_const_one] at heq
  norm_num at heq

end Papers.arxiv_2101_07644
