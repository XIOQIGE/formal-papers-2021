module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Yang, Prasanna Balaprakash, Sven
   Leyffer, "Modeling Design and Control Problems Involving Neural Network Surrogates",
   arXiv:2111.10489, https://arxiv.org/abs/2111.10489. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2111_10489.FeedforwardNet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Swish Activation Smoothness and Uniform ReLU Limit

This module formalizes the parameterized swish activation $\mathrm{swish}_\beta(a) = a / (1 +
e^{-\beta a})$ from Section 3.1 of Dominic Yang, Prasanna Balaprakash, and Sven Leyffer,
*Modeling Design and Control Problems Involving Neural Network Surrogates* (`arXiv:2111.10489v1`),
establishing its linear case at $\beta = 0$, the global uniform error bound
$|\mathrm{swish}_\beta(a) - \mathrm{ReLU}(a)| \le 1/\beta$ ($\beta > 0$), uniform and pointwise
convergence to `Real.relu` as $\beta \to +\infty$, and $C^\infty$/$C^2$ smoothness of
swish-activated surrogate programs under `SatisfiesGeneralAssumption`.

## Main declarations

* `Papers.arxiv_2111_10489.swish`, `Papers.arxiv_2111_10489.swish_def`,
  `Papers.arxiv_2111_10489.swish_zero_right`, `Papers.arxiv_2111_10489.swish_zero_beta`.
* `Papers.arxiv_2111_10489.abs_swish_sub_relu_le`,
  `Papers.arxiv_2111_10489.tendstoUniformly_swish_relu`,
  `Papers.arxiv_2111_10489.tendsto_swish_relu`.
* `Papers.arxiv_2111_10489.contDiff_swish`,
  `Papers.arxiv_2111_10489.contDiff_evalEuclideanAct_swish`,
  `Papers.arxiv_2111_10489.contDiff_embedded_swish_of_generalAssumption`.

## Source correspondence

* Section 3.1 (`embedded.tex`, lines 69–75), ``: `swish`,
  `abs_swish_sub_relu_le`, `tendstoUniformly_swish_relu`, `tendsto_swish_relu`,
  `contDiff_swish`, `contDiff_evalEuclideanAct_swish`,
  `contDiff_embedded_swish_of_generalAssumption`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace Papers.arxiv_2111_10489

/-- Parameterized swish scalar activation $\mathrm{swish}_\beta(a) = a / (1 + e^{-\beta a})$. -/
noncomputable def swish (β a : ℝ) : ℝ := a / (1 + Real.exp (-β * a))

/-- Definitional unfolding of `swish`. -/
lemma swish_def (β a : ℝ) : swish β a = a / (1 + Real.exp (-β * a)) := rfl

@[simp, grind =]
lemma swish_zero_right (β : ℝ) : swish β 0 = 0 := by simp [swish_def]

@[simp, grind =]
lemma swish_zero_beta (a : ℝ) : swish 0 a = a / 2 := by rw [swish_def]; norm_num

/-- Global uniform approximation bound between parameterized swish and `Real.relu`: for every
`β > 0` and `a : ℝ`, `|swish β a - Real.relu a| ≤ 1 / β`. -/
theorem abs_swish_sub_relu_le {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    |swish β a - Real.relu a| ≤ 1 / β := by
  have hden_pos : ∀ t : ℝ, 0 < 1 + Real.exp t := fun t ↦ by linarith [Real.exp_pos t]
  have htail : ∀ u : ℝ, 0 ≤ u → u / (1 + Real.exp (β * u)) ≤ 1 / β := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp [hβ.le]
    · have hexp : β * u < 1 + Real.exp (β * u) := by
        have h1 := Real.add_one_le_exp (β * u); linarith
      rw [div_le_div_iff₀ (hden_pos (β * u)) hβ]; nlinarith
  rcases le_total 0 a with ha | ha
  · have hdiff : swish β a - Real.relu a = -(a / (1 + Real.exp (β * a))) := by
      rw [swish_def, Real.relu_of_nonneg ha]
      have h1 : (1 + Real.exp (-β * a)) ≠ 0 := (hden_pos (-β * a)).ne'
      have h2 : (1 + Real.exp (β * a)) ≠ 0 := (hden_pos (β * a)).ne'
      have hexp_mul : Real.exp (-β * a) * Real.exp (β * a) = 1 := by
        rw [← Real.exp_add, show -β * a + β * a = 0 by ring, Real.exp_zero]
      rw [div_sub' h1, ← neg_div, div_eq_div_iff h1 h2]
      calc (a - (1 + Real.exp (-β * a)) * a) * (1 + Real.exp (β * a))
          = -a * (Real.exp (-β * a) + Real.exp (-β * a) * Real.exp (β * a)) := by ring
        _ = -a * (Real.exp (-β * a) + 1) := by rw [hexp_mul]
        _ = -a * (1 + Real.exp (-β * a)) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg ha (hden_pos (β * a)).le)]
    exact htail a ha
  · have hdiff : swish β a - Real.relu a = -((-a) / (1 + Real.exp (β * (-a)))) := by
      rw [swish_def, Real.relu_of_nonpos ha, sub_zero, show -β * a = β * (-a) by ring,
        neg_div, neg_neg]
    have hna : 0 ≤ -a := neg_nonneg.mpr ha
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hna (hden_pos (β * (-a))).le)]
    exact htail (-a) hna

/-- Uniform convergence of `swish β` to `Real.relu` on `ℝ` as `β → +∞`. -/
theorem tendstoUniformly_swish_relu :
    TendstoUniformly swish Real.relu Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Filter.eventually_gt_atTop (1 / ε),
      Filter.eventually_gt_atTop (0 : ℝ)] with β hβε hβ0 a
  rw [Real.dist_eq, abs_sub_comm]
  have h1 : |swish β a - Real.relu a| ≤ 1 / β := abs_swish_sub_relu_le hβ0 a
  have h2 : 1 / β < ε := (div_lt_iff₀ hβ0).mpr ((div_lt_iff₀ hε).mp hβε |>.trans_eq (mul_comm _ _))
  exact h1.trans_lt h2

/-- Pointwise convergence of `swish β a` to `Real.relu a` as `β → +∞`. -/
theorem tendsto_swish_relu (a : ℝ) :
    Filter.Tendsto (fun β ↦ swish β a) Filter.atTop (nhds (Real.relu a)) :=
  tendstoUniformly_swish_relu.tendsto_at a

/-- For every parameter `β : ℝ` and smoothness order `n : WithTop ℕ∞`, `swish β` is `ContDiff ℝ n`
on `ℝ`. -/
theorem contDiff_swish (β : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (swish β) := by
  have hden : ContDiff ℝ n (fun a : ℝ ↦ 1 + Real.exp (-β * a)) :=
    contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  exact contDiff_id.div hden fun a ↦ by linarith [Real.exp_pos (-β * a)]

private lemma contDiff_layerAffine {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (l : Fin L) {n : WithTop ℕ∞} :
    ContDiff ℝ n (net.layerAffine l) := by
  rw [contDiff_pi]; intro j
  have hlin : ContDiff ℝ n (fun z : Fin (width l.castSucc) → ℝ ↦
      ∑ k : Fin (width l.castSucc), net.weight l k j * z k) :=
    ContDiff.sum fun k _ ↦
      contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin (width l.castSucc) ↦ ℝ) k)
  simpa [FeedforwardNet.layerAffine_apply, dotProduct] using hlin.add contDiff_const

private lemma contDiff_evalAct_of_contDiff {L : ℕ} {width : Fin (L + 1) → ℕ}
    {σ : ℝ → ℝ} {n : WithTop ℕ∞} (hσ : ContDiff ℝ n σ)
    (net : FeedforwardNet L width) (i : Fin (L + 1)) :
    ContDiff ℝ n (fun x ↦ net.evalAct σ x i) := by
  induction i using Fin.induction with
  | zero => exact contDiff_id
  | succ l ih =>
    rw [contDiff_pi]; intro j; simp only [FeedforwardNet.evalAct_succ]
    have hcoord : ContDiff ℝ n (fun x : Fin (width 0) → ℝ ↦
        net.layerAffine l (net.evalAct σ x l.castSucc) j) :=
      (contDiff_apply ℝ (fun _ : Fin (width l.succ) ↦ ℝ) j).comp
        ((contDiff_layerAffine net l).comp ih)
    exact hσ.comp hcoord

/-- Replacing `Real.relu` with `swish β` makes `net.evalEuclideanAct (swish β)` smooth of arbitrary
order `n : WithTop ℕ∞`. -/
theorem contDiff_evalEuclideanAct_swish {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (β : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (net.evalEuclideanAct (swish β)) := by
  have hout : ContDiff ℝ n (net.evalOutAct (swish β)) :=
    contDiff_evalAct_of_contDiff (contDiff_swish β) net (Fin.last L)
  exact (PiLp.contDiff_toLp (p := 2)).comp (hout.comp (PiLp.contDiff_ofLp (p := 2)))

/-- Under `SatisfiesGeneralAssumption f c X`, embedding a swish-activated feedforward network
`net.evalEuclideanAct (swish β)` produces twice continuously differentiable objective and
constraint functions. -/
theorem contDiff_embedded_swish_of_generalAssumption {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (β : ℝ)
    {f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ}
    {c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin (width 0)))}
    (hass : SatisfiesGeneralAssumption f c X) :
    ContDiff ℝ 2 (fun x ↦ f (x, net.evalEuclideanAct (swish β) x)) ∧
      ContDiff ℝ 2 (fun x ↦ c (x, net.evalEuclideanAct (swish β) x)) := by
  have hgraph : ContDiff ℝ 2 (fun x ↦ (x, net.evalEuclideanAct (swish β) x)) :=
    contDiff_id.prodMk (contDiff_evalEuclideanAct_swish net β)
  exact ⟨hass.1.comp hgraph, hass.2.2.1.comp hgraph⟩

end Papers.arxiv_2111_10489
