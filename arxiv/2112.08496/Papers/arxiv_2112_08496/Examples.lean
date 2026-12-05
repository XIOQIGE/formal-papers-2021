module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Shakouri and Nima Assadian, "A Framework for Prescribed-Time Control Design via Time-Scale
Transformation", arXiv:2112.08496 (v1), https://arxiv.org/abs/2112.08496, published in IEEE
Control Systems Letters (2021), https://doi.org/10.1109/LCSYS.2021.3136757. Original paper
copyright (c) 2021 IEEE / Amir Shakouri and Nima Assadian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_08496.PracticalStability
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Example 1 Families, Remarks 1 & 2, and Algorithm 1

This module formalizes the constructive logarithmic and exponential time-scale function families
(Example 1), the linear-decay prescribed-time specialization (Remark 1), ideal
prescribed-time attractivity at zero error (Remark 2), and the four-step
prescribed-time controller synthesis procedure (Algorithm 1). Example 3
(`\label{ex:4}`, Figure 1) and the joint non-vacuity witnesses are formalized in
`Papers/arxiv_2112_08496/BarrierExample.lean`.

## Main declarations

- `Papers.arxiv_2112_08496.example1_classK`,
  `Papers.arxiv_2112_08496.example1_classM`, and
  `Papers.arxiv_2112_08496.expTimeScalePair`: explicit logarithmic and exponential families of
  class $\mathcal{K}(n, \tau)$ and $\mathcal{M}(n, \tau)$ time-scale transformations
  (`\label{ex:1}`, `\eqref{eq:ex:1-1}`–`\eqref{eq:ex:1-2}`).
- `Papers.arxiv_2112_08496.remark1_linearDecay_iff`: equivalence between linear prescribed-time
  state decay $\|x(t)\| \le \sigma \|x(t_0)\| (1 - \Delta t / \tau)$ and exponential decay in
  transformed coordinates.
- `Papers.arxiv_2112_08496.IsPrescribedTimeAttractive`,
  `Papers.arxiv_2112_08496.isPrescribedTimeAttractive_iff_practical_zero`, and
  `Papers.arxiv_2112_08496.corollary3_item2_ideal_attractive`: ideal prescribed-time
  attractivity ($\varsigma = 0$) equivalence.
- `Papers.arxiv_2112_08496.algorithm1_synthesis`: constructive four-step synthesis theorem for
  Problem 1.

## Source correspondence

Formalizes Section II.C Example 1 (`\label{ex:1}`, `\eqref{eq:ex:1-1}`–`\eqref{eq:ex:1-2}`) and
Section III Remark 1, Remark 2, and Algorithm 1 of `root.tex` (`arXiv:2112.08496v1`).

## Formalization Notes

None in these items (see `README.md#formalization-notes` and
`Papers/arxiv_2112_08496/Counterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset Matrix Set
open scoped ContDiff Topology

/-! ### Example 1: logarithmic and exponential time-scale families -/

section Example1Families

/-- **Example 1, first part** (`\label{ex:1}`, `\eqref{eq:ex:1-1}`):
for any $m \ge 1$, $a_i > 0$, $b_i > 1$, $\tau > 0$, and $n \in \mathbb{N}$, the logarithmic sum
$$\kappa(t) = -\sum_{i=1}^m a_i \log_{b_i}\left(1 - \frac{t}{\tau}\right)$$
belongs to class $\mathcal{K}(n, \tau)$. -/
theorem example1_classK {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (a b : Fin m → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 1 < b i) :
    IsClassK n τ (fun t ↦ -∑ i : Fin m, a i * Real.logb (b i) (1 - t / τ)) := by
  set C : ℝ := ∑ i : Fin m, a i / Real.log (b i)
  have hterm_pos : ∀ i : Fin m, 0 < a i / Real.log (b i) := fun i ↦
    div_pos (ha i) (Real.log_pos (hb i))
  have hC_pos : 0 < C :=
    Finset.sum_pos' (fun i _ ↦ (hterm_pos i).le) ⟨⟨0, hm⟩, Finset.mem_univ _, hterm_pos _⟩
  have hκ_eq :
      (fun t ↦ -∑ i : Fin m, a i * Real.logb (b i) (1 - t / τ)) =
        fun t ↦ -C * Real.log (1 - t / τ) := by
    ext t
    simp only [Real.logb, C]
    rw [neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hκ_eq, isClassK_def]
  have hsub_pos : ∀ t ∈ Set.Ico 0 τ, 0 < 1 - t / τ := fun t ht ↦
    sub_pos.mpr ((div_lt_one hτ).mpr ht.2)
  have hderiv : ∀ t ∈ Set.Ico 0 τ,
      HasDerivAt (fun s ↦ -C * Real.log (1 - s / τ)) (C / (τ * (1 - t / τ))) t := by
    intro t ht
    have hp := hsub_pos t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / τ) (-1 / τ) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const τ) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s / τ)) ((1 - t / τ)⁻¹ * (-1 / τ)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hp.ne').comp t h1
    convert h2.const_mul (-C) using 1
    field_simp
  refine ⟨hτ, ?_, fun t ht ↦ ?_, by simp, ?_⟩
  · intro t ht
    have hp := hsub_pos t ht
    have hcd_sub : ContDiffAt ℝ n (fun s : ℝ ↦ 1 - s / τ) t :=
      contDiffAt_const.sub (contDiffAt_id.div_const τ)
    exact (contDiffAt_const.mul
      ((Real.contDiffAt_log.mpr hp.ne').comp t hcd_sub)).contDiffWithinAt
  · rw [(hderiv t ht).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ico 0 τ) t ht)]
    exact div_pos hC_pos (mul_pos hτ (hsub_pos t ht))
  · have htend_sub :
        Tendsto (fun t : ℝ ↦ 1 - t / τ) (nhdsWithin τ (Set.Iio τ))
          (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun t : ℝ ↦ 1 - t / τ) τ :=
          continuousAt_const.sub (continuousAt_id.div_const τ)
        have hlim := hcont.tendsto.mono_left
          (nhdsWithin_le_nhds : nhdsWithin τ (Set.Iio τ) ≤ nhds τ)
        simpa [hτ.ne'] using hlim
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr ((div_lt_one hτ).mpr ht.out)
    have hlog_bot :
        Tendsto (fun t : ℝ ↦ Real.log (1 - t / τ)) (nhdsWithin τ (Set.Iio τ)) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp htend_sub
    have hneg_top :
        Tendsto (fun t : ℝ ↦ -Real.log (1 - t / τ)) (nhdsWithin τ (Set.Iio τ)) atTop :=
      tendsto_neg_atBot_atTop.comp hlog_bot
    simpa [neg_mul, mul_neg] using hneg_top.const_mul_atTop hC_pos

/-- **Example 1, second part** (`\label{ex:1}`, `\eqref{eq:ex:1-2}`):
for any $m \ge 1$, $a_i > 1$, $b_i > 0$, $\tau > 0$, and $n \in \mathbb{N}$, the exponential sum
$$\mu(t) = \frac{1}{m} \sum_{i=1}^m \tau \left(1 - a_i^{-b_i t}\right)$$
belongs to class $\mathcal{M}(n, \tau)$. -/
theorem example1_classM {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (a b : Fin m → ℝ) (ha : ∀ i, 1 < a i) (hb : ∀ i, 0 < b i) :
    IsClassM n τ (fun t ↦ (1 / (m : ℝ)) * ∑ i : Fin m, τ * (1 - a i ^ (-b i * t))) := by
  have ha_pos : ∀ i, 0 < a i := fun i ↦ zero_lt_one.trans (ha i)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let α : Fin m → ℝ := fun i ↦ b i * Real.log (a i)
  have hα_pos : ∀ i, 0 < α i := fun i ↦ mul_pos (hb i) (Real.log_pos (ha i))
  have hμ_eq :
      (fun t ↦ (1 / (m : ℝ)) * ∑ i : Fin m, τ * (1 - a i ^ (-b i * t))) =
        fun t ↦ (1 / (m : ℝ)) * ∑ i : Fin m, τ * (1 - Real.exp (-α i * t)) := by
    ext t
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_def_of_pos (ha_pos i)]
    dsimp [α]
    ring_nf
  rw [hμ_eq, isClassM_def]
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ (1 / (m : ℝ)) * ∑ i : Fin m, τ * (1 - Real.exp (-α i * s)))
        ((1 / (m : ℝ)) * ∑ i : Fin m, τ * α i * Real.exp (-α i * t)) t := by
    intro t
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin m, τ * (1 - Real.exp (-α i * s)))
        (∑ i : Fin m, τ * α i * Real.exp (-α i * t)) t := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      convert (((hasDerivAt_id' t).const_mul (-α i)).exp.const_sub 1).const_mul τ using 1
      ring
    exact hsum.const_mul (1 / (m : ℝ))
  refine ⟨hτ, ?_, fun t ht ↦ ?_, by simp, fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
  · have hcd : ContDiff ℝ n
        (fun t ↦ (1 / (m : ℝ)) * ∑ i : Fin m, τ * (1 - Real.exp (-α i * t))) :=
      contDiff_const.mul (ContDiff.sum fun i _ ↦ by fun_prop)
    exact hcd.contDiffOn
  · rw [(hderiv t).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)]
    have hexp_pos : ∀ i : Fin m, 0 < τ * α i * Real.exp (-α i * t) := fun i ↦
      mul_pos (mul_pos hτ (hα_pos i)) (Real.exp_pos _)
    exact mul_pos (one_div_pos.mpr hm_pos) (Finset.sum_pos' (fun i _ ↦ (hexp_pos i).le)
      ⟨⟨0, hm⟩, Finset.mem_univ _, hexp_pos _⟩)
  · refine mul_nonneg (one_div_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun i _ ↦ ?_)
    have hexp : Real.exp (-α i * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hα_pos i).le) ht.out)
    nlinarith
  · have hsum_lt : (∑ i : Fin m, τ * (1 - Real.exp (-α i * t))) < ∑ _ : Fin m, τ := by
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i _ ↦ ?_)
      have hexp : 0 < Real.exp (-α i * t) := Real.exp_pos _
      nlinarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    calc
      (1 / (m : ℝ)) * ∑ i : Fin m, τ * (1 - Real.exp (-α i * t))
        < (1 / (m : ℝ)) * ((m : ℝ) * τ) :=
          mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hm_pos)
      _ = τ := by field_simp
  · have hterm_lim : ∀ i : Fin m,
        Tendsto (fun t : ℝ ↦ τ * (1 - Real.exp (-α i * t))) atTop (nhds τ) := by
      intro i
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α i * t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (hα_pos i)))
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul τ
    have hsum_lim_fin : ∀ s : Finset (Fin m),
        Tendsto (fun t : ℝ ↦ ∑ i ∈ s, τ * (1 - Real.exp (-α i * t)))
          atTop (nhds (∑ _ ∈ s, τ)) := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm_lim a).add ih
    have htau_eq : (1 / (m : ℝ)) * ∑ _ : Fin m, τ = τ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    convert (hsum_lim_fin Finset.univ).const_mul (1 / (m : ℝ)) using 1
    exact congrArg nhds htau_eq.symm

/-- Canonical exponential mutual-inverse time-scale pair $(\mu, \kappa) \in \mathcal{M}(n, \tau)
\times \mathcal{K}(n, \tau)$ (`Example 1`, `Remark 1`, `Example 3` / `\label{ex:4}`) given by
$$\mu(t) = \tau (1 - e^{-\alpha t}), \qquad \kappa(s) = -\frac{1}{\alpha} \ln\left(1 -
  \frac{s}{\tau}\right)$$
for $\tau > 0$ and $\alpha > 0$. -/
noncomputable def expTimeScalePair (n : ℕ) (τ α : ℝ) (hτ : 0 < τ) (hα : 0 < α) :
    TimeScalePair n τ where
  μ := fun t ↦ τ * (1 - Real.exp (-α * t))
  κ := fun s ↦ -(1 / α) * Real.log (1 - s / τ)
  isClassM_μ := by
    have hm := example1_classM le_rfl n hτ (fun _ : Fin 1 ↦ Real.exp 1) (fun _ : Fin 1 ↦ α)
      (fun _ ↦ Real.one_lt_exp_iff.mpr zero_lt_one) (fun _ ↦ hα)
    convert hm using 1
    ext t
    simp [Real.rpow_def_of_pos (Real.exp_pos 1), mul_comm]
  isClassK_κ := by
    have hk := example1_classK le_rfl n hτ (fun _ : Fin 1 ↦ 1 / α) (fun _ : Fin 1 ↦ Real.exp 1)
      (fun _ ↦ one_div_pos.mpr hα) (fun _ ↦ Real.one_lt_exp_iff.mpr zero_lt_one)
    convert hk using 1
    ext s
    simp [Real.logb]
  κ_comp_μ := fun t _ ↦ by
    have hsub : (1 : ℝ) - τ * (1 - Real.exp (-α * t)) / τ = Real.exp (-α * t) := by
      field_simp
      ring
    rw [hsub, Real.log_exp]
    field_simp
  μ_comp_κ := fun s hs ↦ by
    have hsub : 0 < 1 - s / τ := sub_pos.mpr ((div_lt_one hτ).mpr hs.2)
    have hexp_eq : -α * (-(1 / α) * Real.log (1 - s / τ)) = Real.log (1 - s / τ) := by
      field_simp
    rw [hexp_eq, Real.exp_log hsub]
    field_simp
    ring

@[simp]
theorem expTimeScalePair_μ (n : ℕ) (τ α : ℝ) (hτ : 0 < τ) (hα : 0 < α) (t : ℝ) :
    (expTimeScalePair n τ α hτ hα).μ t = τ * (1 - Real.exp (-α * t)) :=
  rfl

@[simp]
theorem expTimeScalePair_κ (n : ℕ) (τ α : ℝ) (hτ : 0 < τ) (hα : 0 < α) (s : ℝ) :
    (expTimeScalePair n τ α hτ hα).κ s = -(1 / α) * Real.log (1 - s / τ) :=
  rfl

end Example1Families

/-! ### Remark 1, Remark 1p,
and Algorithm 1 -/

section RemarksAndAlgorithm

/-- **Remark 1**: for the exponential time-scale transformation
$\mu(\Delta t) = \tau (1 - e^{-\alpha \Delta t})$ with inverse
$\kappa(\Delta s) = -\frac{1}{\alpha} \ln(1 - \Delta s / \tau)$, choosing the linear prescribed-time
envelope $\zeta(\Delta s) = 1 - \Delta s / \tau$ in Corollary 1 reduces the closed-loop state
constraint
$$\|x(s)\| \le \sigma \|x(t_0)\| \left(1 - \frac{s - t_0}{\tau}\right)
  \qquad \forall s \in [t_0, t_0 + \tau)$$
to the exponential decay envelope in transformed coordinates:
$$\|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\| \le
  \sigma \|\mathfrak{B}_n[\mu(0)]\xi(t_0)\| e^{-\alpha(t - t_0)}
  \qquad \forall t \in [t_0, \infty).$$ -/
theorem remark1_linearDecay_iff {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (τ α : ℝ) (hτ : 0 < τ) (hα : 0 < α)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    let pair := expTimeScalePair n τ α hτ hα
    (∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
      ∀ hf' : (∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        IsNormalFormSolution hn (sys.withDynamics f' hf')
          (fun s ↦ timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀ (x s) s τ) x
          (Set.Ico t₀ (t₀ + τ)) →
        ∃ σ ≥ (1 : ℝ), ∀ s ∈ Set.Ico t₀ (t₀ + τ),
          ‖x s‖ ≤ σ * ‖x t₀‖ * (1 - (s - t₀) / τ)) ↔
    (∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ ξ' t, t ∈ Set.Ici t₀ →
        fμ ξ' t ∈ sys.F (associatedState n (expTimeScalePair n τ α hτ hα).μ t₀ ξ' t)
          (associatedControl sys.g (expTimeScalePair n τ α hτ hα).μ π₀ t₀ ξ' t)
          ((expTimeScalePair n τ α hτ hα).μ (t - t₀) + t₀)) →
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        IsTransformedSolution hn (expTimeScalePair n τ α hτ hα).μ π₀ fμ t₀ ξ (Set.Ici t₀) →
        ∃ σ ≥ (1 : ℝ), ∀ t ∈ Set.Ici t₀,
          ‖associatedState n (expTimeScalePair n τ α hτ hα).μ t₀ (ξ t) t‖ ≤
            σ * ‖associatedState n (expTimeScalePair n τ α hτ hα).μ t₀ (ξ t₀) t₀‖ *
              Real.exp (-α * (t - t₀))) := by
  let pair := expTimeScalePair n τ α hτ hα
  let ζ : ℝ → ℝ := fun s ↦ 1 - s / τ
  have hcor := corollary1_stateBound hn sys t₀ ht₀ {τ} (fun _ ↦ pair.μ) (fun _ ↦ pair.κ)
    (fun _ hmem ↦ by obtain rfl := Set.mem_singleton_iff.mp hmem; exact pair.isClassM_μ)
    (fun _ hmem ↦ by obtain rfl := Set.mem_singleton_iff.mp hmem; exact pair.isClassK_κ)
    (fun _ hmem ↦ by obtain rfl := Set.mem_singleton_iff.mp hmem; exact pair.κ_comp_μ)
    (fun _ hmem ↦ by obtain rfl := Set.mem_singleton_iff.mp hmem; exact pair.μ_comp_κ)
    π₀ ζ
  simpa [pair, ζ, hτ.ne'] using hcor

/-- Ideal (exact) global prescribed-time attractivity at zero error $\varsigma = 0$
(Remark `\label{rem:1p}`): every closed-loop trajectory $x$ of `sys` under $\pi$ satisfies
$\lim_{t \to t_0 + \tau^-} \|x(t)\| = 0$ for every $\tau \in \mathcal{T}$. -/
def IsPrescribedTimeAttractive {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (t₀ : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ τ ∈ T, ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
    ∀ hf' : (∀ x u t, 0 ≤ t → f' x u t ∈ sys.F x u t),
    ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      IsNormalFormSolution hn (sys.withDynamics f' hf') (fun t ↦ π (x t) t τ) x
        (Set.Ico t₀ (t₀ + τ)) →
      Tendsto (fun t ↦ ‖x t‖) (nhdsWithin (t₀ + τ) (Set.Iio (t₀ + τ))) (nhds 0)

theorem isPrescribedTimeAttractive_def {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (t₀ : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ) (T : Set ℝ) :
    IsPrescribedTimeAttractive hn sys t₀ π T ↔
      ∀ τ ∈ T, ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
        ∀ hf' : (∀ x u t, 0 ≤ t → f' x u t ∈ sys.F x u t),
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          IsNormalFormSolution hn (sys.withDynamics f' hf') (fun t ↦ π (x t) t τ) x
            (Set.Ico t₀ (t₀ + τ)) →
          Tendsto (fun t ↦ ‖x t‖) (nhdsWithin (t₀ + τ) (Set.Iio (t₀ + τ))) (nhds 0) :=
  Iff.rfl

/-- **Remark 2**: practical prescribed-time attractivity with error
$\varsigma = 0$ coincides unconditionally with ideal prescribed-time attractivity
$\lim_{t \to t_0 + \tau^-} \|x(t)\| = 0$. -/
theorem isPrescribedTimeAttractive_iff_practical_zero {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ)
    (T : Set ℝ) :
    IsPracticallyPrescribedTimeAttractive hn sys t₀ π T 0 ↔
      IsPrescribedTimeAttractive hn sys t₀ π T := by
  rw [isPracticallyPrescribedTimeAttractive_def, isPrescribedTimeAttractive_def]
  constructor
  · intro hP τ hτ f' hf' x hx
    obtain ⟨l, hl0, hl⟩ := hP τ hτ f' hf' x hx
    have hge : 0 ≤ l := ge_of_tendsto hl (Eventually.of_forall fun _ ↦ norm_nonneg _)
    rwa [le_antisymm hl0 hge] at hl
  · intro hI τ hτ f' hf' x hx
    exact ⟨0, le_rfl, hI τ hτ f' hf' x hx⟩

/-- **Remark 2 & Corollary 3, item 2 at $\varsigma = 0$**:
the closed-loop system `(1)` is ideally prescribed-time attractive ($\lim_{t \to t_0 + \tau^-}
\|x(t)\| = 0$) if and only if every trajectory $\xi$ of the transformed system `(14)` satisfies
$\lim_{t \to \infty} \|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\| = 0$. -/
theorem corollary3_item2_ideal_attractive {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsPrescribedTimeAttractive hn sys t₀ (timeScaleController sys.g κ π₀ t₀) T ↔
      ∀ τ ∈ T, ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ ξ' t, t ∈ Set.Ici t₀ →
          fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
            (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
        ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
          IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
          Tendsto (fun t ↦ ‖associatedState n (μ τ) t₀ (ξ t) t‖) atTop (nhds 0) := by
  rw [← isPrescribedTimeAttractive_iff_practical_zero hn sys t₀
    (timeScaleController sys.g κ π₀ t₀) T,
    corollary3_item2_attractive hn sys t₀ ht₀ T μ κ hμ hκ hκμ hμκ π₀ 0,
    isTransformedPracticallyPrescribedTimeAttractive_def]
  refine forall₂_congr fun τ _ ↦ forall₂_congr fun _ _ ↦
    forall_congr' fun ξ ↦ forall_congr' fun _ ↦ ?_
  constructor
  · rintro ⟨l, hl0, hl⟩
    have hge : 0 ≤ l := ge_of_tendsto hl (Eventually.of_forall fun _ ↦ norm_nonneg _)
    rwa [le_antisymm hl0 hge] at hl
  · intro ht
    exact ⟨0, le_rfl, ht⟩

/-- **Algorithm 1** (`\label{alg:1}`, constructive prescribed-time controller synthesis):
given an $n$-dimensional normal-form system `sys`, objective $(h, \mathcal{H})$, initial time
$t_0 \ge 0$, horizon set $T$, mutual-inverse time-scale maps $(\mu_\tau, \kappa_\tau)$ (Steps 1
and 4), and an infinite-time feedback controller $\pi_0(\xi, t)$ achieving the transformed
objective `IsTransformedProblem1Solution` on $[t_0, \infty)$ (Steps 2–3), the synthesized
time-scale controller $\pi = \text{timeScaleController}\,\text{sys}.g\,\kappa\,\pi_0\,t_0$
solves Problem 1 on $[t_0, t_0 + \tau)$ for every $\tau \in T$. -/
theorem algorithm1_synthesis {n : ℕ} {E : Type*} (hn : 0 < n)
    (sys : NormalFormSystem n) (h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → E)
    (H : ℝ → Set E) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hπ₀ : IsTransformedProblem1Solution hn sys h H t₀ μ κ π₀ T x₀) :
    IsProblem1Solution hn sys h H t₀ (timeScaleController sys.g κ π₀ t₀) T x₀ :=
  (theorem1_timeScaleEquivalence hn sys h H t₀ ht₀ T μ κ hμ hκ hκμ hμκ π₀ x₀).mpr hπ₀

end RemarksAndAlgorithm

end Papers.arxiv_2112_08496

end
