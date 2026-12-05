module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Campos, D. Rabinovich, V. Akshay, J.
   Biamonte, "Training Saturation in Layerwise Quantum Approximate Optimisation",
   arXiv:2106.13814, https://arxiv.org/abs/2106.13814, DOI:
   https://doi.org/10.1103/PhysRevA.104.L030401. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13814.Overlap
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Necessary Saturation Conditions (`arXiv:2106.13814`, §4, Proposition 1)

Formalizes the derivative analysis at $\beta = 0$ (`main.tex:178`) and **Proposition 1**
(`prop_necesary_conditions`, `main.tex:179-189`), together with the contrapositive trainability
statement (`main.tex:203`), local sufficiency (`main.tex:245`), and counterexamples to the missing
factor of $2$ in the source second-derivative expression (`main.tex:178`).

## Main results

* `inner_ketZero_mixerHamiltonianOp_eq`, `inner_ketZero_pauliXOp_eq`: exact proportionality
  $A_1 = n^{-1/2} \langle 0^{\otimes n} | \mathcal{H}_x | \psi \rangle
  = n^{1/2} \langle 0^{\otimes n} | X_i | \psi \rangle$ (`main.tex:183`).
* `hasDerivWithinAt_layerMaxAmp_Ici_zero`, `hasDerivWithinAt_layerMaxAmp_Iic_zero`: one-sided
  derivatives $g'_+(0) = \sqrt{n} |A_1|$ and $g'_-(0) = -\sqrt{n} |A_1|$ (`main.tex:178`).
* `tendsto_layerMaxAmp_sub_div_sq`: exact second-order expansion
  $(g(\beta) - g(0)) / \beta^2 \to -\frac{n}{2} |A_0| + \sqrt{\binom{n}{2}} |A_2|$ when $A_1 = 0$.
* `hasDerivAt_deriv_layerMaxAmp_zero`: exact second derivative
  $g''(0) = -n |A_0| + 2 \sqrt{\binom{n}{2}} |A_2|$ when $A_1 = 0$ and $A_2 \ne 0$.
* `necessary_saturation_conditions_sharp`: sharp necessary conditions for local/global saturation:
  $A_1 = 0$ and $|A_2| \le \sqrt{\frac{n}{2(n-1)}} |A_0|$ ($n \ge 2$).
* `prop_necessary_conditions`: literal **Proposition 1** (`main.tex:179-189`), Eq.
  `\eqref{firt_cond}` and Eq. `\eqref{sec_cond}`
  ($|A_2| \le \sqrt{\frac{2n}{n-1}} |A_0|$).
* `trainable_of_violates_necessary_conditions`: contrapositive (`main.tex:203`).
* `isLocalMax_layerMaxAmp_zero_of_sharp`: local sufficiency (`main.tex:245`) under the sharp bound.
* `second_deriv_missing_two_counterexample`, `discussion_local_max_counterexample`: compiling
  counterexamples showing the missing factor of $2$ in `main.tex:178` and why local-maximum
  sufficiency in `main.tex:245` requires the sharp bound $\sqrt{\frac{n}{2(n-1)}}$.
-/

public section

noncomputable section

open Complex Filter Finset Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2106_13814

/-! ### 1. Proportionality Identities for $A_1$ (`main.tex:183`) -/

private lemma hammingNorm_single_one {n : ℕ} (i : Fin n) :
    hammingNorm (Pi.single (M := fun _ : Fin n ↦ ZMod 2) i (1 : ZMod 2)) = 1 := by
  simp only [hammingNorm]
  have hflt : (Finset.univ.filter fun j : Fin n ↦
      (Pi.single (M := fun _ : Fin n ↦ ZMod 2) i (1 : ZMod 2)) j ≠ 0) = {i} := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hflt, Finset.card_singleton]

/-- For any $n \ge 1$, symmetric state $\psi \in H_s$, and qubit index $i$,
$\langle 0^{\otimes n} | X_i | \psi \rangle = n^{-1/2} A_1$ (`main.tex:183`). -/
theorem inner_ketZero_pauliXOp_eq {n : ℕ} (hn : 1 ≤ n) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) (i : Fin n) :
    ⟪ketZero n, pauliXOp i ψ⟫_ℂ =
      ((Real.sqrt n : ℂ)⁻¹) * dickeCoeff ⟨1, by omega⟩ ψ := by
  rw [inner_ketZero_left, pauliXOp_apply_ofLp, zero_add,
    ofLp_eq_dickeCoeff_of_mem_symmetricSubspace hψ ⟨1, by omega⟩ (hammingNorm_single_one i)]
  simp [Nat.choose_one_right]

/-- For any $n \ge 1$ and symmetric state $\psi \in H_s$,
$\langle 0^{\otimes n} | \mathcal{H}_x | \psi \rangle = \sqrt{n} A_1$ (`main.tex:183`). -/
theorem inner_ketZero_mixerHamiltonianOp_eq {n : ℕ} (hn : 1 ≤ n) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) :
    ⟪ketZero n, mixerHamiltonianOp n ψ⟫_ℂ =
      (Real.sqrt n : ℂ) * dickeCoeff ⟨1, by omega⟩ ψ := by
  rw [mixerHamiltonianOp_apply, inner_sum]
  simp_rw [inner_ketZero_pauliXOp_eq hn hψ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne : (Real.sqrt n : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hn_pos).ne'
  have hsq : (n : ℂ) = (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hn_pos.le, Complex.ofReal_natCast]
  rw [hsq, mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Equivalence of the three vanishing conditions in Eq. `\eqref{firt_cond}` (`main.tex:183`). -/
theorem dickeCoeff_one_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) :
    (dickeCoeff ⟨1, by omega⟩ ψ = 0 ↔ ⟪ketZero n, mixerHamiltonianOp n ψ⟫_ℂ = 0) ∧
    (dickeCoeff ⟨1, by omega⟩ ψ = 0 ↔ ∀ i : Fin n, ⟪ketZero n, pauliXOp i ψ⟫_ℂ = 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne : (Real.sqrt n : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hn_pos).ne'
  constructor
  · rw [inner_ketZero_mixerHamiltonianOp_eq hn hψ, mul_eq_zero]
    simp [hne]
  · constructor
    · intro h i; rw [inner_ketZero_pauliXOp_eq hn hψ i, h, mul_zero]
    · intro h
      have hi := h ⟨0, by omega⟩
      rw [inner_ketZero_pauliXOp_eq hn hψ ⟨0, by omega⟩, mul_eq_zero] at hi
      exact hi.resolve_left (inv_ne_zero hne)

/-! ### 2. First- and Second-Order Calculus of $g(\beta)$ at $\beta = 0$ (`main.tex:178`) -/

private def sinQuot1 {n : ℕ} (ψ : QubitSpace n) (β : ℝ) : ℂ :=
  ∑ k : Fin n,
    (Real.cos β : ℂ) ^ (n - (k.1 + 1)) * (-Complex.I) ^ (k.1 + 1) *
      (Real.sin β : ℂ) ^ k.1 * dickeCoeff k.succ ψ * (Real.sqrt (n.choose (k.1 + 1)) : ℂ)

private lemma dickeSinSum_eq_sin_mul_sinQuot1 {n : ℕ} (ψ : QubitSpace n) (β : ℝ) :
    dickeSinSum ψ β = (Real.sin β : ℂ) * sinQuot1 ψ β :=
  dickeSinSum_eq_sin_mul_sum ψ β

private lemma continuous_sum_fin {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {ι : Type*} (s : Finset ι) (f : ι → ℝ → α)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuous_sinQuot1 {n : ℕ} (ψ : QubitSpace n) : Continuous (sinQuot1 ψ) := by
  unfold sinQuot1
  refine continuous_sum_fin _ _ fun k _ ↦ ?_
  have hcos : Continuous (fun β : ℝ ↦ (Real.cos β : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_cos
  have hsin : Continuous (fun β : ℝ ↦ (Real.sin β : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_sin
  exact (((hcos.pow _).mul continuous_const).mul (hsin.pow _)).mul continuous_const |>.mul
    continuous_const

private lemma sinQuot1_zero {n : ℕ} (hn : 1 ≤ n) (ψ : QubitSpace n) :
    sinQuot1 ψ 0 = (-Complex.I) * dickeCoeff ⟨1, by omega⟩ ψ * (Real.sqrt n : ℂ) := by
  rw [sinQuot1, Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
  · simp [Nat.choose_one_right]
  · intro k _ hk
    have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [zero_pow hk0]
  · intro h; exact (h (mem_univ _)).elim

private lemma tendsto_sin_div_zero :
    Tendsto (fun β : ℝ ↦ Real.sin β / β) (𝓝[≠] 0) (𝓝 1) := by
  have h := Real.hasDerivAt_sin 0
  rw [hasDerivAt_iff_tendsto_slope_zero] at h
  simpa [slope_def_field, Real.sin_zero, Real.cos_zero, smul_eq_mul, div_eq_inv_mul] using h

private lemma tendsto_one_sub_cos_div_sq_zero :
    Tendsto (fun β : ℝ ↦ (1 - Real.cos β) / β ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
  have hhalf : Tendsto (fun β : ℝ ↦ β / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using
        ((continuous_id.div_const (2 : ℝ)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact div_ne_zero hβ (by norm_num)
  have hsin := (tendsto_sin_div_zero.comp hhalf).pow 2
  have hmul : Tendsto (fun β : ℝ ↦ (1 / 2 : ℝ) * (Real.sin (β / 2) / (β / 2)) ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
    simpa using tendsto_const_nhds.mul hsin
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have hcos : 1 - Real.cos β = 2 * Real.sin (β / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (β / 2)
    have hsin2 := Real.sin_sq_add_cos_sq (β / 2)
    have hmul2 : 2 * (β / 2) = β := by ring
    rw [hmul2] at h2
    linarith
  rw [hcos]
  field_simp [hβ]

private lemma tendsto_cos_pow_sub_one_div_sq (n : ℕ) :
    Tendsto (fun β : ℝ ↦ (Real.cos β ^ n - 1) / β ^ 2) (𝓝[≠] 0) (𝓝 (-(n : ℝ) / 2)) := by
  have hgeom : Tendsto (fun β : ℝ ↦ ∑ j ∈ Finset.range n, Real.cos β ^ j)
      (𝓝[≠] 0) (𝓝 (n : ℝ)) := by
    have hcont : Continuous (fun β : ℝ ↦ ∑ j ∈ Finset.range n, Real.cos β ^ j) :=
      continuous_sum_fin _ _ fun j _ ↦ Real.continuous_cos.pow j
    have h0 : Tendsto (fun β : ℝ ↦ ∑ j ∈ Finset.range n, Real.cos β ^ j) (𝓝[≠] 0)
        (𝓝 (∑ j ∈ Finset.range n, Real.cos 0 ^ j)) :=
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.cos_zero] using h0
  have hprod := (tendsto_one_sub_cos_div_sq_zero.neg).mul hgeom
  have hlim : -(1 / 2 : ℝ) * (n : ℝ) = -(n : ℝ) / 2 := by ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β _
  have hfac : Real.cos β ^ n - 1 = -(1 - Real.cos β) * ∑ j ∈ Finset.range n, Real.cos β ^ j := by
    have hg := geom_sum_mul (Real.cos β) n
    linarith
  rw [hfac]
  ring

private lemma hasDerivAt_abs_cos_pow_zero (n : ℕ) :
    HasDerivAt (fun β : ℝ ↦ |Real.cos β| ^ n) 0 0 := by
  have hbase : HasDerivAt (fun β : ℝ ↦ Real.cos β ^ n) 0 0 := by
    have h := (Real.hasDerivAt_cos 0).fun_pow n
    simpa [Real.sin_zero] using h
  refine hbase.congr_of_eventuallyEq ?_
  have hpos : ∀ᶠ β in 𝓝 (0 : ℝ), 0 < Real.cos β :=
    Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by simp))
  filter_upwards [hpos] with β hβ
  rw [abs_of_pos hβ]

/-- Right derivative of $g(\beta) = \mathrm{layerMaxAmp}\ \psi\ \beta$ at $\beta = 0$
(`main.tex:178`): $g'_+(0) = \sqrt{n} |A_1|$ for $n \ge 1$ and $\psi \in H_s$. -/
theorem hasDerivWithinAt_layerMaxAmp_Ici_zero {n : ℕ} (hn : 1 ≤ n) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) :
    HasDerivWithinAt (layerMaxAmp ψ)
      (Real.sqrt n * ‖dickeCoeff ⟨1, by omega⟩ ψ‖) (Set.Ici 0) 0 := by
  have hfun : layerMaxAmp ψ =
      fun β ↦ |Real.cos β| ^ n * ‖dickeCoeff 0 ψ‖ + ‖dickeSinSum ψ β‖ :=
    funext (layerMaxAmp_eq hψ)
  rw [hfun]
  have h1 : HasDerivWithinAt (fun β ↦ |Real.cos β| ^ n * ‖dickeCoeff 0 ψ‖) 0 (Set.Ici 0) 0 := by
    simpa using ((hasDerivAt_abs_cos_pow_zero n).mul_const ‖dickeCoeff 0 ψ‖).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun β ↦ ‖dickeSinSum ψ β‖)
      (Real.sqrt n * ‖dickeCoeff ⟨1, by omega⟩ ψ‖) (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hslope :
        Tendsto (fun β : ℝ ↦ (Real.sin β / β) * ‖sinQuot1 ψ β‖)
          (𝓝[>] 0) (𝓝 (Real.sqrt n * ‖dickeCoeff ⟨1, by omega⟩ ψ‖)) := by
      have hs : Tendsto (fun β : ℝ ↦ Real.sin β / β) (𝓝[>] 0) (𝓝 1) :=
        tendsto_sin_div_zero.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
      have hq : Tendsto (fun β : ℝ ↦ ‖sinQuot1 ψ β‖) (𝓝[>] 0)
          (𝓝 (Real.sqrt n * ‖dickeCoeff ⟨1, by omega⟩ ψ‖)) := by
        have hc : Tendsto (fun β : ℝ ↦ ‖sinQuot1 ψ β‖) (𝓝[>] 0) (𝓝 ‖sinQuot1 ψ 0‖) :=
          ((continuous_sinQuot1 ψ).norm.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
        rw [sinQuot1_zero hn ψ, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm] at hc
        exact hc
      simpa using hs.mul hq
    have hgt : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
      ext x; simp [lt_iff_le_and_ne, eq_comm]
    rw [hgt]
    refine hslope.congr' ?_
    have hsmall : Set.Ioo (0 : ℝ) Real.pi ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT Real.pi_pos
    filter_upwards [hsmall] with β hβ
    have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
    rw [slope_def_field, dickeSinSum_zero, norm_zero, sub_zero, sub_zero,
      dickeSinSum_eq_sin_mul_sinQuot1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hsin_pos.le]
    ring
  simpa using h1.fun_add h2

/-- Left derivative of $g(\beta) = \mathrm{layerMaxAmp}\ \psi\ \beta$ at $\beta = 0$:
$g'_-(0) = -\sqrt{n} |A_1|$ for $n \ge 1$ and $\psi \in H_s$. -/
theorem hasDerivWithinAt_layerMaxAmp_Iic_zero {n : ℕ} (hn : 1 ≤ n) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) :
    HasDerivWithinAt (layerMaxAmp ψ)
      (-(Real.sqrt n * ‖dickeCoeff ⟨1, by omega⟩ ψ‖)) (Set.Iic 0) 0 := by
  have hfun : layerMaxAmp ψ =
      fun β ↦ |Real.cos β| ^ n * ‖dickeCoeff 0 ψ‖ + ‖dickeSinSum ψ β‖ :=
    funext (layerMaxAmp_eq hψ)
  rw [hfun]
  have h1 : HasDerivWithinAt (fun β ↦ |Real.cos β| ^ n * ‖dickeCoeff 0 ψ‖) 0 (Set.Iic 0) 0 := by
    simpa using ((hasDerivAt_abs_cos_pow_zero n).mul_const ‖dickeCoeff 0 ψ‖).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun β ↦ ‖dickeSinSum ψ β‖)
      (-(Real.sqrt n * ‖dickeCoeff ⟨1, by omega⟩ ψ‖)) (Set.Iic 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hslope :
        Tendsto (fun β : ℝ ↦ -(Real.sin β / β) * ‖sinQuot1 ψ β‖)
          (𝓝[<] 0) (𝓝 (-(Real.sqrt n * ‖dickeCoeff ⟨1, by omega⟩ ψ‖))) := by
      have hs : Tendsto (fun β : ℝ ↦ -(Real.sin β / β)) (𝓝[<] 0) (𝓝 (-1)) :=
        (tendsto_sin_div_zero.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_lt hx)).neg
      have hq : Tendsto (fun β : ℝ ↦ ‖sinQuot1 ψ β‖) (𝓝[<] 0)
          (𝓝 (Real.sqrt n * ‖dickeCoeff ⟨1, by omega⟩ ψ‖)) := by
        have hc : Tendsto (fun β : ℝ ↦ ‖sinQuot1 ψ β‖) (𝓝[<] 0) (𝓝 ‖sinQuot1 ψ 0‖) :=
          ((continuous_sinQuot1 ψ).norm.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
        rw [sinQuot1_zero hn ψ, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm] at hc
        exact hc
      simpa using hs.mul hq
    have hlt : Set.Iic (0 : ℝ) \ {0} = Set.Iio (0 : ℝ) := by
      ext x; simp [lt_iff_le_and_ne]
    rw [hlt]
    refine hslope.congr' ?_
    have hsmall : Set.Ioo (-Real.pi) (0 : ℝ) ∈ 𝓝[<] (0 : ℝ) :=
      Ioo_mem_nhdsLT (neg_lt_zero.mpr Real.pi_pos)
    filter_upwards [hsmall] with β hβ
    have hsin_neg : Real.sin β < 0 := by
      have hp := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hβ.2) (by linarith [hβ.1])
      rw [Real.sin_neg] at hp; linarith
    rw [slope_def_field, dickeSinSum_zero, norm_zero, sub_zero, sub_zero,
      dickeSinSum_eq_sin_mul_sinQuot1, norm_mul, Complex.norm_real,
      Real.norm_of_nonpos hsin_neg.le]
    ring
  simpa using h1.fun_add h2

/-- When $A_1 = 0$, $g(\beta)$ is two-sided differentiable at $\beta = 0$ with $g'(0) = 0$. -/
theorem hasDerivAt_layerMaxAmp_zero_of_dickeCoeff_one_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {ψ : QubitSpace n} (hψ : ψ ∈ symmetricSubspace n)
    (hA1 : dickeCoeff ⟨1, by omega⟩ ψ = 0) :
    HasDerivAt (layerMaxAmp ψ) 0 0 := by
  have hr := hasDerivWithinAt_layerMaxAmp_Ici_zero hn hψ
  have hl := hasDerivWithinAt_layerMaxAmp_Iic_zero hn hψ
  rw [hA1, norm_zero, mul_zero] at hr hl
  rw [neg_zero] at hl
  have hu : Set.Ici (0 : ℝ) ∪ Set.Iic (0 : ℝ) = Set.univ := by
    ext x; simp
  exact hasDerivWithinAt_univ.mp (hu ▸ hr.union hl)

private def sinQuot2 {n : ℕ} (ψ : QubitSpace n) (β : ℝ) : ℂ :=
  ∑ j : Fin (n - 1),
    (Real.cos β : ℂ) ^ (n - (j.1 + 2)) * (-Complex.I) ^ (j.1 + 2) *
      (Real.sin β : ℂ) ^ j.1 *
      dickeCoeff ⟨j.1 + 2, by omega⟩ ψ * (Real.sqrt (n.choose (j.1 + 2)) : ℂ)

private lemma dickeSinSum_eq_sin_sq_mul_sinQuot2 {n : ℕ} (hn : 1 ≤ n) {ψ : QubitSpace n}
    (hA1 : dickeCoeff ⟨1, by omega⟩ ψ = 0) (β : ℝ) :
    dickeSinSum ψ β = ((Real.sin β : ℂ) ^ 2) * sinQuot2 ψ β :=
  dickeSinSum_eq_sin_sq_mul_sum hn hA1 β

private lemma continuous_sinQuot2 {n : ℕ} (ψ : QubitSpace n) : Continuous (sinQuot2 ψ) := by
  unfold sinQuot2
  refine continuous_sum_fin _ _ fun j _ ↦ ?_
  have hcos : Continuous (fun β : ℝ ↦ (Real.cos β : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_cos
  have hsin : Continuous (fun β : ℝ ↦ (Real.sin β : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_sin
  exact (((hcos.pow _).mul continuous_const).mul (hsin.pow _)).mul continuous_const |>.mul
    continuous_const

private lemma sinQuot2_zero {n : ℕ} (hn : 2 ≤ n) (ψ : QubitSpace n) :
    sinQuot2 ψ 0 = -(dickeCoeff ⟨2, by omega⟩ ψ * (Real.sqrt (n.choose 2) : ℂ)) := by
  rw [sinQuot2, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n - 1))]
  · simp [pow_two]
  · intro j _ hj
    have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [zero_pow hj0]
  · intro h; exact (h (mem_univ _)).elim

/-- Exact second-order asymptotic expansion of $g(\beta) = \mathrm{layerMaxAmp}\ \psi\ \beta$ at
$\beta = 0$ when $A_1 = 0$ ($n \ge 2$):
$$\lim_{\beta \to 0} \frac{g(\beta) - g(0)}{\beta^2}
  = -\frac{n}{2} |A_0| + \sqrt{\binom{n}{2}} |A_2|.$$ -/
theorem tendsto_layerMaxAmp_sub_div_sq {n : ℕ} (hn : 2 ≤ n) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) (hA1 : dickeCoeff ⟨1, by omega⟩ ψ = 0) :
    Tendsto (fun β : ℝ ↦ (layerMaxAmp ψ β - layerMaxAmp ψ 0) / β ^ 2) (𝓝[≠] 0)
      (𝓝 (-(n : ℝ) / 2 * ‖dickeCoeff 0 ψ‖ +
        Real.sqrt (n.choose 2) * ‖dickeCoeff ⟨2, by omega⟩ ψ‖)) := by
  have h1 : Tendsto (fun β : ℝ ↦ ((Real.cos β ^ n - 1) / β ^ 2) * ‖dickeCoeff 0 ψ‖)
      (𝓝[≠] 0) (𝓝 (-(n : ℝ) / 2 * ‖dickeCoeff 0 ψ‖)) :=
    (tendsto_cos_pow_sub_one_div_sq n).mul_const _
  have h2 : Tendsto (fun β : ℝ ↦ (Real.sin β / β) ^ 2 * ‖sinQuot2 ψ β‖)
      (𝓝[≠] 0) (𝓝 (Real.sqrt (n.choose 2) * ‖dickeCoeff ⟨2, by omega⟩ ψ‖)) := by
    have hs := tendsto_sin_div_zero.pow 2
    have hq : Tendsto (fun β : ℝ ↦ ‖sinQuot2 ψ β‖) (𝓝[≠] 0)
        (𝓝 (Real.sqrt (n.choose 2) * ‖dickeCoeff ⟨2, by omega⟩ ψ‖)) := by
      have hc : Tendsto (fun β : ℝ ↦ ‖sinQuot2 ψ β‖) (𝓝[≠] 0) (𝓝 ‖sinQuot2 ψ 0‖) :=
        ((continuous_sinQuot2 ψ).norm.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      rw [sinQuot2_zero hn ψ, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm] at hc
      exact hc
    simpa using hs.mul hq
  refine (h1.add h2).congr' ?_
  have hpos : ∀ᶠ β in 𝓝[≠] (0 : ℝ), 0 < Real.cos β :=
    (Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by simp))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hpos, self_mem_nhdsWithin] with β hcos hβ
  rw [layerMaxAmp_eq hψ β, layerMaxAmp_zero, ← dickeCoeff_zero, abs_of_pos hcos,
    dickeSinSum_eq_sin_sq_mul_sinQuot2 (by omega) hA1 β, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  field_simp [hβ]
  ring

private lemma hasDerivAt_sinQuot2 {n : ℕ} (ψ : QubitSpace n) :
    ∃ d : ℝ → ℂ, Continuous d ∧ ∀ β : ℝ, HasDerivAt (sinQuot2 ψ) (d β) β := by
  let f : Fin (n - 1) → ℝ → ℂ := fun j β ↦
    (Real.cos β : ℂ) ^ (n - (j.1 + 2)) * (-Complex.I) ^ (j.1 + 2) *
      (Real.sin β : ℂ) ^ j.1 *
      dickeCoeff ⟨j.1 + 2, by omega⟩ ψ * (Real.sqrt (n.choose (j.1 + 2)) : ℂ)
  have hterm : ∀ j : Fin (n - 1), ∃ dj : ℝ →
    ℂ, Continuous dj ∧ ∀ β : ℝ, HasDerivAt (f j) (dj β) β := by
    intro j
    let a : ℝ → ℂ := fun β ↦ (Real.cos β : ℂ) ^ (n - (j.1 + 2))
    let b : ℝ → ℂ := fun β ↦ (Real.sin β : ℂ) ^ j.1
    let c : ℂ := (-Complex.I) ^ (j.1 + 2) * dickeCoeff ⟨j.1 + 2, by omega⟩ ψ *
      (Real.sqrt (n.choose (j.1 + 2)) : ℂ)
    let da : ℝ → ℂ := fun β ↦
      ((n - (j.1 + 2) : ℕ) : ℂ) * (Real.cos β : ℂ) ^ (n - (j.1 + 2) - 1) * (-(Real.sin β : ℂ))
    let db : ℝ → ℂ := fun β ↦
      ((j.1 : ℕ) : ℂ) * (Real.sin β : ℂ) ^ (j.1 - 1) * (Real.cos β : ℂ)
    have ha : ∀ β, HasDerivAt a (da β) β := fun β ↦ by
      have hc1 : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-(Real.sin β : ℂ)) β := by
        simpa using (Real.hasDerivAt_cos β).ofReal_comp
      exact hc1.pow (n - (j.1 + 2))
    have hb : ∀ β, HasDerivAt b (db β) β := fun β ↦ by
      have hs1 : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (Real.cos β : ℂ) β := by
        simpa using (Real.hasDerivAt_sin β).ofReal_comp
      exact hs1.pow j.1
    refine ⟨fun β ↦ (da β * b β + a β * db β) * c, ?_, fun β ↦ ?_⟩
    · have hcos : Continuous (fun β : ℝ ↦ (Real.cos β : ℂ)) :=
        Complex.continuous_ofReal.comp Real.continuous_cos
      have hsin : Continuous (fun β : ℝ ↦ (Real.sin β : ℂ)) :=
        Complex.continuous_ofReal.comp Real.continuous_sin
      have hda : Continuous da :=
        (continuous_const.mul (hcos.pow _)).mul hsin.neg
      have hdb : Continuous db :=
        (continuous_const.mul (hsin.pow _)).mul hcos
      exact ((hda.mul (hsin.pow _)).add ((hcos.pow _).mul hdb)).mul continuous_const
    · have hmul := ((ha β).mul (hb β)).mul_const c
      refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [f, a, b, c, Pi.mul_apply]; ring
  choose dj hdj_cont hdj_deriv using hterm
  refine ⟨fun β ↦ ∑ j : Fin (n - 1), dj j β, continuous_sum_fin _ _ fun j _ ↦ hdj_cont j,
    fun β ↦ HasDerivAt.fun_sum fun j _ ↦ hdj_deriv j β⟩

/-- Exact second derivative of $g(\beta) = \mathrm{layerMaxAmp}\ \psi\ \beta$ at $\beta = 0$ when
$A_1 = 0$ and $A_2 \ne 0$ ($n \ge 2$):
$$g''(0) = -n |A_0| + 2 \sqrt{\binom{n}{2}} |A_2|,$$
correcting the missing factor of $2$ in `main.tex:178`. -/
theorem hasDerivAt_deriv_layerMaxAmp_zero {n : ℕ} (hn : 2 ≤ n) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) (hA1 : dickeCoeff ⟨1, by omega⟩ ψ = 0)
    (hA2 : dickeCoeff ⟨2, by omega⟩ ψ ≠ 0) :
    HasDerivAt (deriv (layerMaxAmp ψ))
      (-(n : ℝ) * ‖dickeCoeff 0 ψ‖ +
        2 * Real.sqrt (n.choose 2) * ‖dickeCoeff ⟨2, by omega⟩ ψ‖) 0 := by
  obtain ⟨dQ, hdQ_cont, hdQ⟩ := hasDerivAt_sinQuot2 ψ
  let h : ℝ → ℝ := fun β ↦ ‖sinQuot2 ψ β‖
  let f : ℝ → ℝ := fun β ↦ (sinQuot2 ψ β).re ^ 2 + (sinQuot2 ψ β).im ^ 2
  let df : ℝ → ℝ := fun β ↦
    2 * (sinQuot2 ψ β).re * (dQ β).re + 2 * (sinQuot2 ψ β).im * (dQ β).im
  have hf_deriv : ∀ β, HasDerivAt f (df β) β := fun β ↦ by
    have hre : HasDerivAt (fun t ↦ (sinQuot2 ψ t).re) (dQ β).re β :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt β (hdQ β)
    have him : HasDerivAt (fun t ↦ (sinQuot2 ψ t).im) (dQ β).im β :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt β (hdQ β)
    have h1 : HasDerivAt (fun t ↦ (sinQuot2 ψ t).re ^ 2) (2 * (sinQuot2 ψ β).re * (dQ β).re) β := by
      simpa [mul_assoc] using hre.fun_pow 2
    have h2 : HasDerivAt (fun t ↦ (sinQuot2 ψ t).im ^ 2) (2 * (sinQuot2 ψ β).im * (dQ β).im) β := by
      simpa [mul_assoc] using him.fun_pow 2
    exact h1.fun_add h2
  have hf_eq : ∀ β, f β = ‖sinQuot2 ψ β‖ ^ 2 := fun β ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [f, sq]
  have hf0_pos : 0 < f 0 := by
    rw [hf_eq, sinQuot2_zero hn ψ, norm_neg, norm_mul]
    have hch : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have hrt : 0 < ‖(Real.sqrt (n.choose 2) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_pos.mpr hch
    exact sq_pos_of_pos (mul_pos (norm_pos_iff.mpr hA2) hrt)
  have hf_cont : Continuous f := by
    have hc := continuous_sinQuot2 ψ
    exact ((Complex.continuous_re.comp hc).pow 2).add ((Complex.continuous_im.comp hc).pow 2)
  have hdf_cont : Continuous df := by
    have hc := continuous_sinQuot2 ψ
    exact ((continuous_const.mul (Complex.continuous_re.comp hc)).mul
        (Complex.continuous_re.comp hdQ_cont)).add
      ((continuous_const.mul (Complex.continuous_im.comp hc)).mul
        (Complex.continuous_im.comp hdQ_cont))
  have hh_eq : ∀ β, h β = Real.sqrt (f β) := fun β ↦ by
    rw [hf_eq, Real.sqrt_sq (norm_nonneg _)]
  let dh : ℝ → ℝ := fun β ↦ df β / (2 * Real.sqrt (f β))
  have hpos_nhds : ∀ᶠ β in 𝓝 (0 : ℝ), 0 < Real.cos β ∧ 0 < f β :=
    (Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by simp))).and
      (hf_cont.continuousAt.eventually (lt_mem_nhds hf0_pos))
  let g1 : ℝ → ℝ := fun β ↦
    (-(n : ℝ) * Real.cos β ^ (n - 1) * Real.sin β) * ‖dickeCoeff 0 ψ‖ +
      (2 * Real.sin β * Real.cos β * Real.sqrt (f β) + Real.sin β ^ 2 * dh β)
  have hderiv_ev : deriv (layerMaxAmp ψ) =ᶠ[𝓝 0] g1 := by
    filter_upwards [hpos_nhds.eventually_nhds] with β hβ_nhds
    have hβ := hβ_nhds.self_of_nhds
    have hloc : layerMaxAmp ψ =ᶠ[𝓝 β]
        fun t ↦ Real.cos t ^ n * ‖dickeCoeff 0 ψ‖ + Real.sin t ^ 2 * Real.sqrt (f t) := by
      filter_upwards [hβ_nhds] with t ht
      rw [layerMaxAmp_eq hψ t, abs_of_pos ht.1,
        dickeSinSum_eq_sin_sq_mul_sinQuot2 (by omega) hA1 t, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, ← hh_eq t]
    have hd1 : HasDerivAt (fun t ↦ Real.cos t ^ n * ‖dickeCoeff 0 ψ‖)
        ((-(n : ℝ) * Real.cos β ^ (n - 1) * Real.sin β) * ‖dickeCoeff 0 ψ‖) β := by
      have hc := ((Real.hasDerivAt_cos β).pow n).mul_const ‖dickeCoeff 0 ψ‖
      convert hc using 1; ring
    have hd_sqrt : HasDerivAt (fun t ↦ Real.sqrt (f t)) (dh β) β := by
      simpa [dh, div_eq_inv_mul, mul_comm] using (hf_deriv β).sqrt hβ.2.ne'
    have hd_sin2 : HasDerivAt (fun t ↦ Real.sin t ^ 2) (2 * Real.sin β * Real.cos β) β := by
      have hs := (Real.hasDerivAt_sin β).pow 2
      convert hs using 1; ring
    have hd2 : HasDerivAt (fun t ↦ Real.sin t ^ 2 * Real.sqrt (f t))
        (2 * Real.sin β * Real.cos β * Real.sqrt (f β) + Real.sin β ^ 2 * dh β) β :=
      hd_sin2.mul hd_sqrt
    exact (hd1.add hd2).congr_of_eventuallyEq hloc |>.deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hderiv_ev
  have hd_t1 : HasDerivAt (fun β ↦ (-(n : ℝ) * Real.cos β ^ (n -
    1) * Real.sin β) * ‖dickeCoeff 0 ψ‖)
      (-(n : ℝ) * ‖dickeCoeff 0 ψ‖) 0 := by
    have hA : HasDerivAt (fun β ↦ -(n : ℝ) * Real.cos β ^ (n - 1)) 0 0 := by
      have h := ((Real.hasDerivAt_cos 0).pow (n - 1)).const_mul (-(n : ℝ))
      simpa [Real.sin_zero] using h
    have hmul := (hA.mul (Real.hasDerivAt_sin 0)).mul_const ‖dickeCoeff 0 ψ‖
    simpa [Real.cos_zero, Real.sin_zero] using hmul
  have hd_t2 : HasDerivAt (fun β ↦ 2 * Real.sin β * Real.cos β * Real.sqrt (f β))
      (2 * Real.sqrt (n.choose 2) * ‖dickeCoeff ⟨2, by omega⟩ ψ‖) 0 := by
    have hrest : ContinuousAt (fun β ↦ Real.cos β * Real.sqrt (f β)) 0 :=
      (Real.continuous_cos.mul (Real.continuous_sqrt.comp hf_cont)).continuousAt
    have hmul : HasDerivAt (fun β ↦ (2 * Real.sin β) * (Real.cos β * Real.sqrt (f β)))
        (2 * (Real.cos 0 * Real.sqrt (f 0))) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h1 : Tendsto (fun t : ℝ ↦ (2 * (Real.sin t / t)) * (Real.cos t * Real.sqrt (f t)))
          (𝓝[≠] 0) (𝓝 (2 * (Real.cos 0 * Real.sqrt (f 0)))) := by
        simpa [mul_one] using
          (tendsto_const_nhds.mul tendsto_sin_div_zero).mul
            (hrest.tendsto.mono_left nhdsWithin_le_nhds)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [zero_add, Real.sin_zero, mul_zero, zero_mul, sub_zero, smul_eq_mul]
      field_simp [ht]
    have hval0 : Real.sqrt (f 0) = Real.sqrt (n.choose 2) * ‖dickeCoeff ⟨2, by omega⟩ ψ‖ := by
      rw [← hh_eq 0]
      simp [h, sinQuot2_zero hn ψ, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    have hrew : (fun β ↦ 2 * Real.sin β * Real.cos β * Real.sqrt (f β)) =
        fun β ↦ (2 * Real.sin β) * (Real.cos β * Real.sqrt (f β)) := funext fun β ↦ by ring
    rw [hrew]
    simpa [Real.cos_zero, hval0, mul_assoc] using hmul
  have hd_t3 : HasDerivAt (fun β ↦ Real.sin β ^ 2 * dh β) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hdh_cont : ContinuousAt dh 0 := by
      refine hdf_cont.continuousAt.div ?_ (by positivity)
      exact continuous_const.continuousAt.mul
        (Real.continuous_sqrt.continuousAt.comp hf_cont.continuousAt)
    have hlim : Tendsto (fun t : ℝ ↦ Real.sin t * (Real.sin t / t) * dh t) (𝓝[≠] 0) (𝓝 0) := by
      have hs0 : Tendsto Real.sin (𝓝[≠] 0) (𝓝 0) := by
        simpa [Real.sin_zero] using
          (Real.continuous_sin.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (hs0.mul tendsto_sin_div_zero).mul (hdh_cont.tendsto.mono_left nhdsWithin_le_nhds)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, Real.sin_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero,
      smul_eq_mul]
    field_simp [ht]
  have hsum := hd_t1.fun_add (hd_t2.fun_add hd_t3)
  simpa [g1, add_zero] using hsum

/-! ### 3. Proposition 1: Necessary Saturation Conditions (`main.tex:179-204`, `245`) -/

private lemma sharp_const_eq {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (n.choose 2) * Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) - 1))) = (n : ℝ) / 2 := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    rw [Nat.cast_div hdiv (by norm_num), Nat.cast_mul, hsub, Nat.cast_ofNat]
  rw [← Real.sqrt_mul (by positivity), hch]
  have hprod : (n : ℝ) * ((n : ℝ) - 1) / 2 * ((n : ℝ) / (2 * ((n : ℝ) - 1))) =
    ((n : ℝ) / 2) ^ 2 := by
    field_simp [hn1.ne']
  rw [hprod, Real.sqrt_sq (by positivity)]

/-- Sharp necessary condition for a local maximum of $g(\beta) = \mathrm{layerMaxAmp}\ \psi\ \beta$
at $\beta = 0$: if $0$ is a local maximum on $[0, \infty)$ (or on $\mathbb{R}$), then
$A_1 = 0$ (for $n \ge 1$) and $|A_2| \le \sqrt{\frac{n}{2(n-1)}} |A_0|$ (for $n \ge 2$). -/
theorem necessary_localMax_conditions_sharp {n : ℕ} (hn : 2 ≤ n) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) (hmax : IsLocalMaxOn (layerMaxAmp ψ) (Set.Ici 0) 0) :
    dickeCoeff ⟨1, by omega⟩ ψ = 0 ∧
      ‖dickeCoeff ⟨2, by omega⟩ ψ‖ ≤
        Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) - 1))) * ‖⟪ketZero n, ψ⟫_ℂ‖ := by
  have hn1 : 1 ≤ n := by omega
  have hA1 : dickeCoeff ⟨1, by omega⟩ ψ = 0 := by
    have hd := hasDerivWithinAt_layerMaxAmp_Ici_zero hn1 hψ
    have hle : Real.sqrt n * ‖dickeCoeff ⟨1, by omega⟩ ψ‖ ≤ 0 := by
      have hslope : Tendsto (slope (layerMaxAmp ψ) 0) (𝓝[>] 0)
          (𝓝 (Real.sqrt n * ‖dickeCoeff ⟨1, by omega⟩ ψ‖)) := by
        rw [hasDerivWithinAt_iff_tendsto_slope] at hd
        have hgt : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
          ext x; simp [lt_iff_le_and_ne, eq_comm]
        rwa [hgt] at hd
      have hev : ∀ᶠ β in 𝓝[>] (0 : ℝ), slope (layerMaxAmp ψ) 0 β ≤ 0 := by
        have hmem : ∀ᶠ β in 𝓝[>] (0 : ℝ), layerMaxAmp ψ β ≤ layerMaxAmp ψ 0 :=
          hmax.filter_mono (nhdsWithin_mono 0 fun _ hx ↦ le_of_lt hx)
        filter_upwards [hmem, self_mem_nhdsWithin] with β hβ hβpos
        rw [slope_def_field, sub_zero]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβ) hβpos.le
      exact le_of_tendsto hslope hev
    have hrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
    have hnorm0 : ‖dickeCoeff ⟨1, by omega⟩ ψ‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hrt
    exact norm_le_zero_iff.mp hnorm0
  refine ⟨hA1, ?_⟩
  have hlim : Tendsto (fun β : ℝ ↦ (layerMaxAmp ψ β - layerMaxAmp ψ 0) / β ^ 2) (𝓝[>] 0)
      (𝓝 (-(n : ℝ) / 2 * ‖dickeCoeff 0 ψ‖ +
        Real.sqrt (n.choose 2) * ‖dickeCoeff ⟨2, by omega⟩ ψ‖)) :=
    (tendsto_layerMaxAmp_sub_div_sq hn hψ hA1).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hev : ∀ᶠ β in 𝓝[>] (0 : ℝ), (layerMaxAmp ψ β - layerMaxAmp ψ 0) / β ^ 2 ≤ 0 := by
    have hmem : ∀ᶠ β in 𝓝[>] (0 : ℝ), layerMaxAmp ψ β ≤ layerMaxAmp ψ 0 :=
      hmax.filter_mono (nhdsWithin_mono 0 fun _ hx ↦ le_of_lt hx)
    filter_upwards [hmem] with β hβ
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβ) (sq_nonneg β)
  have hle0 : -(n : ℝ) / 2 * ‖dickeCoeff 0 ψ‖ +
      Real.sqrt (n.choose 2) * ‖dickeCoeff ⟨2, by omega⟩ ψ‖ ≤ 0 :=
    le_of_tendsto hlim hev
  have hch_pos : 0 < Real.sqrt (n.choose 2) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hn)
  have hineq : Real.sqrt (n.choose 2) * ‖dickeCoeff ⟨2, by omega⟩ ψ‖ ≤
      Real.sqrt (n.choose 2) * (Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) -
        1))) * ‖⟪ketZero n, ψ⟫_ℂ‖) := by
    rw [← mul_assoc, sharp_const_eq hn, ← dickeCoeff_zero]
    linarith
  exact le_of_mul_le_mul_left hineq hch_pos

/-- Sharp necessary saturation conditions for any non-trainable symmetric state $\psi \in H_s$
($n \ge 2$): $A_1 = \frac{1}{\sqrt{n}}\langle 0^{\otimes n}|\mathcal{H}_x|\psi\rangle =
\sqrt{n}\langle 0^{\otimes n}|X_i|\psi\rangle = 0$ and
$|A_2| \le \sqrt{\frac{n}{2(n-1)}} |\langle 0^{\otimes n}|\psi\rangle|$. -/
theorem necessary_saturation_conditions_sharp {n : ℕ} (hn : 2 ≤ n) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) (hnt : IsNonTrainable 0 ψ) :
    dickeCoeff ⟨1, by omega⟩ ψ = 0 ∧
      ⟪ketZero n, mixerHamiltonianOp n ψ⟫_ℂ = 0 ∧
      (∀ i : Fin n, ⟪ketZero n, pauliXOp i ψ⟫_ℂ = 0) ∧
      ‖dickeCoeff ⟨2, by omega⟩ ψ‖ ≤
        Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) - 1))) * ‖⟪ketZero n, ψ⟫_ℂ‖ := by
  have hmax : IsLocalMaxOn (layerMaxAmp ψ) (Set.Ici 0) 0 :=
    Filter.Eventually.of_forall fun β ↦ (isNonTrainable_zero_iff_layerMaxAmp hψ).mp hnt β
  obtain ⟨hA1, hA2⟩ := necessary_localMax_conditions_sharp hn hψ hmax
  have hiff := dickeCoeff_one_eq_zero_iff (by omega) hψ
  exact ⟨hA1, hiff.1.mp hA1, hiff.2.mp hA1, hA2⟩

/-- **Proposition 1 (`prop_necesary_conditions`, `main.tex:179-189`)**:
States $|\psi\rangle \in H_s$ that cannot be trained by QAOA with target state $|0\rangle^{\otimes
n}$
necessarily satisfy:
1. Eq. `\eqref{firt_cond}`: $A_1 = \langle e_1|\psi\rangle = 0$,
   $\langle 0^{\otimes n}|\mathcal{H}_x|\psi\rangle = 0$, and
   $\langle 0^{\otimes n}|X_i|\psi\rangle = 0$ for all $i$;
2. Eq. `\eqref{sec_cond}`: $|A_2| = |\langle e_2|\psi\rangle| \le
   \sqrt{\frac{2n}{n-1}} |\langle 0^{\otimes n}|\psi\rangle|$. -/
theorem prop_necessary_conditions {n : ℕ} (hn : 2 ≤ n) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) (hnt : IsNonTrainable 0 ψ) :
    dickeCoeff ⟨1, by omega⟩ ψ = 0 ∧
      ⟪ketZero n, mixerHamiltonianOp n ψ⟫_ℂ = 0 ∧
      (∀ i : Fin n, ⟪ketZero n, pauliXOp i ψ⟫_ℂ = 0) ∧
      ‖dickeCoeff ⟨2, by omega⟩ ψ‖ ≤
        Real.sqrt ((2 * (n : ℝ)) / ((n : ℝ) - 1)) * ‖⟪ketZero n, ψ⟫_ℂ‖ := by
  obtain ⟨hA1, hHx, hXi, hsharp⟩ := necessary_saturation_conditions_sharp hn hψ hnt
  refine ⟨hA1, hHx, hXi, le_trans hsharp ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  apply Real.sqrt_le_sqrt
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [div_le_div_iff₀ (by positivity) hn1]
  nlinarith

/-- Necessary condition Eq. `\eqref{firt_cond}` also holds for $n = 1$: any non-trainable symmetric
state on $n \ge 1$ qubits satisfies $A_1 = 0$. -/
theorem necessary_saturation_cond_one {n : ℕ} (hn : 1 ≤ n) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) (hnt : IsNonTrainable 0 ψ) :
    dickeCoeff ⟨1, by omega⟩ ψ = 0 ∧
      ⟪ketZero n, mixerHamiltonianOp n ψ⟫_ℂ = 0 ∧
      (∀ i : Fin n, ⟪ketZero n, pauliXOp i ψ⟫_ℂ = 0) := by
  have hmax : IsLocalMaxOn (layerMaxAmp ψ) (Set.Ici 0) 0 :=
    Filter.Eventually.of_forall fun β ↦ (isNonTrainable_zero_iff_layerMaxAmp hψ).mp hnt β
  have hA1 : dickeCoeff ⟨1, by omega⟩ ψ = 0 := by
    have hd := hasDerivWithinAt_layerMaxAmp_Ici_zero hn hψ
    have hslope : Tendsto (slope (layerMaxAmp ψ) 0) (𝓝[>] 0)
        (𝓝 (Real.sqrt n * ‖dickeCoeff ⟨1, by omega⟩ ψ‖)) := by
      rw [hasDerivWithinAt_iff_tendsto_slope] at hd
      have hgt : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
        ext x; simp [lt_iff_le_and_ne, eq_comm]
      rwa [hgt] at hd
    have hev : ∀ᶠ β in 𝓝[>] (0 : ℝ), slope (layerMaxAmp ψ) 0 β ≤ 0 := by
      have hmem : ∀ᶠ β in 𝓝[>] (0 : ℝ), layerMaxAmp ψ β ≤ layerMaxAmp ψ 0 :=
        hmax.filter_mono (nhdsWithin_mono 0 fun _ hx ↦ le_of_lt hx)
      filter_upwards [hmem, self_mem_nhdsWithin] with β hβ hβpos
      rw [slope_def_field, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβ) hβpos.le
    have hle : Real.sqrt n * ‖dickeCoeff ⟨1, by omega⟩ ψ‖ ≤ 0 := le_of_tendsto hslope hev
    have hrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hrt)
  have hiff := dickeCoeff_one_eq_zero_iff hn hψ
  exact ⟨hA1, hiff.1.mp hA1, hiff.2.mp hA1⟩

/-- Contrapositive of Proposition 1 (`main.tex:203`): if a symmetric state $\psi \in H_s$
($n \ge 2$) violates either Eq. `\eqref{firt_cond}` or Eq. `\eqref{sec_cond}` (or the sharp bound),
then one QAOA layer strictly increases its overlap with $|0\rangle^{\otimes n}$. -/
theorem trainable_of_violates_necessary_conditions {n : ℕ} (hn : 2 ≤ n) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n)
    (hviol : dickeCoeff ⟨1, by omega⟩ ψ ≠ 0 ∨
      Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) - 1))) * ‖⟪ketZero n, ψ⟫_ℂ‖ <
        ‖dickeCoeff ⟨2, by omega⟩ ψ‖) :
    ∃ γ β : ℝ, qaoaOverlap 0 ψ < qaoaOverlap 0 (qaoaLayer 0 γ β ψ) := by
  by_contra h
  push Not at h
  have hnt : IsNonTrainable 0 ψ := isNonTrainable_iff.mpr h
  obtain ⟨hA1, -, -, hA2⟩ := necessary_saturation_conditions_sharp hn hψ hnt
  rcases hviol with h1 | h2
  · exact h1 hA1
  · linarith

/-- Local sufficiency (`main.tex:245`, corrected to the sharp bound): if $A_1 = 0$ and
$|A_2| < \sqrt{\frac{n}{2(n-1)}} |A_0|$ ($n \ge 2$), then $\beta = 0$ is a local maximum of
$g(\beta) = \mathrm{layerMaxAmp}\ \psi\ \beta$. -/
theorem isLocalMax_layerMaxAmp_zero_of_sharp {n : ℕ} (hn : 2 ≤ n) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) (hA1 : dickeCoeff ⟨1, by omega⟩ ψ = 0)
    (hA2 : ‖dickeCoeff ⟨2, by omega⟩ ψ‖ <
      Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) - 1))) * ‖⟪ketZero n, ψ⟫_ℂ‖) :
    IsLocalMax (layerMaxAmp ψ) 0 := by
  have hlim := tendsto_layerMaxAmp_sub_div_sq hn hψ hA1
  have hneg : -(n : ℝ) / 2 * ‖dickeCoeff 0 ψ‖ +
      Real.sqrt (n.choose 2) * ‖dickeCoeff ⟨2, by omega⟩ ψ‖ < 0 := by
    have hch_pos : 0 < Real.sqrt (n.choose 2) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hn)
    have hmul : Real.sqrt (n.choose 2) * ‖dickeCoeff ⟨2, by omega⟩ ψ‖ <
        Real.sqrt (n.choose 2) * (Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) - 1))) * ‖⟪ketZero n, ψ⟫_ℂ‖) :=
      mul_lt_mul_of_pos_left hA2 hch_pos
    rw [← mul_assoc, sharp_const_eq hn, ← dickeCoeff_zero] at hmul
    linarith
  have hev : ∀ᶠ β in 𝓝[≠] (0 : ℝ), (layerMaxAmp ψ β - layerMaxAmp ψ 0) / β ^ 2 < 0 :=
    hlim.eventually (gt_mem_nhds hneg)
  rw [IsLocalMax, IsMaxFilter, eventually_nhds_iff]
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hev
  obtain ⟨U, hU, hUopen, h0U⟩ := hev
  refine ⟨U, fun β hβ ↦ ?_, hUopen, h0U⟩
  by_cases hβ0 : β = 0
  · subst hβ0; exact le_rfl
  · have hlt := hU β hβ hβ0
    have hsq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ0
    have hsub : layerMaxAmp ψ β - layerMaxAmp ψ 0 < 0 := by
      have := mul_neg_of_neg_of_pos hlt hsq
      rwa [div_mul_cancel₀ _ hsq.ne'] at this
    linarith

/-! ### 4. Counterexamples to the Missing Factor of 2 (`main.tex:178`, `main.tex:245`) -/

/-- **Source discrepancy counterexample (`main.tex:178`)**: for $n = 2$ and
$|\psi\rangle = |e_2\rangle \in H_s$, we have $g(\beta) = \sin^2\beta$ and $g''(0) = 2$, whereas
the literal formula $-n |A_0| + \sqrt{\binom{n}{2}} |A_2|$ printed on `main.tex:178` evaluates to
$1 \ne 2$. -/
theorem second_deriv_missing_two_counterexample :
    let ψ : QubitSpace 2 := dickeState 2 ⟨2, by omega⟩
    ψ ∈ symmetricSubspace 2 ∧ ‖ψ‖ = 1 ∧ dickeCoeff ⟨1, by omega⟩ ψ = 0 ∧
      deriv (deriv (layerMaxAmp ψ)) 0 = 2 ∧
      deriv (deriv (layerMaxAmp ψ)) 0 ≠
        -(2 : ℝ) * ‖dickeCoeff 0 ψ‖ +
          Real.sqrt (Nat.choose 2 2) * ‖dickeCoeff ⟨2, by omega⟩ ψ‖ := by
  dsimp only
  let ψ : QubitSpace 2 := dickeState 2 ⟨2, by omega⟩
  have hψ : ψ ∈ symmetricSubspace 2 := dickeState_mem_symmetricSubspace 2 ⟨2, by omega⟩
  have hA0 : dickeCoeff (0 : Fin 3) ψ = 0 := by
    change dickeCoeff ⟨0, by omega⟩ (dickeState 2 ⟨2, by omega⟩) = 0
    rw [dickeCoeff_dickeState]; simp [Fin.ext_iff]
  have hA1 : dickeCoeff ⟨1, by omega⟩ ψ = 0 := by
    rw [dickeCoeff_dickeState]; simp [Fin.ext_iff]
  have hA2 : dickeCoeff ⟨2, by omega⟩ ψ = 1 := by
    rw [dickeCoeff_dickeState]; simp
  have hd2 := hasDerivAt_deriv_layerMaxAmp_zero (n := 2) (by omega) hψ hA1
    (by rw [hA2]; exact one_ne_zero)
  have hval : deriv (deriv (layerMaxAmp ψ)) 0 = 2 := by
    rw [hd2.deriv, hA0, hA2]
    norm_num
  refine ⟨hψ, norm_dickeState 2 ⟨2, by omega⟩, hA1, hval, ?_⟩
  rw [hval, hA0, hA2]
  norm_num

/-- **Source discrepancy counterexample (`main.tex:245`)**: for $n = 2$, the normalized symmetric
state $|\psi\rangle = \frac{2}{\sqrt{13}} |e_0\rangle + \frac{3}{\sqrt{13}} |e_2\rangle$ satisfies
both Eq. `\eqref{firt_cond}` ($A_1 = 0$) and Eq. `\eqref{sec_cond}`
($|A_2| = \frac{3}{2} |A_0| \le 2 |A_0| = \sqrt{\frac{2n}{n-1}} |A_0|$), yet $\beta = 0$ is NOT a
local maximum of $g(\beta)$ (in fact $g(\beta) > g(0)$ for every $\beta \in (0, \pi)$). -/
theorem discussion_local_max_counterexample :
    ∃ ψ : QubitSpace 2, ψ ∈ symmetricSubspace 2 ∧ ‖ψ‖ = 1 ∧
      dickeCoeff ⟨1, by omega⟩ ψ = 0 ∧
      ‖dickeCoeff ⟨2, by omega⟩ ψ‖ ≤
        Real.sqrt ((2 * (2 : ℝ)) / ((2 : ℝ) - 1)) * ‖⟪ketZero 2, ψ⟫_ℂ‖ ∧
      ¬ IsLocalMax (layerMaxAmp ψ) 0 ∧ ¬ IsNonTrainable 0 ψ := by
  let s : ℝ := Real.sqrt 13
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  let a0 : ℂ := ((2 / s : ℝ) : ℂ)
  let a2 : ℂ := ((3 / s : ℝ) : ℂ)
  let ψ : QubitSpace 2 := a0 • dickeState 2 0 + a2 • dickeState 2 ⟨2, by omega⟩
  have hψ : ψ ∈ symmetricSubspace 2 :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (dickeState_mem_symmetricSubspace 2 0))
      (Submodule.smul_mem _ _ (dickeState_mem_symmetricSubspace 2 ⟨2, by omega⟩))
  have hA0 : dickeCoeff (0 : Fin 3) ψ = a0 := by
    simp only [ψ, dickeCoeff_add, dickeCoeff_smul, dickeCoeff_dickeState]; simp [Fin.ext_iff]
  have hA1 : dickeCoeff ⟨1, by omega⟩ ψ = 0 := by
    simp only [ψ, dickeCoeff_add, dickeCoeff_smul, dickeCoeff_dickeState]; simp [Fin.ext_iff]
  have hA2 : dickeCoeff ⟨2, by omega⟩ ψ = a2 := by
    simp only [ψ, dickeCoeff_add, dickeCoeff_smul, dickeCoeff_dickeState]; simp [Fin.ext_iff]
  have hnA0 : ‖dickeCoeff (0 : Fin 3) ψ‖ = 2 / s := by
    rw [hA0, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnA2 : ‖dickeCoeff ⟨2, by omega⟩ ψ‖ = 3 / s := by
    rw [hA2, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm : ‖ψ‖ = 1 := by
    have hsq := sum_norm_dickeCoeff_sq hψ
    rw [Fin.sum_univ_three] at hsq
    have h1' : (1 : Fin 3) = ⟨1, by omega⟩ := rfl
    have h2' : (2 : Fin 3) = ⟨2, by omega⟩ := rfl
    rw [h1', h2', hnA0, hA1, hnA2] at hsq
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hsq
    have hs2 : s ^ 2 = 13 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
    have hval : (2 / s) ^ 2 + (3 / s) ^ 2 = 1 := by
      field_simp [hs_pos.ne']
      linarith
    rw [hval] at hsq
    nlinarith [norm_nonneg ψ]
  have hcond2 : ‖dickeCoeff ⟨2, by omega⟩ ψ‖ ≤
      Real.sqrt ((2 * (2 : ℝ)) / ((2 : ℝ) - 1)) * ‖⟪ketZero 2, ψ⟫_ℂ‖ := by
    rw [← dickeCoeff_zero, hnA0, hnA2]
    have hrt4 : Real.sqrt ((2 * (2 : ℝ)) / ((2 : ℝ) - 1)) = 2 := by
      have h4 : (2 * (2 : ℝ)) / ((2 : ℝ) - 1) = 4 := by norm_num
      rw [h4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrt4, show (2 : ℝ) * (2 / s) = 4 / s by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hs_pos.le
  have hnot_max : ¬ IsLocalMax (layerMaxAmp ψ) 0 := by
    intro hloc
    have hloc_on : IsLocalMaxOn (layerMaxAmp ψ) (Set.Ici 0) 0 :=
      hloc.filter_mono nhdsWithin_le_nhds
    have hsharp := (necessary_localMax_conditions_sharp (n := 2) (by omega) hψ hloc_on).2
    rw [← dickeCoeff_zero, hnA0, hnA2] at hsharp
    have hrt1 : Real.sqrt (((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) - 1))) = 1 := by
      have : (((2 : ℕ) : ℝ)) / (2 * ((((2 : ℕ) : ℝ)) - 1)) = 1 := by norm_num
      rw [this, Real.sqrt_one]
    rw [hrt1, one_mul] at hsharp
    have : 2 / s < 3 / s := div_lt_div_of_pos_right (by norm_num) hs_pos
    linarith
  have hnot_nt : ¬ IsNonTrainable 0 ψ := fun hnt ↦
    hnot_max (Filter.Eventually.of_forall fun β ↦ (isNonTrainable_zero_iff_layerMaxAmp hψ).mp hnt β)
  exact ⟨ψ, hψ, hnorm, hA1, hcond2, hnot_max, hnot_nt⟩

end Papers.arxiv_2106_13814
