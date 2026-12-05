module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swaine Chen, Nico Temme, "A distribution
   function from population genetics statistics using Stirling numbers of the first kind:
   Asymptotics, inversion and numerical evaluation", arXiv:2111.11221,
   https://arxiv.org/abs/2111.11221, DOI: https://doi.org/10.1090/mcom/3711. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11221.Monotonicity
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Saddle-Point Phase Functions $\phi(z)$ and $\chi(t)$

This module formalizes the saddle-point phase function $\phi(z)$, its small- and large-argument
asymptotic equivalences, its derivatives up to order three, its unique positive saddle point $z_0$,
and the comparison phase $\chi(t)$ with positive minimum $t_0 = m / (n - m)$ from Section 3.1 of
Swaine L. Chen and Nico M. Temme (`arXiv:2111.11221v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_11221.phi` / `isEquivalent_phi_nhdsGT_zero` / `isEquivalent_phi_atTop`:
  the phase $\phi(z) = \ln((z + 1)_n) - m \ln z$ and its boundary asymptotic equivalences.
* `Papers.arxiv_2111_11221.existsUnique_saddlePointZ0` / `saddlePointZ0` /
  `iteratedDeriv_two_phi_saddlePointZ0_pos`: existence, uniqueness, monotonicity, and strict
  positivity $\phi''(z_0) > 0$ at the positive saddle point $z_0$.
* `Papers.arxiv_2111_11221.chi` / `saddlePointT0` /
  `iteratedDeriv_two_chi_saddlePointT0_pos`: the comparison phase
  $\chi(t) = n \ln(t + 1) - m \ln t$, its positive minimum $t_0 = m / (n - m)$, and derivatives.

## Source correspondence

* `SumAsy02-Rev.tex`, ``,
  ``–``, ``, ``,
  `` (item 1) (`arXiv:2111.11221v1`).

## Formalization Notes

* In ``, the large-$z$ display writes $\phi(z) \sim n \ln(z + 1)$ as
  $z \to \infty$, citing $\Gamma(z + 1 + n) / \Gamma(z + 1) \sim (z + 1)^n$. While
  $\ln((z + 1)_n) \sim n \ln(z + 1)$ holds (`isEquivalent_log_ascPochhammer_atTop`), subtracting
  $m \ln z$ in `` yields $\phi(z) \sim (n - m) \ln(z + 1)$ for $m < n$
  (`isEquivalent_phi_atTop`); the literal coefficient $n$ fails whenever $0 < m < n$
  (`not_isEquivalent_phi_atTop_unrepaired`).
-/

public section

noncomputable section

namespace Papers.arxiv_2111_11221

open Filter Polynomial Topology

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_const_div_add_pow (a c : ℝ) (p : ℕ) {x : ℝ} (hx : x + c ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ a / (w + c) ^ p) (-(a * (p : ℝ)) / (x + c) ^ (p + 1)) x := by
  cases p with
  | zero => simp [hasDerivAt_const]
  | succ k =>
    have hpow : HasDerivAt (fun w : ℝ ↦ (w + c) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (x + c) ^ k) x := by
      simpa using ((hasDerivAt_id' x).add_const c).fun_pow (k + 1)
    refine (((hpow.inv (pow_ne_zero (k + 1) hx)).const_mul a).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [div_eq_mul_inv])).congr_deriv ?_
    push_cast; field_simp; ring

/-! ### Phase function `phi` and asymptotic equivalences -/

/-- The saddle-point phase function `φ(z) = ln ((z + 1)_n) - m ln z`. -/
def phi (n m : ℕ) (z : ℝ) : ℝ :=
  Real.log ((ascPochhammer ℝ n).eval (z + 1)) - (m : ℝ) * Real.log z

theorem phi_def (n m : ℕ) (z : ℝ) :
    phi n m z = Real.log ((ascPochhammer ℝ n).eval (z + 1)) - (m : ℝ) * Real.log z := by rfl

/-- Logarithmic sum representation `φ(z) = (∑_{k=0}^{n-1} ln (z + 1 + k)) - m ln z` for `z > 0`. -/
theorem phi_eq_sum_log (n m : ℕ) {z : ℝ} (hz : 0 < z) :
    phi n m z = (∑ k ∈ Finset.range n, Real.log (z + 1 + (k : ℝ))) - (m : ℝ) * Real.log z := by
  rw [phi_def, (ascPochhammer_eval_eq_prod_and_gamma n (by linarith : 0 < z + 1)).1,
    Real.log_prod fun k _ ↦ by positivity]

/-- Log-Gamma representation `φ(z) = ln Γ(z + 1 + n) - ln Γ(z + 1) - m ln z` for `z > 0`. -/
theorem phi_eq_log_gamma (n m : ℕ) {z : ℝ} (hz : 0 < z) :
    phi n m z = Real.log (Real.Gamma (z + 1 + (n : ℝ))) - Real.log (Real.Gamma (z + 1)) -
        (m : ℝ) * Real.log z := by
  have hz1 : 0 < z + 1 := by linarith
  rw [phi_def, (ascPochhammer_eval_eq_prod_and_gamma n hz1).2,
    Real.log_div (Real.Gamma_pos_of_pos (by positivity)).ne' (Real.Gamma_pos_of_pos hz1).ne']

/-- Small-argument asymptotic equivalence `φ(z) ~ -m ln z` as `z → 0⁺` for `1 ≤ m`. -/
theorem isEquivalent_phi_nhdsGT_zero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Asymptotics.IsEquivalent (𝓝[>] 0) (phi n m) (fun z ↦ -(m : ℝ) * Real.log z) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcont : ContinuousAt (fun z : ℝ ↦ Real.log ((ascPochhammer ℝ n).eval (z + 1))) 0 :=
    ((continuous_eval_ascPochhammer n).comp
      (continuous_id.add continuous_const)).continuousAt.log
      (by dsimp; exact (ascPochhammer_pos n (0 + 1) (by positivity)).ne')
  have hden : Tendsto (fun z : ℝ ↦ -(m : ℝ) * Real.log z) (𝓝[>] 0) atTop := by
    simpa [neg_mul, mul_comm] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop hm_pos
  have hdiv := ((hcont.tendsto.mono_left nhdsWithin_le_nhds).div_atTop hden).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hlog : Real.log z ≠ 0 := (Real.log_neg hz.1 hz.2).ne
  simp only [Pi.div_apply, phi_def]; field_simp; ring

private lemma tendsto_phi_sub_mul_log_atTop (n m : ℕ) :
    Tendsto (fun z : ℝ ↦ phi n m z - ((n : ℝ) - (m : ℝ)) * Real.log (z + 1)) atTop (𝓝 0) := by
  have hsum := tendsto_finset_sum_real (Finset.range n)
    (fun k z ↦ Real.log (1 + (k : ℝ) / (z + 1))) (fun _ ↦ 0) fun k _ ↦ by
      have h1 : Tendsto (fun z : ℝ ↦ 1 + (k : ℝ) / (z + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_id))
      rw [add_zero] at h1; simpa [Real.log_one] using h1.log one_ne_zero
  simp only [Finset.sum_const_zero] at hsum
  have hm_rem : Tendsto (fun z : ℝ ↦ (m : ℝ) * Real.log (1 + 1 / z)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ 1 + 1 / z) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1; simpa [Real.log_one] using (h1.log one_ne_zero).const_mul (m : ℝ)
  have htot := hsum.add hm_rem; rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hz1 : 0 < z + 1 := by linarith
  have hsum_eq : (∑ k ∈ Finset.range n, Real.log (z + 1 + (k : ℝ))) =
      (n : ℝ) * Real.log (z + 1) + ∑ k ∈ Finset.range n, Real.log (1 + (k : ℝ) / (z + 1)) := by
    have hc : ∀ k ∈ Finset.range n,
        Real.log (z + 1 + (k : ℝ)) = Real.log (z + 1) + Real.log (1 + (k : ℝ) / (z + 1)) :=
      fun k _ ↦ by
        rw [show z + 1 + (k : ℝ) = (z + 1) * (1 + (k : ℝ) / (z + 1)) by field_simp,
          Real.log_mul hz1.ne' (by positivity)]
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have hlog_z : Real.log (z + 1) - Real.log z = Real.log (1 + 1 / z) := by
    rw [← Real.log_div hz1.ne' hz.ne', show (z + 1) / z = 1 + 1 / z by field_simp]
  rw [phi_eq_sum_log n m hz, hsum_eq]; linear_combination (m : ℝ) * hlog_z.symm

/-- Large-argument asymptotic equivalence `φ(z) ~ (n - m) ln (z + 1)` as `z → +∞` for `m < n`. -/
theorem isEquivalent_phi_atTop {n m : ℕ} (hmn : m < n) :
    Asymptotics.IsEquivalent atTop (phi n m) (fun z ↦ ((n : ℝ) - (m : ℝ)) * Real.log (z + 1)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hnm : (0 : ℝ) < (n : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmn)
  have hden : Tendsto (fun z : ℝ ↦ ((n : ℝ) - (m : ℝ)) * Real.log (z + 1)) atTop atTop :=
    (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_id)).const_mul_atTop hnm
  have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_phi_sub_mul_log_atTop n m).div_atTop hden)
  rw [add_zero] at hdiv; refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hnm0 : (n : ℝ) - (m : ℝ) ≠ 0 := hnm.ne'
  have hlog : Real.log (z + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  simp only [Pi.div_apply]; field_simp; ring

/-- Large-argument asymptotic equivalence `ln ((z + 1)_n) ~ n ln (z + 1)` as `z → +∞` (`1 ≤ n`). -/
theorem isEquivalent_log_ascPochhammer_atTop {n : ℕ} (hn : 1 ≤ n) :
    Asymptotics.IsEquivalent atTop (fun z : ℝ ↦ Real.log ((ascPochhammer ℝ n).eval (z + 1)))
      (fun z : ℝ ↦ (n : ℝ) * Real.log (z + 1)) :=
  ((isEquivalent_phi_atTop (n := n) (m := 0) hn).congr_left
    (Eventually.of_forall fun z ↦ by simp [phi_def])).congr_right
    (Eventually.of_forall fun z ↦ by simp)

/-- Counterexample showing `φ(z)` is not asymptotically equivalent to `n ln (z + 1)` as `z → +∞`
for `(n, m) = (2, 1)` (`0 < m < n`). -/
theorem not_isEquivalent_phi_atTop_unrepaired :
    ¬ Asymptotics.IsEquivalent atTop (phi 2 1) (fun z : ℝ ↦ (2 : ℝ) * Real.log (z + 1)) := by
  intro h
  have htr := (isEquivalent_phi_atTop (n := 2) (m := 1) (by omega)).symm.trans h
  have hne : ∀ᶠ z : ℝ in atTop, (2 : ℝ) * Real.log (z + 1) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact mul_ne_zero two_ne_zero (Real.log_pos (by linarith)).ne'
  have hhalf : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ)) atTop (𝓝 1) := by
    refine ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp htr).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hlog : Real.log (z + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
    simp only [Pi.div_apply]; push_cast; field_simp; norm_num
  have heq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hhalf
  norm_num at heq

/-! ### Derivatives of `phi` and the saddle point `z_0` -/

/-- First derivative of `φ` on `(0, ∞)` in finite-sum form. -/
theorem hasDerivAt_phi (n m : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (phi n m) ((∑ k ∈ Finset.range n, 1 / (z + 1 + (k : ℝ))) - (m : ℝ) / z) z := by
  have hsum : HasDerivAt (fun w : ℝ ↦ ∑ k ∈ Finset.range n, Real.log (w + 1 + (k : ℝ)))
      (∑ k ∈ Finset.range n, 1 / (z + 1 + (k : ℝ))) z :=
    HasDerivAt.fun_sum fun k _ ↦ by
      have hlin : HasDerivAt (fun w : ℝ ↦ w + 1 + (k : ℝ)) 1 z := by
        simpa using ((hasDerivAt_id' z).add_const (1 : ℝ)).add_const (k : ℝ)
      simpa [one_div] using hlin.log (by positivity : z + 1 + (k : ℝ) ≠ 0)
  have hlog : HasDerivAt (fun w : ℝ ↦ (m : ℝ) * Real.log w) ((m : ℝ) / z) z := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hz.ne').const_mul (m : ℝ)
  refine (hsum.sub hlog).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hz] with w hw; exact phi_eq_sum_log n m hw

/-- Continuity of `φ` on `(0, ∞)`. -/
theorem continuousOn_phi (n m : ℕ) : ContinuousOn (phi n m) (Set.Ioi 0) :=
  fun _ hz ↦ (hasDerivAt_phi n m hz).continuousAt.continuousWithinAt

/-- Sum representation `φ'(z) = (∑_{k=0}^{n-1} 1 / (z + 1 + k)) - m / z` for `z > 0`. -/
theorem deriv_phi_eq_sum (n m : ℕ) {z : ℝ} (hz : 0 < z) :
    deriv (phi n m) z = (∑ k ∈ Finset.range n, 1 / (z + 1 + (k : ℝ))) - (m : ℝ) / z :=
  (hasDerivAt_phi n m hz).deriv

/-- Digamma representation `φ'(z) = ψ(z + n + 1) - ψ(z + 1) - m / z` for `z > 0`. -/
theorem deriv_phi_eq_digamma (n m : ℕ) {z : ℝ} (hz : 0 < z) :
    deriv (phi n m) z = Real.digamma (z + (n : ℝ) + 1) - Real.digamma (z + 1) - (m : ℝ) / z := by
  rw [deriv_phi_eq_sum n m hz, show z + (n : ℝ) + 1 = z + 1 + (n : ℝ) by ring,
    Real.digamma_apply_add_nat (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) n]
  simp [one_div]

/-- Derivative of `φ'` on `(0, ∞)`. -/
theorem hasDerivAt_deriv_phi (n m : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (deriv (phi n m))
      (-(∑ k ∈ Finset.range n, 1 / (z + 1 + (k : ℝ)) ^ 2) + (m : ℝ) / z ^ 2) z := by
  have hsum : HasDerivAt (fun w : ℝ ↦ ∑ k ∈ Finset.range n, 1 / (w + (1 + (k : ℝ))) ^ 1)
      (∑ k ∈ Finset.range n, -(1 * ((1 : ℕ) : ℝ)) / (z + (1 + (k : ℝ))) ^ 2) z :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_const_div_add_pow 1 (1 + (k : ℝ)) 1 (by positivity)
  have hm := hasDerivAt_const_div_add_pow (m : ℝ) 0 1 (by simpa using hz.ne')
  refine ((hsum.sub hm).congr_deriv ?_).congr_of_eventuallyEq ?_
  · push_cast; simp only [mul_one, add_zero, neg_div, Finset.sum_neg_distrib, sub_neg_eq_add]
    exact congrArg (fun s ↦ -s + (m : ℝ) / z ^ 2) (Finset.sum_congr rfl fun k _ ↦ by ring)
  · filter_upwards [Ioi_mem_nhds hz] with w hw
    rw [deriv_phi_eq_sum n m hw]; simp [add_assoc]

/-- Second derivative `φ''(z) = -(∑_{k=0}^{n-1} 1 / (z + 1 + k)^2) + m / z^2` for `z > 0`. -/
theorem iteratedDeriv_two_phi (n m : ℕ) {z : ℝ} (hz : 0 < z) :
    iteratedDeriv 2 (phi n m) z =
      -(∑ k ∈ Finset.range n, 1 / (z + 1 + (k : ℝ)) ^ 2) + (m : ℝ) / z ^ 2 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_phi n m hz).deriv

/-- Third derivative `φ'''(z) = (∑_{k=0}^{n-1} 2 / (z + 1 + k)^3) - 2 m / z^3` for `z > 0`. -/
theorem iteratedDeriv_three_phi (n m : ℕ) {z : ℝ} (hz : 0 < z) :
    iteratedDeriv 3 (phi n m) z =
      (∑ k ∈ Finset.range n, 2 / (z + 1 + (k : ℝ)) ^ 3) - 2 * (m : ℝ) / z ^ 3 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ]
  have hsum : HasDerivAt (fun w : ℝ ↦ ∑ k ∈ Finset.range n, 1 / (w + (1 + (k : ℝ))) ^ 2)
      (∑ k ∈ Finset.range n, -(1 * ((2 : ℕ) : ℝ)) / (z + (1 + (k : ℝ))) ^ 3) z :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_const_div_add_pow 1 (1 + (k : ℝ)) 2 (by positivity)
  have hm := hasDerivAt_const_div_add_pow (m : ℝ) 0 2 (by simpa using hz.ne')
  refine (((hsum.neg.add hm).congr_deriv ?_).congr_of_eventuallyEq ?_).deriv
  · push_cast; simp only [one_mul, add_zero, neg_div, Finset.sum_neg_distrib, neg_neg]
    rw [sub_eq_add_neg]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · ring
  · filter_upwards [Ioi_mem_nhds hz] with w hw
    rw [iteratedDeriv_two_phi n m hw]; simp [add_assoc]

private def psiScaled (n m : ℕ) (z : ℝ) : ℝ :=
  (∑ k ∈ Finset.range n, z / (z + 1 + (k : ℝ))) - (m : ℝ)

private lemma psiScaled_eq_mul_deriv_phi (n m : ℕ) {z : ℝ} (hz : 0 < z) :
    psiScaled n m z = z * deriv (phi n m) z := by
  rw [psiScaled, deriv_phi_eq_sum n m hz, mul_sub, Finset.mul_sum, mul_div_cancel₀ _ hz.ne']
  exact congrArg (· - (m : ℝ)) (Finset.sum_congr rfl fun k _ ↦ (mul_one_div z _).symm)

private lemma strictMonoOn_psiScaled {n m : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (psiScaled n m) (Set.Ioi 0) := fun z₁ hz₁ z₂ hz₂ hlt ↦ by
  rw [Set.mem_Ioi] at hz₁ hz₂; rw [psiScaled, psiScaled, sub_lt_sub_iff_right]
  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun k _ ↦ ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma continuousOn_psiScaled_Ici (n m : ℕ) : ContinuousOn (psiScaled n m) (Set.Ici 0) := by
  unfold psiScaled; refine ContinuousOn.sub ?_ continuousOn_const; classical
  induction n with
  | zero => simp [continuousOn_const]
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    refine ih.add (continuousOn_id.div
      ((continuousOn_id.add continuousOn_const).add continuousOn_const) fun z hz ↦ ?_)
    have : 0 ≤ z := hz; positivity

/-- Existence and uniqueness of the positive saddle point `z_0 > 0` solving `φ'(z_0) = 0` for
`1 ≤ m < n`. -/
theorem existsUnique_saddlePointZ0 {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ∃! z : ℝ, 0 < z ∧ deriv (phi n m) z = 0 := by
  have hcont_zero : Tendsto (psiScaled n m) (𝓝[>] 0) (𝓝 (psiScaled n m 0)) :=
    ((continuousOn_psiScaled_Ici n m 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).mono
      Set.Ioi_subset_Ici_self).tendsto
  have h0_val : psiScaled n m 0 < 0 := by
    simp only [psiScaled, zero_div, Finset.sum_const_zero, zero_sub, Right.neg_neg_iff]
    exact Nat.cast_pos.mpr hm
  obtain ⟨a, ha_neg, ha_pos⟩ :=
    ((hcont_zero.eventually (eventually_lt_nhds h0_val)).and self_mem_nhdsWithin).exists
  have htop : Tendsto (psiScaled n m) atTop (𝓝 ((n : ℝ) - (m : ℝ))) := by
    have hsum := tendsto_finset_sum_real (Finset.range n)
      (fun k z ↦ z / (z + 1 + (k : ℝ))) (fun _ ↦ 1) fun k _ ↦ by
        have h1 : Tendsto (fun z : ℝ ↦ 1 / (1 + (1 + (k : ℝ)) / z)) atTop (𝓝 (1 / (1 + 0))) :=
          tendsto_const_nhds.div
            (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
        simp only [add_zero, div_one] at h1; refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
        have hz0 : z ≠ 0 := hz.ne'; have hzk : z + 1 + (k : ℝ) ≠ 0 := by positivity
        field_simp; ring
    simp only [Finset.sum_const, Finset.card_range, nsmul_one] at hsum
    exact hsum.sub tendsto_const_nhds
  obtain ⟨b, hb_pos, hab⟩ :=
    ((htop.eventually (eventually_gt_nhds (sub_pos.mpr (Nat.cast_lt.mpr hmn)))).and
      (eventually_gt_atTop a)).exists
  have ha0 : 0 < a := ha_pos
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := intermediate_value_Icc hab.le
    ((continuousOn_psiScaled_Ici n m).mono fun z hz ↦ (ha0.trans_le hz.1).le)
    ⟨ha_neg.le, hb_pos.le⟩
  have hz₀_pos : 0 < z₀ := ha0.trans_le hz₀_mem.1
  have hiff : ∀ {z : ℝ}, 0 < z → (deriv (phi n m) z = 0 ↔ psiScaled n m z = 0) :=
    fun {z} hz ↦ by rw [psiScaled_eq_mul_deriv_phi n m hz, mul_eq_zero, or_iff_right hz.ne']
  refine ⟨z₀, ⟨hz₀_pos, (hiff hz₀_pos).mpr hz₀_eq⟩, fun z hz ↦ ?_⟩
  exact (strictMonoOn_psiScaled (by omega)).injOn hz.1 hz₀_pos
    (((hiff hz.1).mp hz.2).trans hz₀_eq.symm)

/-- The positive saddle point `z_0` of `φ(z)` for `1 ≤ m < n`, totalized by `0` outside
`1 ≤ m ∧ m < n`. -/
def saddlePointZ0 (n m : ℕ) : ℝ :=
  if h : 1 ≤ m ∧ m < n then Classical.choose (existsUnique_saddlePointZ0 h.1 h.2).exists else 0

/-- Strict positivity `0 < z_0` of the saddle point for `1 ≤ m < n`. -/
theorem saddlePointZ0_pos {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) : 0 < saddlePointZ0 n m := by
  rw [saddlePointZ0, dite_eq_left ⟨hm, hmn⟩]
  exact (Classical.choose_spec (existsUnique_saddlePointZ0 hm hmn).exists).1

/-- Vanishing `φ'(z_0) = 0` at the saddle point `z_0` for `1 ≤ m < n`. -/
theorem deriv_phi_saddlePointZ0 {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    deriv (phi n m) (saddlePointZ0 n m) = 0 := by
  rw [saddlePointZ0, dite_eq_left ⟨hm, hmn⟩]
  exact (Classical.choose_spec (existsUnique_saddlePointZ0 hm hmn).exists).2

/-- Negativity `φ'(z) < 0` on `(0, z_0)` for `1 ≤ m < n`. -/
theorem deriv_phi_neg_of_lt {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {z : ℝ} (hz : 0 < z)
    (hlt : z < saddlePointZ0 n m) : deriv (phi n m) z < 0 := by
  have hz₀ : 0 < saddlePointZ0 n m := saddlePointZ0_pos hm hmn
  have hpsi := strictMonoOn_psiScaled (n := n) (m := m) (by omega) hz hz₀ hlt
  rw [psiScaled_eq_mul_deriv_phi n m hz, psiScaled_eq_mul_deriv_phi n m hz₀,
    deriv_phi_saddlePointZ0 hm hmn, mul_zero] at hpsi
  nlinarith

/-- Positivity `0 < φ'(z)` on `(z_0, ∞)` for `1 ≤ m < n`. -/
theorem deriv_phi_pos_of_gt {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {z : ℝ}
    (hgt : saddlePointZ0 n m < z) : 0 < deriv (phi n m) z := by
  have hz₀ : 0 < saddlePointZ0 n m := saddlePointZ0_pos hm hmn
  have hz : 0 < z := hz₀.trans hgt
  have hpsi := strictMonoOn_psiScaled (n := n) (m := m) (by omega) hz₀ hz hgt
  rw [psiScaled_eq_mul_deriv_phi n m hz, psiScaled_eq_mul_deriv_phi n m hz₀,
    deriv_phi_saddlePointZ0 hm hmn, mul_zero] at hpsi
  nlinarith

/-- Strict decrease of `φ` on `(0, z_0]` for `1 ≤ m < n`. -/
theorem strictAntiOn_phi_Ioc {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    StrictAntiOn (phi n m) (Set.Ioc 0 (saddlePointZ0 n m)) :=
  strictAntiOn_of_deriv_neg (convex_Ioc 0 _) ((continuousOn_phi n m).mono Set.Ioc_subset_Ioi_self)
    fun _ hz ↦ by rw [interior_Ioc] at hz; exact deriv_phi_neg_of_lt hm hmn hz.1 hz.2

/-- Strict increase of `φ` on `[z_0, ∞)` for `1 ≤ m < n`. -/
theorem strictMonoOn_phi_Ici {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    StrictMonoOn (phi n m) (Set.Ici (saddlePointZ0 n m)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _)
    ((continuousOn_phi n m).mono fun _ hz ↦ (saddlePointZ0_pos hm hmn).trans_le hz)
    fun _ hz ↦ by rw [interior_Ici] at hz; exact deriv_phi_pos_of_gt hm hmn hz

/-- Global minimum bound `φ(z_0) ≤ φ(z)` for `z > 0` and `1 ≤ m < n`. -/
theorem phi_saddlePointZ0_le {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {z : ℝ} (hz : 0 < z) :
    phi n m (saddlePointZ0 n m) ≤ phi n m z := by
  rcases le_or_gt z (saddlePointZ0 n m) with hle | hgt
  · exact (strictAntiOn_phi_Ioc hm hmn).antitoneOn ⟨hz, hle⟩ ⟨saddlePointZ0_pos hm hmn, le_rfl⟩ hle
  · exact ((strictMonoOn_phi_Ici hm hmn) (le_rfl : _ ∈ Set.Ici _) hgt.le hgt).le

/-- Uniqueness of the global minimum `φ(z) = φ(z_0) ↔ z = z_0` on `(0, ∞)` for `1 ≤ m < n`. -/
theorem phi_eq_phi_saddlePointZ0_iff {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {z : ℝ} (hz : 0 < z) :
    phi n m z = phi n m (saddlePointZ0 n m) ↔ z = saddlePointZ0 n m := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases lt_trichotomy z (saddlePointZ0 n m) with hlt | rfl | hgt
  · exact absurd heq ((strictAntiOn_phi_Ioc hm hmn ⟨hz, hlt.le⟩
      ⟨saddlePointZ0_pos hm hmn, le_rfl⟩ hlt).ne')
  · rfl
  · exact absurd heq ((strictMonoOn_phi_Ici hm hmn (le_rfl : _ ∈ Set.Ici _) hgt.le hgt).ne')

/-- Divergence `φ(z) → +∞` as `z → 0⁺` for `1 ≤ m`. -/
theorem tendsto_phi_nhdsGT_zero_atTop {n m : ℕ} (hm : 1 ≤ m) :
    Tendsto (phi n m) (𝓝[>] 0) atTop := by
  rw [(isEquivalent_phi_nhdsGT_zero n hm).tendsto_atTop_iff]
  simpa [neg_mul, mul_comm] using
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop
      (Nat.cast_pos.mpr hm)

/-- Divergence `φ(z) → +∞` as `z → +∞` for `m < n`. -/
theorem tendsto_phi_atTop {n m : ℕ} (hmn : m < n) : Tendsto (phi n m) atTop atTop := by
  rw [(isEquivalent_phi_atTop hmn).tendsto_atTop_iff]
  exact (Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_id)).const_mul_atTop
    (sub_pos.mpr (Nat.cast_lt.mpr hmn))

/-- Strict positivity `0 < φ''(z_0)` of the second derivative at `z_0` for `1 ≤ m < n`. -/
theorem iteratedDeriv_two_phi_saddlePointZ0_pos {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    0 < iteratedDeriv 2 (phi n m) (saddlePointZ0 n m) := by
  let z₀ := saddlePointZ0 n m
  have hz₀ : 0 < z₀ := saddlePointZ0_pos hm hmn
  have hd : deriv (phi n m) z₀ = 0 := deriv_phi_saddlePointZ0 hm hmn
  rw [deriv_phi_eq_sum n m hz₀, sub_eq_zero] at hd
  have hz0' : z₀ ≠ 0 := hz₀.ne'
  have hmz : (m : ℝ) / z₀ ^ 2 = ∑ k ∈ Finset.range n, 1 / (z₀ * (z₀ + 1 + (k : ℝ))) := by
    calc (m : ℝ) / z₀ ^ 2 = ((m : ℝ) / z₀) * (1 / z₀) := by ring
      _ = (∑ k ∈ Finset.range n, 1 / (z₀ + 1 + (k : ℝ))) * (1 / z₀) := by rw [← hd]
      _ = ∑ k ∈ Finset.range n, 1 / (z₀ * (z₀ + 1 + (k : ℝ))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hzk : z₀ + 1 + (k : ℝ) ≠ 0 := by positivity
        field_simp
  have halg : iteratedDeriv 2 (phi n m) z₀ =
      ∑ k ∈ Finset.range n, (1 + (k : ℝ)) / (z₀ * (z₀ + 1 + (k : ℝ)) ^ 2) := by
    rw [iteratedDeriv_two_phi n m hz₀, hmz, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzk : z₀ + 1 + (k : ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [halg]
  exact Finset.sum_pos (fun k _ ↦ by positivity) (Finset.nonempty_range_iff.mpr (by omega))

/-! ### Comparison phase `chi` and minimum `t_0` -/

/-- The comparison phase function `χ(t) = n ln (t + 1) - m ln t`. -/
def chi (n m : ℕ) (t : ℝ) : ℝ := (n : ℝ) * Real.log (t + 1) - (m : ℝ) * Real.log t

theorem chi_def (n m : ℕ) (t : ℝ) :
    chi n m t = (n : ℝ) * Real.log (t + 1) - (m : ℝ) * Real.log t := by rfl

/-- The positive minimum `t_0 = m / (n - m)` of `χ(t)`. -/
def saddlePointT0 (n m : ℕ) : ℝ := (m : ℝ) / ((n : ℝ) - (m : ℝ))

theorem saddlePointT0_def (n m : ℕ) :
    saddlePointT0 n m = (m : ℝ) / ((n : ℝ) - (m : ℝ)) := by rfl

/-- Strict positivity `0 < t_0` for `1 ≤ m < n`. -/
theorem saddlePointT0_pos {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) : 0 < saddlePointT0 n m :=
  div_pos (Nat.cast_pos.mpr hm) (sub_pos.mpr (Nat.cast_lt.mpr hmn))

private lemma hasDerivAt_chi_raw (n m : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (chi n m) ((n : ℝ) / (t + 1) - (m : ℝ) / t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := by
    simpa using (hasDerivAt_id' t).add_const (1 : ℝ)
  have h1 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * Real.log (s + 1)) ((n : ℝ) / (t + 1)) t := by
    simpa [div_eq_mul_inv] using (hlin.log (by linarith : t + 1 ≠ 0)).const_mul (n : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * Real.log s) ((m : ℝ) / t) t := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log ht.ne').const_mul (m : ℝ)
  exact h1.sub h2

/-- Continuity of `χ` on `(0, ∞)`. -/
theorem continuousOn_chi (n m : ℕ) : ContinuousOn (chi n m) (Set.Ioi 0) :=
  fun _ ht ↦ (hasDerivAt_chi_raw n m ht).continuousAt.continuousWithinAt

/-- Factored first derivative `χ'(t) = (n - m) (t - t_0) / (t (1 + t))` on `(0, ∞)` for `m < n`. -/
theorem hasDerivAt_chi {n m : ℕ} (hmn : m < n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (chi n m)
      (((n : ℝ) - (m : ℝ)) * (t - saddlePointT0 n m) / (t * (1 + t))) t := by
  refine (hasDerivAt_chi_raw n m ht).congr_deriv ?_
  have hnm : (n : ℝ) - (m : ℝ) ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hmn)).ne'
  have ht0 : t ≠ 0 := ht.ne'; have ht1 : t + 1 ≠ 0 := by linarith
  have ht1' : 1 + t ≠ 0 := by linarith
  rw [saddlePointT0_def]; field_simp; ring

/-- Factored formula `χ'(t) = (n - m) (t - t_0) / (t (1 + t))` for `t > 0` and `m < n`. -/
theorem deriv_chi_eq {n m : ℕ} (hmn : m < n) {t : ℝ} (ht : 0 < t) :
    deriv (chi n m) t = ((n : ℝ) - (m : ℝ)) * (t - saddlePointT0 n m) / (t * (1 + t)) :=
  (hasDerivAt_chi hmn ht).deriv

/-- Vanishing `χ'(t_0) = 0` at `t_0` for `1 ≤ m < n`. -/
theorem deriv_chi_saddlePointT0 {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    deriv (chi n m) (saddlePointT0 n m) = 0 := by
  rw [deriv_chi_eq hmn (saddlePointT0_pos hm hmn), sub_self, mul_zero, zero_div]

/-- Strict decrease of `χ` on `(0, t_0]` for `m < n`. -/
theorem strictAntiOn_chi_Ioc {n m : ℕ} (hmn : m < n) :
    StrictAntiOn (chi n m) (Set.Ioc 0 (saddlePointT0 n m)) :=
  strictAntiOn_of_deriv_neg (convex_Ioc 0 _) ((continuousOn_chi n m).mono Set.Ioc_subset_Ioi_self)
    fun t ht ↦ by
      rw [interior_Ioc] at ht; rw [deriv_chi_eq hmn ht.1]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (sub_pos.mpr (Nat.cast_lt.mpr hmn)) (sub_neg.mpr ht.2))
        (mul_pos ht.1 (by linarith [ht.1]))

/-- Strict increase of `χ` on `[t_0, ∞)` for `1 ≤ m < n`. -/
theorem strictMonoOn_chi_Ici {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    StrictMonoOn (chi n m) (Set.Ici (saddlePointT0 n m)) := by
  have ht₀ : 0 < saddlePointT0 n m := saddlePointT0_pos hm hmn
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    ((continuousOn_chi n m).mono fun _ ht ↦ ht₀.trans_le ht) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have ht_pos : 0 < t := ht₀.trans ht
  rw [deriv_chi_eq hmn ht_pos]
  exact div_pos (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hmn)) (sub_pos.mpr ht))
    (mul_pos ht_pos (by linarith))

/-- Divergence `χ(t) → +∞` as `t → 0⁺` for `1 ≤ m`. -/
theorem tendsto_chi_nhdsGT_zero_atTop {n m : ℕ} (hm : 1 ≤ m) :
    Tendsto (chi n m) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun t : ℝ ↦ (n : ℝ) * Real.log (t + 1)) (𝓝[>] 0)
      (𝓝 ((n : ℝ) * Real.log (0 + 1))) :=
    (((continuous_id.add continuous_const).continuousAt.log
      (by dsimp; norm_num)).const_mul (n : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ -(m : ℝ) * Real.log t) (𝓝[>] 0) atTop := by
    simpa [neg_mul, mul_comm] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop
        (Nat.cast_pos.mpr hm)
  exact (h1.add_atTop h2).congr fun t ↦ by simp only [chi_def]; ring

/-- Divergence `χ(t) → +∞` as `t → +∞` for `m < n`. -/
theorem tendsto_chi_atTop {n m : ℕ} (hmn : m < n) : Tendsto (chi n m) atTop atTop := by
  have hmain : Tendsto (fun t : ℝ ↦ ((n : ℝ) - (m : ℝ)) * Real.log (t + 1)) atTop atTop :=
    (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_id)).const_mul_atTop
      (sub_pos.mpr (Nat.cast_lt.mpr hmn))
  have hrem : Tendsto (fun t : ℝ ↦ (m : ℝ) * Real.log (1 + 1 / t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + 1 / t) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1; simpa [Real.log_one] using (h1.log one_ne_zero).const_mul (m : ℝ)
  refine (hmain.atTop_add hrem).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht1 : 0 < t + 1 := by linarith
  have hlog : Real.log (t + 1) - Real.log t = Real.log (1 + 1 / t) := by
    rw [← Real.log_div ht1.ne' ht.ne', show (t + 1) / t = 1 + 1 / t by field_simp]
  simp only [chi_def]; linear_combination -(m : ℝ) * hlog

/-- Derivative of `χ'` on `(0, ∞)`. -/
theorem hasDerivAt_deriv_chi (n m : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (chi n m)) (-(n : ℝ) / (t + 1) ^ 2 + (m : ℝ) / t ^ 2) t := by
  have h1 := hasDerivAt_const_div_add_pow (n : ℝ) 1 1 (by linarith : t + 1 ≠ 0)
  have h2 := hasDerivAt_const_div_add_pow (m : ℝ) 0 1 (by simpa using ht.ne')
  refine ((h1.sub h2).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [add_zero, neg_div]; ring
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [(hasDerivAt_chi_raw n m hs).deriv]; simp

/-- Second derivative formula `χ''(t) = -n / (t + 1)^2 + m / t^2` for `t > 0`. -/
theorem iteratedDeriv_two_chi (n m : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (chi n m) t = -(n : ℝ) / (t + 1) ^ 2 + (m : ℝ) / t ^ 2 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_chi n m ht).deriv

/-- Evaluation `χ''(t_0) = (n - m) / (t_0 (1 + t_0))` and positivity `0 < χ''(t_0)` for
`1 ≤ m < n`. -/
theorem iteratedDeriv_two_chi_saddlePointT0_pos {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    iteratedDeriv 2 (chi n m) (saddlePointT0 n m) =
        ((n : ℝ) - (m : ℝ)) / (saddlePointT0 n m * (1 + saddlePointT0 n m)) ∧
      0 < iteratedDeriv 2 (chi n m) (saddlePointT0 n m) := by
  have ht₀ : 0 < saddlePointT0 n m := saddlePointT0_pos hm hmn
  have hnm_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmn)
  have heq : iteratedDeriv 2 (chi n m) (saddlePointT0 n m) =
      ((n : ℝ) - (m : ℝ)) / (saddlePointT0 n m * (1 + saddlePointT0 n m)) := by
    rw [iteratedDeriv_two_chi n m ht₀, saddlePointT0_def]
    have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 1 ≤ n)).ne'
    have hnm0 : (n : ℝ) - (m : ℝ) ≠ 0 := hnm_pos.ne'
    field_simp; ring
  exact ⟨heq, heq.symm ▸ div_pos hnm_pos (mul_pos ht₀ (by linarith))⟩

/-- Third derivative formula `χ'''(t) = 2 n / (t + 1)^3 - 2 m / t^3` for `t > 0`. -/
theorem iteratedDeriv_three_chi (n m : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 3 (chi n m) t = 2 * (n : ℝ) / (t + 1) ^ 3 - 2 * (m : ℝ) / t ^ 3 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ]
  have h1 := hasDerivAt_const_div_add_pow (-(n : ℝ)) 1 2 (by linarith : t + 1 ≠ 0)
  have h2 := hasDerivAt_const_div_add_pow (m : ℝ) 0 2 (by simpa using ht.ne')
  refine (((h1.add h2).congr_deriv ?_).congr_of_eventuallyEq ?_).deriv
  · push_cast; simp only [add_zero, neg_mul, neg_neg, neg_div]; ring
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [iteratedDeriv_two_chi n m hs]; simp

end Papers.arxiv_2111_11221
