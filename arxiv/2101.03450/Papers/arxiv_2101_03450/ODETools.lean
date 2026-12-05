module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyeok Byeon, Seung-Yeal Ha, Hansol Park,
   "Asymptotic interplay of states and adapted coupling gains in the Lohe hermitian sphere
   model", arXiv:2101.03450 (v1), https://arxiv.org/abs/2101.03450. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Scalar ODE Comparison, Barbalat's Lemma, and Barrier Tools

Scalar differential inequality comparison lemmas on `[0, ∞)`, Barbalat's lemma, the damped
linear ODE decay estimate of Ha–Kim–Lee–Noh, and a finite-maximum Riccati barrier lemma for
state diameter decay.

## Main declarations

- `linear_ode_eq_exp`, `linear_ode_lower_exp`, `linear_ode_const_lower`,
  `linear_ode_const_upper`: integrating-factor identities and comparison bounds for scalar
  linear ODEs on `[0, ∞)`.
- `ode_le_mul_exp_neg_integral`: exponential integral comparison for `L' ≤ -K * L`.
- `barbalat_lemma`: Barbalat's lemma (`L4.4`).
- `damped_ode_bound`, `damped_ode_tendsto_zero`: damped linear ODE bound and asymptotic
  vanishing (`L4.5`).
- `finset_sup_riccati_le_exp`: barrier decay estimate for a finite maximum of differentiable
  functions satisfying a Riccati differential inequality at maximizing indices.

## Source correspondence

- `arXiv:2101.03450v1`, `main.tex`:
  - Section 4 (`L4.4`, `L4.5`, `D-2-0-0`, `D-2-0-1`, `D-2-2`)
  - Section 5 (`E-3`, `NE-7`, `NE-8`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03450

open Filter MeasureTheory Set Topology

section MonotoneCalculus

/-- A continuous function on `[a, b]` whose derivative is nonnegative on `(a, b)` is
monotone nondecreasing on `[a, b]`. -/
theorem monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Ioo a b, 0 ≤ f' t) :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hf ?_ ?_
  · rw [interior_Icc]
    exact fun t ht ↦ (hf' t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hf' t ht).deriv]
    exact hnn t ht

/-- A continuous function on `[a, b]` whose derivative is nonpositive on `(a, b)` is
antitone on `[a, b]`. -/
theorem antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hnp : ∀ t ∈ Ioo a b, f' t ≤ 0) :
    AntitoneOn f (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hf ?_ ?_
  · rw [interior_Icc]
    exact fun t ht ↦ (hf' t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hf' t ht).deriv]
    exact hnp t ht

/-- A continuous function on `[0, ∞)` whose derivative is nonnegative on `(0, ∞)` is
monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_Ici_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0))
    (hf' : ∀ t > 0, HasDerivAt f (f' t) t)
    (hnn : ∀ t > 0, 0 ≤ f' t) :
    MonotoneOn f (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  have hy0 : 0 ≤ y := mem_Ici.mp hy
  exact monotoneOn_Icc_of_hasDerivAt_nonneg (hf.mono (fun _ hz ↦ hz.1))
    (fun t ht ↦ hf' t ht.1)
    (fun t ht ↦ hnn t ht.1)
    ⟨hx0, hxy⟩ (right_mem_Icc.mpr hy0) hxy

/-- A continuous function on `[0, ∞)` whose derivative is nonpositive on `(0, ∞)` is
antitone on `[0, ∞)`. -/
theorem antitoneOn_Ici_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0))
    (hf' : ∀ t > 0, HasDerivAt f (f' t) t)
    (hnp : ∀ t > 0, f' t ≤ 0) :
    AntitoneOn f (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  have hy0 : 0 ≤ y := mem_Ici.mp hy
  exact antitoneOn_Icc_of_hasDerivAt_nonpos (hf.mono (fun _ hz ↦ hz.1))
    (fun t ht ↦ hf' t ht.1)
    (fun t ht ↦ hnp t ht.1)
    ⟨hx0, hxy⟩ (right_mem_Icc.mpr hy0) hxy

/-- A continuous function on `[0, ∞)` with zero derivative on `(0, ∞)` is constant on `[0, ∞)`. -/
theorem eq_on_Ici_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0))
    (hf' : ∀ t > 0, HasDerivAt f 0 t) :
    ∀ t ≥ 0, f t = f 0 := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
  have hmono := monotoneOn_Ici_of_hasDerivAt_nonneg hf hf' (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_Ici_of_hasDerivAt_nonpos hf hf' (fun _ _ ↦ le_rfl)
  exact le_antisymm (hanti h0 ht ht) (hmono h0 ht ht)

/-- Bounded derivative on `(0, ∞)` implies uniform continuity on `[0, ∞)`. -/
theorem uniformContinuousOn_Ici_of_hasDerivAt_bdd {f f' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ContinuousOn f (Ici 0))
    (hf' : ∀ t > 0, HasDerivAt f (f' t) t)
    (hbdd : ∀ t > 0, |f' t| ≤ M) :
    UniformContinuousOn f (Ici 0) := by
  have hupper : AntitoneOn (fun t ↦ f t - M * t) (Ici 0) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos
      (hf.sub (continuous_const.mul continuous_id).continuousOn)
      (fun t ht ↦ (hf' t ht).sub ((hasDerivAt_id t).const_mul M)) fun t ht ↦ ?_
    have h1 := (abs_le.mp (hbdd t ht)).2
    linarith
  have hlower : MonotoneOn (fun t ↦ f t + M * t) (Ici 0) := by
    refine monotoneOn_Ici_of_hasDerivAt_nonneg
      (hf.add (continuous_const.mul continuous_id).continuousOn)
      (fun t ht ↦ (hf' t ht).add ((hasDerivAt_id t).const_mul M)) fun t ht ↦ ?_
    have h1 := (abs_le.mp (hbdd t ht)).1
    linarith
  have hlip : LipschitzOnWith M.toNNReal f (Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal M hM, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · have hu : f y - M * y ≤ f x - M * x := hupper hx hy hxy
      have hl : f x + M * x ≤ f y + M * y := hlower hx hy hxy
      rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_le]
      constructor <;> linarith
    · have hu : f x - M * x ≤ f y - M * y := hupper hy hx hyx
      have hl : f y + M * y ≤ f x + M * x := hlower hy hx hyx
      rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_le]
      constructor <;> linarith
  exact hlip.uniformContinuousOn

end MonotoneCalculus

section LinearODE

private lemma hasDerivAt_exp_mul {y : ℝ → ℝ} {γ y' t : ℝ} (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ Real.exp (γ * s) * y s) (Real.exp (γ * t) * (y' + γ * y t)) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (γ * s)) (Real.exp (γ * t) * γ) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul γ).exp
  convert hexp.mul hy using 1
  ring

/-- Unique solution `y(t) = y(0) e^{-γ t}` for `y' = -γ y` on `[0, ∞)`. -/
theorem linear_ode_eq_exp {y : ℝ → ℝ} {γ : ℝ}
    (hy : ContinuousOn y (Ici 0))
    (hy' : ∀ t > 0, HasDerivAt y (-γ * y t) t) :
    ∀ t ≥ 0, y t = y 0 * Real.exp (-γ * t) := by
  have hconst : ∀ t ≥ 0, Real.exp (γ * t) * y t = Real.exp (γ * 0) * y 0 := by
    refine eq_on_Ici_of_hasDerivAt_zero
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hy)
      fun t ht ↦ ?_
    convert hasDerivAt_exp_mul (γ := γ) (hy' t ht) using 1
    ring
  intro t ht
  have h := hconst t ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  calc y t = Real.exp (-γ * t) * (Real.exp (γ * t) * y t) := by
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf
        simp
    _ = y 0 * Real.exp (-γ * t) := by rw [h, mul_comm]

/-- Lower bound `y(a) e^{-γ (t - a)} ≤ y(t)` for `y' ≥ -γ y` on `[a, b]`. -/
theorem linear_ode_lower_exp_Icc {y y' : ℝ → ℝ} {γ a b : ℝ}
    (hy : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo a b, -γ * y t ≤ y' t) :
    ∀ t ∈ Icc a b, y a * Real.exp (-γ * (t - a)) ≤ y t := by
  intro t ht
  have hmono : MonotoneOn (fun s ↦ Real.exp (γ * s) * y s) (Icc a b) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hy)
      (fun s hs ↦ hasDerivAt_exp_mul (hy' s hs)) fun s hs ↦ ?_
    have h1 := hineq s hs
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hle := hmono (left_mem_Icc.mpr (le_trans ht.1 ht.2)) ht ht.1
  calc y a * Real.exp (-γ * (t - a))
      = Real.exp (-γ * t) * (Real.exp (γ * a) * y a) := by
        rw [mul_comm (y a), ← mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (-γ * t) * (Real.exp (γ * t) * y t) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = y t := by
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf
        simp

/-- Lower bound `y(0) e^{-γ t} ≤ y(t)` for `y' ≥ -γ y` on `[0, ∞)`. -/
theorem linear_ode_lower_exp {y y' : ℝ → ℝ} {γ : ℝ}
    (hy : ContinuousOn y (Ici 0))
    (hy' : ∀ t > 0, HasDerivAt y (y' t) t)
    (hineq : ∀ t > 0, -γ * y t ≤ y' t) :
    ∀ t ≥ 0, y 0 * Real.exp (-γ * t) ≤ y t := by
  intro t ht
  have h := linear_ode_lower_exp_Icc (a := 0) (b := t) (hy.mono Icc_subset_Ici_self)
    (fun s hs ↦ hy' s hs.1) (fun s hs ↦ hineq s hs.1) t (right_mem_Icc.mpr ht)
  simpa using h

/-- Upper bound `y(t) ≤ (y(a) - C / γ) e^{-γ (t - a)} + C / γ` for `y' ≤ -γ y + C` on `[a, b]`. -/
theorem linear_ode_const_upper_Icc {y y' : ℝ → ℝ} {γ C a b : ℝ} (hγ : γ ≠ 0)
    (hy : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo a b, y' t ≤ -γ * y t + C) :
    ∀ t ∈ Icc a b, y t ≤ (y a - C / γ) * Real.exp (-γ * (t - a)) + C / γ := by
  intro t ht
  have hlow := linear_ode_lower_exp_Icc (y := fun s ↦ C / γ - y s) (y' := fun s ↦ -y' s) (γ := γ)
    (continuousOn_const.sub hy)
    (fun s hs ↦ (hy' s hs).const_sub (C / γ) |>.congr_deriv (by ring))
    (fun s hs ↦ by
      have h1 := hineq s hs
      have h2 : γ * (C / γ) = C := mul_div_cancel₀ C hγ
      linarith) t ht
  linarith

/-- Lower bound `(y(a) - c / γ) e^{-γ (t - a)} + c / γ ≤ y(t)` for `y' ≥ -γ y + c` on `[a, b]`. -/
theorem linear_ode_const_lower_Icc {y y' : ℝ → ℝ} {γ c a b : ℝ} (hγ : γ ≠ 0)
    (hy : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo a b, -γ * y t + c ≤ y' t) :
    ∀ t ∈ Icc a b, (y a - c / γ) * Real.exp (-γ * (t - a)) + c / γ ≤ y t := by
  intro t ht
  have hlow := linear_ode_lower_exp_Icc (y := fun s ↦ y s - c / γ) (y' := y') (γ := γ)
    (hy.sub continuousOn_const)
    (fun s hs ↦ (hy' s hs).sub_const (c / γ))
    (fun s hs ↦ by
      have h1 := hineq s hs
      have h2 : γ * (c / γ) = c := mul_div_cancel₀ c hγ
      linarith) t ht
  linarith

/-- Upper bound `y(t) ≤ (y(0) - C / γ) e^{-γ t} + C / γ` for `y' ≤ -γ y + C` on `[0, ∞)`. -/
theorem linear_ode_const_upper {y y' : ℝ → ℝ} {γ C : ℝ} (hγ : γ ≠ 0)
    (hy : ContinuousOn y (Ici 0))
    (hy' : ∀ t > 0, HasDerivAt y (y' t) t)
    (hineq : ∀ t > 0, y' t ≤ -γ * y t + C) :
    ∀ t ≥ 0, y t ≤ (y 0 - C / γ) * Real.exp (-γ * t) + C / γ := by
  intro t ht
  have h := linear_ode_const_upper_Icc hγ (a := 0) (b := t) (hy.mono Icc_subset_Ici_self)
    (fun s hs ↦ hy' s hs.1) (fun s hs ↦ hineq s hs.1) t (right_mem_Icc.mpr ht)
  simpa using h

/-- Lower bound `(y(0) - c / γ) e^{-γ t} + c / γ ≤ y(t)` for `y' ≥ -γ y + c` on `[0, ∞)`. -/
theorem linear_ode_const_lower {y y' : ℝ → ℝ} {γ c : ℝ} (hγ : γ ≠ 0)
    (hy : ContinuousOn y (Ici 0))
    (hy' : ∀ t > 0, HasDerivAt y (y' t) t)
    (hineq : ∀ t > 0, -γ * y t + c ≤ y' t) :
    ∀ t ≥ 0, (y 0 - c / γ) * Real.exp (-γ * t) + c / γ ≤ y t := by
  intro t ht
  have h := linear_ode_const_lower_Icc hγ (a := 0) (b := t) (hy.mono Icc_subset_Ici_self)
    (fun s hs ↦ hy' s hs.1) (fun s hs ↦ hineq s hs.1) t (right_mem_Icc.mpr ht)
  simpa using h

/-- Exponential integral comparison `L(t) ≤ L(0) exp(-∫_0^t K(s) ds)` for `L' ≤ -K L` on
`[0, ∞)`. -/
theorem ode_le_mul_exp_neg_integral {L L' K : ℝ → ℝ}
    (hL : ContinuousOn L (Ici 0))
    (hK : ContinuousOn K (Ici 0))
    (hL' : ∀ t > 0, HasDerivAt L (L' t) t)
    (hineq : ∀ t > 0, L' t ≤ -K t * L t) :
    ∀ t ≥ 0, L t ≤ L 0 * Real.exp (-∫ s in (0 : ℝ)..t, K s) := by
  intro t ht
  have h := TauCeti.le_mul_exp_integral_of_deriv_le_mul (a := 0) (b := t) ht
    (hL.mono Icc_subset_Ici_self)
    (hK.neg.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self))
    ((hK.neg.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
    (fun s hs ↦ hL' s hs.1)
    (fun s hs ↦ hineq s hs.1)
  simpa [intervalIntegral.integral_neg] using h

end LinearODE

section BarbalatAndDampedODE

/-- Barbalat's lemma: if `f` is uniformly continuous on `[0, ∞)` and `t ↦ ∫_0^t f(s) ds`
converges to a finite real limit as `t → ∞`, then `lim_{t → ∞} f(t) = 0`. -/
theorem barbalat_lemma {f : ℝ → ℝ} (huc : UniformContinuousOn f (Ici 0))
    (hint : ∃ L : ℝ, Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, f s) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := hint
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  set η : ℝ := min (δ / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) one_pos
  have hη_lt_δ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hdiff : Tendsto (fun t ↦ (∫ s in (0 : ℝ)..(t + η), f s) - ∫ s in (0 : ℝ)..t, f s)
      atTop (𝓝 0) := by
    have hshift : Tendsto (fun t : ℝ ↦ t + η) atTop atTop :=
      tendsto_atTop_add_const_right atTop η tendsto_id
    simpa [sub_self] using (hL.comp hshift).sub hL
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hdiff ((ε / 2) * η) (mul_pos (half_pos hε) hη_pos)
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right T 0) ht
  have htT : T ≤ t := le_trans (le_max_left T 0) ht
  have hf_cont : ContinuousOn f (Ici 0) := huc.continuousOn
  have hint1 : IntervalIntegrable f volume 0 t :=
    (hf_cont.mono (by rw [uIcc_of_le ht0]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hint2 : IntervalIntegrable f volume t (t + η) :=
    (hf_cont.mono (by
      rw [uIcc_of_le (by linarith)]
      exact fun x hx ↦ le_trans ht0 hx.1)).intervalIntegrable
  have hadj : (∫ s in (0 : ℝ)..(t + η), f s) - ∫ s in (0 : ℝ)..t, f s =
      ∫ s in t..(t + η), f s := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hsmall : |∫ s in t..(t + η), f s| < (ε / 2) * η := by
    simpa [Real.dist_eq, hadj] using hT t htT
  rw [Real.dist_eq, sub_zero]
  by_contra hge
  push Not at hge
  rcases le_iff_lt_or_eq.mp (abs_nonneg (f t)) with hpos_abs | habs0
  · rcases abs_cases (f t) with ⟨hft, h_eq⟩ | ⟨hft, h_eq⟩
    · have hft_ge : ε ≤ f t := by linarith
      have hlow_on : ∀ s ∈ Icc t (t + η), ε / 2 ≤ f s := fun s hs ↦ by
        have hs0 : s ∈ Ici (0 : ℝ) := le_trans ht0 hs.1
        have hdist : dist s t < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.2]
        have hclose : |f s - f t| < ε / 2 := by
          simpa [Real.dist_eq] using hδ s hs0 t ht0 hdist
        linarith [(abs_lt.mp hclose).1]
      have hint_ge : (ε / 2) * η ≤ ∫ s in t..(t + η), f s := by
        have hconst : ∫ _s in t..(t + η), (ε / 2 : ℝ) = (ε / 2) * η := by
          simp
          ring
        rw [← hconst]
        exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint2 hlow_on
      linarith [(abs_lt.mp hsmall).2]
    · have hft_le : f t ≤ -ε := by linarith
      have hupp_on : ∀ s ∈ Icc t (t + η), f s ≤ -(ε / 2) := fun s hs ↦ by
        have hs0 : s ∈ Ici (0 : ℝ) := le_trans ht0 hs.1
        have hdist : dist s t < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.2]
        have hclose : |f s - f t| < ε / 2 := by
          simpa [Real.dist_eq] using hδ s hs0 t ht0 hdist
        linarith [(abs_lt.mp hclose).2]
      have hint_le : ∫ s in t..(t + η), f s ≤ -(ε / 2) * η := by
        have hconst : ∫ _s in t..(t + η), (-(ε / 2) : ℝ) = -(ε / 2) * η := by
          simp
          ring
        rw [← hconst]
        exact intervalIntegral.integral_mono_on (by linarith) hint2 intervalIntegrable_const hupp_on
      linarith [(abs_lt.mp hsmall).1]
  · linarith

/-- Monotone dichotomy for the integral of a nonnegative continuous function on `[0, ∞)`: either
the integral diverges to `+∞` or it converges to a finite nonnegative limit. -/
theorem tendsto_integral_atTop_or_exists_tendsto {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hnn : ∀ t ≥ 0, 0 ≤ g t) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, g s) atTop atTop ∨
      ∃ L : ℝ, 0 ≤ L ∧ (∀ t ≥ 0, ∫ s in (0 : ℝ)..t, g s ≤ L) ∧
        Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, g s) atTop (𝓝 L) := by
  set G : ℝ → ℝ := fun t ↦ if 0 ≤ t then ∫ s in (0 : ℝ)..t, g s else 0
  have hG_eq : ∀ t ≥ 0, G t = ∫ s in (0 : ℝ)..t, g s := fun t ht ↦ by
    simp [G, ht]
  have hG_mono : Monotone G := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := le_trans ha hab
      rw [hG_eq a ha, hG_eq b hb]
      have hint1 : IntervalIntegrable g volume 0 a :=
        (hg.mono (by rw [uIcc_of_le ha]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hint2 : IntervalIntegrable g volume a b :=
        (hg.mono (by
          rw [uIcc_of_le hab]
          exact fun x hx ↦ le_trans ha hx.1)).intervalIntegrable
      have hadj := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have hpos : 0 ≤ ∫ s in a..b, g s :=
        intervalIntegral.integral_nonneg hab fun s hs ↦ hnn s (le_trans ha hs.1)
      linarith
    · have ha_neg : G a = 0 := by simp [G, ha]
      rw [ha_neg]
      by_cases hb : 0 ≤ b
      · rw [hG_eq b hb]
        exact intervalIntegral.integral_nonneg hb fun s hs ↦ hnn s hs.1
      · simp [G, hb]
  have hev : (fun t ↦ ∫ s in (0 : ℝ)..t, g s) =ᶠ[atTop] G := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hG_eq t ht).symm
  by_cases hbdd : BddAbove (range G)
  · right
    refine ⟨⨆ t, G t, ?_, ?_, ?_⟩
    · have h0 : G 0 = 0 := by simp [G]
      rw [← h0]
      exact le_ciSup hbdd 0
    · intro t ht
      rw [← hG_eq t ht]
      exact le_ciSup hbdd t
    · exact (tendsto_atTop_ciSup hG_mono hbdd).congr' hev.symm
  · left
    refine (tendsto_atTop_atTop_of_monotone hG_mono fun M ↦ ?_).congr' hev.symm
    obtain ⟨y, ⟨x, rfl⟩, hy⟩ := not_bddAbove_iff.mp hbdd M
    exact ⟨x, hy.le⟩

/-- A continuous function on `[0, ∞)` converging to `0` at `+∞` has bounded absolute value on
`[0, ∞)`. -/
theorem bddAbove_abs_image_Ici_of_tendsto_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (htend : Tendsto f atTop (𝓝 0)) :
    BddAbove ((fun s ↦ |f s|) '' Ici 0) := by
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend 1 one_pos
  set T₀ : ℝ := max T 0
  have hcomp : IsCompact ((fun s ↦ |f s|) '' Icc 0 T₀) :=
    isCompact_Icc.image_of_continuousOn (hf.abs.mono Icc_subset_Ici_self)
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  refine ⟨max M 1, ?_⟩
  rintro _ ⟨s, hs : 0 ≤ s, rfl⟩
  by_cases hsT : s ≤ T₀
  · exact le_trans (hM ⟨s, ⟨hs, hsT⟩, rfl⟩) (le_max_left M 1)
  · push Not at hsT
    have hlt : |f s| < 1 := by
      simpa [Real.dist_eq] using hT s (le_trans (le_max_left T 0) hsT.le)
    exact le_trans hlt.le (le_max_right M 1)

/-- Quantitative bound for a damped linear differential inequality (Ha–Kim–Lee–Noh): if
`y' ≤ -α y + f` on `(0, ∞)` with `α > 0`, `f` continuous on `[0, ∞)`, and `lim_{t → ∞} f(t) = 0`,
then for all `t ≥ 0`,
`y(t) ≤ α⁻¹ sup_{s ∈ [t/2, t]} |f(s)| + y(0) e^{-α t} + (sup_{s ≥ 0} |f(s)| / α) e^{-α t / 2}`. -/
theorem damped_ode_bound {y y' f : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hy : ContinuousOn y (Ici 0))
    (hy' : ∀ t > 0, HasDerivAt y (y' t) t)
    (hf : ContinuousOn f (Ici 0))
    (hf0 : Tendsto f atTop (𝓝 0))
    (hineq : ∀ t > 0, y' t ≤ -α * y t + f t) :
    ∀ t ≥ 0,
      y t ≤ α⁻¹ * sSup ((fun s ↦ |f s|) '' Icc (t / 2) t) +
        y 0 * Real.exp (-α * t) +
        (sSup ((fun s ↦ |f s|) '' Ici 0) / α) * Real.exp (-α * t / 2) := by
  intro t ht
  set Finf : ℝ := sSup ((fun s ↦ |f s|) '' Ici 0)
  set Mt : ℝ := sSup ((fun s ↦ |f s|) '' Icc (t / 2) t)
  have hbinf : BddAbove ((fun s ↦ |f s|) '' Ici 0) :=
    bddAbove_abs_image_Ici_of_tendsto_zero hf hf0
  have hbt : BddAbove ((fun s ↦ |f s|) '' Icc (t / 2) t) :=
    (isCompact_Icc.image_of_continuousOn
      (hf.abs.mono (fun x hx ↦ mem_Ici.mpr (by linarith [hx.1])))).bddAbove
  have hFinf_nn : 0 ≤ Finf :=
    le_trans (abs_nonneg (f 0)) (le_csSup hbinf ⟨0, mem_Ici.mpr le_rfl, rfl⟩)
  have hMt_nn : 0 ≤ Mt :=
    le_trans (abs_nonneg (f (t / 2))) (le_csSup hbt ⟨t / 2, ⟨le_rfl, by linarith⟩, rfl⟩)
  have h1 : y (t / 2) ≤ (y 0 - Finf / α) * Real.exp (-α * (t / 2 - 0)) + Finf / α := by
    refine linear_ode_const_upper_Icc hα.ne' (hy.mono Icc_subset_Ici_self)
      (fun s hs ↦ hy' s hs.1) (fun s hs ↦ ?_) (t / 2) ⟨by positivity, le_rfl⟩
    have hfs : f s ≤ Finf := le_trans (le_abs_self _) (le_csSup hbinf ⟨s, hs.1.le, rfl⟩)
    linarith [hineq s hs.1]
  have h2 : y t ≤ (y (t / 2) - Mt / α) * Real.exp (-α * (t - t / 2)) + Mt / α := by
    refine linear_ode_const_upper_Icc hα.ne'
      (hy.mono fun x hx ↦ mem_Ici.mpr (by linarith [hx.1]))
      (fun s hs ↦ hy' s (by linarith [hs.1]))
      (fun s hs ↦ ?_) t ⟨by linarith, le_rfl⟩
    have hfs : f s ≤ Mt := le_trans (le_abs_self _) (le_csSup hbt ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
    linarith [hineq s (by linarith [hs.1])]
  have hexp_pos : 0 < Real.exp (-α * (t / 2)) := Real.exp_pos _
  have hexp_sq : Real.exp (-α * (t / 2)) * Real.exp (-α * (t / 2)) = Real.exp (-α * t) := by
    rw [← Real.exp_add]
    ring_nf
  have hsub1 : t / 2 - 0 = t / 2 := sub_zero _
  have hsub2 : t - t / 2 = t / 2 := by ring
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hMt_div : 0 ≤ Mt / α := div_nonneg hMt_nn hα.le
  have hFinf_div : 0 ≤ Finf / α := div_nonneg hFinf_nn hα.le
  have hstep1 : y t ≤ y (t / 2) * Real.exp (-α * (t / 2)) + Mt / α := by
    nlinarith [mul_nonneg hMt_div hexp_pos.le]
  have hstep2 : y (t / 2) * Real.exp (-α * (t / 2)) ≤
      y 0 * Real.exp (-α * t) + (Finf / α) * Real.exp (-α * (t / 2)) := by
    have hm := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    calc y (t / 2) * Real.exp (-α * (t / 2))
        ≤ (y 0 - Finf / α) * (Real.exp (-α * (t / 2)) * Real.exp (-α * (t / 2))) +
            (Finf / α) * Real.exp (-α * (t / 2)) := by linarith
      _ = y 0 * Real.exp (-α * t) - (Finf / α) * Real.exp (-α * t) +
            (Finf / α) * Real.exp (-α * (t / 2)) := by rw [hexp_sq]; ring
      _ ≤ y 0 * Real.exp (-α * t) + (Finf / α) * Real.exp (-α * (t / 2)) := by
            linarith [mul_nonneg hFinf_div (Real.exp_pos (-α * t)).le]
  have heq_half : -α * (t / 2) = -α * t / 2 := by ring
  have heq_Mt : Mt / α = α⁻¹ * Mt := div_eq_inv_mul Mt α
  rw [heq_half, heq_Mt] at hstep1
  rw [heq_half] at hstep2
  linarith

/-- Asymptotic vanishing for a nonnegative function satisfying a damped linear differential
inequality: if `0 ≤ y(t)` for all `t ≥ 0` and `y' ≤ -α y + f` with `α > 0` and `f(t) → 0`, then
`y(t) → 0` as `t → ∞`. -/
theorem damped_ode_tendsto_zero {y y' f : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hy : ContinuousOn y (Ici 0))
    (hy_nn : ∀ t ≥ 0, 0 ≤ y t)
    (hy' : ∀ t > 0, HasDerivAt y (y' t) t)
    (hf : ContinuousOn f (Ici 0))
    (hf0 : Tendsto f atTop (𝓝 0))
    (hineq : ∀ t > 0, y' t ≤ -α * y t + f t) :
    Tendsto y atTop (𝓝 0) := by
  have hbnd := damped_ode_bound hα hy hy' hf hf0 hineq
  set Finf : ℝ := sSup ((fun s ↦ |f s|) '' Ici 0)
  have hsup0 : Tendsto (fun t ↦ if 0 ≤ t then sSup ((fun s ↦ |f s|) '' Icc (t / 2) t) else 0)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hf0 (ε / 2) (half_pos hε)
    refine ⟨max (2 * T) 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
    have htT : 2 * T ≤ t := le_trans (le_max_left _ _) ht
    simp only [ht0, ↓reduceIte, Real.dist_eq, sub_zero]
    have hbt : BddAbove ((fun s ↦ |f s|) '' Icc (t / 2) t) :=
      (isCompact_Icc.image_of_continuousOn
        (hf.abs.mono (fun x hx ↦ mem_Ici.mpr (by linarith [hx.1])))).bddAbove
    have hnn : 0 ≤ sSup ((fun s ↦ |f s|) '' Icc (t / 2) t) :=
      le_trans (abs_nonneg (f (t / 2))) (le_csSup hbt ⟨t / 2, ⟨le_rfl, by linarith⟩, rfl⟩)
    rw [abs_of_nonneg hnn]
    have hle : sSup ((fun s ↦ |f s|) '' Icc (t / 2) t) ≤ ε / 2 := by
      refine csSup_le ⟨|f (t / 2)|, ⟨t / 2, ⟨le_rfl, by linarith⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hslt : |f s| < ε / 2 := by
        simpa [Real.dist_eq] using hT s (by linarith [hs.1])
      exact hslt.le
    linarith
  have hexp1 : Tendsto (fun t : ℝ ↦ y 0 * Real.exp (-α * t)) atTop (𝓝 0) := by
    have h0 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    simpa using h0.const_mul (y 0)
  have hexp2 : Tendsto (fun t : ℝ ↦ (Finf / α) * Real.exp (-α * t / 2)) atTop (𝓝 0) := by
    have hneg : -α / 2 < 0 := by linarith
    have heq : (fun t : ℝ ↦ (Finf / α) * Real.exp (-α * t / 2)) =
        fun t : ℝ ↦ (Finf / α) * Real.exp ((-α / 2) * t) := by
      ext t
      ring_nf
    rw [heq]
    have h0 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
    simpa using h0.const_mul (Finf / α)
  have hRHS : Tendsto (fun t ↦
      α⁻¹ * (if 0 ≤ t then sSup ((fun s ↦ |f s|) '' Icc (t / 2) t) else 0) +
        y 0 * Real.exp (-α * t) + (Finf / α) * Real.exp (-α * t / 2)) atTop (𝓝 0) := by
    simpa using ((hsup0.const_mul α⁻¹).add hexp1).add hexp2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRHS ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hy_nn t ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h := hbnd t ht
    simp only [ht, ↓reduceIte]
    exact h

end BarbalatAndDampedODE

section RiccatiMaxBarrier

/-- Barrier decay estimate for a finite supremum `F(t) = sup_{p} f_p(t)`: if each `f_p` is
continuous on `[0, b]` and differentiable on `(0, b]`, `0 ≤ F(0) < α / β`, and at every
`t ∈ (0, b]` and maximizing index `p` with `f_p(t) = F(t)` the derivative satisfies
`f_p'(t) ≤ -α F(t) + β F(t)^2`, then `F(t) ≤ F(0) exp(-(α - β F(0)) t)` on `[0, b]`. -/
theorem finset_sup_riccati_le_exp {ι : Type*} [Fintype ι] [Nonempty ι]
    {f f' : ι → ℝ → ℝ} {b α β : ℝ} (_hb : 0 ≤ b) (_hα : 0 < α) (hβ : 0 < β)
    (hf : ∀ p, ContinuousOn (f p) (Icc 0 b))
    (hf' : ∀ p, ∀ t ∈ Ioc 0 b, HasDerivAt (f p) (f' p t) t)
    (hF0_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun p ↦ f p 0))
    (hF0_lt : Finset.univ.sup' Finset.univ_nonempty (fun p ↦ f p 0) < α / β)
    (hineq : ∀ t ∈ Ioc 0 b, ∀ p,
      f p t = Finset.univ.sup' Finset.univ_nonempty (fun q ↦ f q t) →
        f' p t ≤ -α * Finset.univ.sup' Finset.univ_nonempty (fun q ↦ f q t) +
          β * (Finset.univ.sup' Finset.univ_nonempty (fun q ↦ f q t)) ^ 2) :
    ∀ t ∈ Icc 0 b,
      Finset.univ.sup' Finset.univ_nonempty (fun p ↦ f p t) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun p ↦ f p 0) *
          Real.exp (-(α - β * Finset.univ.sup' Finset.univ_nonempty (fun p ↦ f p 0)) * t) := by
  set F : ℝ → ℝ := fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun p ↦ f p t)
  have hF_cont : ContinuousOn F (Icc 0 b) := by
    have hsup : ∀ (S : Finset ι) (hS : S.Nonempty),
        ContinuousOn (fun t ↦ S.sup' hS (fun p ↦ f p t)) (Icc 0 b) := by
      intro S hS
      induction hS using Finset.Nonempty.cons_induction with
      | singleton p => simpa using hf p
      | cons p S' hp hS' ih =>
        have heq : (fun t ↦ (Finset.cons p S' hp).sup' (Finset.cons_nonempty hp)
            fun q ↦ f q t) = fun t ↦ f p t ⊔ S'.sup' hS' (fun q ↦ f q t) := by
          ext t
          exact Finset.sup'_cons hS' _
        rw [heq]
        exact (hf p).sup ih
    exact hsup Finset.univ Finset.univ_nonempty
  have hbar : ∀ ε : ℝ, 0 < ε → F 0 + ε < α / β → ∀ t ∈ Icc 0 b,
      F t < (F 0 + ε) * Real.exp (-(α - β * (F 0 + ε)) * t) := by
    intro ε hε hε_lt
    set r : ℝ := α - β * (F 0 + ε)
    have hr_pos : 0 < r := by
      have h1 := (lt_div_iff₀ hβ).mp hε_lt
      linarith
    set B : ℝ → ℝ := fun t ↦ (F 0 + ε) * Real.exp (-r * t)
    have hB_cont : Continuous B :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hB_deriv : ∀ t, HasDerivAt B (-r * B t) t := fun t ↦ by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-r)).exp
      convert hexp.const_mul (F 0 + ε) using 1
      simp only [B]
      ring
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀_mem, ht₀_ge⟩ := hnot
    set S : Set ℝ := {t ∈ Icc 0 b | B t ≤ F t}
    have hS_ne : S.Nonempty := ⟨t₀, ht₀_mem, ht₀_ge⟩
    have hS_closed : IsClosed S := by
      have heq : S = Icc 0 b ∩ {t | 0 ≤ F t - B t} := by
        ext t
        simp [S, sub_nonneg]
      rw [heq]
      exact (hF_cont.sub hB_cont.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    set t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have h0_not : (0 : ℝ) ∉ S := by
      intro h0S
      have hB0 : B 0 = F 0 + ε := by simp [B]
      linarith [h0S.2]
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 (fun h ↦ h0_not (h ▸ ht₁_mem))
    have ht₁_Ioc : t₁ ∈ Ioc 0 b := ⟨ht₁_pos, ht₁_mem.1.2⟩
    have hlt_before : ∀ s ∈ Ico 0 t₁, F s < B s := fun s hs ↦ by
      by_contra hge
      push Not at hge
      have hsS : s ∈ S := ⟨⟨hs.1, le_trans hs.2.le ht₁_mem.1.2⟩, hge⟩
      linarith [csInf_le hS_bdd hsS, hs.2]
    have hFB_eq : F t₁ = B t₁ := by
      refine le_antisymm ?_ ht₁_mem.2
      have hlim : Tendsto (fun s ↦ B s - F s) (𝓝[<] t₁) (𝓝 (B t₁ - F t₁)) := by
        have hwithin : ContinuousWithinAt (fun s ↦ B s - F s) (Icc 0 b) t₁ :=
          (hB_cont.continuousOn.sub hF_cont) t₁ ht₁_mem.1
        refine hwithin.mono_of_mem_nhdsWithin ?_
        have hmem : Ioo 0 t₁ ∈ 𝓝[<] t₁ := Ioo_mem_nhdsLT ht₁_pos
        filter_upwards [hmem] with s hs using ⟨hs.1.le, le_trans hs.2.le ht₁_mem.1.2⟩
      have hnn : ∀ᶠ s in 𝓝[<] t₁, 0 ≤ B s - F s := by
        filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs
        exact (hlt_before s ⟨hs.1.le, hs.2⟩).le |> sub_nonneg.mpr
      linarith [ge_of_tendsto hlim hnn]
    obtain ⟨p, _, hp_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun q ↦ f q t₁)
    have hp_eq_F : f p t₁ = F t₁ := hp_max.symm
    have hp_eq_B : f p t₁ = B t₁ := hp_eq_F.trans hFB_eq
    have hdiff_deriv : HasDerivAt (fun s ↦ B s - f p s) (-r * B t₁ - f' p t₁) t₁ :=
      (hB_deriv t₁).sub (hf' p t₁ ht₁_Ioc)
    have hslope_lim : Tendsto (slope (fun s ↦ B s - f p s) t₁)
        (𝓝[<] t₁) (𝓝 (-r * B t₁ - f' p t₁)) := by
      have hw := hdiff_deriv.hasDerivWithinAt (s := Iio t₁)
      rw [hasDerivWithinAt_iff_tendsto_slope] at hw
      rwa [Set.sdiff_singleton_eq_self (lt_irrefl t₁)] at hw
    have hslope_le : ∀ᶠ s in 𝓝[<] t₁, slope (fun s ↦ B s - f p s) t₁ s ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs
      rw [slope_def_field]
      have hfp_le : f p s ≤ F s :=
        Finset.le_sup' (f := fun q ↦ f q s) (Finset.mem_univ p)
      have hpos_num : 0 < B s - f p s := by linarith [hlt_before s ⟨hs.1.le, hs.2⟩]
      have hzero_t1 : B t₁ - f p t₁ = 0 := sub_eq_zero.mpr hp_eq_B.symm
      rw [hzero_t1, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos hpos_num.le (by linarith [hs.2])
    have hderiv_ge : -r * B t₁ ≤ f' p t₁ := by
      have hle0 := le_of_tendsto hslope_lim hslope_le
      linarith
    have hricc : f' p t₁ ≤ -α * F t₁ + β * F t₁ ^ 2 := hineq t₁ ht₁_Ioc p hp_eq_F
    have hB_pos : 0 < B t₁ := mul_pos (by linarith) (Real.exp_pos _)
    have hB_lt : B t₁ < F 0 + ε := by
      have hneg : -r * t₁ < 0 := by nlinarith
      calc B t₁ = (F 0 + ε) * Real.exp (-r * t₁) := rfl
        _ < (F 0 + ε) * 1 :=
            mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr hneg) (by linarith)
        _ = F 0 + ε := mul_one _
    rw [hFB_eq] at hricc
    have hcomb : (-r) * B t₁ ≤ (-α + β * B t₁) * B t₁ := by nlinarith
    have hdiv : -r ≤ -α + β * B t₁ := le_of_mul_le_mul_right hcomb hB_pos
    have hcontra : F 0 + ε ≤ B t₁ := by
      have : β * (F 0 + ε) ≤ β * B t₁ := by linarith [show r = α - β * (F 0 + ε) from rfl]
      exact le_of_mul_le_mul_left this hβ
    linarith
  intro t ht
  have hF0_lt' : F 0 < α / β := hF0_lt
  set δ₀ : ℝ := (α / β - F 0) / 2
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    linarith
  have hlim : Tendsto (fun ε : ℝ ↦ (F 0 + ε) * Real.exp (-(α - β * (F 0 + ε)) * t))
      (𝓝[>] 0) (𝓝 (F 0 * Real.exp (-(α - β * F 0) * t))) := by
    have hlin : Continuous fun ε : ℝ ↦ -(α - β * (F 0 + ε)) * t :=
      (continuous_const.sub
        (continuous_const.mul (continuous_const.add continuous_id))).neg.mul continuous_const
    have hc : Continuous fun ε : ℝ ↦ (F 0 + ε) * Real.exp (-(α - β * (F 0 + ε)) * t) :=
      (continuous_const.add continuous_id).mul (Real.continuous_exp.comp hlin)
    have hc0 : ContinuousAt (fun ε : ℝ ↦ (F 0 + ε) * Real.exp (-(α - β * (F 0 + ε)) * t)) 0 :=
      hc.continuousAt
    have htend0 := hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [add_zero] using htend0
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
  exact (hbar ε hε.1 (by dsimp [δ₀] at hε; linarith [hε.2]) t ht).le

end RiccatiMaxBarrier

end Papers.arxiv_2101_03450
