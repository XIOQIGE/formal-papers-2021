module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, "Existence of steady
   states of the massless Einstein-Vlasov system surrounding a Schwarzschild black hole",
   arXiv:2102.08170 (v1), https://arxiv.org/abs/2102.08170, DOI:
   https://doi.org/10.1007/s00023-021-01104-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08170.System

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hawking Mass Law, Fundamental TOV Identity, and Andréasson Compactness Bound

Formalizes the Hawking mass integration of Eq. (1), the equivalence with the corrected
Schwarzschild-to-shell radial mass integral, the generalized Tolman–Oppenheimer–Volkoff integral
identity (26) (with corrected boundary term `-M₀ / r²`), and the sharp
Andréasson compactness bound `2 m(r) / r < 8 / 9` surrounding a Schwarzschild black hole.

## Main declarations

- `hawkingMass_eq_integral_from_two_mul`, `exp_neg_two_mul_lam_eq_hawkingMass`,
  `exp_neg_two_mul_lam_eq_schwarzschildMetricCoeff`: Hawking mass relation `e^{-2λ} = 1 - 2 m / r`
  and inverse metric relation `e^{2λ} = (1 - 2 m / r)⁻¹`.
- `fundamental_tov_integral_eq`: generalized TOV integral identity.
- `andreasson_compactness_bound`, `compactnessRatio_lt_eight_ninths`: sharp `2 m / r < 8 / 9`
  bound on `[R₀, Rmax]` and global compactness bound `Γ < 8 / 9` for compactly supported shells.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Sections 2 & 4):
Hawking mass definition, relation `e^{2λ} = (1 - 2m/r)^{-1}`, compactness bound `Γ < 8 / 9`,
and fundamental identity (26).

## Formalization notes

In Section 4 (line 487 of `massless-bh-7.tex`), Eq. (26) writes the boundary
term as `-M₀ / R₀²`; differentiating `s² μ'(s) e^{μ(s) - λ(s)}` from `R₀` to `r` and dividing by
`r²` yields `-M₀ / r²`, formalized in `fundamental_tov_integral_eq`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2102_08170

section HawkingMassAndCompactness

private theorem eq_const_on_Icc_of_hasDerivAt_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_deriv : ∀ t ∈ Ioo a b, HasDerivAt g 0 t) :
    ∀ t ∈ Icc a b, g t = g a := by
  have hd : ∀ t ∈ interior (Icc a b), HasDerivWithinAt g 0 (interior (Icc a b)) t :=
    fun t ht ↦ (hg_deriv t (by rwa [interior_Icc] at ht)).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont hd fun _ _ ↦ le_rfl
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hd fun _ _ ↦ le_rfl
  exact fun t ht ↦ le_antisymm (hanti ⟨le_rfl, hab⟩ ht ht.1) (hmono ⟨le_rfl, hab⟩ ht ht.1)

/-- In a Schwarzschild vacuum region `[2 M₀, R₀]` (`ρ = 0`), integrating the Hawking mass from the
horizon `2 M₀` gives the exact same value as `hawkingMass M₀ R₀ ρ r`. -/
theorem hawkingMass_eq_integral_from_two_mul {M₀ R₀ r : ℝ} (h2M : 2 * M₀ ≤ R₀) (hr : R₀ ≤ r)
    {ρ : ℝ → ℝ} (hρ_cont : ContinuousOn ρ (Icc (2 * M₀) r))
    (hvac : ∀ s ∈ Icc (2 * M₀) R₀, ρ s = 0) :
    M₀ + 4 * Real.pi * ∫ s in (2 * M₀)..r, s ^ 2 * ρ s = hawkingMass M₀ R₀ ρ r := by
  have hint1 : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume (2 * M₀) R₀ :=
    ((continuousOn_pow 2).mul (hρ_cont.mono (Icc_subset_Icc_right hr))).intervalIntegrable_of_Icc
      h2M
  have hint2 : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume R₀ r :=
    ((continuousOn_pow 2).mul (hρ_cont.mono (Icc_subset_Icc_left h2M))).intervalIntegrable_of_Icc
      hr
  have hzero : ∫ s in (2 * M₀)..R₀, s ^ 2 * ρ s = 0 := by
    have hcongr : ∫ s in (2 * M₀)..R₀, s ^ 2 * ρ s = ∫ _ in (2 * M₀)..R₀, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le h2M] at hs
      rw [hvac s hs, mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hzero, zero_add,
    hawkingMass_def]

/-- Hawking mass relation `e^{-2λ(s)} = 1 - 2 m(s) / s` on `[R₀, r]` integrated from the
first radial Einstein equation `e^{-2λ} (2 s λ' - 1) + 1 = 8π s² ρ` and initial data
`e^{-2λ(R₀)} = 1 - 2 M₀ / R₀`. -/
theorem exp_neg_two_mul_lam_eq_hawkingMass {M₀ R₀ r : ℝ} (hR₀ : 0 < R₀) (hr : R₀ ≤ r)
    {lam lam' ρ : ℝ → ℝ}
    (hlam_cont : ContinuousOn lam (Icc R₀ r))
    (hlam_deriv : ∀ s ∈ Ioo R₀ r, HasDerivAt lam (lam' s) s)
    (hρ_cont : ContinuousOn ρ (Icc R₀ r))
    (hee12 : ∀ s ∈ Ioo R₀ r,
      Real.exp (-2 * lam s) * (2 * s * lam' s - 1) + 1 = 8 * Real.pi * s ^ 2 * ρ s)
    (hinit : Real.exp (-2 * lam R₀) = 1 - 2 * M₀ / R₀) :
    ∀ s ∈ Icc R₀ r, Real.exp (-2 * lam s) = 1 - 2 * hawkingMass M₀ R₀ ρ s / s := by
  let m := hawkingMass M₀ R₀ ρ
  have hint : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume R₀ r :=
    ((continuousOn_pow 2).mul hρ_cont).intervalIntegrable_of_Icc hr
  have hm_cont : ContinuousOn m (Icc R₀ r) := by
    have hprim : ContinuousOn (fun s ↦ ∫ u in R₀..s, u ^ 2 * ρ u) (Icc R₀ r) := by
      simpa only [uIcc_of_le hr] using
        intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    have hm_eq : m = fun s ↦ M₀ + 4 * Real.pi * ∫ u in R₀..s, u ^ 2 * ρ u := by
      ext s
      exact hawkingMass_def M₀ R₀ ρ s
    rw [hm_eq]
    exact continuousOn_const.add (continuousOn_const.mul hprim)
  have hm_deriv : ∀ s ∈ Ioo R₀ r, HasDerivAt m (4 * Real.pi * s ^ 2 * ρ s) s := by
    intro s hs
    have hprim : HasDerivAt (fun t ↦ ∫ u in R₀..t, u ^ 2 * ρ u) (s ^ 2 * ρ s) s := by
      apply intervalIntegral.integral_hasDerivAt_right
      · exact hint.mono_set (uIcc_subset_uIcc_left (by
          simpa only [uIcc_of_le hr] using Ioo_subset_Icc_self hs))
      · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          ((continuousOn_pow 2).mul (hρ_cont.mono Ioo_subset_Icc_self)) s hs
      · exact ((continuousOn_pow 2).mul (hρ_cont.mono Ioo_subset_Icc_self)).continuousAt
          (isOpen_Ioo.mem_nhds hs)
    convert (hprim.const_mul (4 * Real.pi)).const_add M₀ using 1
    · ext x
      dsimp only [m]
      rw [hawkingMass_def]
    · ring
  let g : ℝ → ℝ := fun s ↦ s * (1 - Real.exp (-2 * lam s)) - 2 * m s
  have hg_cont : ContinuousOn g (Icc R₀ r) :=
    (continuousOn_id.mul (continuousOn_const.sub
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hlam_cont)))).sub
      (continuousOn_const.mul hm_cont)
  have hg_deriv : ∀ s ∈ Ioo R₀ r, HasDerivAt g 0 s := by
    intro s hs
    have hexp : HasDerivAt (fun t ↦ Real.exp (-2 * lam t))
        (Real.exp (-2 * lam s) * (-2 * lam' s)) s := by
      simpa [Function.comp_def, mul_comm] using ((hlam_deriv s hs).const_mul (-2)).exp
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-2 * lam t))
        (-(Real.exp (-2 * lam s) * (-2 * lam' s))) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub hexp).congr_deriv (by ring)
    have hprod : HasDerivAt (fun t ↦ t * (1 - Real.exp (-2 * lam t)))
        (1 * (1 - Real.exp (-2 * lam s)) + s * -(Real.exp (-2 * lam s) * (-2 * lam' s))) s :=
      (hasDerivAt_id s).mul hsub
    convert hprod.sub ((hm_deriv s hs).const_mul 2) using 1
    linarith [hee12 s hs]
  intro s hs
  have hs_pos : 0 < s := lt_of_lt_of_le hR₀ hs.1
  have hgs : g s = g R₀ := eq_const_on_Icc_of_hasDerivAt_zero hr hg_cont hg_deriv s hs
  have hgR₀ : g R₀ = 0 := by
    simp only [g, m, hawkingMass_self, hinit]
    field_simp [hR₀.ne']
    ring
  have hzero : s * (1 - Real.exp (-2 * lam s)) - 2 * hawkingMass M₀ R₀ ρ s = 0 :=
    hgs.trans hgR₀
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, div_eq_iff hs_pos.ne']
  linarith

/-- Inverse radial metric identity `e^{2λ(s)} = 1 / (1 - 2 m(s) / s)` on `[R₀, r]` integrated from
the first radial Einstein equation `e^{-2λ} (2 s λ' - 1) + 1 = 8π s² ρ` and initial data
`e^{-2λ(R₀)} = 1 - 2 M₀ / R₀`. -/
theorem exp_neg_two_mul_lam_eq_schwarzschildMetricCoeff {M₀ R₀ r : ℝ} (hR₀ : 0 < R₀) (hr : R₀ ≤ r)
    {lam lam' ρ : ℝ → ℝ}
    (hlam_cont : ContinuousOn lam (Icc R₀ r))
    (hlam_deriv : ∀ s ∈ Ioo R₀ r, HasDerivAt lam (lam' s) s)
    (hρ_cont : ContinuousOn ρ (Icc R₀ r))
    (hee12 : ∀ s ∈ Ioo R₀ r,
      Real.exp (-2 * lam s) * (2 * s * lam' s - 1) + 1 = 8 * Real.pi * s ^ 2 * ρ s)
    (hinit : Real.exp (-2 * lam R₀) = 1 - 2 * M₀ / R₀) :
    ∀ s ∈ Icc R₀ r,
      Real.exp (2 * lam s) = 1 / (1 - 2 * hawkingMass M₀ R₀ ρ s / s) := by
  intro s hs
  have hneg := exp_neg_two_mul_lam_eq_hawkingMass hR₀ hr hlam_cont hlam_deriv hρ_cont hee12 hinit
    s hs
  exact (rotationalHawkingMass_eq_hawkingMass (lt_of_lt_of_le hR₀ hs.1).ne' hneg).2

private theorem hasDerivAt_tov_flux {μ μ' μ'' lam lam' : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hμ : HasDerivAt μ (μ' r) r) (hμ' : HasDerivAt μ' (μ'' r) r)
    (hlam : HasDerivAt lam (lam' r) r) :
    HasDerivAt (fun s ↦ s ^ 2 * μ' s * Real.exp (μ s - lam s))
      (r ^ 2 * Real.exp (μ r - lam r) *
        (μ'' r + (μ' r - lam' r) * (μ' r + 1 / r) + (μ' r + lam' r) / r)) r := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (μ s - lam s))
      (Real.exp (μ r - lam r) * (μ' r - lam' r)) r := by
    simpa [Function.comp_def, mul_comm] using (hμ.sub hlam).exp
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa [pow_one] using hasDerivAt_pow 2 r
  convert ((hpow.mul hμ').mul hexp) using 1
  simp only [Pi.mul_apply]
  field_simp [hr]
  ring

/-- **Fundamental Tolman–Oppenheimer–Volkoff integral identity**:
`(m(r) / r² + 4π r p(r)) e^{μ(r) + λ(r)} - M₀ / r² =`
`(1 / r²) ∫_{R₀}^r 4π η² e^{μ + λ} (ρ + p + 2 p_T) dη`
(correcting the boundary term `- M₀ / R₀²` in Eq. (26)). -/
theorem fundamental_tov_integral_eq {M₀ R₀ r : ℝ} (hR₀ : 0 < R₀) (hr : R₀ ≤ r)
    {μ μ' μ'' lam lam' ρ p pT : ℝ → ℝ}
    (hμ_cont : ContinuousOn μ (Icc R₀ r))
    (hμ'_cont : ContinuousOn μ' (Icc R₀ r))
    (hlam_cont : ContinuousOn lam (Icc R₀ r))
    (hderiv : ∀ s ∈ Ioo R₀ r,
      HasDerivAt μ (μ' s) s ∧ HasDerivAt μ' (μ'' s) s ∧ HasDerivAt lam (lam' s) s)
    (hρ_cont : ContinuousOn ρ (Icc R₀ r))
    (hee12 : ∀ s ∈ Icc R₀ r,
      Real.exp (-2 * lam s) * (2 * s * lam' s - 1) + 1 = 8 * Real.pi * s ^ 2 * ρ s)
    (hee22 : ∀ s ∈ Icc R₀ r,
      Real.exp (-2 * lam s) * (2 * s * μ' s + 1) - 1 = 8 * Real.pi * s ^ 2 * p s)
    (hee4 : ∀ s ∈ Ioo R₀ r,
      μ'' s + (μ' s - lam' s) * (μ' s + 1 / s) = 8 * Real.pi * pT s * Real.exp (2 * lam s))
    (hlam0 : Real.exp (-2 * lam R₀) = 1 - 2 * M₀ / R₀)
    (hp0 : p R₀ = 0)
    (hml0 : μ R₀ + lam R₀ = 0)
    (hint_rhs : IntervalIntegrable
      (fun η ↦ 4 * Real.pi * η ^ 2 * Real.exp (μ η + lam η) * (ρ η + p η + 2 * pT η))
      volume R₀ r) :
    let m := hawkingMass M₀ R₀ ρ
    (m r / r ^ 2 + 4 * Real.pi * r * p r) * Real.exp (μ r + lam r) - M₀ / r ^ 2 =
      (1 / r ^ 2) * ∫ η in R₀..r,
        4 * Real.pi * η ^ 2 * Real.exp (μ η + lam η) * (ρ η + p η + 2 * pT η) := by
  intro m
  have hr_pos : 0 < r := lt_of_lt_of_le hR₀ hr
  have hm_eq : ∀ s ∈ Icc R₀ r, Real.exp (-2 * lam s) = 1 - 2 * m s / s :=
    exp_neg_two_mul_lam_eq_hawkingMass hR₀ hr hlam_cont (fun s hs ↦ (hderiv s hs).2.2) hρ_cont
      (fun s hs ↦ hee12 s (Ioo_subset_Icc_self hs)) hlam0
  let F : ℝ → ℝ := fun s ↦ s ^ 2 * μ' s * Real.exp (μ s - lam s)
  have hF_eq : ∀ s ∈ Icc R₀ r,
      F s = (m s + 4 * Real.pi * s ^ 3 * p s) * Real.exp (μ s + lam s) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hR₀ hs.1
    have hms := hm_eq s hs
    have hp_s := hee22 s hs
    have hsum : m s + 4 * Real.pi * s ^ 3 * p s = s ^ 2 * μ' s * Real.exp (-2 * lam s) := by
      have hm_s : m s = (s / 2) * (1 - Real.exp (-2 * lam s)) := by
        field_simp [hs_pos.ne'] at hms ⊢
        linarith
      have hp_s' : 4 * Real.pi * s ^ 3 * p s =
          (s / 2) * (Real.exp (-2 * lam s) * (2 * s * μ' s + 1) - 1) := by
        linear_combination (s / 2) * hp_s.symm
      rw [hm_s, hp_s']
      ring
    calc F s = s ^ 2 * μ' s * Real.exp (μ s - lam s) := rfl
      _ = s ^ 2 * μ' s * (Real.exp (-2 * lam s) * Real.exp (μ s + lam s)) := by
          rw [← Real.exp_add]
          congr 2
          ring
      _ = (s ^ 2 * μ' s * Real.exp (-2 * lam s)) * Real.exp (μ s + lam s) := by ring
      _ = (m s + 4 * Real.pi * s ^ 3 * p s) * Real.exp (μ s + lam s) := by rw [hsum]
  have hF_cont : ContinuousOn F (Icc R₀ r) :=
    ((continuousOn_pow 2).mul hμ'_cont).mul
      (Real.continuous_exp.comp_continuousOn (hμ_cont.sub hlam_cont))
  have hF_deriv : ∀ s ∈ Ioo R₀ r, HasDerivAt F
      (4 * Real.pi * s ^ 2 * Real.exp (μ s + lam s) * (ρ s + p s + 2 * pT s)) s := by
    intro s hs
    have hs_pos : 0 < s := lt_trans hR₀ hs.1
    obtain ⟨h1, h2, h3⟩ := hderiv s hs
    convert hasDerivAt_tov_flux hs_pos.ne' h1 h2 h3 using 1
    have h12 := hee12 s (Ioo_subset_Icc_self hs)
    have h22 := hee22 s (Ioo_subset_Icc_self hs)
    have h4 := hee4 s hs
    have hsum12 : (μ' s + lam' s) / s =
        4 * Real.pi * (ρ s + p s) * Real.exp (2 * lam s) := by
      have hadd : Real.exp (-2 * lam s) * (2 * s * (μ' s + lam' s)) =
          8 * Real.pi * s ^ 2 * (ρ s + p s) := by
        linear_combination h12 + h22
      have hmul : Real.exp (2 * lam s) * (Real.exp (-2 * lam s) * (2 * s * (μ' s + lam' s))) =
          Real.exp (2 * lam s) * (8 * Real.pi * s ^ 2 * (ρ s + p s)) := by
        rw [hadd]
      rw [← mul_assoc, ← Real.exp_add, show 2 * lam s + -2 * lam s = 0 by ring,
        Real.exp_zero, one_mul] at hmul
      have h2s : 2 * s * (μ' s + lam' s) =
          2 * s * (4 * Real.pi * (ρ s + p s) * Real.exp (2 * lam s) * s) := by
        calc 2 * s * (μ' s + lam' s)
            = Real.exp (2 * lam s) * (8 * Real.pi * s ^ 2 * (ρ s + p s)) := hmul
          _ = 2 * s * (4 * Real.pi * (ρ s + p s) * Real.exp (2 * lam s) * s) := by ring
      have h1 : μ' s + lam' s =
          4 * Real.pi * (ρ s + p s) * Real.exp (2 * lam s) * s :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero hs_pos.ne') h2s
      rw [div_eq_iff hs_pos.ne']
      exact h1
    rw [h4, hsum12]
    have hexp_eq : Real.exp (μ s - lam s) * Real.exp (2 * lam s) = Real.exp (μ s + lam s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 4 * Real.pi * s ^ 2 * Real.exp (μ s + lam s) * (ρ s + p s + 2 * pT s)
        = 4 * Real.pi * s ^ 2 * (Real.exp (μ s - lam s) * Real.exp (2 * lam s)) *
            (ρ s + p s + 2 * pT s) := by rw [hexp_eq]
      _ = s ^ 2 * Real.exp (μ s - lam s) *
            (8 * Real.pi * pT s * Real.exp (2 * lam s) +
              4 * Real.pi * (ρ s + p s) * Real.exp (2 * lam s)) := by ring
  have hint_eq : ∫ η in R₀..r,
      4 * Real.pi * η ^ 2 * Real.exp (μ η + lam η) * (ρ η + p η + 2 * pT η) = F r - F R₀ := by
    rcases eq_or_lt_of_le hr with rfl | hlt
    · simp
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hF_cont hF_deriv hint_rhs
  have hFR₀ : F R₀ = M₀ := by
    rw [hF_eq R₀ (left_mem_Icc.mpr hr)]
    simp only [m, hawkingMass_self, hp0, hml0, mul_zero, add_zero, Real.exp_zero, mul_one]
  have hFr : F r = (m r + 4 * Real.pi * r ^ 3 * p r) * Real.exp (μ r + lam r) :=
    hF_eq r (right_mem_Icc.mpr hr)
  rw [hint_eq, hFr, hFR₀]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
  field_simp [hr_pos.ne', hr2]

private theorem phi0_factorization {r μ lam μ' m p : ℝ} (hr : r ≠ 0)
    (hm : Real.exp (-2 * lam) = 1 - 2 * m / r)
    (h22 : Real.exp (-2 * lam) * (2 * r * μ' + 1) - 1 = 8 * Real.pi * r ^ 2 * p) :
    r * Real.exp (μ - lam) * (r * μ' + 2) - 2 * r * Real.exp μ =
      r * Real.exp (μ + lam) * ((3 * Real.exp (-lam) - 1) * (Real.exp (-lam) - 1) / 2) +
        4 * Real.pi * r ^ 3 * p * Real.exp (μ + lam) := by
  have hexp1 : Real.exp (μ - lam) = Real.exp (μ + lam) * Real.exp (-2 * lam) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp μ = Real.exp (μ + lam) * Real.exp (-lam) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp3 : Real.exp (-2 * lam) = Real.exp (-lam) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h4p : 4 * Real.pi * r ^ 3 * p =
      r ^ 2 * μ' * Real.exp (-2 * lam) - (r / 2) * (1 - Real.exp (-2 * lam)) := by
    have hm1 : m = (r / 2) * (1 - Real.exp (-2 * lam)) := by
      field_simp [hr] at hm ⊢
      linarith
    have hp1 : 4 * Real.pi * r ^ 3 * p =
        (r / 2) * (Real.exp (-2 * lam) * (2 * r * μ' + 1) - 1) := by
      linear_combination (r / 2) * h22.symm
    linarith
  rw [h4p, hexp1, hexp2, hexp3]
  ring

private theorem nonneg_lam_of_exp_neg_two_mul_eq {lam m s : ℝ} (hs : 0 < s) (hm : 0 ≤ m)
    (heq : Real.exp (-2 * lam) = 1 - 2 * m / s) : 0 ≤ lam := by
  have hexp_neg_le : Real.exp (-2 * lam) ≤ 1 := by
    rw [heq]
    exact sub_le_self 1 (by positivity)
  by_contra! hlt
  have hgt : 1 < Real.exp (-2 * lam) := Real.one_lt_exp_iff.mpr (by linarith)
  linarith

private theorem hasDerivAt_buchdahl_phi0 {R₀ Rmax : ℝ} (hR₀_pos : 0 < R₀)
    {μ μ' μ'' lam lam' ρ p pT : ℝ → ℝ}
    (hderiv : ∀ s ∈ Ioo R₀ Rmax,
      HasDerivAt μ (μ' s) s ∧ HasDerivAt μ' (μ'' s) s ∧ HasDerivAt lam (lam' s) s)
    (hee12 : ∀ s ∈ Icc R₀ Rmax,
      Real.exp (-2 * lam s) * (2 * s * lam' s - 1) + 1 = 8 * Real.pi * s ^ 2 * ρ s)
    (hee22 : ∀ s ∈ Icc R₀ Rmax,
      Real.exp (-2 * lam s) * (2 * s * μ' s + 1) - 1 = 8 * Real.pi * s ^ 2 * p s)
    (hee4 : ∀ s ∈ Ioo R₀ Rmax,
      μ'' s + (μ' s - lam' s) * (μ' s + 1 / s) = 8 * Real.pi * pT s * Real.exp (2 * lam s))
    {s : ℝ} (hs : s ∈ Ioo R₀ Rmax) :
    HasDerivAt
      (fun t ↦ t * Real.exp (μ t - lam t) * (t * μ' t + 2) - 2 * t * Real.exp (μ t))
      (Real.exp (μ s + lam s) *
        (4 * Real.pi * s ^ 2 * (2 * pT s - ρ s + 3 * p s - 2 * p s * Real.exp (lam s)) -
          Real.exp (lam s) * (1 - Real.exp (-lam s)) ^ 2)) s := by
  have hs_pos : 0 < s := lt_of_lt_of_le hR₀_pos hs.1.le
  obtain ⟨hμs, hμ's, hlams⟩ := hderiv s hs
  have hflux := hasDerivAt_tov_flux hs_pos.ne' hμs hμ's hlams
  have hexp_ml : HasDerivAt (fun t ↦ Real.exp (μ t - lam t))
      (Real.exp (μ s - lam s) * (μ' s - lam' s)) s := by
    simpa [Function.comp_def, mul_comm] using (hμs.sub hlams).exp
  have h2 : HasDerivAt (fun t ↦ 2 * (t * Real.exp (μ t - lam t)))
      (2 * (1 * Real.exp (μ s - lam s) + s * (Real.exp (μ s - lam s) * (μ' s - lam' s)))) s :=
    ((hasDerivAt_id s).mul hexp_ml).const_mul 2
  have hexp_m : HasDerivAt (fun t ↦ Real.exp (μ t)) (Real.exp (μ s) * μ' s) s := by
    simpa [Function.comp_def, mul_comm] using hμs.exp
  have h3 : HasDerivAt (fun t ↦ 2 * t * Real.exp (μ t))
      (2 * Real.exp (μ s) + 2 * s * (Real.exp (μ s) * μ' s)) s := by
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
      simpa using (hasDerivAt_id s).const_mul 2
    exact h2t.mul hexp_m
  have hrewrite :
      (fun t ↦ t * Real.exp (μ t - lam t) * (t * μ' t + 2) - 2 * t * Real.exp (μ t)) =
      fun t ↦ t ^ 2 * μ' t * Real.exp (μ t - lam t) +
        2 * (t * Real.exp (μ t - lam t)) - 2 * t * Real.exp (μ t) := by
    ext t
    ring
  rw [hrewrite]
  convert (hflux.add h2).sub h3 using 1
  have h12 := hee12 s (Ioo_subset_Icc_self hs)
  have h22 := hee22 s (Ioo_subset_Icc_self hs)
  have h4 := hee4 s hs
  have hexp_cancel : Real.exp (2 * lam s) * Real.exp (-2 * lam s) = 1 := by
    rw [← Real.exp_add, show 2 * lam s + -2 * lam s = 0 by ring, Real.exp_zero]
  have hμ'_eq : μ' s = (Real.exp (2 * lam s) * (1 + 8 * Real.pi * s ^ 2 * p s) - 1) /
      (2 * s) := by
    have hmul : (Real.exp (2 * lam s) * Real.exp (-2 * lam s)) * (2 * s * μ' s + 1) =
        Real.exp (2 * lam s) * (1 + 8 * Real.pi * s ^ 2 * p s) := by
      rw [mul_assoc]
      exact congrArg (Real.exp (2 * lam s) * ·) (by linarith)
    rw [hexp_cancel, one_mul] at hmul
    rw [eq_div_iff (mul_ne_zero two_ne_zero hs_pos.ne')]
    linarith
  have hlam'_eq : lam' s = (Real.exp (2 * lam s) * (8 * Real.pi * s ^ 2 * ρ s - 1) + 1) /
      (2 * s) := by
    have hmul : (Real.exp (2 * lam s) * Real.exp (-2 * lam s)) * (2 * s * lam' s - 1) =
        Real.exp (2 * lam s) * (8 * Real.pi * s ^ 2 * ρ s - 1) := by
      rw [mul_assoc]
      exact congrArg (Real.exp (2 * lam s) * ·) (by linarith)
    rw [hexp_cancel, one_mul] at hmul
    rw [eq_div_iff (mul_ne_zero two_ne_zero hs_pos.ne')]
    linarith
  set U := Real.exp (lam s)
  set E0 := Real.exp (μ s + lam s)
  have hU_ne : U ≠ 0 := Real.exp_ne_zero _
  have hexp_n1 : Real.exp (-lam s) = U⁻¹ := by rw [Real.exp_neg]
  have hexp_n2 : Real.exp (-2 * lam s) = (U⁻¹) ^ 2 := by
    rw [show -2 * lam s = -(2 * lam s) by ring, Real.exp_neg,
      show 2 * lam s = lam s + lam s by ring, Real.exp_add, ← sq, inv_pow]
  have hexp_a : Real.exp (μ s - lam s) = E0 * (U⁻¹) ^ 2 := by
    rw [← hexp_n2]
    simp only [E0]
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_b : Real.exp (μ s) = E0 * U⁻¹ := by
    rw [← hexp_n1]
    simp only [E0]
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_c : Real.exp (2 * lam s) = U ^ 2 := by
    simp only [U]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h4, hμ'_eq, hlam'_eq, hexp_a, hexp_b, hexp_c, hexp_n1]
  field_simp [hs_pos.ne', hU_ne]
  ring

/-- **Sharp Andréasson compactness bound `2 m(r) / r < 8 / 9`**: for any static spherically
symmetric solution on `[R₀, Rmax]` surrounding a Schwarzschild black hole of mass `M₀ ≥ 0`
(`R₀ > 3 M₀`) with `p(R₀) = 0`, `ρ ≥ 0`, `p ≥ 0`, and `p + 2 p_T ≤ ρ`, the compactness ratio
satisfies `2 m(r) / r < 8 / 9` everywhere on `[R₀, Rmax]`. -/
theorem andreasson_compactness_bound {M₀ R₀ Rmax : ℝ} (hM₀ : 0 ≤ M₀) (hR₀ : 3 * M₀ < R₀)
    (hRmax : R₀ ≤ Rmax) {μ μ' μ'' lam lam' ρ p pT : ℝ → ℝ}
    (hμ_cont : ContinuousOn μ (Icc R₀ Rmax))
    (hμ'_cont : ContinuousOn μ' (Icc R₀ Rmax))
    (hlam_cont : ContinuousOn lam (Icc R₀ Rmax))
    (hderiv : ∀ s ∈ Ioo R₀ Rmax,
      HasDerivAt μ (μ' s) s ∧ HasDerivAt μ' (μ'' s) s ∧ HasDerivAt lam (lam' s) s)
    (hρ_cont : ContinuousOn ρ (Icc R₀ Rmax))
    (hee12 : ∀ s ∈ Icc R₀ Rmax,
      Real.exp (-2 * lam s) * (2 * s * lam' s - 1) + 1 = 8 * Real.pi * s ^ 2 * ρ s)
    (hee22 : ∀ s ∈ Icc R₀ Rmax,
      Real.exp (-2 * lam s) * (2 * s * μ' s + 1) - 1 = 8 * Real.pi * s ^ 2 * p s)
    (hee4 : ∀ s ∈ Ioo R₀ Rmax,
      μ'' s + (μ' s - lam' s) * (μ' s + 1 / s) = 8 * Real.pi * pT s * Real.exp (2 * lam s))
    (hlam0 : Real.exp (-2 * lam R₀) = 1 - 2 * M₀ / R₀)
    (hp0 : p R₀ = 0)
    (hρ_nn : ∀ s ∈ Icc R₀ Rmax, 0 ≤ ρ s)
    (hp_nn : ∀ s ∈ Icc R₀ Rmax, 0 ≤ p s)
    (htrace : ∀ s ∈ Ioo R₀ Rmax, p s + 2 * pT s ≤ ρ s) :
    ∀ r ∈ Icc R₀ Rmax, 2 * hawkingMass M₀ R₀ ρ r / r < 8 / 9 := by
  have hR₀_pos : 0 < R₀ := by linarith
  let m := hawkingMass M₀ R₀ ρ
  have hm_eq : ∀ s ∈ Icc R₀ Rmax, Real.exp (-2 * lam s) = 1 - 2 * m s / s :=
    exp_neg_two_mul_lam_eq_hawkingMass hR₀_pos hRmax hlam_cont (fun s hs ↦ (hderiv s hs).2.2)
      hρ_cont (fun s hs ↦ hee12 s (Ioo_subset_Icc_self hs)) hlam0
  have hm_ge_M₀ : ∀ s ∈ Icc R₀ Rmax, M₀ ≤ m s := by
    intro s hs
    simp only [m, hawkingMass_def]
    have hnn : 0 ≤ ∫ η in R₀..s, η ^ 2 * ρ η := by
      refine intervalIntegral.integral_nonneg hs.1 fun η hη ↦ ?_
      exact mul_nonneg (sq_nonneg η) (hρ_nn η ⟨hη.1, hη.2.trans hs.2⟩)
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) hnn]
  let Φ₀ : ℝ → ℝ := fun s ↦
    s * Real.exp (μ s - lam s) * (s * μ' s + 2) - 2 * s * Real.exp (μ s)
  have hΦ₀_cont : ContinuousOn Φ₀ (Icc R₀ Rmax) :=
    ((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn (hμ_cont.sub hlam_cont))).mul
      ((continuousOn_id.mul hμ'_cont).add continuousOn_const)).sub
      ((continuousOn_const.mul continuousOn_id).mul (Real.continuous_exp.comp_continuousOn hμ_cont))
  have hΦ₀_nonpos_deriv : ∀ s ∈ Ioo R₀ Rmax,
      Real.exp (μ s + lam s) *
        (4 * Real.pi * s ^ 2 * (2 * pT s - ρ s + 3 * p s - 2 * p s * Real.exp (lam s)) -
          Real.exp (lam s) * (1 - Real.exp (-lam s)) ^ 2) ≤ 0 := by
    intro s hs
    have hs_cc := Ioo_subset_Icc_self hs
    have hs_pos : 0 < s := lt_trans hR₀_pos hs.1
    have hlam_nn : 0 ≤ lam s :=
      nonneg_lam_of_exp_neg_two_mul_eq hs_pos (le_trans hM₀ (hm_ge_M₀ s hs_cc)) (hm_eq s hs_cc)
    have hexp_ge : 1 ≤ Real.exp (lam s) := Real.one_le_exp hlam_nn
    have hmat : 2 * pT s - ρ s + 3 * p s - 2 * p s * Real.exp (lam s) ≤ 0 := by
      have h1 : 2 * pT s - ρ s ≤ -p s := by linarith [htrace s hs]
      have h2 : 2 * p s * (1 - Real.exp (lam s)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (hp_nn s hs_cc)) (by linarith)
      linarith
    have hgeom : 0 ≤ Real.exp (lam s) * (1 - Real.exp (-lam s)) ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hmat) hgeom))
  have hΦ₀_anti : AntitoneOn Φ₀ (Icc R₀ Rmax) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc R₀ Rmax) hΦ₀_cont
      (fun s hs ↦ (hasDerivAt_buchdahl_phi0 hR₀_pos hderiv hee12 hee22 hee4
        (by rwa [interior_Icc] at hs)).hasDerivWithinAt)
      (fun s hs ↦ hΦ₀_nonpos_deriv s (by rwa [interior_Icc] at hs))
  have hΦ₀_R₀ : Φ₀ R₀ ≤ 0 := by
    have hfact := phi0_factorization (μ := μ R₀) hR₀_pos.ne' hlam0
      (hee22 R₀ (left_mem_Icc.mpr hRmax))
    simp only [Φ₀] at hfact ⊢
    rw [hfact, hp0]
    have hu0_sq : Real.exp (-lam R₀) ^ 2 = 1 - 2 * M₀ / R₀ := by
      rw [sq, ← Real.exp_add, show -lam R₀ + -lam R₀ = -2 * lam R₀ by ring, hlam0]
    have hu0_gt : 1 / 3 < Real.exp (-lam R₀) := by
      have hgt9 : (1 / 3 : ℝ) ^ 2 < Real.exp (-lam R₀) ^ 2 := by
        rw [hu0_sq]
        have hlt23 : 2 * M₀ / R₀ < 2 / 3 := by
          rw [div_lt_div_iff₀ hR₀_pos (by norm_num : (0 : ℝ) < 3)]
          linarith
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hgt9
    have hu0_le : Real.exp (-lam R₀) ≤ 1 := by
      have hsq_le : Real.exp (-lam R₀) ^ 2 ≤ 1 ^ 2 := by
        rw [hu0_sq, one_pow]
        exact sub_le_self 1 (by positivity)
      exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one hsq_le
    have hquad : (3 * Real.exp (-lam R₀) - 1) * (Real.exp (-lam R₀) - 1) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) zero_le_two
    have hterm1 : R₀ * Real.exp (μ R₀ + lam R₀) *
        ((3 * Real.exp (-lam R₀) - 1) * (Real.exp (-lam R₀) - 1) / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hR₀_pos.le (Real.exp_pos _).le) hquad
    linarith
  intro r hr
  have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr.1
  have hΦ₀_r : Φ₀ r ≤ 0 := (hΦ₀_anti (left_mem_Icc.mpr hRmax) hr hr.1).trans hΦ₀_R₀
  have hfact_r := phi0_factorization (μ := μ r) hr_pos.ne' (hm_eq r hr) (hee22 r hr)
  simp only [Φ₀] at hfact_r hΦ₀_r
  have hp_term : 0 ≤ 4 * Real.pi * r ^ 3 * p r * Real.exp (μ r + lam r) :=
    mul_nonneg (mul_nonneg (by positivity) (hp_nn r hr)) (Real.exp_pos _).le
  have hquad_le : (3 * Real.exp (-lam r) - 1) * (Real.exp (-lam r) - 1) / 2 ≤ 0 := by
    by_contra! hpos
    have hgt0 : 0 < r * Real.exp (μ r + lam r) *
        ((3 * Real.exp (-lam r) - 1) * (Real.exp (-lam r) - 1) / 2) :=
      mul_pos (mul_pos hr_pos (Real.exp_pos _)) hpos
    rw [hfact_r] at hΦ₀_r
    linarith
  have hu_sq : Real.exp (-lam r) ^ 2 = 1 - 2 * m r / r := by
    rw [sq, ← Real.exp_add, show -lam r + -lam r = -2 * lam r by ring, hm_eq r hr]
  have hu_le : Real.exp (-lam r) ≤ 1 := by
    have hm_nn : 0 ≤ m r := le_trans hM₀ (hm_ge_M₀ r hr)
    have hsq_le : Real.exp (-lam r) ^ 2 ≤ 1 ^ 2 := by
      rw [hu_sq, one_pow]
      exact sub_le_self 1 (by positivity)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one hsq_le
  rcases eq_or_lt_of_le hu_le with hu1 | hu_lt1
  · have hzero_m : 1 - 2 * m r / r = 1 := by rw [← hu_sq, hu1, one_pow]
    linarith
  · have hu_ge : 1 / 3 ≤ Real.exp (-lam r) := by
      by_contra! hlt
      have hpos : 0 < (3 * Real.exp (-lam r) - 1) * (Real.exp (-lam r) - 1) / 2 :=
        div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) zero_lt_two
      linarith
    have hu_ne : Real.exp (-lam r) ≠ 1 / 3 := by
      intro hu_third
      have hr_gt : R₀ < r := by
        rcases eq_or_lt_of_le hr.1 with rfl | hgt
        · have hgt9 : (1 / 3 : ℝ) ^ 2 < Real.exp (-lam R₀) ^ 2 := by
            rw [hu_sq]
            have hmR₀ : m R₀ = M₀ := hawkingMass_self M₀ R₀ ρ
            rw [hmR₀]
            have hlt23 : 2 * M₀ / R₀ < 2 / 3 := by
              rw [div_lt_div_iff₀ hR₀_pos (by norm_num : (0 : ℝ) < 3)]
              linarith
            linarith
          rw [hu_third] at hgt9
          norm_num at hgt9
        · exact hgt
      have hΦ₀_r_ge : 0 ≤ Φ₀ r := by
        simp only [Φ₀]
        rw [hfact_r, hu_third]
        norm_num
        exact hp_term
      have hΦ₀_eq_zero : ∀ s ∈ Icc R₀ r, Φ₀ s = 0 := fun s hs ↦
        le_antisymm ((hΦ₀_anti (left_mem_Icc.mpr hRmax) ⟨hs.1, hs.2.trans hr.2⟩ hs.1).trans hΦ₀_R₀)
          (hΦ₀_r_ge.trans (hΦ₀_anti ⟨hs.1, hs.2.trans hr.2⟩ hr hs.2))
      have hlam_zero : ∀ s ∈ Ioo R₀ r, lam s = 0 := by
        intro s hs
        have hsub : Ioo R₀ r ⊆ Ioo R₀ Rmax := fun t ht ↦ ⟨ht.1, ht.2.trans_le hr.2⟩
        have hd_zero : HasDerivAt Φ₀ 0 s := by
          have hev : Φ₀ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
            exact hΦ₀_eq_zero t (Ioo_subset_Icc_self ht)
          exact (hasDerivAt_const s 0).congr_of_eventuallyEq hev
        have heq_d : Real.exp (μ s + lam s) *
            (4 * Real.pi * s ^ 2 * (2 * pT s - ρ s + 3 * p s - 2 * p s * Real.exp (lam s)) -
              Real.exp (lam s) * (1 - Real.exp (-lam s)) ^ 2) = 0 :=
          (hasDerivAt_buchdahl_phi0 hR₀_pos hderiv hee12 hee22 hee4 (hsub hs)).unique hd_zero
        have hbracket : 4 * Real.pi * s ^ 2 *
            (2 * pT s - ρ s + 3 * p s - 2 * p s * Real.exp (lam s)) -
            Real.exp (lam s) * (1 - Real.exp (-lam s)) ^ 2 = 0 :=
          (mul_eq_zero.mp heq_d).resolve_left (Real.exp_ne_zero _)
        have hs_cc : s ∈ Icc R₀ Rmax := Ioo_subset_Icc_self (hsub hs)
        have hs_pos : 0 < s := lt_of_lt_of_le hR₀_pos hs_cc.1
        have hlam_nn : 0 ≤ lam s :=
          nonneg_lam_of_exp_neg_two_mul_eq hs_pos (le_trans hM₀ (hm_ge_M₀ s hs_cc))
            (hm_eq s hs_cc)
        have hmat : 4 * Real.pi * s ^ 2 *
            (2 * pT s - ρ s + 3 * p s - 2 * p s * Real.exp (lam s)) ≤ 0 := by
          have h1 : 2 * pT s - ρ s ≤ -p s := by linarith [htrace s (hsub hs)]
          have h2 : 2 * p s * (1 - Real.exp (lam s)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (hp_nn s hs_cc))
              (by linarith [Real.one_le_exp hlam_nn])
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        have hgeom_eq : Real.exp (lam s) * (1 - Real.exp (-lam s)) ^ 2 = 0 := by
          have hgeom_nn : 0 ≤ Real.exp (lam s) * (1 - Real.exp (-lam s)) ^ 2 :=
            mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
          linarith
        have hexp_neg_one : Real.exp (-lam s) = 1 := by
          have hsq0 : (1 - Real.exp (-lam s)) ^ 2 = 0 :=
            (mul_eq_zero.mp hgeom_eq).resolve_left (Real.exp_ne_zero _)
          linarith [sq_eq_zero_iff.mp hsq0]
        have hneg0 : -lam s = 0 := Real.exp_injective (by simpa using hexp_neg_one)
        linarith
      have hlam_r_zero : lam r = 0 := by
        by_contra! hne
        have hpos : 0 < |lam r| := abs_pos.mpr hne
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hlam_cont r hr) |lam r| hpos
        set s := max ((R₀ + r) / 2) (r - δ / 2)
        have hs_gt : R₀ < s := lt_max_of_lt_left (by linarith)
        have hs_lt : s < r := max_lt (by linarith) (by linarith)
        have hs_mem : s ∈ Icc R₀ Rmax := ⟨hs_gt.le, hs_lt.le.trans hr.2⟩
        have hdist : dist s r < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
          have hs_ge : r - δ / 2 ≤ s := le_max_right _ _
          linarith
        have hlt := hδ hs_mem hdist
        rw [hlam_zero s ⟨hs_gt, hs_lt⟩, dist_zero_left, Real.norm_eq_abs] at hlt
        exact lt_irrefl _ hlt
      rw [hlam_r_zero, neg_zero, Real.exp_zero] at hu_third
      norm_num at hu_third
    have hu_gt : 1 / 3 < Real.exp (-lam r) := lt_of_le_of_ne hu_ge hu_ne.symm
    have hu_sq_gt : (1 / 3 : ℝ) ^ 2 < Real.exp (-lam r) ^ 2 :=
      pow_lt_pow_left₀ hu_gt (by positivity) (by norm_num)
    rw [hu_sq] at hu_sq_gt
    dsimp only [m] at hu_sq_gt
    linarith

/-- If a nondecreasing mass function `m` is continuous on `[R₀, R₁]` (`0 < R₀ ≤ R₁`), satisfies
`2 m(r) / r < 8 / 9` on `[R₀, R₁]`, and stays constant `m(r) = m(R₁)` for `r ≥ R₁`, then
`compactnessRatio m R₀ < 8 / 9` and `(2 m / r) '' [R₀, ∞)` is bounded above by `< 8 / 9`. -/
theorem compactnessRatio_lt_eight_ninths {m : ℝ → ℝ} {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR : R₀ ≤ R₁)
    (hm_cont : ContinuousOn m (Icc R₀ R₁))
    (hm_bnd : ∀ r ∈ Icc R₀ R₁, 2 * m r / r < 8 / 9)
    (hm_ext : ∀ r, R₁ ≤ r → m r = m R₁) (hm_nn : 0 ≤ m R₁) :
    compactnessRatio m R₀ < 8 / 9 ∧ BddAbove ((fun r ↦ 2 * m r / r) '' Set.Ici R₀) := by
  have hcont_q : ContinuousOn (fun r ↦ 2 * m r / r) (Icc R₀ R₁) :=
    (continuousOn_const.mul hm_cont).div continuousOn_id fun r hr heq ↦
      (lt_of_lt_of_le hR₀ hr.1).ne' heq
  obtain ⟨rmax, hrmax_mem, hrmax_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨R₀, left_mem_Icc.mpr hR⟩ hcont_q
  set c := 2 * m rmax / rmax
  have hc_lt : c < 8 / 9 := hm_bnd rmax hrmax_mem
  have hle_c : ∀ r ∈ Set.Ici R₀, 2 * m r / r ≤ c := by
    intro r hr
    rcases le_or_gt r R₁ with hr1 | hr1
    · exact hrmax_max ⟨hr, hr1⟩
    · rw [hm_ext r hr1.le]
      have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR₀ hR
      have hle_R₁ : 2 * m R₁ / r ≤ 2 * m R₁ / R₁ :=
        div_le_div_of_nonneg_left (by positivity) hR₁_pos hr1.le
      exact hle_R₁.trans (hrmax_max (right_mem_Icc.mpr hR))
  have hne : ((fun r ↦ 2 * m r / r) '' Set.Ici R₀).Nonempty := ⟨2 * m R₀ / R₀, R₀, le_rfl, rfl⟩
  have hbdd : BddAbove ((fun r ↦ 2 * m r / r) '' Set.Ici R₀) :=
    ⟨c, by
      rintro y ⟨r, hr, rfl⟩
      exact hle_c r hr⟩
  have hsup : compactnessRatio m R₀ ≤ c := by
    rw [compactnessRatio_def]
    exact csSup_le hne fun y ⟨r, hr, hy⟩ ↦ hy ▸ hle_c r hr
  exact ⟨lt_of_le_of_lt hsup hc_lt, hbdd⟩

end HawkingMassAndCompactness

end Papers.arxiv_2102_08170
