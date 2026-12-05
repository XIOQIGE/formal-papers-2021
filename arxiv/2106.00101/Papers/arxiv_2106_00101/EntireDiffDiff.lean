module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachid Bellaama, Benharrat Belaïdi, "Lower
   Bound Estimates of the Order of Meromorphic Solutions to Non-Homogeneous Linear
   Differential-Difference Equations", arXiv:2106.00101, https://arxiv.org/abs/2106.00101.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Defs
public import Papers.arxiv_2106_00101.Defs

import PaperLib.Analysis.Nevanlinna.DyadicMarkov
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2106_00101.PrelimLemmas

/-!
# Order Lower Bounds for Linear Differential-Difference Equations with Entire Coefficients

Formalization of Theorem `1.1` (non-homogeneous and homogeneous parts) and Theorem `C` from
Bellaama and Belaïdi (`main.tex`, `arXiv:2106.00101v1`) under
standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers (`Differentiable ℂ`,
`Meromorphic`, `IsMeroDiffDiffSolution`, `ValueDistribution.nevanlinnaOrder`,
`ValueDistribution.lowerOrder`, `Complex.maxModType`, and `Complex.maxModLowerType`).

Following Section 3 (`main.tex`, lines 423–869), we isolate `-A_{l0}(z)` outside a radial set of
finite logarithmic measure (`hasFiniteLogMeasure_norm_image_of_eventually_codiscrete`) and combine
`lemma_2_1_meromorphic`, `lemma_2_2`, `lemma_2_3_nevanlinnaOrder`, and `lemma_2_4` on circles
attaining `maxMod (A l 0) r`, then rule out smaller solution orders across Cases `(i)`–`(iv)` via
`lemma_2_5` and `lemma_2_6_repaired_toReal`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2106_00101`:
* `theorem_1_1_nonhomogeneous`: `lowerOrder (A l 0) ≤ nevanlinnaOrder f` when `F ≠ 0`.
* `theorem_1_1_homogeneous`: `lowerOrder (A l 0) + 1 ≤ nevanlinnaOrder f` when `F = 0` and
  `¬ (f =ᶠ[codiscrete ℂ] 0)`.
* `theorem_1_1`: combined non-homogeneous and homogeneous statement matching Theorem `1.1`.
* `theorem_C`: Chen–Zheng homogeneous growth theorem deduced from `theorem_1_1_homogeneous`.

## Source correspondence

* `main.tex`:
  - Theorem `C` (lines 193–209): `theorem_C`
  - Theorem `1.1` (lines 247–271) and Section 3 proof (lines 423–869):
    `theorem_1_1_nonhomogeneous`, `theorem_1_1_homogeneous`, `theorem_1_1`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_00101

open Complex Filter MeasureTheory Metric Real Set Topology ValueDistribution
open scoped ENNReal NNReal

/-! ### Section 1: Radial, Codiscrete, and Asymptotic Helpers -/

private lemma hasFiniteLogMeasure_biUnion {ι : Type*} (s : Finset ι) {E : ι → Set ℝ}
    (hE : ∀ i ∈ s, HasFiniteLogMeasure (E i)) : HasFiniteLogMeasure (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hE a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi))

private lemma prod_ne_of_lowerType_lt {n m : ℕ} {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ}
    {k l : Fin (n + 1)} {p : Fin (m + 1)}
    (h2 : lowerOrder (A l 0) = lowerOrder (A k p) →
      maxModLowerType (A k p) < maxModLowerType (A l 0)) :
    (k, p) ≠ (l, (0 : Fin (m + 1))) := by
  intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_irrefl _ (h2 rfl)

private lemma not_eventuallyEq_codiscrete_zero_of_differentiable_ne_zero {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hF0 : F ≠ 0) : ¬ (F =ᶠ[codiscrete ℂ] 0) := by
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hF0
  intro hcod
  have h1 : ∀ᶠ z in 𝓝[≠] z₀, F z = 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod z₀
  have h2 : ∀ᶠ z in 𝓝[≠] z₀, F z ≠ 0 :=
    (hF.continuous.continuousAt.eventually_ne hz₀).filter_mono nhdsWithin_le_nhds
  rcases (h1.and h2).exists with ⟨_, hz1, hz2⟩
  exact hz2 hz1

private lemma not_eventuallyEq_codiscrete_zero_of_sol {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hF0 : F ≠ 0) (hsol : IsMeroDiffDiffSolution n m A c F f) :
    ¬ (f =ᶠ[codiscrete ℂ] 0) := by
  intro hf0
  have hlhs : linDiffDiffEval n m A c f =ᶠ[codiscrete ℂ] 0 :=
    (linDiffDiffEval_congr_codiscrete A c hf0).trans
      (Filter.Eventually.of_forall (linDiffDiffEval_zero n m A c))
  exact not_eventuallyEq_codiscrete_zero_of_differentiable_ne_zero hF hF0
    (hsol.eventuallyEq.symm.trans hlhs)

private lemma eventually_rpow_lt_mul_rpow {α β c : ℝ} (hαβ : α < β) (hc : 0 < c) :
    ∀ᶠ r : ℝ in atTop, r ^ α < c * r ^ β := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hαβ)).eventually_gt_atTop c⁻¹] with r hr0 hgt
  rw [Real.rpow_sub hr0] at hgt
  have h1 : c * (c⁻¹ * r ^ α) < c * r ^ β :=
    mul_lt_mul_of_pos_left ((lt_div_iff₀ (Real.rpow_pos_of_pos hr0 α)).mp hgt) hc
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h1

private lemma eventually_const_mul_rpow_le_exp_mul_rpow (C d : ℝ) {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) : ∀ᶠ r : ℝ in atTop, C * r ^ d ≤ Real.exp (c * r ^ α) := by
  rcases le_or_gt C 0 with hC | hC
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr0
    exact (mul_nonpos_of_nonpos_of_nonneg hC (Real.rpow_nonneg hr0.le d)).trans
      (Real.exp_pos _).le
  · have hlo : (fun r : ℝ ↦ |d| * Real.log r) =o[atTop] fun r : ℝ ↦ r ^ α :=
      (isLittleO_log_rpow_atTop hα).const_mul_left |d|
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlo.bound (half_pos hc),
      (tendsto_rpow_atTop hα).eventually_ge_atTop (Real.log C / (c / 2))] with r hr1 hlog hC_ge
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
    have hd_le : d * Real.log r ≤ (c / 2) * r ^ α :=
      (mul_le_mul_of_nonneg_right (le_abs_self d) hlog_nn).trans
        (by simpa [Real.norm_eq_abs, abs_of_nonneg hlog_nn,
          abs_of_pos (Real.rpow_pos_of_pos hr0 α)] using hlog)
    have hC_le : Real.log C ≤ (c / 2) * r ^ α := by
      have hmul := mul_le_mul_of_nonneg_left hC_ge (half_pos hc).le
      rwa [mul_div_cancel₀ _ (half_pos hc).ne'] at hmul
    have heq : C * r ^ d = Real.exp (Real.log C + d * Real.log r) := by
      rw [Real.exp_add, Real.exp_log hC, Real.rpow_def_of_pos hr0, mul_comm (Real.log r) d]
    exact heq.trans_le (Real.exp_le_exp.mpr (by linarith))

/-! ### Section 2: Circle Maximum-Modulus Estimate Outside Finite Logarithmic Measure -/

private lemma circle_log_deriv_shift_bound {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfin : nevanlinnaOrder f < ⊤) (w : ℂ) {j m : ℕ} (hjm : j ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ E →
      ‖iteratedDeriv j f (z + w) / f (z + w)‖ ≤
        ‖z‖ ^ ((m : ℝ) * max ((nevanlinnaOrder f).toReal - 1 + δ) 0) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · refine ⟨∅, hasFiniteLogMeasure_empty, fun z hz1 _ ↦ ?_⟩
    simp only [iteratedDeriv_zero]
    have hle1 : ‖f (z + w) / f (z + w)‖ ≤ 1 := by by_cases h0 : f (z + w) = 0 <;> simp [h0]
    exact hle1.trans (Real.one_le_rpow hz1.le (by positivity))
  · let g : ℂ → ℂ := fun z ↦ f (z + w)
    have hg : Meromorphic g := Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
    have hord : nevanlinnaOrder g = nevanlinnaOrder f := lemma_2_3_nevanlinnaOrder hf w
    have hfin_g : nevanlinnaOrder g < ⊤ := by rwa [hord]
    obtain ⟨E₁, _, _, hE₁_log, hE₁_bd⟩ := lemma_2_1_meromorphic hg hfin_g hj_pos hδ
    refine ⟨E₁, hE₁_log, fun z hz1 hzE ↦ ?_⟩
    have hz_mem : ‖z‖ ∉ Set.Icc 0 1 ∪ E₁ := by
      rintro (⟨_, hle1⟩ | hE); · linarith
      exact hzE hE
    have hstep := hE₁_bd z hz_mem
    simp only [g, iteratedDeriv_comp_add_const, iteratedDeriv_zero, Nat.sub_zero, hord] at hstep
    refine hstep.trans (Real.rpow_le_rpow_of_exponent_le hz1.le ?_)
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg j)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjm) (le_max_right _ _))

private lemma circle_shift_quot_bound {n : ℕ} {c : Fin (n + 1) → ℂ} (hc : Function.Injective c)
    {f : ℂ → ℂ} (hf : Meromorphic f) (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0))
    (hfin : nevanlinnaOrder f < ⊤) (i l : Fin (n + 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ E →
      ‖f (z + c i) / f (z + c l)‖ ≤ Real.exp (‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + δ)) := by
  by_cases hil : i = l
  · subst hil
    refine ⟨∅, hasFiniteLogMeasure_empty, fun z hz1 _ ↦ ?_⟩
    have hle1 : ‖f (z + c i) / f (z + c i)‖ ≤ 1 := by by_cases h0 : f (z + c i) = 0 <;> simp [h0]
    exact hle1.trans (Real.one_le_exp (Real.rpow_nonneg (zero_lt_one.trans hz1).le _))
  · obtain ⟨E₂, _, _, hE₂_log, hE₂_bd⟩ := lemma_2_2 hf hf0 hfin (hc.ne hil) hδ
    refine ⟨E₂, hE₂_log, fun z hz1 hzE ↦ (hE₂_bd z ?_).2⟩
    rintro (⟨_, hle1⟩ | hE); · linarith
    exact hzE hE

section PrivateCore

variable {n m : ℕ} {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ}
  {F f : ℂ → ℂ} {k l : Fin (n + 1)} {p : Fin (m + 1)} {η : ℝ}

private lemma circle_maxMod_bound (hc : Function.Injective c)
    (hA : ∀ i j, Differentiable ℂ (A i j)) (hF : Differentiable ℂ F)
    (hkp_ne : (k, p) ≠ (l, (0 : Fin (m + 1)))) (hsol : IsMeroDiffDiffSolution n m A c F f)
    (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) (hfin_f : nevanlinnaOrder f < ⊤)
    (hcase : (F = 0 ∧ η = max ((nevanlinnaOrder f).toReal - 1) 0) ∨
      (F ≠ 0 ∧ η = (nevanlinnaOrder f).toReal)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℝ, 0 ≤ d ∧ ∃ E_bad : Set ℝ, HasFiniteLogMeasure E_bad ∧
      ∀ ⦃r : ℝ⦄, 1 < r → r ∉ E_bad →
        maxMod (A l 0) r ≤ r ^ d * Real.exp (r ^ (η + δ)) *
          (maxMod (A k p) r + maxMod F r +
            ∑ q ∈ (Finset.univ.erase (l, (0 : Fin (m + 1)))).erase (k, p),
              maxMod (A q.1 q.2) r) := by
  set d : ℝ := (m : ℝ) * max ((nevanlinnaOrder f).toReal - 1 + δ) 0
  have hd_nn : 0 ≤ d := by positivity
  have hf_ne : ∀ᶠ w in codiscrete ℂ, f w ≠ 0 :=
    eventually_codiscrete_ne_zero_of_not_eventuallyEq_zero hsol.meromorphic hf0
  have hgood : ∀ᶠ z in codiscrete ℂ,
      linDiffDiffEval n m A c f z = F z ∧ ∀ i : Fin (n + 1), f (z + c i) ≠ 0 :=
    hsol.eventuallyEq.and
      (eventually_all.mpr fun i ↦ eventually_codiscrete_comp_add (c i) hf_ne)
  let E₀ : Set ℝ := (fun z : ℂ ↦ ‖z‖) '' {z : ℂ |
    ¬ (linDiffDiffEval n m A c f z = F z ∧ ∀ i : Fin (n + 1), f (z + c i) ≠ 0)}
  have hE₀_log : HasFiniteLogMeasure E₀ :=
    hasFiniteLogMeasure_norm_image_of_eventually_codiscrete hgood
  choose E_ld hE_ld_log hE_ld_bd using fun q : Fin (n + 1) × Fin (m + 1) ↦
    circle_log_deriv_shift_bound hsol.meromorphic hfin_f (c q.1) (Nat.le_of_lt_succ q.2.isLt) hδ
  choose E_sq hE_sq_log hE_sq_bd using fun i : Fin (n + 1) ↦
    circle_shift_quot_bound hc hsol.meromorphic hf0 hfin_f i l hδ
  have hF_term : ∃ E₃ : Set ℝ, HasFiniteLogMeasure E₃ ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ E₃ →
      ‖F z / f (z + c l)‖ ≤ maxMod F ‖z‖ * Real.exp (‖z‖ ^ (η + δ)) := by
    rcases hcase with ⟨hFz, _⟩ | ⟨_, hη⟩
    · refine ⟨∅, hasFiniteLogMeasure_empty, fun z _ _ ↦ ?_⟩
      subst hFz; simp only [Pi.zero_apply, zero_div, norm_zero]
      exact mul_nonneg (maxMod_nonneg _ _) (Real.exp_pos _).le
    · let g_l : ℂ → ℂ := fun z ↦ f (z + c l)
      have hg_l : Meromorphic g_l :=
        Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hsol.meromorphic
      have hg_l_ne : ¬ (g_l =ᶠ[codiscrete ℂ] 0) := fun hg0 ↦ hf0
        ((eventually_codiscrete_comp_add (-c l) hg0).mono fun z hz ↦ by
          simpa [g_l, sub_add_cancel] using hz)
      have hord_gl : nevanlinnaOrder g_l = nevanlinnaOrder f :=
        lemma_2_3_nevanlinnaOrder hsol.meromorphic (c l)
      have hfin_gl : nevanlinnaOrder g_l < ⊤ := by rwa [hord_gl]
      obtain ⟨E₃, _, _, _, hE₃_log, hE₃_bd⟩ := lemma_2_4 hg_l hg_l_ne hfin_gl hδ
      refine ⟨E₃, hE₃_log, fun z hz1 hzE₃ ↦ ?_⟩
      have hz_mem : ‖z‖ ∉ Set.Icc 0 1 ∪ E₃ := by
        rintro (⟨_, hle1⟩ | hE); · linarith
        exact hzE₃ hE
      have hlo := (hE₃_bd z hz_mem).1
      rw [hord_gl, ← hη] at hlo
      have hinv : (‖f (z + c l)‖)⁻¹ ≤ Real.exp (‖z‖ ^ (η + δ)) := by
        have h1 : (‖f (z + c l)‖)⁻¹ ≤ (Real.exp (-‖z‖ ^ (η + δ)))⁻¹ :=
          inv_anti₀ (Real.exp_pos _) hlo
        rwa [← Real.exp_neg, neg_neg] at h1
      have hFz_le : ‖F z‖ ≤ maxMod F ‖z‖ :=
        norm_le_maxMod_of_mem_sphere hF.continuous (mem_sphere_zero_iff_norm.mpr rfl)
      rw [norm_div, div_eq_mul_inv]
      exact mul_le_mul hFz_le hinv (inv_nonneg.mpr (norm_nonneg _)) (maxMod_nonneg _ _)
  obtain ⟨E₃, hE₃_log, hE₃_bd⟩ := hF_term
  let E_bad : Set ℝ := E₀ ∪ (⋃ q ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (m + 1))), E_ld q) ∪
    (⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), E_sq i) ∪ E₃
  have hE_bad_log : HasFiniteLogMeasure E_bad :=
    ((hE₀_log.union (hasFiniteLogMeasure_biUnion Finset.univ fun q _ ↦ hE_ld_log q)).union
      (hasFiniteLogMeasure_biUnion Finset.univ fun i _ ↦ hE_sq_log i)).union hE₃_log
  refine ⟨d, hd_nn, E_bad, hE_bad_log, fun r hr1 hr_not_bad ↦ ?_⟩
  have hr0 : 0 ≤ r := (zero_lt_one.trans hr1).le
  obtain ⟨z, hz_sph, hz_norm_eq⟩ := exists_mem_sphere_norm_eq_maxMod (hA l 0).continuous hr0
  have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz_sph
  have hz1 : 1 < ‖z‖ := by linarith
  have hz_good : linDiffDiffEval n m A c f z = F z ∧ ∀ i : Fin (n + 1), f (z + c i) ≠ 0 := by
    by_contra hbad; exact hr_not_bad (Or.inl (Or.inl (Or.inl ⟨z, hbad, hzr⟩)))
  have hη_ge : (nevanlinnaOrder f).toReal - 1 + δ ≤ η + δ := by
    rcases hcase with ⟨_, hη⟩ | ⟨_, hη⟩ <;> subst hη
    · linarith [le_max_left ((nevanlinnaOrder f).toReal - 1) 0]
    · linarith
  have hexp_le : Real.exp (r ^ ((nevanlinnaOrder f).toReal - 1 + δ)) ≤ Real.exp (r ^ (η + δ)) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hr1.le hη_ge)
  have hiso := norm_coeff_le_of_linDiffDiffEval_eq hz_good.1 (hz_good.2 l)
    (fun i _ _ ↦ hz_good.2 i)
  rw [hz_norm_eq] at hiso
  have hsum_term : ∀ q ∈ Finset.univ.erase (l, (0 : Fin (m + 1))),
      ‖A q.1 q.2 z‖ * ‖iteratedDeriv (q.2 : ℕ) f (z + c q.1) / f (z + c q.1)‖ *
          ‖f (z + c q.1) / f (z + c l)‖ ≤
        maxMod (A q.1 q.2) r * (r ^ d * Real.exp (r ^ (η + δ))) := by
    intro q _
    have hnot_ld : ‖z‖ ∉ E_ld q := fun h ↦ hr_not_bad
      (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨q, Finset.mem_univ q, hzr ▸ h⟩))))
    have hnot_sq : ‖z‖ ∉ E_sq q.1 := fun h ↦ hr_not_bad
      (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨q.1, Finset.mem_univ q.1, hzr ▸ h⟩)))
    have hA_le := norm_le_maxMod_of_mem_sphere (hA q.1 q.2).continuous hz_sph
    have hld_le : ‖iteratedDeriv (q.2 : ℕ) f (z + c q.1) / f (z + c q.1)‖ ≤ r ^ d := by
      simpa [hzr] using hE_ld_bd q z hz1 hnot_ld
    have hsq0 : ‖f (z + c q.1) / f (z + c l)‖ ≤
        Real.exp (r ^ ((nevanlinnaOrder f).toReal - 1 + δ)) := by
      simpa [hzr] using hE_sq_bd q.1 z hz1 hnot_sq
    rw [mul_assoc]
    exact mul_le_mul hA_le
      (mul_le_mul hld_le (hsq0.trans hexp_le) (norm_nonneg _) (Real.rpow_nonneg hr0 d))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (maxMod_nonneg _ _)
  have hnot_E₃ : ‖z‖ ∉ E₃ := fun h ↦ hr_not_bad (Or.inr (hzr ▸ h))
  have hF_le : ‖F z / f (z + c l)‖ ≤ maxMod F r * (r ^ d * Real.exp (r ^ (η + δ))) := by
    have h1 : ‖F z / f (z + c l)‖ ≤ maxMod F r * Real.exp (r ^ (η + δ)) := by
      simpa [hzr] using hE₃_bd z hz1 hnot_E₃
    exact h1.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_rpow hr1.le hd_nn))
      (maxMod_nonneg _ _))
  have hkp_mem : (k, p) ∈ Finset.univ.erase (l, (0 : Fin (m + 1))) :=
    Finset.mem_erase.mpr ⟨hkp_ne, Finset.mem_univ _⟩
  have hstep1 := hiso.trans (add_le_add (Finset.sum_le_sum hsum_term) hF_le)
  rw [← Finset.sum_mul, ← Finset.add_sum_erase _ _ hkp_mem] at hstep1
  refine hstep1.trans_eq ?_; dsimp only; ring

/-! ### Section 3: Coefficient Growth Helpers and Cases `(i)`–`(iv)` -/

private noncomputable def maskedMaxModType (μ₀ : ℝ≥0∞) (g : ℂ → ℂ) : ℝ≥0∞ := by
  classical exact if nevanlinnaOrder g = μ₀ then maxModType g else 0

private lemma maskedMaxModType_eq_of_eq {μ₀ : ℝ≥0∞} {g : ℂ → ℂ} (h : nevanlinnaOrder g = μ₀) :
    maskedMaxModType μ₀ g = maxModType g := by classical simp [maskedMaxModType, h]

private lemma maskedMaxModType_lt_of_bound {μ₀ B : ℝ≥0∞} {g : ℂ → ℂ} (hB : 0 < B)
    (h : nevanlinnaOrder g = μ₀ → maxModType g < B) : maskedMaxModType μ₀ g < B := by
  classical dsimp [maskedMaxModType]; split_ifs with heq; · exact h heq
  exact hB

private lemma eventually_maxMod_le_of_order_le {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {μ₀ : ℝ≥0∞} (hpos : 0 < μ₀) (hfin : μ₀ < ⊤) (hord : nevanlinnaOrder g ≤ μ₀) {t_u ε : ℝ}
    (ht_u : 0 ≤ t_u) (hε : 0 < ε)
    (htype : nevanlinnaOrder g = μ₀ → maxModType g ≤ ENNReal.ofReal t_u) :
    ∀ᶠ r : ℝ in atTop, maxMod g r ≤ Real.exp ((t_u + ε) * r ^ μ₀.toReal) := by
  have hmord : maxModOrder g = nevanlinnaOrder g := maxModOrder_eq_nevanlinnaOrder hg
  rcases lt_or_eq_of_le hord with hlt | heq
  · have hg_fin : maxModOrder g < ⊤ := by rw [hmord]; exact hlt.trans hfin
    have hlt_real : (maxModOrder g).toReal < μ₀.toReal := by
      rw [hmord]; exact (ENNReal.toReal_lt_toReal (hlt.trans hfin).ne hfin.ne).mpr hlt
    set δ := (μ₀.toReal - (maxModOrder g).toReal) / 2
    have hexp_lt : (maxModOrder g).toReal + δ < μ₀.toReal := by dsimp [δ]; linarith
    filter_upwards [eventually_maxMod_le_exp_rpow hg_fin (half_pos (sub_pos.mpr hlt_real)),
      eventually_rpow_lt_mul_rpow hexp_lt (by linarith : 0 < t_u + ε)] with r hmax hrpow
    exact hmax.trans (Real.exp_le_exp.mpr hrpow.le)
  · have hτ_le : maxModType g ≤ ENNReal.ofReal t_u := htype heq
    have hτ_fin : maxModType g < ⊤ := hτ_le.trans_lt ENNReal.ofReal_lt_top
    have hτ_real : (maxModType g).toReal ≤ t_u := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hτ_le
      rwa [ENNReal.toReal_ofReal ht_u] at h1
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      eventually_maxMod_le_exp_type_mul (hmord ▸ heq ▸ hpos) (hmord ▸ heq ▸ hfin) hτ_fin hε]
      with r hr0 hmax
    rw [hmord, heq] at hmax
    exact hmax.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr0.le _)))

private lemma exists_bound_lt_of_forall_lt {ι : Type*} (s : Finset ι) {f₀ : ι → ℝ≥0∞}
    {B : ℝ≥0∞} (hB : 0 < B) (hf : ∀ x ∈ s, f₀ x < B) : ∃ M : ℝ≥0∞, M < B ∧ ∀ x ∈ s, f₀ x ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, hB, fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩
  | insert a s _ ih =>
    obtain ⟨M, hMB, hMs⟩ := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    refine ⟨max (f₀ a) M, max_lt (hf a (Finset.mem_insert_self a s)) hMB, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact le_max_left _ _
    · exact (hMs x hxs).trans (le_max_right _ _)

private lemma exists_type_bound_lt_lowerType
    (h3_F : nevanlinnaOrder F = lowerOrder (A l 0) → maxModType F < maxModLowerType (A l 0))
    (h3_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) = lowerOrder (A l 0) → maxModType (A i j) < maxModLowerType (A l 0))
    (hatt : nevanlinnaOrder F = lowerOrder (A l 0) ∨
      ∃ q ∈ (Finset.univ.erase (l, (0 : Fin (m + 1)))).erase (k, p),
        nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0)) :
    ∃ τ₁ : ℝ≥0∞, τ₁ < maxModLowerType (A l 0) ∧
      (nevanlinnaOrder F = lowerOrder (A l 0) → maxModType F ≤ τ₁) ∧
      (∀ q ∈ (Finset.univ.erase (l, (0 : Fin (m + 1)))).erase (k, p),
        nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0) → maxModType (A q.1 q.2) ≤ τ₁) := by
  let S_idx := (Finset.univ.erase (l, (0 : Fin (m + 1)))).erase (k, p)
  have hS_ne : ∀ q ∈ S_idx, (q.1, q.2) ≠ (l, 0) ∧ (q.1, q.2) ≠ (k, p) := fun q hq ↦ by
    have hq1 := Finset.mem_erase.mp hq; have hq2 := Finset.mem_erase.mp hq1.2
    exact ⟨by simpa using hq2.1, by simpa using hq1.1⟩
  have hτ_pos : 0 < maxModLowerType (A l 0) := by
    rcases hatt with hFeq | ⟨q, hq, hq_eq⟩
    · exact zero_le.trans_lt (h3_F hFeq)
    · exact zero_le.trans_lt (h3_ij q.1 q.2 (hS_ne q hq).1 (hS_ne q hq).2 hq_eq)
  let τF : ℝ≥0∞ := maskedMaxModType (lowerOrder (A l 0)) F
  obtain ⟨M_S, hMS_lt, hMS_bd⟩ := exists_bound_lt_of_forall_lt S_idx hτ_pos fun q hq ↦
    maskedMaxModType_lt_of_bound hτ_pos (h3_ij q.1 q.2 (hS_ne q hq).1 (hS_ne q hq).2)
  refine ⟨max τF M_S, max_lt (maskedMaxModType_lt_of_bound hτ_pos h3_F) hMS_lt,
    fun hFeq ↦ ?_, fun q hq hq_eq ↦ ?_⟩
  · rw [← maskedMaxModType_eq_of_eq hFeq]; exact le_max_left _ _
  · rw [(maskedMaxModType_eq_of_eq hq_eq).symm]; exact (hMS_bd q hq).trans (le_max_right _ _)

private lemma contradiction_case_i (hc : Function.Injective c)
    (hA : ∀ i j, Differentiable ℂ (A i j)) (hF : Differentiable ℂ F)
    (h1_pos : 0 < lowerOrder (A l 0)) (h1_fin : lowerOrder (A l 0) < ⊤)
    (hkp_ne : (k, p) ≠ (l, (0 : Fin (m + 1)))) (hsol : IsMeroDiffDiffSolution n m A c F f)
    (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) (hfin_f : nevanlinnaOrder f < ⊤)
    (hcase : (F = 0 ∧ η = max ((nevanlinnaOrder f).toReal - 1) 0) ∨
      (F ≠ 0 ∧ η = (nevanlinnaOrder f).toReal))
    (hη_nn : 0 ≤ η) (hη_lt : η < (lowerOrder (A l 0)).toReal)
    (hkp_lt : lowerOrder (A k p) < lowerOrder (A l 0))
    (hF_lt : nevanlinnaOrder F < lowerOrder (A l 0))
    (hS_lt : ∀ q ∈ (Finset.univ.erase (l, (0 : Fin (m + 1)))).erase (k, p),
      nevanlinnaOrder (A q.1 q.2) < lowerOrder (A l 0)) : False := by
  let S_idx := (Finset.univ.erase (l, (0 : Fin (m + 1)))).erase (k, p)
  obtain ⟨M_S, hMS_lt, hMS_bd⟩ := exists_bound_lt_of_forall_lt S_idx h1_pos hS_lt
  set ρ_rem := max (nevanlinnaOrder F) M_S
  have hrem_lt : ρ_rem < lowerOrder (A l 0) := max_lt hF_lt hMS_lt
  set μ := (lowerOrder (A l 0)).toReal
  have hkp_fin : lowerOrder (A k p) < ⊤ := hkp_lt.trans h1_fin
  have hrem_fin : ρ_rem < ⊤ := hrem_lt.trans h1_fin
  have hkp_real : (lowerOrder (A k p)).toReal < μ :=
    (ENNReal.toReal_lt_toReal hkp_fin.ne h1_fin.ne).mpr hkp_lt
  have hrem_real : ρ_rem.toReal < μ :=
    (ENNReal.toReal_lt_toReal hrem_fin.ne h1_fin.ne).mpr hrem_lt
  set M := max (max (lowerOrder (A k p)).toReal ρ_rem.toReal) η
  have hM_nn : 0 ≤ M := hη_nn.trans (le_max_right _ _)
  have hM_lt : M < μ := max_lt (max_lt hkp_real hrem_real) hη_lt
  set ε := (μ - M) / 4
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨d, _, E_bad, hE_bad_log, hcirc⟩ :=
    circle_maxMod_bound hc hA hF hkp_ne hsol hf0 hfin_f hcase hε_pos
  obtain ⟨E₄, hE₄_sub, hE₄_inf, _, hE₄_bd⟩ := lemma_2_5 (hA k p) hkp_fin hε_pos
  have hmord_Al0 : maxModLowerOrder (A l 0) = lowerOrder (A l 0) :=
    maxModLowerOrder_eq_lowerOrder (hA l 0)
  have hAl0_pos : 0 < maxModLowerOrder (A l 0) := by rwa [hmord_Al0]
  have hAl0_fin : maxModLowerOrder (A l 0) < ⊤ := by rwa [hmord_Al0]
  have hev_lo : ∀ᶠ r : ℝ in atTop, Real.exp (r ^ (μ - ε)) ≤ maxMod (A l 0) r := by
    have h := eventually_exp_rpow_le_maxMod hAl0_pos hAl0_fin hε_pos; rwa [hmord_Al0] at h
  have hev_F : ∀ᶠ r : ℝ in atTop, maxMod F r ≤ Real.exp (r ^ (M + ε)) := by
    have hF_fin : maxModOrder F < ⊤ := by
      rw [maxModOrder_eq_nevanlinnaOrder hF]; exact (le_max_left _ _).trans_lt hrem_fin
    have hF_le : (maxModOrder F).toReal ≤ M := by
      rw [maxModOrder_eq_nevanlinnaOrder hF]
      exact (ENNReal.toReal_mono hrem_fin.ne (le_max_left _ _)).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_maxMod_le_exp_rpow hF_fin hε_pos] with r hr1 hmax
    exact hmax.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)))
  have hev_S : ∀ᶠ r : ℝ in atTop, ∀ q ∈ S_idx, maxMod (A q.1 q.2) r ≤ Real.exp (r ^ (M + ε)) := by
    refine (Filter.eventually_all_finset S_idx).mpr fun q hq ↦ ?_
    have hq_le : nevanlinnaOrder (A q.1 q.2) ≤ ρ_rem := (hMS_bd q hq).trans (le_max_right _ _)
    have hq_fin : maxModOrder (A q.1 q.2) < ⊤ := by
      rw [maxModOrder_eq_nevanlinnaOrder (hA q.1 q.2)]; exact hq_le.trans_lt hrem_fin
    have hq_real : (maxModOrder (A q.1 q.2)).toReal ≤ M := by
      rw [maxModOrder_eq_nevanlinnaOrder (hA q.1 q.2)]
      exact (ENNReal.toReal_mono hrem_fin.ne hq_le).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_maxMod_le_exp_rpow hq_fin hε_pos] with r hr1 hmax
    exact hmax.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)))
  set N_c : ℝ := 2 + (S_idx.card : ℝ)
  have hev_poly := eventually_const_mul_rpow_le_exp_mul_rpow N_c d (by linarith : 0 < M + ε)
    zero_lt_one
  have hev_rpow := eventually_rpow_lt_mul_rpow (by dsimp [ε]; linarith : M + ε < μ - ε)
    (by norm_num : (0 : ℝ) < 1 / 3)
  have hfreq := frequently_notMem_atTop_of_not_hasFiniteLogMeasure hE₄_inf hE_bad_log
  obtain ⟨r, ⟨hrE₄, hr_not_bad⟩, hr_lo, hr_F, hr_S, hr_poly, hr_rpow⟩ :=
    (hfreq.and_eventually (hev_lo.and (hev_F.and (hev_S.and (hev_poly.and hev_rpow))))).exists
  have hr1 : 1 < r := hE₄_sub hrE₄
  have hr0 : 0 ≤ r := (zero_lt_one.trans hr1).le
  have hkp_le : maxMod (A k p) r ≤ Real.exp (r ^ (M + ε)) := by
    have h2 : (lowerOrder (A k p)).toReal ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    exact (hE₄_bd r hrE₄).le.trans
      (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)))
  have hsum_le : maxMod (A k p) r + maxMod F r + ∑ q ∈ S_idx, maxMod (A q.1 q.2) r ≤
      N_c * Real.exp (r ^ (M + ε)) := by
    have hS_sum : ∑ q ∈ S_idx, maxMod (A q.1 q.2) r ≤
        (S_idx.card : ℝ) * Real.exp (r ^ (M + ε)) := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul S_idx _ _ hr_S
    dsimp [N_c]; linarith
  have hη_exp : Real.exp (r ^ (η + ε)) ≤ Real.exp (r ^ (M + ε)) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hr1.le
      (by linarith [le_max_right (max (lowerOrder (A k p)).toReal ρ_rem.toReal) η]))
  have hupper : maxMod (A l 0) r ≤ Real.exp (3 * r ^ (M + ε)) := by
    calc maxMod (A l 0) r
        ≤ r ^ d * Real.exp (r ^ (η + ε)) * (N_c * Real.exp (r ^ (M + ε))) :=
          (hcirc hr1 hr_not_bad).trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ ≤ r ^ d * Real.exp (r ^ (M + ε)) * (N_c * Real.exp (r ^ (M + ε))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hη_exp (Real.rpow_nonneg hr0 d)) (by positivity)
      _ = (N_c * r ^ d) * (Real.exp (r ^ (M + ε)) * Real.exp (r ^ (M + ε))) := by ring
      _ ≤ Real.exp (1 * r ^ (M + ε)) * (Real.exp (r ^ (M + ε)) * Real.exp (r ^ (M + ε))) :=
          mul_le_mul_of_nonneg_right hr_poly (by positivity)
      _ = Real.exp (3 * r ^ (M + ε)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hstrict : Real.exp (3 * r ^ (M + ε)) < Real.exp (r ^ (μ - ε)) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Cases `(ii)`–`(iv)` common contradiction when an upper type `τ_u < maxModLowerType (A l 0)`
dominates both the `(k, p)` term and all remaining equal-order terms. -/
private lemma contradiction_of_lowerType_dominates (hc : Function.Injective c)
    (hA : ∀ i j, Differentiable ℂ (A i j)) (hF : Differentiable ℂ F)
    (h1_pos : 0 < lowerOrder (A l 0)) (h1_fin : lowerOrder (A l 0) < ⊤)
    (h1_F : nevanlinnaOrder F ≤ lowerOrder (A l 0))
    (h1_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) ≤ lowerOrder (A l 0))
    (hkp_ne : (k, p) ≠ (l, (0 : Fin (m + 1)))) (hsol : IsMeroDiffDiffSolution n m A c F f)
    (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) (hfin_f : nevanlinnaOrder f < ⊤)
    (hcase : (F = 0 ∧ η = max ((nevanlinnaOrder f).toReal - 1) 0) ∨
      (F ≠ 0 ∧ η = (nevanlinnaOrder f).toReal))
    (hη_lt : η < (lowerOrder (A l 0)).toReal) {τ_u : ℝ≥0∞} (hτ_lt : τ_u < maxModLowerType (A l 0))
    (hF_type : nevanlinnaOrder F = lowerOrder (A l 0) → maxModType F ≤ τ_u)
    (hS_type : ∀ q ∈ (Finset.univ.erase (l, (0 : Fin (m + 1)))).erase (k, p),
      nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0) → maxModType (A q.1 q.2) ≤ τ_u)
    (hkp_case : lowerOrder (A k p) < lowerOrder (A l 0) ∨
      (lowerOrder (A k p) = lowerOrder (A l 0) ∧ maxModLowerType (A k p) ≤ τ_u)) : False := by
  let S_idx := (Finset.univ.erase (l, (0 : Fin (m + 1)))).erase (k, p)
  set μ := (lowerOrder (A l 0)).toReal
  have hμ_pos : 0 < μ := ENNReal.toReal_pos h1_pos.ne' h1_fin.ne
  have hτ_fin : τ_u < ⊤ := hτ_lt.trans_le le_top
  set t_u := τ_u.toReal
  have ht_u_nn : 0 ≤ t_u := ENNReal.toReal_nonneg
  have hof_tu : ENNReal.ofReal t_u = τ_u := ENNReal.ofReal_toReal hτ_fin.ne
  obtain ⟨q_mid, hτ_lt_q, hq_lt_Al0⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hτ_lt
  set c_lo : ℝ := (q_mid : ℝ)
  have hc_lo_pos : 0 < c_lo := by
    exact_mod_cast ENNReal.coe_pos.mp (zero_le.trans_lt hτ_lt_q)
  have htu_lt_clo : t_u < c_lo := by
    simpa [t_u, c_lo] using (ENNReal.toReal_lt_toReal hτ_fin.ne ENNReal.coe_ne_top).mpr hτ_lt_q
  set ε := min ((c_lo - t_u) / 4) ((μ - η) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_clo : t_u + 3 * ε < c_lo := by linarith [min_le_left ((c_lo - t_u) / 4) ((μ - η) / 2)]
  have hηε_lt : η + ε < μ := by linarith [min_le_right ((c_lo - t_u) / 4) ((μ - η) / 2)]
  obtain ⟨d, _, E_bad, hE_bad_log, hcirc⟩ :=
    circle_maxMod_bound hc hA hF hkp_ne hsol hf0 hfin_f hcase hε_pos
  have hkp_witness : ∃ E_w : Set ℝ, E_w ⊆ Set.Ioi 1 ∧ ¬ HasFiniteLogMeasure E_w ∧
      ∀ᶠ r : ℝ in atTop, r ∈ E_w → maxMod (A k p) r ≤ Real.exp ((t_u + ε) * r ^ μ) := by
    rcases hkp_case with hkp_lt | ⟨hkp_eq, hkp_tau⟩
    · have hkp_fin : lowerOrder (A k p) < ⊤ := hkp_lt.trans h1_fin
      have hkp_real : (lowerOrder (A k p)).toReal < μ :=
        (ENNReal.toReal_lt_toReal hkp_fin.ne h1_fin.ne).mpr hkp_lt
      set δ_kp := (μ - (lowerOrder (A k p)).toReal) / 2
      have hexp_lt : (lowerOrder (A k p)).toReal + δ_kp < μ := by dsimp [δ_kp]; linarith
      obtain ⟨E₄, hE₄_sub, hE₄_inf, _, hE₄_bd⟩ :=
        lemma_2_5 (hA k p) hkp_fin (half_pos (sub_pos.mpr hkp_real))
      refine ⟨E₄, hE₄_sub, hE₄_inf, ?_⟩
      filter_upwards [eventually_rpow_lt_mul_rpow hexp_lt (by linarith : 0 < t_u + ε)]
        with r hrpow hrE₄
      exact (hE₄_bd r hrE₄).le.trans (Real.exp_le_exp.mpr hrpow.le)
    · have hkp_pos : 0 < lowerOrder (A k p) := by rwa [hkp_eq]
      have hkp_fin : lowerOrder (A k p) < ⊤ := by rwa [hkp_eq]
      have htau_le : (maxModLowerType (A k p)).toReal ≤ t_u :=
        ENNReal.toReal_mono hτ_fin.ne hkp_tau
      obtain ⟨E₅, hE₅_sub, hE₅_inf, _, hE₅_bd⟩ :=
        lemma_2_6_repaired_toReal (hA k p) hkp_pos hkp_fin (hkp_tau.trans_lt hτ_fin) hε_pos
      refine ⟨E₅, hE₅_sub, hE₅_inf, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr0 hrE₅
      have hbd := (hE₅_bd r hrE₅).le; rw [hkp_eq] at hbd
      exact hbd.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr0.le _)))
  obtain ⟨E_w, hEw_sub, hEw_inf, hev_kp⟩ := hkp_witness
  have hev_lo : ∀ᶠ r : ℝ in atTop, Real.exp (c_lo * r ^ μ) ≤ maxMod (A l 0) r := by
    have hof_clo : ENNReal.ofReal c_lo < maxModLowerType (A l 0) := by
      simpa [c_lo, ENNReal.ofReal_coe_nnreal] using hq_lt_Al0
    have hstep := eventually_exp_mul_le_maxMod_of_lt_lowerType hc_lo_pos hof_clo
    rwa [maxModLowerOrder_eq_lowerOrder (hA l 0)] at hstep
  have hev_F : ∀ᶠ r : ℝ in atTop, maxMod F r ≤ Real.exp ((t_u + ε) * r ^ μ) :=
    eventually_maxMod_le_of_order_le hF h1_pos h1_fin h1_F ht_u_nn hε_pos
      (fun hFeq ↦ by rw [hof_tu]; exact hF_type hFeq)
  have hev_S : ∀ᶠ r : ℝ in atTop,
      ∀ q ∈ S_idx, maxMod (A q.1 q.2) r ≤ Real.exp ((t_u + ε) * r ^ μ) := by
    refine (Filter.eventually_all_finset S_idx).mpr fun q hq ↦ ?_
    have hq1 := Finset.mem_erase.mp hq; have hq2 := Finset.mem_erase.mp hq1.2
    exact eventually_maxMod_le_of_order_le (hA q.1 q.2) h1_pos h1_fin
      (h1_ij q.1 q.2 (by simpa using hq2.1) (by simpa using hq1.1)) ht_u_nn hε_pos
      (fun hq_eq ↦ by rw [hof_tu]; exact hS_type q hq hq_eq)
  set N_c : ℝ := 2 + (S_idx.card : ℝ)
  have hev_poly := eventually_const_mul_rpow_le_exp_mul_rpow N_c d hμ_pos hε_pos
  have hev_η := eventually_rpow_lt_mul_rpow hηε_lt hε_pos
  have hfreq := frequently_notMem_atTop_of_not_hasFiniteLogMeasure hEw_inf hE_bad_log
  obtain ⟨r, ⟨hrEw, hr_not_bad⟩, hr_lo, hr_kp, hr_F, hr_S, hr_poly, hr_η⟩ :=
    (hfreq.and_eventually
      (hev_lo.and (hev_kp.and (hev_F.and (hev_S.and (hev_poly.and hev_η)))))).exists
  have hr1 : 1 < r := hEw_sub hrEw
  have hkp_le : maxMod (A k p) r ≤ Real.exp ((t_u + ε) * r ^ μ) := hr_kp hrEw
  have hsum_le : maxMod (A k p) r + maxMod F r + ∑ q ∈ S_idx, maxMod (A q.1 q.2) r ≤
      N_c * Real.exp ((t_u + ε) * r ^ μ) := by
    have hS_sum : ∑ q ∈ S_idx, maxMod (A q.1 q.2) r ≤
        (S_idx.card : ℝ) * Real.exp ((t_u + ε) * r ^ μ) := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul S_idx _ _ hr_S
    dsimp [N_c]; linarith
  have hupper : maxMod (A l 0) r ≤ Real.exp ((t_u + 3 * ε) * r ^ μ) := by
    calc maxMod (A l 0) r
        ≤ r ^ d * Real.exp (r ^ (η + ε)) * (N_c * Real.exp ((t_u + ε) * r ^ μ)) :=
          (hcirc hr1 hr_not_bad).trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = (N_c * r ^ d) * Real.exp (r ^ (η + ε)) * Real.exp ((t_u + ε) * r ^ μ) := by ring
      _ ≤ Real.exp (ε * r ^ μ) * Real.exp (ε * r ^ μ) * Real.exp ((t_u + ε) * r ^ μ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hr_poly (Real.exp_le_exp.mpr hr_η.le)
              (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp ((t_u + 3 * ε) * r ^ μ) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hstrict : Real.exp ((t_u + 3 * ε) * r ^ μ) < Real.exp (c_lo * r ^ μ) :=
    Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_right hε_clo (Real.rpow_pos_of_pos (zero_lt_one.trans hr1) μ))
  linarith

/-- Unified contradiction dispatching the four exhaustive regimes Cases `(i)`–`(iv)`. -/
private lemma contradiction_all_cases (hc : Function.Injective c)
    (hA : ∀ i j, Differentiable ℂ (A i j)) (hF : Differentiable ℂ F)
    (h1_pos : 0 < lowerOrder (A l 0)) (h1_fin : lowerOrder (A l 0) < ⊤)
    (h1_kp : lowerOrder (A k p) ≤ lowerOrder (A l 0))
    (h1_F : nevanlinnaOrder F ≤ lowerOrder (A l 0))
    (h1_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) ≤ lowerOrder (A l 0))
    (h2 : lowerOrder (A l 0) = lowerOrder (A k p) →
      maxModLowerType (A k p) < maxModLowerType (A l 0))
    (h3_F : nevanlinnaOrder F = lowerOrder (A l 0) → maxModType F < maxModLowerType (A l 0))
    (h3_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) = lowerOrder (A l 0) → maxModType (A i j) < maxModLowerType (A l 0))
    (hsol : IsMeroDiffDiffSolution n m A c F f) (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0))
    (hfin_f : nevanlinnaOrder f < ⊤)
    (hcase : (F = 0 ∧ η = max ((nevanlinnaOrder f).toReal - 1) 0) ∨
      (F ≠ 0 ∧ η = (nevanlinnaOrder f).toReal))
    (hη_nn : 0 ≤ η) (hη_lt : η < (lowerOrder (A l 0)).toReal) : False := by
  have hkp_ne : (k, p) ≠ (l, (0 : Fin (m + 1))) := prod_ne_of_lowerType_lt h2
  let S_idx := (Finset.univ.erase (l, (0 : Fin (m + 1)))).erase (k, p)
  have hS_ord_le : ∀ q ∈ S_idx, nevanlinnaOrder (A q.1 q.2) ≤ lowerOrder (A l 0) := fun q hq ↦ by
    have hq1 := Finset.mem_erase.mp hq; have hq2 := Finset.mem_erase.mp hq1.2
    exact h1_ij q.1 q.2 (by simpa using hq2.1) (by simpa using hq1.1)
  have hrem_split : (nevanlinnaOrder F < lowerOrder (A l 0) ∧
      ∀ q ∈ S_idx, nevanlinnaOrder (A q.1 q.2) < lowerOrder (A l 0)) ∨
      (nevanlinnaOrder F = lowerOrder (A l 0) ∨
        ∃ q ∈ S_idx, nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0)) := by
    by_cases hFeq : nevanlinnaOrder F = lowerOrder (A l 0)
    · exact Or.inr (Or.inl hFeq)
    · by_cases hSeq : ∃ q ∈ S_idx, nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0)
      · exact Or.inr (Or.inr hSeq)
      · push Not at hSeq
        exact Or.inl ⟨lt_of_le_of_ne h1_F hFeq,
          fun q hq ↦ lt_of_le_of_ne (hS_ord_le q hq) (hSeq q hq)⟩
  rcases lt_or_eq_of_le h1_kp with hkp_lt | hkp_eq <;>
    rcases hrem_split with ⟨hF_lt, hS_lt⟩ | hatt
  · exact contradiction_case_i hc hA hF h1_pos h1_fin hkp_ne hsol hf0 hfin_f hcase
      hη_nn hη_lt hkp_lt hF_lt hS_lt
  · obtain ⟨τ₁, hτ₁_lt, hF_t, hS_t⟩ := exists_type_bound_lt_lowerType h3_F h3_ij hatt
    exact contradiction_of_lowerType_dominates hc hA hF h1_pos h1_fin h1_F h1_ij hkp_ne
      hsol hf0 hfin_f hcase hη_lt hτ₁_lt hF_t hS_t (Or.inl hkp_lt)
  · exact contradiction_of_lowerType_dominates hc hA hF h1_pos h1_fin h1_F h1_ij hkp_ne
      hsol hf0 hfin_f hcase hη_lt (h2 hkp_eq.symm)
      (fun h ↦ absurd h hF_lt.ne) (fun q hq h ↦ absurd h (hS_lt q hq).ne)
      (Or.inr ⟨hkp_eq, le_rfl⟩)
  · obtain ⟨τ₁, hτ₁_lt, hF_t, hS_t⟩ := exists_type_bound_lt_lowerType h3_F h3_ij hatt
    exact contradiction_of_lowerType_dominates hc hA hF h1_pos h1_fin h1_F h1_ij hkp_ne
      hsol hf0 hfin_f hcase hη_lt (max_lt (h2 hkp_eq.symm) hτ₁_lt)
      (fun h ↦ (hF_t h).trans (le_max_right _ _))
      (fun q hq h ↦ (hS_t q hq h).trans (le_max_right _ _))
      (Or.inr ⟨hkp_eq, le_max_left _ _⟩)

end PrivateCore

/-! ### Section 4: Main Order Lower-Bound Theorems -/

/-- For a non-homogeneous linear differential-difference equation with entire coefficients
`A i j`, nonzero entire right-hand side `F ≠ 0`, and distinct shifts `c`, if
`0 < lowerOrder (A l 0) < ⊤` dominates `lowerOrder (A k p)`, `nevanlinnaOrder F`, and all
remaining `nevanlinnaOrder (A i j)` (with strict dominance of `maxModLowerType (A l 0)` over
`maxModLowerType (A k p)` in case of equal lower order and over `maxModType` of every remaining
term attaining `lowerOrder (A l 0)`), then every meromorphic solution `f` satisfies
`lowerOrder (A l 0) ≤ nevanlinnaOrder f`. -/
theorem theorem_1_1_nonhomogeneous {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ}
    {F f : ℂ → ℂ} {k l : Fin (n + 1)} {p : Fin (m + 1)}
    (hc : Function.Injective c) (hA : ∀ i j, Differentiable ℂ (A i j)) (hF : Differentiable ℂ F)
    (h1_pos : 0 < lowerOrder (A l 0)) (h1_fin : lowerOrder (A l 0) < ⊤)
    (h1_kp : lowerOrder (A k p) ≤ lowerOrder (A l 0))
    (h1_F : nevanlinnaOrder F ≤ lowerOrder (A l 0))
    (h1_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) ≤ lowerOrder (A l 0))
    (h2 : lowerOrder (A l 0) = lowerOrder (A k p) →
      maxModLowerType (A k p) < maxModLowerType (A l 0))
    (h3_F : nevanlinnaOrder F = lowerOrder (A l 0) → maxModType F < maxModLowerType (A l 0))
    (h3_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) = lowerOrder (A l 0) → maxModType (A i j) < maxModLowerType (A l 0))
    (hF0 : F ≠ 0) (hsol : IsMeroDiffDiffSolution n m A c F f) :
    lowerOrder (A l 0) ≤ nevanlinnaOrder f := by
  rcases eq_or_lt_of_le (le_top : nevanlinnaOrder f ≤ ⊤) with htop | hfin_f
  · rw [htop]; exact le_top
  · by_contra! hlt
    exact contradiction_all_cases hc hA hF h1_pos h1_fin h1_kp h1_F h1_ij h2 h3_F h3_ij hsol
      (not_eventuallyEq_codiscrete_zero_of_sol hF hF0 hsol) hfin_f (Or.inr ⟨hF0, rfl⟩)
      ENNReal.toReal_nonneg ((ENNReal.toReal_lt_toReal hfin_f.ne h1_fin.ne).mpr hlt)

/-- For a homogeneous linear differential-difference equation with entire coefficients `A i j` and
distinct shifts `c`, if `0 < lowerOrder (A l 0) < ⊤` dominates `lowerOrder (A k p)` and all
remaining `nevanlinnaOrder (A i j)` (with strict dominance of `maxModLowerType (A l 0)` over
`maxModLowerType (A k p)` in case of equal lower order and over `maxModType (A i j)` whenever
`nevanlinnaOrder (A i j) = lowerOrder (A l 0)`), then every meromorphic solution `f` that is not
codiscretely zero satisfies `lowerOrder (A l 0) + 1 ≤ nevanlinnaOrder f`. -/
theorem theorem_1_1_homogeneous {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ}
    {f : ℂ → ℂ} {k l : Fin (n + 1)} {p : Fin (m + 1)}
    (hc : Function.Injective c) (hA : ∀ i j, Differentiable ℂ (A i j))
    (h1_pos : 0 < lowerOrder (A l 0)) (h1_fin : lowerOrder (A l 0) < ⊤)
    (h1_kp : lowerOrder (A k p) ≤ lowerOrder (A l 0))
    (h1_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) ≤ lowerOrder (A l 0))
    (h2 : lowerOrder (A l 0) = lowerOrder (A k p) →
      maxModLowerType (A k p) < maxModLowerType (A l 0))
    (h3_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) = lowerOrder (A l 0) → maxModType (A i j) < maxModLowerType (A l 0))
    (hsol : IsMeroDiffDiffSolution n m A c 0 f) (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) :
    lowerOrder (A l 0) + 1 ≤ nevanlinnaOrder f := by
  rcases eq_or_lt_of_le (le_top : nevanlinnaOrder f ≤ ⊤) with htop | hfin_f
  · rw [htop]; exact le_top
  · by_contra! hlt
    have hadd_ne : lowerOrder (A l 0) + 1 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨h1_fin.ne, ENNReal.one_ne_top⟩
    have hlt_real : (nevanlinnaOrder f).toReal < (lowerOrder (A l 0)).toReal + 1 := by
      have h1 := (ENNReal.toReal_lt_toReal hfin_f.ne hadd_ne).mpr hlt
      rwa [ENNReal.toReal_add h1_fin.ne ENNReal.one_ne_top, ENNReal.toReal_one] at h1
    have hη_lt : max ((nevanlinnaOrder f).toReal - 1) 0 < (lowerOrder (A l 0)).toReal :=
      max_lt (by linarith) (ENNReal.toReal_pos h1_pos.ne' h1_fin.ne)
    have h0_ord : nevanlinnaOrder (0 : ℂ → ℂ) = 0 := nevanlinnaOrder_const 0
    have h0_le : nevanlinnaOrder (0 : ℂ → ℂ) ≤ lowerOrder (A l 0) := by rw [h0_ord]; exact zero_le
    have h3_0 : nevanlinnaOrder (0 : ℂ → ℂ) = lowerOrder (A l 0) →
        maxModType (0 : ℂ → ℂ) < maxModLowerType (A l 0) := by
      intro h0_eq; rw [h0_ord] at h0_eq; exact absurd h0_eq.symm h1_pos.ne'
    exact contradiction_all_cases hc hA (differentiable_const (0 : ℂ)) h1_pos h1_fin h1_kp
      h0_le h1_ij h2 h3_0 h3_ij hsol hf0 hfin_f (Or.inl ⟨rfl, rfl⟩) (le_max_right _ _) hη_lt

/-- Combined growth estimate for linear differential-difference equations with entire coefficients
`A i j` and entire right-hand side `F` under distinct shifts `c`: when `F ≠ 0` every meromorphic
solution satisfies `lowerOrder (A l 0) ≤ nevanlinnaOrder f`, and when `F = 0` every meromorphic
solution not codiscretely zero satisfies `lowerOrder (A l 0) + 1 ≤ nevanlinnaOrder f`. -/
theorem theorem_1_1 {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ}
    {F f : ℂ → ℂ} {k l : Fin (n + 1)} {p : Fin (m + 1)}
    (hc : Function.Injective c) (hA : ∀ i j, Differentiable ℂ (A i j)) (hF : Differentiable ℂ F)
    (h1_pos : 0 < lowerOrder (A l 0)) (h1_fin : lowerOrder (A l 0) < ⊤)
    (h1_kp : lowerOrder (A k p) ≤ lowerOrder (A l 0))
    (h1_F : nevanlinnaOrder F ≤ lowerOrder (A l 0))
    (h1_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) ≤ lowerOrder (A l 0))
    (h2 : lowerOrder (A l 0) = lowerOrder (A k p) →
      maxModLowerType (A k p) < maxModLowerType (A l 0))
    (h3_F : nevanlinnaOrder F = lowerOrder (A l 0) → maxModType F < maxModLowerType (A l 0))
    (h3_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) = lowerOrder (A l 0) → maxModType (A i j) < maxModLowerType (A l 0))
    (hsol : IsMeroDiffDiffSolution n m A c F f) :
    (F ≠ 0 → lowerOrder (A l 0) ≤ nevanlinnaOrder f) ∧
      (F = 0 → ¬ (f =ᶠ[codiscrete ℂ] 0) → lowerOrder (A l 0) + 1 ≤ nevanlinnaOrder f) := by
  refine ⟨fun hF0 ↦ theorem_1_1_nonhomogeneous hc hA hF h1_pos h1_fin h1_kp h1_F h1_ij
    h2 h3_F h3_ij hF0 hsol, fun hFz hf0 ↦ ?_⟩
  subst hFz
  exact theorem_1_1_homogeneous hc hA h1_pos h1_fin h1_kp h1_ij h2 h3_ij hsol hf0

/-- Homogeneous Chen–Zheng lower-bound theorem for linear differential-difference equations with
entire coefficients `A i j` and distinct shifts `c` (note that `(a, b) ≠ (l, 0)` follows
automatically from the strict lower-type inequality when
`lowerOrder (A l 0) = lowerOrder (A a b)`): every meromorphic solution `f` that is not
codiscretely zero satisfies `lowerOrder (A l 0) + 1 ≤ nevanlinnaOrder f`. -/
theorem theorem_C {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ}
    {f : ℂ → ℂ} {a l : Fin (n + 1)} {b : Fin (m + 1)}
    (hc : Function.Injective c) (hA : ∀ i j, Differentiable ℂ (A i j))
    (h1_pos : 0 < lowerOrder (A l 0)) (h1_fin : lowerOrder (A l 0) < ⊤)
    (h1_ab : lowerOrder (A a b) ≤ lowerOrder (A l 0))
    (h1_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (a, b) →
      nevanlinnaOrder (A i j) ≤ lowerOrder (A l 0))
    (h2 : lowerOrder (A l 0) = lowerOrder (A a b) →
      maxModLowerType (A a b) < maxModLowerType (A l 0))
    (h3_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (a, b) →
      nevanlinnaOrder (A i j) = lowerOrder (A l 0) → maxModType (A i j) < maxModLowerType (A l 0))
    (hsol : IsMeroDiffDiffSolution n m A c 0 f) (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) :
    lowerOrder (A l 0) + 1 ≤ nevanlinnaOrder f :=
  theorem_1_1_homogeneous hc hA h1_pos h1_fin h1_ab h1_ij h2 h3_ij hsol hf0

end Papers.arxiv_2106_00101
