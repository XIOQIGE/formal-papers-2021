module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Deng, Zhenyun Qin, "Soliton resolution
   for the Harry Dym equation with weighted Sobolev initial data", arXiv:2103.10053 (v1),
   https://arxiv.org/abs/2103.10053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10053.ConjugationProp4Analytic
public import Papers.arxiv_2103_10053.ConjugationProp4Jump
public import Papers.arxiv_2103_10053.ConjugationProp4Asymp

import Mathlib.Tactic.NormNum

/-!
# Positive Properties of the Section 4 Conjugation Function $T(\lambda, \lambda_0)$

This umbrella module re-exports the split `Proposition 4.1(1, 2, 3, 5)` developments from Section 4
of Lin Deng and Zhenyun Qin, *"Soliton resolution for the Harry Dym equation with weighted Sobolev
initial data"* (`arXiv:2103.10053v1`) — `ConjugationProp4Analytic`, `ConjugationProp4Jump`, and
`ConjugationProp4Asymp` — and records the joint non-vacuity witness
`nonvacuity_prop4_1_positive_items` on `reflectionExample`, $\lambda_0 = 1$, and `{I / 2}`.
-/

public section

namespace Papers.arxiv_2103_10053

open Complex Filter MeasureTheory Set
open scoped Asymptotics

/-! ### Joint non-vacuity witness (`Proposition 4.1(1, 2, 3, 5)`) -/

/-- Joint non-vacuity witness instantiating `prop4_1_item1_*`,
`prop4_1_item2_unit_conj_symm_Iplus` ($\lambda = 2$), `prop4_1_item3_jump_Iplus` ($\lambda = 2$),
`prop4_1_item3_jump_Iminus` ($\lambda = 1/2$), and `prop4_1_item5_asymptotic` on
`reflectionExample`, $\lambda_0 = 1$, and non-empty `poles = {I / 2}`. -/
theorem nonvacuity_prop4_1_positive_items :
    let poles : Finset ℂ := {I / 2}
    poles.Nonempty ∧
      DifferentiableOn ℂ (conjugationT poles reflectionExample 1)
        ((Complex.ofReal '' Icc (-1 : ℝ) 1 ∪ {z ∈ poles | ‖z‖ < 1})ᶜ) ∧
      MeromorphicOn (conjugationT poles reflectionExample 1)
        (Complex.ofReal '' Icc (-1 : ℝ) 1)ᶜ ∧
      (meromorphicOrderAt (conjugationT poles reflectionExample 1) (I / 2) = (-1 : ℤ) ∧
        ∃ c ≠ 0,
          Tendsto (fun lam ↦ (lam - I / 2) * conjugationT poles reflectionExample 1 lam)
            (nhdsWithin (I / 2) {I / 2}ᶜ) (nhds c) ∧
          DifferentiableAt ℂ (Function.update
            (fun lam ↦ (lam - I / 2) * conjugationT poles reflectionExample 1 lam)
            (I / 2) c) (I / 2)) ∧
      (meromorphicOrderAt (conjugationT poles reflectionExample 1)
          (starRingEnd ℂ (I / 2)) = (1 : ℤ) ∧
        conjugationT poles reflectionExample 1 (starRingEnd ℂ (I / 2)) = 0 ∧
        deriv (conjugationT poles reflectionExample 1) (starRingEnd ℂ (I / 2)) ≠ 0) ∧
      (conjugationT poles reflectionExample 1 ((2 : ℝ) : ℂ) *
          starRingEnd ℂ (conjugationT poles reflectionExample 1 ((2 : ℝ) : ℂ)) = 1 ∧
        ‖conjugationT poles reflectionExample 1 ((2 : ℝ) : ℂ)‖ = 1) ∧
      (Tendsto (conjugationT poles reflectionExample 1)
          (nhdsWithin ((2 : ℝ) : ℂ) {z : ℂ | 0 < z.im})
          (nhds (conjugationT poles reflectionExample 1 ((2 : ℝ) : ℂ))) ∧
        Tendsto (conjugationT poles reflectionExample 1)
          (nhdsWithin ((2 : ℝ) : ℂ) {z : ℂ | z.im < 0})
          (nhds (conjugationT poles reflectionExample 1 ((2 : ℝ) : ℂ)))) ∧
      (∃ TPlus TMinus : ℂ,
        Tendsto (conjugationT poles reflectionExample 1)
            (nhdsWithin ((1 / 2 : ℝ) : ℂ) {z : ℂ | 0 < z.im}) (nhds TPlus) ∧
          Tendsto (conjugationT poles reflectionExample 1)
            (nhdsWithin ((1 / 2 : ℝ) : ℂ) {z : ℂ | z.im < 0}) (nhds TMinus) ∧
          TPlus = TMinus * (((1 - ‖reflectionExample (1 / 2)‖ ^ 2 : ℝ) : ℂ))) ∧
      (fun lam : ℂ ↦ conjugationT poles reflectionExample 1 lam -
          (1 + (I / lam) * conjugationAsymptoticCoeff poles reflectionExample 1))
        =O[cocompact ℂ] fun lam : ℂ ↦ lam ^ (-2 : ℤ) := by
  intro poles
  have hadm := nonvacuity_prop4_1_hypotheses
  have hlam0 : (0 : ℝ) < 1 := hadm.lam0_pos
  have hr_cont : ContinuousOn reflectionExample (Icc (-1 : ℝ) 1) :=
    hadm.continuous.continuousOn
  have hr_lt1 : ∀ s ∈ Icc (-1 : ℝ) 1, ‖reflectionExample s‖ < 1 := fun s _ ↦ hadm.norm_lt_one s
  have hpoles : ∀ z ∈ poles, 0 < z.im := fun z hz ↦ by
    rcases Finset.mem_singleton.mp hz with rfl
    simp only [div_ofNat_im, I_im, one_div, inv_pos, Nat.ofNat_pos]
  have hz_mem : I / 2 ∈ poles := Finset.mem_singleton_self _
  have hz_norm : ‖I / 2‖ < 1 := by rw [norm_div, norm_I, norm_ofNat]; norm_num
  refine ⟨⟨I / 2, hz_mem⟩,
    prop4_1_item1_differentiableOn hlam0 hr_cont hr_lt1,
    prop4_1_item1_meromorphicOn hlam0 hr_cont hr_lt1,
    prop4_1_item1_simplePole hpoles hlam0 hr_cont hr_lt1 hz_mem hz_norm,
    prop4_1_item1_simpleZero hpoles hlam0 hr_cont hr_lt1 hz_mem hz_norm,
    prop4_1_item2_unit_conj_symm_Iplus hpoles hlam0 (Or.inr (by norm_num)),
    prop4_1_item3_jump_Iplus hpoles hlam0 hr_cont hr_lt1 (Or.inr (by norm_num)),
    prop4_1_item3_jump_Iminus hpoles hlam0 hadm.memWeightedH11 hr_cont hr_lt1
      ⟨by norm_num, by norm_num⟩,
    (prop4_1_item5_asymptotic poles hlam0 hr_cont hr_lt1).2⟩

end Papers.arxiv_2103_10053
