module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Probability.Martingale.SupermartingaleHitting
public import Papers.arxiv_2102_05279.UpperBoundExit

/-!
# Post-Magnetization Coupling Hitting Bound and Finite-`n` TV Upper Bound

This module formalizes the finite-`n` ingredients of Section 5.1 (`\thlabel{upperbound}`) of
Heejune Kim, *Cutoff phenomenon of the Glauber dynamics for the Ising model on complete multipartite
graphs in the high temperature regime* (`arXiv:2102.05279`):

1. **Gibbs convexity on the $2m$-coordinate chain**: reducing `tvDistVec ((glauberMatrix ^ T) ref)
   gibbsVec` to the worst-case pairwise $2m$-coordinate TV distance across starting states `σ'`.
2. **Post-magnetization supermartingale hitting bound**: defining the block stopping indicator
   `postMagStopBool`, proving bounded/same-sign `coordDiffR` increments along
   `postMagAbsorbedMatrix`, and applying the supermartingale hitting-time tail inequality to
   `|coordDiffR|`.
3. **Combined finite-`n` TV upper bound**: pairing `magCoupleTwoPhaseMatrix` (`t₁ + t₂` steps)
   with `postMagAbsorbedKernel` (`t₄` steps) to bound pairwise $2m$-coordinate TV distances.

## Main declarations

- `tvDistVec_pow_glauberMatrix_le_sup'_twoMCoord`
- `postMagStopBool`
- `measureReal_hittingPostMagStop_gt_le`
- `tvDistVec_twoMCoord_pow_glauberMatrix_le`

## Source correspondence

In `main.tex` (`arXiv:2102.05279`), Section `\label{section5}`,
proof of Theorem `\thlabel{upperbound}` (lines 850–871 and 936–962):
- Gibbs convexity reduction: `tvDistVec_pow_glauberMatrix_le_sup'_twoMCoord`.
- Supermartingale hitting bound `\mathbb{P}(\tau_{i,c} > t_n(2\gamma), H_i, H_M)`:
  `measureReal_hittingPostMagStop_gt_le`.
- Finite-`n` combined two-phase and post-magnetization bound:
  `tvDistVec_twoMCoord_pow_glauberMatrix_le`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2102_05279

open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Two-$m$-coordinate Gibbs convexity reduction -/

section GibbsConvexity

/-- **Gibbs convexity reduction on the $2m$-coordinate chain** (`main.tex` lines 850–868):
for any `ref : Config sizes` and `T : ℕ`, the TV distance from `(glauberMatrix sizes β ^ T) ref`
to `gibbsVec sizes β` is bounded by the maximum pairwise $2m$-coordinate TV distance from `ref`
over all initial configurations `σ'`. -/
theorem tvDistVec_pow_glauberMatrix_le_sup'_twoMCoord {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) (T : ℕ) :
    tvDistVec ((glauberMatrix sizes β ^ T) ref) (gibbsVec sizes β) ≤
      Finset.univ.sup' Finset.univ_nonempty fun σ' : Config sizes ↦
        tvDistVec (pushforwardVec (configToTwoMCoord sizes ref) ((glauberMatrix sizes β ^ T) ref))
          (pushforwardVec (configToTwoMCoord sizes ref) ((glauberMatrix sizes β ^ T) σ')) := by
  let φ := configToTwoMCoord sizes ref
  let P := glauberMatrix sizes β
  let π := gibbsVec sizes β
  have hπ_prob : IsProbDist π := isProbDist_gibbsVec sizes β
  have hstat : IsStationaryMeasure (P ^ T) π := (isStationaryMeasure_glauberMatrix hn β).pow T
  have hstat_apply : ∀ τ : Config sizes, ∑ σ' : Config sizes, π σ' * (P ^ T) σ' τ = π τ :=
    fun τ ↦ congrFun ((isStationaryMeasure_iff _ _).mp hstat) τ
  have hnu_eq (u : TwoMCoord sizes) :
      twoMCoordStatVec sizes β ref u =
        ∑ σ' : Config sizes, π σ' * pushforwardVec φ ((P ^ T) σ') u := by
    rw [twoMCoordStatVec_def, pushforwardVec_apply]
    have h1 : ∑ τ ∈ Finset.univ.filter (fun τ ↦ φ τ = u), π τ =
        ∑ τ ∈ Finset.univ.filter (fun τ ↦ φ τ = u),
          ∑ σ' : Config sizes, π σ' * (P ^ T) σ' τ :=
      Finset.sum_congr rfl fun τ _ ↦ (hstat_apply τ).symm
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    rw [pushforwardVec_apply, Finset.mul_sum]
  have hdiff_eq (u : TwoMCoord sizes) :
      pushforwardVec φ ((P ^ T) ref) u - twoMCoordStatVec sizes β ref u =
        ∑ σ' : Config sizes, π σ' *
          (pushforwardVec φ ((P ^ T) ref) u - pushforwardVec φ ((P ^ T) σ') u) := by
    rw [hnu_eq u]
    calc pushforwardVec φ ((P ^ T) ref) u -
          ∑ σ' : Config sizes, π σ' * pushforwardVec φ ((P ^ T) σ') u
        = ∑ σ' : Config sizes, π σ' * pushforwardVec φ ((P ^ T) ref) u -
            ∑ σ' : Config sizes, π σ' * pushforwardVec φ ((P ^ T) σ') u := by
          rw [← Finset.sum_mul, hπ_prob.sum_eq_one, one_mul]
      _ = ∑ σ' : Config sizes, π σ' *
            (pushforwardVec φ ((P ^ T) ref) u - pushforwardVec φ ((P ^ T) σ') u) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [tvDistVec_pow_glauberMatrix_eq_twoMCoord_self sizes β ref T, tvDistVec_apply]
  have hsum_le :
      ∑ u : TwoMCoord sizes, |pushforwardVec φ ((P ^ T) ref) u - twoMCoordStatVec sizes β ref u| ≤
        ∑ σ' : Config sizes, π σ' *
          ∑ u : TwoMCoord sizes,
            |pushforwardVec φ ((P ^ T) ref) u - pushforwardVec φ ((P ^ T) σ') u| := by
    calc ∑ u : TwoMCoord sizes,
            |pushforwardVec φ ((P ^ T) ref) u - twoMCoordStatVec sizes β ref u|
        = ∑ u : TwoMCoord sizes, |∑ σ' : Config sizes, π σ' *
            (pushforwardVec φ ((P ^ T) ref) u - pushforwardVec φ ((P ^ T) σ') u)| :=
          Finset.sum_congr rfl fun u _ ↦ congrArg abs (hdiff_eq u)
      _ ≤ ∑ u : TwoMCoord sizes, ∑ σ' : Config sizes, |π σ' *
            (pushforwardVec φ ((P ^ T) ref) u - pushforwardVec φ ((P ^ T) σ') u)| :=
          Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ' : Config sizes, π σ' * ∑ u : TwoMCoord sizes,
            |pushforwardVec φ ((P ^ T) ref) u - pushforwardVec φ ((P ^ T) σ') u| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ' _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [abs_mul, abs_of_nonneg (hπ_prob.nonneg σ')]
  calc (1 / 2 : ℝ) *
        ∑ u : TwoMCoord sizes,
          |pushforwardVec φ ((P ^ T) ref) u - twoMCoordStatVec sizes β ref u|
      ≤ (1 / 2 : ℝ) * ∑ σ' : Config sizes, π σ' * ∑ u : TwoMCoord sizes,
          |pushforwardVec φ ((P ^ T) ref) u - pushforwardVec φ ((P ^ T) σ') u| :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = ∑ σ' : Config sizes, π σ' *
          tvDistVec (pushforwardVec φ ((P ^ T) ref)) (pushforwardVec φ ((P ^ T) σ')) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ' _ ↦ by rw [tvDistVec_apply]; ring
    _ ≤ ∑ σ' : Config sizes, π σ' * Finset.univ.sup' Finset.univ_nonempty
          (fun η : Config sizes ↦
            tvDistVec (pushforwardVec φ ((P ^ T) ref)) (pushforwardVec φ ((P ^ T) η))) :=
        Finset.sum_le_sum fun σ' _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun η : Config sizes ↦
            tvDistVec (pushforwardVec φ ((P ^ T) ref)) (pushforwardVec φ ((P ^ T) η)))
            (Finset.mem_univ σ'))
          (hπ_prob.nonneg σ')
    _ = Finset.univ.sup' Finset.univ_nonempty fun σ' : Config sizes ↦
          tvDistVec (pushforwardVec φ ((P ^ T) ref)) (pushforwardVec φ ((P ^ T) σ')) := by
        rw [← Finset.sum_mul, hπ_prob.sum_eq_one, one_mul]

end GibbsConvexity

/-! ### 2. Supermartingale hitting bound for `coordDiffR` on `postMagAbsorbedKernel` -/

section PostMagHitting

/-- Boolean stopping indicator for block `i`: `true` iff either `coordDiffR sizes ref p.1 p.2 i = 0`
or at least one coordinate has exited `InThetaBlock sizes ref i`. -/
noncomputable def postMagStopBool {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m)
    (p : Config sizes × Config sizes) : Bool :=
  @decide (coordDiffR sizes ref p.1 p.2 i = 0 ∨
    ¬ (InThetaBlock sizes ref i p.1 ∧ InThetaBlock sizes ref i p.2)) (Classical.propDecidable _)

theorem postMagStopBool_def {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m)
    (p : Config sizes × Config sizes) :
    postMagStopBool sizes ref i p =
      @decide (coordDiffR sizes ref p.1 p.2 i = 0 ∨
        ¬ (InThetaBlock sizes ref i p.1 ∧ InThetaBlock sizes ref i p.2))
        (Classical.propDecidable _) := by rfl

@[simp, grind =]
theorem postMagStopBool_eq_true_iff {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m)
    (p : Config sizes × Config sizes) :
    postMagStopBool sizes ref i p = true ↔
      coordDiffR sizes ref p.1 p.2 i = 0 ∨
        ¬ (InThetaBlock sizes ref i p.1 ∧ InThetaBlock sizes ref i p.2) := by
  rw [postMagStopBool_def, @decide_eq_true_eq _ (Classical.propDecidable _)]

theorem postMagStopBool_eq_false_iff {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m)
    (p : Config sizes × Config sizes) :
    postMagStopBool sizes ref i p = false ↔
      coordDiffR sizes ref p.1 p.2 i ≠ 0 ∧
        (InThetaBlock sizes ref i p.1 ∧ InThetaBlock sizes ref i p.2) := by
  rw [postMagStopBool_def, @decide_eq_false_iff_not _ (Classical.propDecidable _)]
  tauto

private lemma coordDiffR_step_of_postMagAbsorbedMatrix_ne_zero {m : ℕ} {sizes : Fin m → ℕ}
    (β : ℝ) (ref : Config sizes) {p q : Config sizes × Config sizes}
    (hmag : configToMagState sizes p.1 = configToMagState sizes p.2)
    (hq_ne : postMagAbsorbedMatrix sizes β ref p q ≠ 0) (i : Fin m) :
    |coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref p.1 p.2 i| ≤ 1 ∧
      (0 ≤ coordDiffR sizes ref p.1 p.2 i → 0 ≤ coordDiffR sizes ref q.1 q.2 i) ∧
      (coordDiffR sizes ref p.1 p.2 i ≤ 0 → coordDiffR sizes ref q.1 q.2 i ≤ 0) := by
  rcases p with ⟨σ, σ'⟩
  have hstep_bound : |coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i| ≤ 1 := by
    rw [postMagAbsorbedMatrix_def, Matrix.of_apply] at hq_ne
    simp only [hmag, ↓reduceIte] at hq_ne
    by_contra hgt; apply hq_ne
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    have hsub (w : Fin (sizes j)) (hvw : σ' ⟨j, w⟩ = σ ⟨j, v⟩) :
        sitePairStep sizes β σ σ' j v w q.1 q.2 = 0 := by
      rw [sitePairStep_def]
      have hbt (b : Bool) : ¬ (q.1 = Function.update σ ⟨j, v⟩ b ∧
          q.2 = Function.update σ' ⟨j, w⟩ b) := by
        rintro ⟨hq1, hq2⟩; apply hgt
        have hqeq : coordDiffR sizes ref q.1 q.2 i =
            coordDiffR sizes ref (Function.update σ ⟨j, v⟩ b)
              (Function.update σ' ⟨j, w⟩ b) i := by rw [hq1, hq2]
        rw [hqeq, coordDiffR_update_pair sizes ref i j v w hvw b, add_sub_cancel_left]
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]
          cases ref ⟨j, w⟩ <;> cases ref ⟨j, v⟩ <;> cases b <;> cases σ ⟨j, v⟩ <;> norm_num
        · simp [hji]
      simp [hbt true, hbt false]
    split_ifs with hRj
    · exact hsub _ (zeroDiffBlockPerm_spec sizes ref hmag hRj v).2
    · refine Finset.sum_eq_zero fun w hw ↦ ?_; rw [hsub w (Finset.mem_filter.mp hw).2, mul_zero]
  have hint0 : ∃ z : ℤ, coordDiffR sizes ref σ σ' i = z :=
    ⟨(coordU sizes ref σ' i : ℤ) - (coordU sizes ref σ i : ℤ), by simp [coordDiffR_def]⟩
  have hint1 : ∃ z : ℤ, coordDiffR sizes ref q.1 q.2 i = z :=
    ⟨(coordU sizes ref q.2 i : ℤ) - (coordU sizes ref q.1 i : ℤ), by simp [coordDiffR_def]⟩
  rcases hint0 with ⟨z₀, hz₀⟩; rcases hint1 with ⟨z₁, hz₁⟩
  refine ⟨hstep_bound, ?_⟩
  rw [hz₀, hz₁] at hstep_bound ⊢
  have hzd : |z₁ - z₀| ≤ 1 := by exact_mod_cast hstep_bound
  have hzd2 : -1 ≤ z₁ - z₀ ∧ z₁ - z₀ ≤ 1 := abs_le.mp hzd
  constructor
  · intro h0; have hz0_ge : 0 ≤ z₀ := by exact_mod_cast h0
    by_cases hz : z₀ = 0
    · have h0r : coordDiffR sizes ref σ σ' i = 0 := by rw [hz₀, hz]; simp
      by_contra hneg
      have hz1_ne : z₁ ≠ 0 := fun heq ↦ hneg (by rw [heq]; norm_num)
      exact hq_ne (postMagAbsorbedMatrix_eq_zero_of_coordDiffR_ne sizes β ref hmag i h0r
        (Or.inr (by rw [hz₁]; exact_mod_cast hz1_ne)))
    · exact_mod_cast (by omega : 0 ≤ z₁)
  · intro h0; have hz0_le : z₀ ≤ 0 := by exact_mod_cast h0
    by_cases hz : z₀ = 0
    · have h0r : coordDiffR sizes ref σ σ' i = 0 := by rw [hz₀, hz]; simp
      by_contra hpos
      have hz1_ne : z₁ ≠ 0 := fun heq ↦ hpos (by rw [heq]; norm_num)
      exact hq_ne (postMagAbsorbedMatrix_eq_zero_of_coordDiffR_ne sizes β ref hmag i h0r
        (Or.inr (by rw [hz₁]; exact_mod_cast hz1_ne)))
    · exact_mod_cast (by omega : z₁ ≤ 0)

private lemma one_le_sq_abs_coordDiffR_sub_of_ne {m : ℕ} {sizes : Fin m → ℕ}
    (β : ℝ) (ref : Config sizes) {p q : Config sizes × Config sizes}
    (hmag : configToMagState sizes p.1 = configToMagState sizes p.2)
    (hq_ne : postMagAbsorbedMatrix sizes β ref p q ≠ 0) (i : Fin m)
    (hne : coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref p.1 p.2 i) :
    1 ≤ (|coordDiffR sizes ref q.1 q.2 i| - |coordDiffR sizes ref p.1 p.2 i|) ^ 2 := by
  have hstep := coordDiffR_step_of_postMagAbsorbedMatrix_ne_zero β ref hmag hq_ne i
  have hint0 : ∃ z : ℤ, coordDiffR sizes ref p.1 p.2 i = z :=
    ⟨(coordU sizes ref p.2 i : ℤ) - (coordU sizes ref p.1 i : ℤ), by simp [coordDiffR_def]⟩
  have hint1 : ∃ z : ℤ, coordDiffR sizes ref q.1 q.2 i = z :=
    ⟨(coordU sizes ref q.2 i : ℤ) - (coordU sizes ref q.1 i : ℤ), by simp [coordDiffR_def]⟩
  rcases hint0 with ⟨z₀, hz₀⟩; rcases hint1 with ⟨z₁, hz₁⟩
  have hzne : z₁ ≠ z₀ := fun h ↦ hne (by rw [hz₀, hz₁, h])
  have hdiff_abs : |(|coordDiffR sizes ref q.1 q.2 i| - |coordDiffR sizes ref p.1 p.2 i|)| =
      |((z₁ - z₀ : ℤ) : ℝ)| := by
    rcases le_total 0 (coordDiffR sizes ref p.1 p.2 i) with hpos | hneg
    · have hq_pos := hstep.2.1 hpos
      rw [abs_of_nonneg hq_pos, abs_of_nonneg hpos, hz₀, hz₁]
      push_cast; rfl
    · have hq_neg := hstep.2.2 hneg
      rw [abs_of_nonpos hq_neg, abs_of_nonpos hneg, hz₀, hz₁,
        show -(z₁ : ℝ) - -(z₀ : ℝ) = -(((z₁ - z₀ : ℤ) : ℝ)) by push_cast; ring, abs_neg]
  have h1 : (1 : ℝ) ≤ |((z₁ - z₀ : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hzne)
  rw [← hdiff_abs] at h1
  have h2 : (1 : ℝ) ^ 2 ≤
      |(|coordDiffR sizes ref q.1 q.2 i| - |coordDiffR sizes ref p.1 p.2 i|)| ^ 2 :=
    pow_le_pow_left₀ zero_le_one h1 2
  rw [one_pow, sq_abs] at h2
  exact h2

private lemma condExp_abs_coordDiffR_sq_diff_eq {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes)
    (q₀ : Config sizes × Config sizes) (i : Fin m) (t : ℕ) :
    (markovChainLaw (Measure.dirac q₀) (postMagAbsorbedKernel hn β ref))[fun ω' ↦
        (abs (coordDiffR sizes ref (ω' (t + 1)).1 (ω' (t + 1)).2 i) -
          abs (coordDiffR sizes ref (ω' t).1 (ω' t).2 i)) ^ 2 | Filtration.piLE t] =ᵐ[
      markovChainLaw (Measure.dirac q₀) (postMagAbsorbedKernel hn β ref)]
    fun ω ↦ vecExpect (fun q ↦ postMagAbsorbedMatrix sizes β ref (ω t) q) (fun q ↦
      (|coordDiffR sizes ref q.1 q.2 i| - |coordDiffR sizes ref (ω t).1 (ω t).2 i|) ^ 2) := by
  have hW_bdd (s : ℕ) (ω : ℕ → Config sizes × Config sizes) :
      |coordDiffR sizes ref (ω s).1 (ω s).2 i| ≤ (sizes i : ℝ) := by
    rw [coordDiffR_def, abs_le]
    have h1 : (coordU sizes ref (ω s).1 i : ℝ) ≤ (sizes i : ℝ) := by
      exact_mod_cast coordU_le_sizes sizes ref (ω s).1 i
    have h2 : (coordU sizes ref (ω s).2 i : ℝ) ≤ (sizes i : ℝ) := by
      exact_mod_cast coordU_le_sizes sizes ref (ω s).2 i
    exact ⟨by linarith, by linarith⟩
  let f : (ℕ → Config sizes × Config sizes) → ℝ := fun y ↦
    (|coordDiffR sizes ref (y 1).1 (y 1).2 i| - |coordDiffR sizes ref (y 0).1 (y 0).2 i|) ^ 2
  have hf_meas : Measurable f :=
    (((measurable_of_finite (f := fun p : Config sizes × Config sizes ↦
        |coordDiffR sizes ref p.1 p.2 i|)).comp (measurable_pi_apply 1)).sub
      ((measurable_of_finite (f := fun p : Config sizes × Config sizes ↦
        |coordDiffR sizes ref p.1 p.2 i|)).comp (measurable_pi_apply 0))).pow_const 2
  have hf_bdd : ∀ y, ‖f y‖ ≤ (2 * (sizes i : ℝ)) ^ 2 := fun y ↦ by
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    have h1 := hW_bdd 1 y
    have h0 := hW_bdd 0 y
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [abs_nonneg (coordDiffR sizes ref (y 1).1 (y 1).2 i)],
        by linarith [abs_nonneg (coordDiffR sizes ref (y 0).1 (y 0).2 i)]⟩) 2
  have hshift_int : Integrable f
      (markovChainLaw (((postMagAbsorbedKernel hn β ref ^ t :
          Kernel (Config sizes × Config sizes) (Config sizes × Config sizes)) ∘ₘ
        Measure.dirac q₀)) (postMagAbsorbedKernel hn β ref)) :=
    Integrable.of_bound hf_meas.stronglyMeasurable.aestronglyMeasurable _ (ae_of_all _ hf_bdd)
  have hce := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac q₀)
    (postMagAbsorbedKernel hn β ref) t hshift_int
  have hfun : (fun x : ℕ → Config sizes × Config sizes ↦
      f ((shift (Config sizes × Config sizes))^[t] x)) =
      fun ω' ↦ (|coordDiffR sizes ref (ω' (t + 1)).1 (ω' (t + 1)).2 i| -
        |coordDiffR sizes ref (ω' t).1 (ω' t).2 i|) ^ 2 := by
    ext x; simp [f, add_comm]
  rw [hfun] at hce
  refine hce.trans (ae_of_all _ fun ω ↦ ?_)
  let νω := markovChainLaw (Measure.dirac (ω t)) (postMagAbsorbedKernel hn β ref)
  have h0_ae : f =ᵐ[νω] fun y ↦
      (|coordDiffR sizes ref (y 1).1 (y 1).2 i| -
        |coordDiffR sizes ref (ω t).1 (ω t).2 i|) ^ 2 := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (postMagAbsorbedKernel hn β ref) (ω t)]
      with y hy
    simp [f, hy]
  have hmap : νω.map (fun y ↦ y 1) = postMagAbsorbedKernel hn β ref (ω t) := by
    rw [Measure.markovChainLaw_map_eval, pow_one, Measure.comp_eq_comp_const_apply]
    exact (Measure.dirac_bind (Kernel.measurable _) (ω t) : _)
  have hint_q : Integrable (fun q : Config sizes × Config sizes ↦
      (|coordDiffR sizes ref q.1 q.2 i| - |coordDiffR sizes ref (ω t).1 (ω t).2 i|) ^ 2)
      (postMagAbsorbedKernel hn β ref (ω t)) :=
    Integrable.of_bound (Measurable.stronglyMeasurable
      (measurable_of_finite _)).aestronglyMeasurable ((2 * (sizes i : ℝ)) ^ 2)
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
        have hq1 : |coordDiffR sizes ref q.1 q.2 i| ≤ (sizes i : ℝ) := by
          rw [coordDiffR_def, abs_le]
          have hu1 : (coordU sizes ref q.1 i : ℝ) ≤ (sizes i : ℝ) := by
            exact_mod_cast coordU_le_sizes sizes ref q.1 i
          have hu2 : (coordU sizes ref q.2 i : ℝ) ≤ (sizes i : ℝ) := by
            exact_mod_cast coordU_le_sizes sizes ref q.2 i
          exact ⟨by linarith, by linarith⟩
        have hq0 := hW_bdd t ω
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [abs_nonneg (coordDiffR sizes ref q.1 q.2 i)],
            by linarith [abs_nonneg (coordDiffR sizes ref (ω t).1 (ω t).2 i)]⟩) 2)
  dsimp only
  rw [integral_congr_ae h0_ae]
  have hstep := integral_map (measurable_pi_apply 1).aemeasurable
    (Measurable.stronglyMeasurable (measurable_of_finite fun q : Config sizes × Config sizes ↦
      (|coordDiffR sizes ref q.1 q.2 i| -
        |coordDiffR sizes ref (ω t).1 (ω t).2 i|) ^ 2)).aestronglyMeasurable
    (μ := νω)
  rw [hmap, integral_fintype hint_q] at hstep
  rw [← hstep, vecExpect_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [smul_eq_mul, Measure.real_def, postMagAbsorbedKernel_apply_singleton,
    ENNReal.toReal_ofReal ((isStochasticMatrix_postMagAbsorbedMatrix hn β ref).nonneg _ _)]

private lemma vecExpect_postMagAbsorbedMatrix_sq_diff_ge {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) {ref : Config sizes}
    (href : IsGoodConfig sizes ref) {p : Config sizes × Config sizes}
    (hmag : configToMagState sizes p.1 = configToMagState sizes p.2)
    {i : Fin m} (hfalse : postMagStopBool sizes ref i p = false) :
    partProp sizes i / 352 ≤
      vecExpect (fun q ↦ postMagAbsorbedMatrix sizes β ref p q) (fun q ↦
        (|coordDiffR sizes ref q.1 q.2 i| - |coordDiffR sizes ref p.1 p.2 i|) ^ 2) := by
  obtain ⟨hR_ne, hθ1, hθ2⟩ := (postMagStopBool_eq_false_iff sizes ref i p).mp hfalse
  rcases p with ⟨σ, σ'⟩
  dsimp only at hmag hR_ne hθ1 hθ2 ⊢
  have hnonlazy := partProp_div_le_sum_postMagAbsorbedMatrix_coordDiffR_ne
    hn β href hmag hθ1 hθ2 hR_ne
  rw [vecExpect_apply]
  have hpt : ∀ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
        coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
      postMagAbsorbedMatrix sizes β ref (σ, σ') q ≤
        postMagAbsorbedMatrix sizes β ref (σ, σ') q *
          (|coordDiffR sizes ref q.1 q.2 i| - |coordDiffR sizes ref σ σ' i|) ^ 2 := by
    intro q hq
    by_cases hq0 : postMagAbsorbedMatrix sizes β ref (σ, σ') q = 0
    · simp [hq0]
    · have h1_sq := one_le_sq_abs_coordDiffR_sub_of_ne β ref hmag hq0 i
        (Finset.mem_filter.mp hq).2
      exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left h1_sq
        ((isStochasticMatrix_postMagAbsorbedMatrix hn β ref).nonneg (σ, σ') q))
  have hsub_sum :
      ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
          coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
        postMagAbsorbedMatrix sizes β ref (σ, σ') q ≤
      ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
          coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
        postMagAbsorbedMatrix sizes β ref (σ, σ') q *
          (|coordDiffR sizes ref q.1 q.2 i| - |coordDiffR sizes ref σ σ' i|) ^ 2 :=
    Finset.sum_le_sum hpt
  have hall_sum :
      ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
          coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
        postMagAbsorbedMatrix sizes β ref (σ, σ') q *
          (|coordDiffR sizes ref q.1 q.2 i| - |coordDiffR sizes ref σ σ' i|) ^ 2 ≤
      ∑ q : Config sizes × Config sizes,
        postMagAbsorbedMatrix sizes β ref (σ, σ') q *
          (|coordDiffR sizes ref q.1 q.2 i| - |coordDiffR sizes ref σ σ' i|) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ ↦
      mul_nonneg ((isStochasticMatrix_postMagAbsorbedMatrix hn β ref).nonneg _ q) (sq_nonneg _)
  exact hnonlazy.trans (hsub_sum.trans hall_sum)

private lemma postMagStopBool_eq_false_of_lt_hittingAfter {m : ℕ} (sizes : Fin m → ℕ)
    (ref : Config sizes) (i : Fin m) {t : ℕ} {ω : ℕ → Config sizes × Config sizes}
    (hlt : (t : WithTop ℕ) <
      hittingAfter (fun s ω ↦ postMagStopBool sizes ref i (ω s)) {true} 0 ω) :
    postMagStopBool sizes ref i (ω t) = false := by
  have h := notMem_of_lt_hittingAfter hlt (Nat.zero_le t)
  exact Bool.eq_false_iff.mpr fun ht ↦ h (ht ▸ Set.mem_singleton true)

private lemma condExp_abs_coordDiffR_sq_diff_ge {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (hpos : ∀ j, 0 < sizes j) (β : ℝ) {ref : Config sizes}
    (href : IsGoodConfig sizes ref) {q₀ : Config sizes × Config sizes}
    (hmag : configToMagState sizes q₀.1 = configToMagState sizes q₀.2) (i : Fin m)
    (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac q₀) (postMagAbsorbedKernel hn β ref)),
      (t : WithTop ℕ) <
          hittingAfter (fun s ω ↦ postMagStopBool sizes ref i (ω s)) {true} 0 ω →
      Real.sqrt (partProp sizes i / 352) ^ 2 ≤
        (markovChainLaw (Measure.dirac q₀) (postMagAbsorbedKernel hn β ref))[fun ω' ↦
          (abs (coordDiffR sizes ref (ω' (t + 1)).1 (ω' (t + 1)).2 i) -
            abs (coordDiffR sizes ref (ω' t).1 (ω' t).2 i)) ^ 2 | Filtration.piLE t] ω := by
  have hpi_pos : 0 < partProp sizes i := partProp_pos (hpos i)
  have hmag_ae : ∀ᵐ ω ∂(markovChainLaw (Measure.dirac q₀) (postMagAbsorbedKernel hn β ref)),
      configToMagState sizes (ω t).1 = configToMagState sizes (ω t).2 :=
    markovChainLaw_ae_eq_of_absorbing (postMagAbsorbedKernel hn β ref)
      {p | configToMagState sizes p.1 = configToMagState sizes p.2}
      (fun p hp q hq ↦ by
        rw [postMagAbsorbedKernel_apply_singleton,
          postMagAbsorbedMatrix_eq_zero_of_mag_ne sizes β ref hp hq, ENNReal.ofReal_zero])
      _ (by rw [Measure.dirac_apply]; simp [hmag]) t
  filter_upwards [condExp_abs_coordDiffR_sq_diff_eq hn β ref q₀ i t, hmag_ae] with ω hω hmt hlt
  rw [hω, Real.sq_sqrt (by positivity)]
  exact vecExpect_postMagAbsorbedMatrix_sq_diff_ge hn β href hmt
    (postMagStopBool_eq_false_of_lt_hittingAfter sizes ref i hlt)


/-- **Post-magnetization supermartingale hitting-time tail bound**: started from any configuration
pair `q₀` with equal block magnetizations, the first time `τ_i` that either `coordDiffR` vanishes
or a coordinate exits `InThetaBlock` satisfies
`ℙ_{q₀}(t₄ < τ_i) ≤ 4 * |coordDiffR q₀| / (√(p_i / 352) * √t₄)`
whenever `1408 / (3 * p_i) < t₄`. -/
theorem measureReal_hittingPostMagStop_gt_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ j, 0 < sizes j) (β : ℝ) {ref : Config sizes}
    (href : IsGoodConfig sizes ref) {q₀ : Config sizes × Config sizes}
    (hmag : configToMagState sizes q₀.1 = configToMagState sizes q₀.2)
    (i : Fin m) {t₄ : ℕ} (ht₄ : 1408 / (3 * partProp sizes i) < (t₄ : ℝ)) :
    (markovChainLaw (Measure.dirac q₀)
        (postMagAbsorbedKernel (totalVertices_pos hm hpos) β ref)).real
        {ω | (t₄ : WithTop ℕ) <
          hittingAfter (fun t ω ↦ postMagStopBool sizes ref i (ω t)) {true} 0 ω} ≤
      4 * |coordDiffR sizes ref q₀.1 q₀.2 i| /
        (Real.sqrt (partProp sizes i / 352) * Real.sqrt (t₄ : ℝ)) := by
  have hn := totalVertices_pos hm hpos
  let κ := postMagAbsorbedKernel hn β ref
  let μ := markovChainLaw (Measure.dirac q₀) κ
  let W : ℕ → (ℕ → Config sizes × Config sizes) → ℝ :=
    fun t ω ↦ |coordDiffR sizes ref (ω t).1 (ω t).2 i|
  let τ : (ℕ → Config sizes × Config sizes) → WithTop ℕ :=
    hittingAfter (fun t ω ↦ postMagStopBool sizes ref i (ω t)) {true} 0
  have hW : Supermartingale W Filtration.piLE μ := by
    have hW0 := supermartingale_abs_coordDiffR_postMagAbsorbedKernel hn β ref hmag i
    simpa only [Prod.mk.eta] using hW0
  have hW0 : ∀ t, 0 ≤ᵐ[μ] W t := fun t ↦ ae_of_all _ fun ω ↦ abs_nonneg _
  have hW_meas (t : ℕ) : Measurable (W t) :=
    (measurable_of_finite fun p : Config sizes × Config sizes ↦
      |coordDiffR sizes ref p.1 p.2 i|).comp (measurable_pi_apply t)
  have hW_bdd (t : ℕ) (ω : ℕ → Config sizes × Config sizes) : ‖W t ω‖ ≤ (sizes i : ℝ) := by
    rw [Real.norm_eq_abs, abs_abs, coordDiffR_def, abs_le]
    have h1 : (coordU sizes ref (ω t).1 i : ℝ) ≤ (sizes i : ℝ) := by
      exact_mod_cast coordU_le_sizes sizes ref (ω t).1 i
    have h2 : (coordU sizes ref (ω t).2 i : ℝ) ≤ (sizes i : ℝ) := by
      exact_mod_cast coordU_le_sizes sizes ref (ω t).2 i
    exact ⟨by linarith, by linarith⟩
  have hWL2 : ∀ t, MemLp (W t) 2 μ := fun t ↦
    MemLp.of_bound (hW_meas t).stronglyMeasurable.aestronglyMeasurable (sizes i : ℝ)
      (ae_of_all _ (hW_bdd t))
  have hτ : IsStoppingTime Filtration.piLE τ := by
    have had : Adapted Filtration.piLE (fun t (ω : ℕ → Config sizes × Config sizes) ↦
        postMagStopBool sizes ref i (ω t)) := fun t ↦
      (measurable_of_finite (f := postMagStopBool sizes ref i)).comp
        (Filtration.adapted_piLE (X := fun _ : ℕ ↦ Config sizes × Config sizes) t)
    exact had.isStoppingTime_hittingAfter (measurableSet_singleton true)
  have hk : 0 ≤ |coordDiffR sizes ref q₀.1 q₀.2 i| := abs_nonneg _
  have hpi_pos : 0 < partProp sizes i := partProp_pos (hpos i)
  have hσ : 0 < Real.sqrt (partProp sizes i / 352) := Real.sqrt_pos.mpr (by positivity)
  have hinit : W 0 =ᵐ[μ] fun _ ↦ |coordDiffR sizes ref q₀.1 q₀.2 i| := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ q₀] with ω hω
    simp [W, hω]
  have hmag_ae : ∀ t : ℕ,
      ∀ᵐ ω ∂μ, configToMagState sizes (ω t).1 = configToMagState sizes (ω t).2 :=
    fun t ↦ markovChainLaw_ae_eq_of_absorbing κ
      {p | configToMagState sizes p.1 = configToMagState sizes p.2}
      (fun p hp q hq ↦ by
        rw [postMagAbsorbedKernel_apply_singleton,
          postMagAbsorbedMatrix_eq_zero_of_mag_ne sizes β ref hp hq, ENNReal.ofReal_zero])
      _ (by rw [Measure.dirac_apply]; simp [hmag]) t
  have hinc : ∀ t, ∀ᵐ ω ∂μ, W (t + 1) ω - W t ω ≤ 1 := fun t ↦ by
    filter_upwards [ae_postMagAbsorbedMatrix_ne_zero hn β ref (Measure.dirac q₀) t, hmag_ae t]
      with ω hne hmt
    have hstep := (coordDiffR_step_of_postMagAbsorbedMatrix_ne_zero β ref hmt hne i).1
    dsimp only [W]
    exact (abs_sub_abs_le_abs_sub _ _).trans hstep
  have hvar : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : WithTop ℕ) < τ ω →
      Real.sqrt (partProp sizes i / 352) ^ 2 ≤
        μ[fun ω' ↦ (W (t + 1) ω' - W t ω') ^ 2 | Filtration.piLE t] ω :=
    fun t ↦ condExp_abs_coordDiffR_sq_diff_ge hn hpos β href hmag i t
  have hu : 4 * (1 : ℝ) ^ 2 / (3 * Real.sqrt (partProp sizes i / 352) ^ 2) < (t₄ : ℝ) := by
    have heq : 4 * (1 : ℝ) ^ 2 / (3 * (partProp sizes i / 352)) =
        1408 / (3 * partProp sizes i) := by
      field_simp [hpi_pos.ne']
      norm_num
    rw [Real.sq_sqrt (by positivity), heq]
    exact ht₄
  simpa only [Nat.floor_natCast] using
    hW.measureReal_stoppingTime_gt_le_of_condExp_sq_diff
      hW0 hWL2 hτ hk hσ hinit hinc hvar hu

end PostMagHitting

/-! ### 3. Combined finite-`n` post-magnetization TV bound -/

section CombinedFiniteNBound

private lemma configToTwoMCoord_eq_of_postMag_events {m : ℕ} {sizes : Fin m → ℕ}
    (β : ℝ) (ref : Config sizes) {t₄ : ℕ} {ω : ℕ → Config sizes × Config sizes}
    (hstep : ∀ t : ℕ, postMagAbsorbedMatrix sizes β ref (ω t) (ω (t + 1)) ≠ 0)
    (hmag0 : configToMagState sizes (ω 0).1 = configToMagState sizes (ω 0).2)
    (hθ : ∀ i : Fin m, ∀ t ≤ t₄,
      InThetaBlock sizes ref i (ω t).1 ∧ InThetaBlock sizes ref i (ω t).2)
    (hhit : ∀ i : Fin m,
      hittingAfter (fun t ω ↦ postMagStopBool sizes ref i (ω t)) {true} 0 ω ≤ (t₄ : WithTop ℕ)) :
    configToTwoMCoord sizes ref (ω t₄).1 = configToTwoMCoord sizes ref (ω t₄).2 := by
  have hmag_all : ∀ t : ℕ, configToMagState sizes (ω t).1 = configToMagState sizes (ω t).2 := by
    intro t
    induction t with
    | zero => exact hmag0
    | succ t ih =>
      by_contra hne
      exact hstep t (postMagAbsorbedMatrix_eq_zero_of_mag_ne sizes β ref ih hne)
  rw [configToTwoMCoord_eq_iff]
  intro i
  rw [← coordDiffR_eq_zero_iff sizes ref (hmag_all t₄) i]
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top (hhit i))
  have hs_le : s ≤ t₄ := WithTop.coe_le_coe.mp (hs.symm ▸ hhit i)
  have hmem := hittingAfter_mem_set_of_ne_top
    (u := fun t ω ↦ postMagStopBool sizes ref i (ω t)) (s := {true}) (n := 0) (ω := ω)
    (by rw [← hs]; exact WithTop.coe_ne_top)
  have huntop : (hittingAfter (fun t ω ↦ postMagStopBool sizes ref i (ω t))
      {true} 0 ω).untopA = s := by rw [← hs]; rfl
  rw [huntop, Set.mem_singleton_iff, postMagStopBool_eq_true_iff] at hmem
  have hR_s : coordDiffR sizes ref (ω s).1 (ω s).2 i = 0 := by
    rcases hmem with hR | hnot
    · exact hR
    · exact (hnot (hθ i s hs_le)).elim
  have hR_ge : ∀ k : ℕ, coordDiffR sizes ref (ω (s + k)).1 (ω (s + k)).2 i = 0 := by
    intro k
    induction k with
    | zero => simpa using hR_s
    | succ k ih =>
      by_contra hne
      exact hstep (s + k) (postMagAbsorbedMatrix_eq_zero_of_coordDiffR_ne sizes β ref
        (hmag_all (s + k)) i ih (Or.inr hne))
  simpa [Nat.add_sub_of_le hs_le] using hR_ge (t₄ - s)

private lemma sum_magCoupleTwoPhaseMatrix_abs_coordDiffR_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ j, 0 < sizes j) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (ref σ' : Config sizes) {t₁ t₂ : ℕ}
    (ht12 : cutoffTime (partProp sizes) β (totalVertices sizes) ≤ (t₁ + t₂ : ℝ)) (i : Fin m) :
    ∑ q : Config sizes × Config sizes,
        magCoupleTwoPhaseMatrix sizes β t₁ t₂ (ref, σ') q * |coordDiffR sizes ref q.1 q.2 i| ≤
      2 * Real.sqrt (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
          (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
        Real.sqrt (totalVertices sizes : ℝ) := by
  have hn := totalVertices_pos hm hpos
  let ξ := magCoupleTwoPhaseMatrix sizes β t₁ t₂ (ref, σ')
  have hP := isStochasticMatrix_magCoupleTwoPhaseMatrix hn β t₁ t₂
  have htri (q : Config sizes × Config sizes) :
      |coordDiffR sizes ref q.1 q.2 i| ≤
        |halfSubMag sizes i (posRefSet sizes ref i) q.1| +
          |halfSubMag sizes i (posRefSet sizes ref i) q.2| := by
    rw [← halfSubMag_posRefSet_sub_eq_coordDiffR sizes ref q.1 q.2 i]
    calc |halfSubMag sizes i (posRefSet sizes ref i) q.2 -
            halfSubMag sizes i (posRefSet sizes ref i) q.1|
        ≤ |halfSubMag sizes i (posRefSet sizes ref i) q.2| +
            |halfSubMag sizes i (posRefSet sizes ref i) q.1| := abs_sub _ _
      _ = _ := add_comm _ _
  have hsum1 : ∑ q : Config sizes × Config sizes,
        ξ q * |halfSubMag sizes i (posRefSet sizes ref i) q.1| ≤
      Real.sqrt (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
          (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
        Real.sqrt (totalVertices sizes : ℝ) := by
    calc ∑ q : Config sizes × Config sizes,
            ξ q * |halfSubMag sizes i (posRefSet sizes ref i) q.1|
        = ∑ τ : Config sizes, ∑ τ' : Config sizes,
            ξ (τ, τ') * |halfSubMag sizes i (posRefSet sizes ref i) τ| := Fintype.sum_prod_type _
      _ = ∑ τ : Config sizes, (∑ τ' : Config sizes, ξ (τ, τ')) *
            |halfSubMag sizes i (posRefSet sizes ref i) τ| :=
          Finset.sum_congr rfl fun τ _ ↦ (Finset.sum_mul ..).symm
      _ = vecExpect ((glauberMatrix sizes β ^ (t₁ + t₂)) ref)
            (fun τ ↦ |halfSubMag sizes i (posRefSet sizes ref i) τ|) := by
          rw [vecExpect_apply]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [sum_magCoupleTwoPhaseMatrix_snd_eq_pow_glauberMatrix hn β t₁ t₂ ref σ' τ]
      _ ≤ _ := vecExpect_pow_glauberMatrix_abs_halfSubMag_le hm hpos hβ hυ i
          (posRefSet sizes ref i) ref (by simpa only [Nat.cast_add] using ht12)
  have hsum2 : ∑ q : Config sizes × Config sizes,
        ξ q * |halfSubMag sizes i (posRefSet sizes ref i) q.2| ≤
      Real.sqrt (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
          (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
        Real.sqrt (totalVertices sizes : ℝ) := by
    calc ∑ q : Config sizes × Config sizes,
            ξ q * |halfSubMag sizes i (posRefSet sizes ref i) q.2|
        = ∑ τ : Config sizes, ∑ τ' : Config sizes,
            ξ (τ, τ') * |halfSubMag sizes i (posRefSet sizes ref i) τ'| := Fintype.sum_prod_type _
      _ = ∑ τ' : Config sizes, ∑ τ : Config sizes,
            ξ (τ, τ') * |halfSubMag sizes i (posRefSet sizes ref i) τ'| := Finset.sum_comm
      _ = ∑ τ' : Config sizes, (∑ τ : Config sizes, ξ (τ, τ')) *
            |halfSubMag sizes i (posRefSet sizes ref i) τ'| :=
          Finset.sum_congr rfl fun τ' _ ↦ (Finset.sum_mul ..).symm
      _ = vecExpect ((glauberMatrix sizes β ^ (t₁ + t₂)) σ')
            (fun τ' ↦ |halfSubMag sizes i (posRefSet sizes ref i) τ'|) := by
          rw [vecExpect_apply]
          refine Finset.sum_congr rfl fun τ' _ ↦ ?_
          rw [sum_magCoupleTwoPhaseMatrix_fst_eq_pow_glauberMatrix hn β t₁ t₂ ref σ' τ']
      _ ≤ _ := vecExpect_pow_glauberMatrix_abs_halfSubMag_le hm hpos hβ hυ i
          (posRefSet sizes ref i) σ' (by simpa only [Nat.cast_add] using ht12)
  calc ∑ q : Config sizes × Config sizes, ξ q * |coordDiffR sizes ref q.1 q.2 i|
      ≤ ∑ q : Config sizes × Config sizes, ξ q *
          (|halfSubMag sizes i (posRefSet sizes ref i) q.1| +
            |halfSubMag sizes i (posRefSet sizes ref i) q.2|) :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (htri q) (hP.nonneg (ref, σ') q)
    _ = ∑ q : Config sizes × Config sizes,
            ξ q * |halfSubMag sizes i (posRefSet sizes ref i) q.1| +
          ∑ q : Config sizes × Config sizes,
            ξ q * |halfSubMag sizes i (posRefSet sizes ref i) q.2| := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := by linarith

/-- **Finite-`n` combined two-phase and post-magnetization $2m$-coordinate TV bound**
(`main.tex` lines 943–962): coupling `magCoupleTwoPhaseMatrix` (`t₁ + t₂` steps) with
`postMagAbsorbedKernel` (`t₄` steps) bounds `tvDistVec` between the $2m$-coordinate laws at time
`t₁ + t₂ + t₄` started from `ref ∈ goodConfigs` and arbitrary `σ'`. -/
theorem tvDistVec_twoMCoord_pow_glauberMatrix_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (h32 : ∀ j : Fin m, 32 ≤ sizes j) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) {ref : Config sizes} (href : IsGoodConfig sizes ref)
    (σ' : Config sizes) {t₁ t₂ t₄ : ℕ}
    (ht12 : cutoffTime (partProp sizes) β (totalVertices sizes) ≤ (t₁ + t₂ : ℝ))
    (ht4_exit : ∀ i : Fin m, 2 * (sizes i / 32) ≤ t₄)
    (ht4_hit : ∀ i : Fin m, 1408 / (3 * partProp sizes i) < (t₄ : ℝ)) :
    tvDistVec
        (pushforwardVec (configToTwoMCoord sizes ref)
          ((glauberMatrix sizes β ^ (t₁ + t₂ + t₄)) ref))
        (pushforwardVec (configToTwoMCoord sizes ref)
          ((glauberMatrix sizes β ^ (t₁ + t₂ + t₄)) σ')) ≤
      (∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
          configToMagState sizes q.1 ≠ configToMagState sizes q.2),
        magCoupleTwoPhaseMatrix sizes β t₁ t₂ (ref, σ') q) +
      (∑ i : Fin m,
        131072 * ((t₄ : ℝ) + 1) *
          (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
            (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
          (totalVertices sizes : ℝ) / (sizes i : ℝ) ^ 3) +
      (∑ i : Fin m,
        8 * Real.sqrt (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
            (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
          Real.sqrt (totalVertices sizes : ℝ) /
          (Real.sqrt (partProp sizes i / 352) * Real.sqrt (t₄ : ℝ))) := by
  classical
  have hpos : ∀ j, 0 < sizes j := fun j ↦ lt_of_lt_of_le (by norm_num) (h32 j)
  have hn := totalVertices_pos hm hpos
  let ξ := magCoupleTwoPhaseMatrix sizes β t₁ t₂ (ref, σ')
  have hPξ := isStochasticMatrix_magCoupleTwoPhaseMatrix hn β t₁ t₂
  have hξ : IsProbDist ξ := ⟨hPξ.nonneg (ref, σ'), hPξ.row_sum (ref, σ')⟩
  have hξ_fst : ∀ τ, ∑ τ', ξ (τ, τ') = (glauberMatrix sizes β ^ (t₁ + t₂)) ref τ :=
    fun τ ↦ sum_magCoupleTwoPhaseMatrix_snd_eq_pow_glauberMatrix hn β t₁ t₂ ref σ' τ
  have hξ_snd : ∀ τ', ∑ τ, ξ (τ, τ') = (glauberMatrix sizes β ^ (t₁ + t₂)) σ' τ' :=
    fun τ' ↦ sum_magCoupleTwoPhaseMatrix_fst_eq_pow_glauberMatrix hn β t₁ t₂ ref σ' τ'
  let μ_post := markovChainLaw hξ.toPMF.toMeasure (postMagAbsorbedKernel hn β ref)
  let X : (ℕ → Config sizes × Config sizes) → TwoMCoord sizes :=
    fun ω ↦ configToTwoMCoord sizes ref (ω t₄).1
  let Y : (ℕ → Config sizes × Config sizes) → TwoMCoord sizes :=
    fun ω ↦ configToTwoMCoord sizes ref (ω t₄).2
  have hX_meas : Measurable X := by
    dsimp only [X]
    exact (measurable_of_finite (configToTwoMCoord sizes ref)).comp
      (measurable_fst.comp (measurable_pi_apply t₄))
  have hY_meas : Measurable Y := by
    dsimp only [Y]
    exact (measurable_of_finite (configToTwoMCoord sizes ref)).comp
      (measurable_snd.comp (measurable_pi_apply t₄))
  have hX_law (u : TwoMCoord sizes) :
      pushforwardVec (configToTwoMCoord sizes ref)
          ((glauberMatrix sizes β ^ (t₁ + t₂ + t₄)) ref) u =
        μ_post.real (X ⁻¹' {u}) := by
    let F_u := Finset.univ.filter fun η : Config sizes ↦ configToTwoMCoord sizes ref η = u
    have hpre : X ⁻¹' {u} = ⋃ η ∈ F_u, (fun ω : ℕ → Config sizes × Config sizes ↦ (ω t₄).1) ⁻¹'
        {η} := by
      ext ω; simp [X, F_u]
    have hdisj : Set.PairwiseDisjoint (F_u : Set (Config sizes))
        (fun η ↦ (fun ω : ℕ → Config sizes × Config sizes ↦ (ω t₄).1) ⁻¹' {η}) :=
      fun η₁ _ η₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hmeas : ∀ η ∈ F_u, MeasurableSet
        ((fun ω : ℕ → Config sizes × Config sizes ↦ (ω t₄).1) ⁻¹' {η}) := fun _ _ ↦
      (measurable_fst.comp (measurable_pi_apply t₄)) (measurableSet_singleton _)
    rw [hpre, MeasureTheory.measureReal_biUnion_finset hdisj hmeas, pushforwardVec_apply]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    have hev := markovChainLaw_postMagAbsorbedKernel_eval_fst_real hn β ref hξ hξ_fst t₄ η
    rw [Measure.real_def, Measure.map_apply ((measurable_pi_apply t₄).fst)
      (measurableSet_singleton η), ← Measure.real_def] at hev
    exact hev.symm
  have hY_law (u : TwoMCoord sizes) :
      pushforwardVec (configToTwoMCoord sizes ref)
          ((glauberMatrix sizes β ^ (t₁ + t₂ + t₄)) σ') u =
        μ_post.real (Y ⁻¹' {u}) := by
    let F_u := Finset.univ.filter fun η : Config sizes ↦ configToTwoMCoord sizes ref η = u
    have hpre : Y ⁻¹' {u} = ⋃ η ∈ F_u, (fun ω : ℕ → Config sizes × Config sizes ↦ (ω t₄).2) ⁻¹'
        {η} := by
      ext ω; simp [Y, F_u]
    have hdisj : Set.PairwiseDisjoint (F_u : Set (Config sizes))
        (fun η ↦ (fun ω : ℕ → Config sizes × Config sizes ↦ (ω t₄).2) ⁻¹' {η}) :=
      fun η₁ _ η₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hmeas : ∀ η ∈ F_u, MeasurableSet
        ((fun ω : ℕ → Config sizes × Config sizes ↦ (ω t₄).2) ⁻¹' {η}) := fun _ _ ↦
      (measurable_snd.comp (measurable_pi_apply t₄)) (measurableSet_singleton _)
    rw [hpre, MeasureTheory.measureReal_biUnion_finset hdisj hmeas, pushforwardVec_apply]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    have hev := markovChainLaw_postMagAbsorbedKernel_eval_snd_real hn β ref hξ hξ_snd t₄ η
    rw [Measure.real_def, Measure.map_apply ((measurable_pi_apply t₄).snd)
      (measurableSet_singleton η), ← Measure.real_def] at hev
    exact hev.symm
  have htv := tvDistVec_le_measureReal_ne hX_meas hY_meas hX_law hY_law
  let E_mag : Set (ℕ → Config sizes × Config sizes) :=
    {ω | configToMagState sizes (ω 0).1 ≠ configToMagState sizes (ω 0).2}
  let E_exit : Fin m → Set (ℕ → Config sizes × Config sizes) := fun i ↦
    {ω | ∃ t ≤ t₄, ¬ (InThetaBlock sizes ref i (ω t).1 ∧ InThetaBlock sizes ref i (ω t).2)}
  let E_hit : Fin m → Set (ℕ → Config sizes × Config sizes) := fun i ↦
    {ω | (t₄ : WithTop ℕ) <
      hittingAfter (fun t ω ↦ postMagStopBool sizes ref i (ω t)) {true} 0 ω}
  have hae_step : ∀ᵐ ω ∂μ_post, ∀ t : ℕ,
      postMagAbsorbedMatrix sizes β ref (ω t) (ω (t + 1)) ≠ 0 :=
    ae_all_iff.mpr fun t ↦ ae_postMagAbsorbedMatrix_ne_zero hn β ref hξ.toPMF.toMeasure t
  have hsub_ae : {ω | X ω ≠ Y ω} ≤ᵐ[μ_post]
      (E_mag ∪ ((⋃ i : Fin m, E_exit i) ∪ (⋃ i : Fin m, E_hit i ∩ E_magᶜ))) := by
    filter_upwards [hae_step] with ω hstep hne
    by_cases hm0 : ω ∈ E_mag
    · exact Or.inl hm0
    · right
      by_cases hex : ∃ i : Fin m, ω ∈ E_exit i
      · exact Or.inl (Set.mem_iUnion.mpr hex)
      · right
        have hmag0 : configToMagState sizes (ω 0).1 = configToMagState sizes (ω 0).2 := by
          simpa [E_mag] using hm0
        have hθ : ∀ i : Fin m, ∀ t ≤ t₄,
            InThetaBlock sizes ref i (ω t).1 ∧ InThetaBlock sizes ref i (ω t).2 := by
          intro i t ht
          by_contra hnot
          exact hex ⟨i, t, ht, hnot⟩
        by_contra hnot_hit
        have hhit : ∀ i : Fin m,
            hittingAfter (fun t ω ↦ postMagStopBool sizes ref i (ω t)) {true} 0 ω ≤
              (t₄ : WithTop ℕ) := by
          intro i
          by_contra hgt
          exact hnot_hit (Set.mem_iUnion.mpr ⟨i, not_le.mp hgt, hm0⟩)
        exact hne (configToTwoMCoord_eq_of_postMag_events β ref hstep hmag0 hθ hhit)
  have hprob_split : μ_post.real {ω | X ω ≠ Y ω} ≤
      μ_post.real E_mag + (∑ i : Fin m, μ_post.real (E_exit i)) +
        (∑ i : Fin m, μ_post.real (E_hit i ∩ E_magᶜ)) := by
    calc μ_post.real {ω | X ω ≠ Y ω}
        ≤ μ_post.real (E_mag ∪ ((⋃ i : Fin m, E_exit i) ∪
            (⋃ i : Fin m, E_hit i ∩ E_magᶜ))) := by
          rw [Measure.real_def, Measure.real_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
      _ ≤ μ_post.real E_mag + (μ_post.real (⋃ i : Fin m, E_exit i) +
            μ_post.real (⋃ i : Fin m, E_hit i ∩ E_magᶜ)) :=
          (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
      _ ≤ μ_post.real E_mag + ((∑ i : Fin m, μ_post.real (E_exit i)) +
            (∑ i : Fin m, μ_post.real (E_hit i ∩ E_magᶜ))) :=
          add_le_add le_rfl (add_le_add (measureReal_iUnion_fintype_le _)
            (measureReal_iUnion_fintype_le _))
      _ = _ := by ring
  have hmag_eq : μ_post.real E_mag =
      ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
          configToMagState sizes q.1 ≠ configToMagState sizes q.2), ξ q := by
    let F_mag : Finset (Config sizes × Config sizes) := Finset.univ.filter fun q ↦
      configToMagState sizes q.1 ≠ configToMagState sizes q.2
    have hpre : E_mag = ⋃ q ∈ F_mag,
        (fun ω : ℕ → Config sizes × Config sizes ↦ ω 0) ⁻¹' {q} := by
      ext ω; simp [E_mag, F_mag]
    have hdisj : Set.PairwiseDisjoint (F_mag : Set (Config sizes × Config sizes))
        (fun q ↦ (fun ω : ℕ → Config sizes × Config sizes ↦ ω 0) ⁻¹' {q}) :=
      fun q₁ _ q₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hmeas : ∀ q ∈ F_mag, MeasurableSet
        ((fun ω : ℕ → Config sizes × Config sizes ↦ ω 0) ⁻¹' {q}) := fun _ _ ↦
      (measurable_pi_apply 0) (measurableSet_singleton _)
    rw [hpre, MeasureTheory.measureReal_biUnion_finset hdisj hmeas]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Measure.real_def, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton q),
      markovChainLaw_map_eval_zero, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q),
      hξ.toPMF_apply, ENNReal.toReal_ofReal (hξ.nonneg q)]
  have hexit_le (i : Fin m) : μ_post.real (E_exit i) ≤
      131072 * ((t₄ : ℝ) + 1) *
        (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
          (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
        (totalVertices sizes : ℝ) / (sizes i : ℝ) ^ 3 :=
    prob_exit_inThetaBlock_le hm hpos hβ hυ href (by simpa only [Nat.cast_add] using ht12)
      hξ hξ_fst hξ_snd i (h32 i) (ht4_exit i)
  have hhit_le (i : Fin m) : μ_post.real (E_hit i ∩ E_magᶜ) ≤
      8 * Real.sqrt (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
          (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
        Real.sqrt (totalVertices sizes : ℝ) /
        (Real.sqrt (partProp sizes i / 352) * Real.sqrt (t₄ : ℝ)) := by
    have hτ : IsStoppingTime Filtration.piLE
        (hittingAfter (fun t ω ↦ postMagStopBool sizes ref i (ω t)) {true} 0) := by
      have had : Adapted Filtration.piLE (fun t (ω : ℕ → Config sizes × Config sizes) ↦
          postMagStopBool sizes ref i (ω t)) := fun t ↦
        (measurable_of_finite (f := postMagStopBool sizes ref i)).comp
          (Filtration.adapted_piLE (X := fun _ : ℕ ↦ Config sizes × Config sizes) t)
      exact had.isStoppingTime_hittingAfter (measurableSet_singleton true)
    have hEhit_meas : MeasurableSet (E_hit i) := by
      have hset : E_hit i = {ω | hittingAfter (fun t ω ↦ postMagStopBool sizes ref i (ω t))
          {true} 0 ω ≤ (t₄ : WithTop ℕ)}ᶜ := by
        ext ω; simp [E_hit]
      rw [hset]
      exact (Filtration.le _ t₄ _ (hτ.measurableSet_le t₄)).compl
    have hEmag_meas : MeasurableSet E_magᶜ := by
      have hset : E_magᶜ = (fun ω : ℕ → Config sizes × Config sizes ↦ ω 0) ⁻¹'
          {q | configToMagState sizes q.1 = configToMagState sizes q.2} := by
        ext ω; simp [E_mag]
      rw [hset]
      exact (measurable_pi_apply 0) .of_discrete
    rw [show μ_post.real (E_hit i ∩ E_magᶜ) =
        ∑ q : Config sizes × Config sizes, ξ q *
          (markovChainLaw (Measure.dirac q) (postMagAbsorbedKernel hn β ref)).real
            (E_hit i ∩ E_magᶜ) from
      markovChainLaw_real_eq_sum_of_isProbDist (postMagAbsorbedKernel hn β ref) hξ
        (hEhit_meas.inter hEmag_meas)]
    have hpt (q : Config sizes × Config sizes) :
        (markovChainLaw (Measure.dirac q) (postMagAbsorbedKernel hn β ref)).real
            (E_hit i ∩ E_magᶜ) ≤
          4 * |coordDiffR sizes ref q.1 q.2 i| /
            (Real.sqrt (partProp sizes i / 352) * Real.sqrt (t₄ : ℝ)) := by
      by_cases hmq : configToMagState sizes q.1 = configToMagState sizes q.2
      · exact (measureReal_mono Set.inter_subset_left).trans
          (measureReal_hittingPostMagStop_gt_le hm hpos β href hmq i (ht4_hit i))
      · have hzero : (markovChainLaw (Measure.dirac q)
            (postMagAbsorbedKernel hn β ref)).real (E_hit i ∩ E_magᶜ) = 0 := by
          rw [Measure.real_def]
          have h0 : markovChainLaw (Measure.dirac q)
              (postMagAbsorbedKernel hn β ref) (E_hit i ∩ E_magᶜ) = 0 := by
            rw [← nonpos_iff_eq_zero]
            refine (measure_mono Set.inter_subset_right).trans ?_
            have hae := markovChainLaw_dirac_ae_apply_zero (postMagAbsorbedKernel hn β ref) q
            have hp : ∀ᵐ ω ∂(markovChainLaw (Measure.dirac q) (postMagAbsorbedKernel hn β ref)),
                ω ∈ E_mag :=
              hae.mono fun ω hω ↦ by simp [E_mag, hω, hmq]
            exact (show (markovChainLaw (Measure.dirac q)
              (postMagAbsorbedKernel hn β ref)) E_magᶜ = 0 from ae_iff.mp hp).le
          rw [h0, ENNReal.toReal_zero]
        rw [hzero]
        have hpi_pos : 0 < partProp sizes i := partProp_pos (hpos i)
        positivity
    calc ∑ q : Config sizes × Config sizes, ξ q *
          (markovChainLaw (Measure.dirac q) (postMagAbsorbedKernel hn β ref)).real
            (E_hit i ∩ E_magᶜ)
        ≤ ∑ q : Config sizes × Config sizes, ξ q *
            (4 * |coordDiffR sizes ref q.1 q.2 i| /
              (Real.sqrt (partProp sizes i / 352) * Real.sqrt (t₄ : ℝ))) :=
          Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hpt q) (hξ.nonneg q)
      _ = (4 / (Real.sqrt (partProp sizes i / 352) * Real.sqrt (t₄ : ℝ))) *
            ∑ q : Config sizes × Config sizes, ξ q * |coordDiffR sizes ref q.1 q.2 i| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
      _ ≤ (4 / (Real.sqrt (partProp sizes i / 352) * Real.sqrt (t₄ : ℝ))) *
            (2 * Real.sqrt (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
                (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
              Real.sqrt (totalVertices sizes : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (sum_magCoupleTwoPhaseMatrix_abs_coordDiffR_le hm hpos hβ hυ ref σ' ht12 i)
            (by positivity)
      _ = _ := by ring
  refine htv.trans (hprob_split.trans ?_)
  rw [hmag_eq]
  exact add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hexit_le i))
    (Finset.sum_le_sum fun i _ ↦ hhit_le i)

end CombinedFiniteNBound

end Papers.arxiv_2102_05279
