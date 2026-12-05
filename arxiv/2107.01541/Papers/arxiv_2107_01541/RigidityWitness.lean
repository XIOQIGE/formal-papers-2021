module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kunze, "A second look at the Kurth
   solution in galactic dynamics", arXiv:2107.01541, https://arxiv.org/abs/2107.01541 (Kinetic
   and Related Models, DOI: 10.3934/krm.2021028). Original paper copyright (c) 2021 Markus Kunze,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2107_01541.RigidityTheorem

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Non-Vacuity Witness for the Kurth Rigidity Theorem

Instantiates `Papers.«arxiv-2107.01541».kurth_rigidity_theorem` and
`Papers.«arxiv-2107.01541».kurth_rigidity_profile_on_Icc` directly on the genuine time-periodic
Kurth Vlasov-Poisson solution `Papers.«arxiv-2107.01541».kurthFamily (1 / 2)` from Markus Kunze,
*A second look at the Kurth solution in galactic dynamics* (`arXiv:2107.01541`), verifying that all
theorem hypotheses are jointly satisfiable on a non-degenerate time-dependent solution and
recovering `α = 1`, `uQ(r) = r^2 / 2 - 3 / 2` on `[0, 1]`, `φ = kurthScale (1 / 2)`, and the
explicit transformations `kurthR (1 / 2)` and `kurthP (1 / 2)`.

## Main declarations

* `Papers.«arxiv-2107.01541».kurth_rigidity_witness`: non-vacuity check directly applying
  `Papers.«arxiv-2107.01541».kurth_rigidity_theorem` and
  `Papers.«arxiv-2107.01541».kurth_rigidity_profile_on_Icc` to the periodic Kurth family
  `kurthFamily (1 / 2)`.

## Source correspondence

* `main.tex`:
  * Section 1, Kurth periodic family `(\ref{kurthf})`--`(\ref{B_kurth})` and Theorem
    `\ref{mainthm}` (lines 168--269, 287--316).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2107_01541

open Filter MeasureTheory Metric Set
open scoped Real Topology

section KurthRigidityWitness

private lemma mem_activePlanarSupport_kurth_iff (w : ℝ × ℝ) :
    w ∈ activePlanarSupport kurthReducedDist kurthPotentialProfile ↔
      0 < w.1 ∧ w.1 < 1 ∧ w.2 ^ 2 < 1 - w.1 ^ 2 := by
  rcases w with ⟨R', P'⟩
  constructor
  · rintro ⟨hR', β, hβ, hQpos⟩
    rw [kurthReducedDist_pos_iff] at hQpos
    obtain ⟨hpos, hβ1⟩ := hQpos
    have hR1 : R' < 1 := by
      by_contra hge; push Not at hge
      have huQ_eq : kurthPotentialProfile R' = -(R'⁻¹) := by
        rcases eq_or_lt_of_le hge with rfl | hgt
        · simp
        · exact kurthPotentialProfile_of_one_lt hgt
      rw [huQ_eq] at hpos
      have hmul : 0 < R' ^ 2 *
          (-2 * (1 + (P' ^ 2 / 2 + -(R'⁻¹) + β / (2 * R' ^ 2))) + β) :=
        mul_pos (sq_pos_of_pos hR') hpos
      have hid : R' ^ 2 * (-2 * (1 + (P' ^ 2 / 2 + -(R'⁻¹) + β / (2 * R' ^ 2))) + β) =
          -(R' - 1) ^ 2 - (1 - β) * (R' ^ 2 - 1) - R' ^ 2 * P' ^ 2 := by
        field_simp [hR'.ne']; ring
      rw [hid] at hmul
      have hsq1 : 0 ≤ (R' - 1) ^ 2 := sq_nonneg _
      have hterm2 : 0 ≤ (1 - β) * (R' ^ 2 - 1) :=
        mul_nonneg (sub_nonneg.mpr hβ1.le) (by nlinarith)
      have hterm3 : 0 ≤ R' ^ 2 * P' ^ 2 := mul_nonneg (sq_nonneg R') (sq_nonneg P')
      linarith
    refine ⟨hR', hR1, ?_⟩
    rw [kurthPotentialProfile_of_le_one hR1.le] at hpos
    have hmul : 0 < R' ^ 2 *
        (-2 * (1 + (P' ^ 2 / 2 + (R' ^ 2 / 2 - 3 / 2) + β / (2 * R' ^ 2))) + β) :=
      mul_pos (sq_pos_of_pos hR') hpos
    have hid : R' ^ 2 *
        (-2 * (1 + (P' ^ 2 / 2 + (R' ^ 2 / 2 - 3 / 2) + β / (2 * R' ^ 2))) + β) =
        R' ^ 2 * (1 - R' ^ 2 - P' ^ 2) - β * (1 - R' ^ 2) := by
      field_simp [hR'.ne']; ring
    rw [hid] at hmul
    have hbc : 0 < β * (1 - R' ^ 2) := mul_pos hβ (by nlinarith)
    have hprod : 0 < R' ^ 2 * (1 - R' ^ 2 - P' ^ 2) := by linarith
    have hdiff : 0 < 1 - R' ^ 2 - P' ^ 2 :=
      (mul_pos_iff_of_pos_left (sq_pos_of_pos hR')).mp hprod
    linarith
  · rintro ⟨hR', hR1, hP2⟩
    let A : ℝ := 1 - R' ^ 2 - P' ^ 2
    let c : ℝ := (1 - R' ^ 2) / R' ^ 2
    have hA : 0 < A := by dsimp [A]; linarith
    have hc : 0 < c := div_pos (by nlinarith) (sq_pos_of_pos hR')
    let β : ℝ := min (1 / 2) (A / (2 * c))
    have hβ : 0 < β := lt_min (by norm_num) (div_pos hA (mul_pos two_pos hc))
    have hβ1 : β < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨hR', β, hβ, (kurthReducedDist_pos_iff _ _).mpr ⟨?_, hβ1⟩⟩
    rw [kurthPotentialProfile_of_le_one hR1.le]
    have hbc : β * c ≤ A / 2 := by
      calc β * c ≤ (A / (2 * c)) * c := mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le
        _ = A / 2 := by field_simp [hc.ne']
    have heq : -2 * (1 + (P' ^ 2 / 2 + (R' ^ 2 / 2 - 3 / 2) + β / (2 * R' ^ 2))) + β =
        A - β * c := by
      dsimp only [A, c]; field_simp [hR'.ne']; ring
    rw [heq]
    linarith

private lemma measurable_kurthReducedDist : Measurable (Function.uncurry kurthReducedDist) := by
  let cond : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < -2 * (1 + q.1) + q.2 ∧ q.2 < 1}
  have hopen : IsOpen cond := by
    have hc1 : Continuous fun q : ℝ × ℝ ↦ -2 * (1 + q.1) + q.2 := by fun_prop
    exact (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_snd continuous_const)
  have hfun : Function.uncurry kurthReducedDist = cond.indicator (fun q : ℝ × ℝ ↦
      (3 / (4 * π ^ 3)) * (-2 * (1 + q.1) + q.2) ^ (-(1 / 2 : ℝ))) := by
    ext ⟨e, β⟩
    dsimp only [Function.uncurry]
    rw [kurthReducedDist_def]
    simp only [Set.indicator_apply, cond, Set.mem_ofPred_eq]
  rw [hfun]
  have hpow_meas : Measurable fun q : ℝ × ℝ ↦
      (3 / (4 * π ^ 3)) * (-2 * (1 + q.1) + q.2) ^ (-(1 / 2 : ℝ)) :=
    measurable_const.mul
      (((measurable_const.mul (measurable_const.add measurable_fst)).add
        measurable_snd).pow_const _)
  exact hpow_meas.indicator hopen.measurableSet

private lemma isOpen_kurthReducedDist_pos :
    IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ 0 < kurthReducedDist q.1 q.2} := by
  have heq : {q : ℝ × ℝ | 0 < q.2 ∧ 0 < kurthReducedDist q.1 q.2} =
      {q : ℝ × ℝ | 0 < q.2 ∧ 0 < -2 * (1 + q.1) + q.2 ∧ q.2 < 1} := by
    ext ⟨e, β⟩
    simp only [Set.mem_ofPred_eq, kurthReducedDist_pos_iff]
  rw [heq]
  have hc1 : Continuous fun q : ℝ × ℝ ↦ -2 * (1 + q.1) + q.2 := by fun_prop
  exact (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_snd continuous_const))

private lemma reg_kurthReducedDist (q : ℝ × ℝ) (_ : 0 < q.2)
    (hQpos : 0 < kurthReducedDist q.1 q.2) :
    DifferentiableAt ℝ (Function.uncurry kurthReducedDist) q ∧
      deriv (fun e ↦ kurthReducedDist e q.2) q.1 ≠ 0 := by
  rcases q with ⟨e, β⟩
  obtain ⟨h1, h2⟩ := (kurthReducedDist_pos_iff e β).mp hQpos
  refine ⟨?_, deriv_kurthReducedDist_ne_zero h1 h2⟩
  have hopen : IsOpen {p : ℝ × ℝ | 0 < -2 * (1 + p.1) + p.2 ∧ p.2 < 1} := by
    have hc1 : Continuous fun p : ℝ × ℝ ↦ -2 * (1 + p.1) + p.2 := by fun_prop
    exact (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_snd continuous_const)
  have hev : Function.uncurry kurthReducedDist =ᶠ[𝓝 (e, β)]
      fun p : ℝ × ℝ ↦ (3 / (4 * π ^ 3)) * (-2 * (1 + p.1) + p.2) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with p hp
    dsimp only [Function.uncurry]; rw [kurthReducedDist_def, ite_eq_left hp]
  refine (DifferentiableAt.const_mul ?_ _).congr_of_eventuallyEq hev
  have hlin : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ -2 * (1 + p.1) + p.2) (e, β) :=
    ((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_fst)).add
      differentiableAt_snd
  exact (Real.differentiableAt_rpow_const_of_ne (-(1 / 2 : ℝ)) h1.ne').comp (e, β) hlin

private lemma activePlanarSupport_kurth_slices (R' : ℝ) (hR' : R' ∈ Set.Ioo (0 : ℝ) 1) :
    ({P' : ℝ | (R', P') ∈ activePlanarSupport kurthReducedDist kurthPotentialProfile}).Nonempty ∧
      IsPreconnected
        {P' : ℝ | (R', P') ∈ activePlanarSupport kurthReducedDist kurthPotentialProfile} := by
  have h1R : 0 < 1 - R' ^ 2 := by nlinarith [hR'.1, hR'.2]
  refine ⟨⟨0, (mem_activePlanarSupport_kurth_iff (R', 0)).mpr
      ⟨hR'.1, hR'.2, by simpa using h1R⟩⟩, ?_⟩
  let B : ℝ := √(1 - R' ^ 2)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hB_sq : B ^ 2 = 1 - R' ^ 2 := Real.sq_sqrt h1R.le
  have heq : {P' : ℝ | (R', P') ∈ activePlanarSupport kurthReducedDist kurthPotentialProfile} =
      Set.Ioo (-B) B := by
    ext P'
    simp only [Set.mem_ofPred_eq, mem_activePlanarSupport_kurth_iff, hR'.1, hR'.2, true_and,
      Set.mem_Ioo]
    constructor
    · intro hlt
      have habs : |P'| < |B| := sq_lt_sq.mp (by linarith [hB_sq])
      rw [abs_of_nonneg hB_nn] at habs
      exact abs_lt.mp habs
    · intro ⟨h1, h2⟩
      have habs : |P'| < B := abs_lt.mpr ⟨h1, h2⟩
      nlinarith [abs_nonneg P', sq_abs P', hB_sq]
  rw [heq]
  exact isPreconnected_Ioo

private lemma contDiff_deriv_kurthScale (ε : ℝ) : ContDiff ℝ ⊤ (deriv (kurthScale ε)) := by
  have heq : deriv (kurthScale ε) = fun t ↦ fderiv ℝ (kurthScale ε) t (1 : ℝ) :=
    funext fun t ↦ by simp
  rw [heq]
  exact ((contDiff_kurthScale ε).fderiv_right (m := ⊤) le_rfl).clm_apply contDiff_const

private lemma contDiff_kurthR_kurthP (ε : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (kurthR ε q.1 q.2.1 q.2.2, kurthP ε q.1 q.2.1 q.2.2)) := by
  have hφ_cd : ContDiff ℝ ⊤ (kurthScale ε) := contDiff_kurthScale ε
  have hφ'_cd : ContDiff ℝ ⊤ (deriv (kurthScale ε)) := contDiff_deriv_kurthScale ε
  have hR_cd : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ kurthR ε q.1 q.2.1 q.2.2) := by
    have hReq : (fun q : ℝ × ℝ × ℝ ↦ kurthR ε q.1 q.2.1 q.2.2) =
        fun q : ℝ × ℝ × ℝ ↦ q.2.1 / kurthScale ε q.1 := funext fun q ↦ kurthR_def _ _ _ _
    rw [hReq]
    exact (contDiff_fst.comp contDiff_snd).div (hφ_cd.comp contDiff_fst)
      (fun q ↦ (kurthScale_pos ε q.1).ne')
  have hP_cd : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ kurthP ε q.1 q.2.1 q.2.2) := by
    have hPeq : (fun q : ℝ × ℝ × ℝ ↦ kurthP ε q.1 q.2.1 q.2.2) =
        fun q : ℝ × ℝ × ℝ ↦ kurthScale ε q.1 * q.2.2 - deriv (kurthScale ε) q.1 * q.2.1 :=
      funext fun q ↦ kurthP_def _ _ _ _
    rw [hPeq]
    exact ((hφ_cd.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd)).sub
      ((hφ'_cd.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd))
  exact (hR_cd.prodMk hP_cd).of_le le_top

private lemma bijOn_kurthR_kurthP (ε t : ℝ) :
    Set.BijOn (fun q : ℝ × ℝ ↦ (kurthR ε t q.1 q.2, kurthP ε t q.1 q.2))
      (Set.Ioi 0 ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hφ : 0 < kurthScale ε t := kurthScale_pos ε t
  let invZ : ℝ × ℝ → ℝ × ℝ := fun w ↦
    (kurthScale ε t * w.1,
      (kurthScale ε t)⁻¹ * (w.2 + deriv (kurthScale ε) t * (kurthScale ε t * w.1)))
  refine Set.BijOn.mk ?_ ?_ ?_
  · intro ⟨r, p_r⟩ ⟨(hr : 0 < r), _⟩
    exact ⟨div_pos hr hφ, Set.mem_univ _⟩
  · intro ⟨r₁, p₁⟩ _ ⟨r₂, p₂⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    simp only [kurthR_def, kurthP_def] at h1 h2
    have hr : r₁ = r₂ := (div_left_inj₀ hφ.ne').mp h1
    subst hr
    have hp : p₁ = p₂ := mul_left_cancel₀ hφ.ne' (by linarith)
    exact Prod.ext rfl hp
  · rintro ⟨R', P'⟩ ⟨(hR' : 0 < R'), _⟩
    refine ⟨invZ (R', P'), ⟨mul_pos hφ hR', Set.mem_univ _⟩, ?_⟩
    ext
    · simp only [invZ, kurthR_def]
      exact mul_div_cancel_left₀ _ hφ.ne'
    · simp only [invZ, kurthP_def]
      field_simp [hφ.ne']
      ring

private lemma contDiff_kurthHam (ε : ℝ) :
    ContDiff ℝ 2 (Function.uncurry fun t (q : ℝ × ℝ) ↦ kurthHam ε t q.1 q.2) := by
  have hφ_cd : ContDiff ℝ ⊤ (kurthScale ε) := contDiff_kurthScale ε
  have hφ'_cd : ContDiff ℝ ⊤ (deriv (kurthScale ε)) := contDiff_deriv_kurthScale ε
  have hφ''_cd : ContDiff ℝ ⊤ (deriv (deriv (kurthScale ε))) := by
    have heq : deriv (deriv (kurthScale ε)) = fun t ↦ fderiv ℝ (deriv (kurthScale ε)) t (1 : ℝ) :=
      funext fun t ↦ by simp
    rw [heq]
    exact (hφ'_cd.fderiv_right (m := ⊤) le_rfl).clm_apply contDiff_const
  have hfun : (Function.uncurry fun t (q : ℝ × ℝ) ↦ kurthHam ε t q.1 q.2) = fun q : ℝ × ℝ × ℝ ↦
      -(deriv (kurthScale ε) q.1 / kurthScale ε q.1) * q.2.1 * q.2.2 -
        (deriv (kurthScale ε) q.1 ^ 2 -
          kurthScale ε q.1 * deriv (deriv (kurthScale ε)) q.1) * q.2.1 ^ 2 / 2 :=
    funext fun ⟨t, r, p_r⟩ ↦ kurthHam_def ε t r p_r
  rw [hfun]
  have hdiv : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ deriv (kurthScale ε) q.1 / kurthScale ε q.1) :=
    (hφ'_cd.comp contDiff_fst).div (hφ_cd.comp contDiff_fst)
      (fun q ↦ (kurthScale_pos ε q.1).ne')
  refine ContDiff.of_le ?_ le_top
  exact ((hdiv.neg.mul (contDiff_fst.comp contDiff_snd)).mul
    (contDiff_snd.comp contDiff_snd)).sub
    (((((hφ'_cd.comp contDiff_fst).pow 2).sub
      ((hφ_cd.comp contDiff_fst).mul (hφ''_cd.comp contDiff_fst))).mul
      ((contDiff_fst.comp contDiff_snd).pow 2)).div_const 2)

private lemma kurthScale_nonstatic_half : ∃ t₀ : ℝ, (kurthScale (1 / 2) t₀)⁻¹ ≠ 1 := by
  by_contra hconst; push Not at hconst
  have hφ1 : ∀ t : ℝ, kurthScale (1 / 2) t = 1 := fun t ↦ inv_eq_one.mp (hconst t)
  have hd0 : deriv (kurthScale (1 / 2)) 0 = 0 := by
    rw [show kurthScale (1 / 2) = fun _ ↦ (1 : ℝ) from funext hφ1, deriv_const]
  have hd_half : deriv (kurthScale (1 / 2)) 0 = 1 / 2 :=
    deriv_kurthScale_zero (by norm_num : |(1 / 2 : ℝ)| < 1)
  linarith

/-- **Non-vacuity witness for the Kurth rigidity theorem**: directly instantiating
`Papers.«arxiv-2107.01541».kurth_rigidity_theorem` and
`Papers.«arxiv-2107.01541».kurth_rigidity_profile_on_Icc` on the genuine
time-periodic Kurth Vlasov-Poisson solution `kurthFamily (1 / 2)` recovers `α = 1`,
`kurthPotentialProfile r = r^2 / 2 - 3 / 2` on `[0, 1]`, `φ = kurthScale (1 / 2)`,
`IsKurthScaleODE 1 (kurthScale (1 / 2))`, and the explicit expressions for `kurthR (1 / 2)` and
`kurthP (1 / 2)`. -/
theorem kurth_rigidity_witness :
    ∃ (α : ℝ) (φ : ℝ → ℝ),
      α = 1 ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, deriv kurthPotentialProfile r = α * r) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, kurthPotentialProfile r = α * r ^ 2 / 2 - 3 / 2) ∧
      (∀ t r p_r : ℝ, 0 < r →
        (kurthR (1 / 2) t r p_r, kurthP (1 / 2) t r p_r) ∈
          activePlanarSupport kurthReducedDist kurthPotentialProfile →
        partialSnd (fun q : ℝ × ℝ ↦ kurthR (1 / 2) t q.1 q.2) (r, p_r) = 0 ∧
          kurthR (1 / 2) t r p_r = r / φ t ∧
          kurthP (1 / 2) t r p_r = φ t * p_r - deriv φ t * r) ∧
      IsKurthScaleODE α φ ∧
      φ = kurthScale (1 / 2) := by
  let ε : ℝ := 1 / 2
  let Q : Vec3 → Vec3 → ℝ := kurthDist
  let UQ : Vec3 → ℝ := kurthPotential
  let Qtilde : ℝ → ℝ → ℝ := kurthReducedDist
  let uQ : ℝ → ℝ := kurthPotentialProfile
  let f : ℝ → Vec3 → Vec3 → ℝ := kurthFamily ε
  let Uf : ℝ → Vec3 → ℝ := kurthFamilyPotential ε
  let uF : ℝ → ℝ → ℝ := fun t r ↦
    (kurthScale ε t)⁻¹ * kurthPotentialProfile ((kurthScale ε t)⁻¹ * r)
  let R : ℝ → ℝ → ℝ → ℝ := kurthR ε
  let P : ℝ → ℝ → ℝ → ℝ := kurthP ε
  let H : ℝ → ℝ × ℝ → ℝ := fun t q ↦ kurthHam ε t q.1 q.2
  let σ : ℝ → ℝ := fun t ↦ (kurthScale ε t)⁻¹
  let ΩVlasov_Q : Set (ℝ × Vec3 × Vec3) := {q : ℝ × Vec3 × Vec3 | kurthRegularPhase q.2.1 q.2.2}
  let ΩVlasov_f : Set (ℝ × Vec3 × Vec3) := {q : ℝ × Vec3 × Vec3 |
    kurthRegularPhase (kurthShear ε q.1 q.2.1 q.2.2).1 (kurthShear ε q.1 q.2.1 q.2.2).2}
  let SQ_rad : Finset ℝ := {1}
  let Sf : ℝ → Finset ℝ := fun t ↦ {kurthScale ε t}
  have hQ_vp : IsGravitationalVlasovPoissonOn (fun _ ↦ Q) (fun _ ↦ UQ) ΩVlasov_Q
      {q : ℝ × Vec3 | ‖q.2‖ ∉ insert (0 : ℝ) (SQ_rad : Set ℝ)} := by
    have h0 := kurthDist_isGravitationalVlasovPoissonOn
    rw [isGravitationalVlasovPoissonOn_iff] at h0 ⊢
    refine ⟨h0.1, fun t x hx ↦ h0.2.1 t x (fun h1 ↦ hx (by simp [SQ_rad, h1])),
      h0.2.2.1, h0.2.2.2⟩
  have hQ_ansatz : ∀ x : Vec3, x ≠ 0 → ∀ v : Vec3, Q x v = jeansPhaseFunc Qtilde uQ x v :=
    fun x _ v ↦ kurthDist_eq_kurthReducedDist x v
  have hUQ : ∀ x : Vec3, UQ x = uQ ‖x‖ := kurthPotential_def
  have huQ_c2_zero : DifferentiableAt ℝ (deriv uQ) 0 := by
    have hev : deriv uQ =ᶠ[𝓝 0] id := by
      filter_upwards [Iio_mem_nhds zero_lt_one] with r hr
      rw [(hasDerivAt_kurthPotentialProfile r).deriv, ite_eq_left hr.le, id]
    exact (differentiableAt_id).congr_of_eventuallyEq hev
  have hQtilde_nn : ∀ e β : ℝ, 0 ≤ β → 0 ≤ Qtilde e β := fun e β _ ↦ kurthReducedDist_nonneg e β
  have hS_sub : activePlanarSupport Qtilde uQ ⊆ Set.Ioo 0 1 ×ˢ Set.univ := fun w hw ↦ by
    obtain ⟨h1, h2, _⟩ := (mem_activePlanarSupport_kurth_iff w).mp hw
    exact ⟨⟨h1, h2⟩, Set.mem_univ _⟩
  have hS_origin : Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆
      activePlanarSupport Qtilde uQ := by
    rintro ⟨R', P'⟩ ⟨⟨hR0, hRhalf⟩, ⟨hP1, hP2⟩⟩
    rw [mem_activePlanarSupport_kurth_iff]
    exact ⟨hR0, hRhalf.trans (by norm_num), by nlinarith [sq_nonneg R', sq_nonneg P']⟩
  have hf_vp : IsGravitationalVlasovPoissonOn f Uf ΩVlasov_f
      {q : ℝ × Vec3 | ‖q.2‖ ∉ insert (0 : ℝ) (Sf q.1 : Set ℝ)} := by
    have h0 := kurthFamily_isGravitationalVlasovPoissonOn ε
    rw [isGravitationalVlasovPoissonOn_iff] at h0 ⊢
    refine ⟨h0.1, fun t x hx ↦ h0.2.1 t x (fun h1 ↦ hx (by simp [Sf, h1])), h0.2.2.1, h0.2.2.2⟩
  have hf_ansatz : ∀ t : ℝ, ∀ x : Vec3, x ≠ 0 → ∀ v : Vec3,
      f t x v = ansatzPhaseFunc Qtilde uQ R P t x v := fun t x hx v ↦ by
    rw [ansatzPhaseFunc_def, ansatzRadial_def]
    refine (kurthFamily_eq_kurthReducedDist_sphericalVars ε t hx v).trans ?_
    dsimp only [Qtilde, uQ, R, P]
    rw [kurthEffPotential_def, kurthB_apply, add_assoc]
  have hf_supp_vlasov : ∀ t : ℝ, ∀ x v : Vec3, x ≠ 0 → 0 < f t x v → (t, x, v) ∈ ΩVlasov_f := by
    intro t x v _ hfpos
    dsimp only [ΩVlasov_f, f] at hfpos ⊢
    rw [kurthFamily_def, kurthDist_pos_iff] at hfpos
    exact Or.inl hfpos
  have hUf : ∀ t : ℝ, ∀ x : Vec3, Uf t x = uF t ‖x‖ := fun t x ↦ by
    dsimp only [Uf, uF]
    rw [kurthFamilyPotential_def, kurthPotential_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (kurthScale_pos ε t).le)]
  have hODE : ∀ r p_r s : ℝ, HasDerivAt (fun τ ↦ (R τ r p_r, P τ r p_r))
      (partialSnd (H s) (R s r p_r, P s r p_r), -partialFst (H s) (R s r p_r, P s r p_r)) s := by
    intro r p_r s
    obtain ⟨h1, h2⟩ := kurthR_kurthP_solve_ham ε s r p_r
    have hp1 : partialSnd (H s) (R s r p_r, P s r p_r) =
        deriv (fun p ↦ kurthHam ε s (kurthR ε s r p_r) p) (kurthP ε s r p_r) := rfl
    have hp2 : partialFst (H s) (R s r p_r, P s r p_r) =
        deriv (fun r' ↦ kurthHam ε s r' (kurthP ε s r p_r)) (kurthR ε s r p_r) := rfl
    rw [hp1, hp2]
    exact h1.prodMk h2
  have hR_dr_pos : ∀ t r p_r : ℝ, 0 < r →
      0 < partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) := by
    intro t r p_r _
    have hd : HasDerivAt (fun x : ℝ ↦ x / kurthScale ε t) (kurthScale ε t)⁻¹ r := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id r).div_const (kurthScale ε t)
    rw [partialFst_def, show (fun x : ℝ ↦ R t x p_r) = fun x ↦ x / kurthScale ε t from rfl,
      hd.deriv]
    exact inv_pos.mpr (kurthScale_pos ε t)
  have hR_lim : ∀ t p_r : ℝ, Tendsto (fun δ ↦ R t δ p_r / δ) (𝓝[>] 0) (𝓝 (σ t)) := by
    intro t p_r
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    dsimp only [R, kurthR_def, σ]
    field_simp [hδ.ne']
  have hdet0 : ∀ r p_r : ℝ, jacobianDet2 R P 0 r p_r = 1 := by
    intro r p_r
    have hdet := det_fderiv_kurthR_kurthP_zero ε (r, p_r)
    have hR_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ kurthR ε 0 q.1 q.2) (r, p_r) := by
      simp only [kurthR_def]; fun_prop
    have hP_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ kurthP ε 0 q.1 q.2) (r, p_r) := by
      simp only [kurthP_def]; fun_prop
    rwa [det_fderiv_prodMk_eq_jacobianDet2 hR_d hP_d] at hdet
  obtain ⟨α, φ, hα_eq, _, hderiv_lin_cl, hRP, hφ_ode⟩ :=
    kurth_rigidity_theorem isPreconnected_Ioo Set.Ioo_subset_Ioi_self
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      hQ_vp hQ_ansatz hUQ contDiff_one_kurthPotential huQ_c2_zero deriv_kurthPotentialProfile_zero
      hQtilde_nn measurable_kurthReducedDist isOpen_kurthReducedDist_pos reg_kurthReducedDist
      hS_sub activePlanarSupport_kurth_slices hS_origin hf_vp hf_ansatz hf_supp_vlasov hUf
      (contDiff_one_kurthFamilyPotential ε) (contDiff_kurthR_kurthP ε) (bijOn_kurthR_kurthP ε)
      (contDiff_kurthHam ε) hODE hR_dr_pos hR_lim hdet0 kurthScale_nonstatic_half
  have hderiv_lin : ∀ r ∈ Set.Icc (0 : ℝ) 1, deriv kurthPotentialProfile r = α * r := by
    rwa [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at hderiv_lin_cl
  obtain ⟨α', φ', hα'_eq, hRsnd', hprof', hRP', hφ'_ode⟩ :=
    kurth_rigidity_profile_on_Icc one_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) hQ_vp hQ_ansatz hUQ contDiff_one_kurthPotential
      huQ_c2_zero deriv_kurthPotentialProfile_zero hQtilde_nn measurable_kurthReducedDist
      isOpen_kurthReducedDist_pos reg_kurthReducedDist hS_sub activePlanarSupport_kurth_slices
      hS_origin hf_vp hf_ansatz hf_supp_vlasov hUf (contDiff_one_kurthFamilyPotential ε)
      (contDiff_kurthR_kurthP ε) (bijOn_kurthR_kurthP ε) (contDiff_kurthHam ε) hODE hR_dr_pos
      hR_lim hdet0 kurthScale_nonstatic_half
  have hα1 : α = 1 := hα_eq.trans deriv_deriv_kurthPotentialProfile_zero
  have hα'1 : α' = 1 := hα'_eq.trans deriv_deriv_kurthPotentialProfile_zero
  have hφ_eq : φ = kurthScale ε := by
    ext t
    have hφt_pos : 0 < kurthScale ε t := kurthScale_pos ε t
    let r₀ : ℝ := kurthScale ε t / 4
    let p₀ : ℝ := deriv (kurthScale ε) t * r₀ / kurthScale ε t
    have hr₀_pos : 0 < r₀ := by positivity
    have hR_val : R t r₀ p₀ = 1 / 4 := by
      dsimp only [R, kurthR_def, r₀]; field_simp [hφt_pos.ne']
    have hP_val : P t r₀ p₀ = 0 := by
      dsimp only [P, kurthP_def, p₀]; field_simp [hφt_pos.ne']; ring
    have hmem_t : (R t r₀ p₀, P t r₀ p₀) ∈ activePlanarSupport Qtilde uQ := by
      rw [hR_val, hP_val, mem_activePlanarSupport_kurth_iff]
      norm_num
    have h1 := (hRP t r₀ p₀ hr₀_pos hmem_t).1
    rw [hR_val] at h1
    dsimp only [r₀] at h1
    have hφ_ne0 : φ t ≠ 0 := hφ_ode.ne_zero t
    field_simp [hφt_pos.ne', hφ_ne0] at h1
    linarith
  refine ⟨α, φ, hα1, hderiv_lin, fun r hr ↦ ?_, fun t r p_r hr hmem ↦ ⟨hRsnd' t r p_r hr hmem, ?_⟩,
    hφ_ode, hφ_eq⟩
  · have hpr := hprof' r hr
    dsimp only [uQ] at hpr
    rw [hα'1, ← hα1, kurthPotentialProfile_zero] at hpr
    linarith
  · exact hRP t r p_r hr hmem

end KurthRigidityWitness

end Papers.arxiv_2107_01541

end
