module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Lekang, Andrew Lamperski,
   "Wasserstein Contraction Bounds on Closed Convex Domains with Applications to Stochastic
   Adaptive Control", arXiv:2109.12198, https://arxiv.org/abs/2109.12198. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12198.OrnsteinUhlenbeck

import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import all Papers.arxiv_2109_12198.ReflectedSDE
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic

/-!
# Counterexample to Theorem 1 Part 2 (1D Ornstein–Uhlenbeck RSDE)

Disproves `GenContractionWassersteinClaim` (Theorem `\label{thm:genContraction}` Part 2,
`general.tex:124–133`, `arXiv:2109.12198v1`) under all Section 3 hypotheses using the 1D
Ornstein–Uhlenbeck process `dX_t = -X_t dt + dW_t` on `Set.univ` with `V(x) = 10^7 x^2 + 1`,
`λ = 2`, `C = 10^7 + 2`, `α = 0`, `κ = 0`, `M = 10`, and initial states `0` vs `1 / 2` at
`t₀ = 1 / 1000`. All proofs hold strictly under standard Lean axioms.

## Main declarations

* Parameters: `ouKappaConst`, `ouK`, `ouV`, `ouPhi`, `ouM`, `ouLam`, `ouC`, `ouAlpha`, `ouG`,
  `ouHdrift`, `ouTestTime` (all in `Papers.arxiv_2109_12198`).
* Standing hypotheses & joint non-vacuity: `strictMono_ouPhi`, `ouV_eq_ouPhi_norm`,
  `contDiff_ouV`, `ouV_nonneg`, `hasOneSidedGrowth_ou`, `hasFosterLyapunovGen_ou`,
  `lyapunovPairDiam_ou_bounds`, `ballPairDiam_ou_eq`, `ou_linGrowth`,
  `section3_standing_hypotheses_nonvacuous`.
* Chernoff bounds, rate & disproof: `ou_zero_tail_le`, `ou_half_tail_le`,
  `ou_coupling_lower_bound`, `ou_wasserstein_target_ge`, `contractionRate_ou_eq`,
  `contractionRate_ou_le`, `ou_wasserstein_init_le`,
  `ou_counterexample_violates_thm_genContraction`,
  `not_thm_genContraction_wasserstein_contraction`.

## Source correspondence

* `general.tex`, Section 3 (`\label{thm:genContraction}`, lines 124–133, `arXiv:2109.12198v1`).

## Formalization Notes

Refutes Theorem `\label{thm:genContraction}` Part 2 (`general.tex:124–133`, `arXiv:2109.12198v1`);
see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_12198

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Concrete counterexample parameters -/

section CounterexampleParameters

/-- Zero one-sided Lipschitz curvature coefficient `κ ≡ 0`. -/
def ouKappaConst : ℝ → ℝ := fun _ ↦ 0
theorem ouKappaConst_def : ouKappaConst = fun _ ↦ 0 := by rfl
@[simp] theorem ouKappaConst_apply (r : ℝ) : ouKappaConst r = 0 := by rfl
/-- Large quadratic Lyapunov scaling constant `K = 10^7`. -/
def ouK : ℝ := (10 : ℝ) ^ 7
theorem ouK_def : ouK = (10 : ℝ) ^ 7 := by rfl
/-- Quadratic Lyapunov function `V(x) = 10^7 x^2 + 1`. -/
def ouV (x : ℝ) : ℝ := ouK * x ^ 2 + 1
theorem ouV_def : ouV = fun x ↦ ouK * x ^ 2 + 1 := by rfl
@[simp] theorem ouV_apply (x : ℝ) : ouV x = ouK * x ^ 2 + 1 := by rfl
/-- Strictly increasing radial profile `φ(r)` agreeing with `ouV` on `[0, ∞)`. -/
def ouPhi (r : ℝ) : ℝ := if 0 ≤ r then ouK * r ^ 2 + 1 else Real.exp r
theorem ouPhi_def : ouPhi = fun r ↦ if 0 ≤ r then ouK * r ^ 2 + 1 else Real.exp r := by rfl
@[simp] theorem ouPhi_apply (r : ℝ) :
    ouPhi r = if 0 ≤ r then ouK * r ^ 2 + 1 else Real.exp r := by rfl
/-- Ball cutoff radius `M = 10`. -/
def ouM : ℝ := 10
theorem ouM_def : ouM = 10 := by rfl
/-- Foster–Lyapunov decay rate `λ = 2`. -/
def ouLam : ℝ := 2
theorem ouLam_def : ouLam = 2 := by rfl
/-- Foster–Lyapunov constant `C = 10^7 + 2`. -/
def ouC : ℝ := ouK + 2
theorem ouC_def : ouC = ouK + 2 := by rfl
/-- Linear one-sided growth parameter `α = 0`. -/
def ouAlpha : ℝ := 0
theorem ouAlpha_def : ouAlpha = 0 := by rfl
/-- Identity diffusion matrix `G = I` on `ℝ`. -/
def ouG : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
theorem ouG_def : ouG = ContinuousLinearEquiv.refl ℝ ℝ := by rfl
@[simp] theorem ouG_apply (x : ℝ) : ouG x = x := by rfl
/-- Linear restoring drift `H(x) = -x`. -/
def ouHdrift (x : ℝ) : ℝ := -x
theorem ouHdrift_def : ouHdrift = fun x ↦ -x := by rfl
@[simp] theorem ouHdrift_apply (x : ℝ) : ouHdrift x = -x := by rfl
/-- Short test horizon `t₀ = 1 / 1000`. -/
def ouTestTime : ℝ≥0 := ⟨(1 : ℝ) / 1000, by norm_num⟩
theorem ouTestTime_def : ouTestTime = ⟨(1 : ℝ) / 1000, by norm_num⟩ := by rfl

end CounterexampleParameters

/-! ### 2. Verification of all Section 3 standing hypotheses -/

section StandingHypotheses

/-- The radial profile `ouPhi` is strictly monotone on `ℝ`. -/
theorem strictMono_ouPhi : StrictMono ouPhi := by
  intro a b hab
  rw [ouPhi_apply, ouPhi_apply]
  split_ifs with ha hb hb
  · have hK : 0 < ouK := by rw [ouK_def]; norm_num
    have hsq : a ^ 2 < b ^ 2 := by nlinarith
    nlinarith
  · exfalso; exact hb (ha.trans hab.le)
  · have hexp : Real.exp a < 1 := Real.exp_lt_one_iff.mpr (lt_of_not_ge ha)
    have hK : 0 ≤ ouK * b ^ 2 := by rw [ouK_def]; positivity
    linarith
  · exact Real.exp_lt_exp.mpr hab

/-- Compatibility `ouV x = ouPhi ‖x‖` for all `x : ℝ`. -/
theorem ouV_eq_ouPhi_norm (x : ℝ) : ouV x = ouPhi ‖x‖ := by
  rw [ouV_apply, ouPhi_apply]
  split_ifs with h
  · rw [Real.norm_eq_abs, sq_abs]
  · exact absurd (norm_nonneg x) h

/-- Smoothness `ContDiff ℝ 2 ouV`. -/
theorem contDiff_ouV : ContDiff ℝ 2 ouV := by
  rw [ouV_def]; exact (contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const

/-- Nonnegativity `0 ≤ ouV x` for all `x : ℝ`. -/
theorem ouV_nonneg (x : ℝ) : 0 ≤ ouV x := by rw [ouV_apply, ouK_def]; positivity

/-- Global one-sided drift growth condition for `ouHdrift` with `κ = 0`, `α = 0`. -/
theorem hasOneSidedGrowth_ou :
    HasOneSidedGrowth Set.univ ouHdrift ouKappaConst ouAlpha := by
  rw [HasOneSidedGrowth_def]
  refine ⟨by rw [ouAlpha_def], fun _ _ ↦ by rw [ouKappaConst_apply],
    fun r _ ↦ by simp [ouKappaConst_apply], fun x _ y _ ↦ ?_⟩
  simp only [ouHdrift_apply, ouKappaConst_apply, ouAlpha_def, zero_mul, add_zero]
  change (-x - -y) * (x - y) ≤ 0
  nlinarith [sq_nonneg (x - y)]

/-- Foster–Lyapunov generator condition on `Set.univ` for `(ouHdrift, ouG, ouV, ouLam, ouC)`. -/
theorem hasFosterLyapunovGen_ou :
    HasFosterLyapunovGen Set.univ ouHdrift ouG ouV ouLam ouC := by
  rw [HasFosterLyapunovGen_def]
  refine ⟨by rw [ouLam_def]; norm_num, by rw [ouC_def, ouK_def]; norm_num,
    contDiff_ouV, fun x _ ↦ ouV_nonneg x, fun Ω _ W P X hW hX x _ hX0 ↦ ?_⟩
  refine ⟨ouC - ouLam * ouV x, ?_, le_rfl⟩
  rw [ouHdrift_def, ouG_def] at hX
  simpa only [ouV_def, ouC_def, ouLam_def] using tendsto_ou_generator hW hX ouK x hX0

private lemma lyapunovPair_ou_dist_le {p : ℝ × ℝ}
    (hp : ouV p.1 + ouV p.2 ≤ 4 * ouC / ouLam) : ‖p.1 - p.2‖ ≤ 3 := by
  simp only [ouV_apply, ouC_def, ouLam_def, ouK_def] at hp
  have hsq : (p.1 - p.2) ^ 2 ≤ 9 := by nlinarith [sq_nonneg (p.1 + p.2)]
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; linarith

private lemma bddAbove_lyapunovPairDiam_ou :
    BddAbove ((fun p : ℝ × ℝ ↦ ‖p.1 - p.2‖) ''
      {p : ℝ × ℝ | p.1 ∈ Set.univ ∧ p.2 ∈ Set.univ ∧ ouV p.1 + ouV p.2 ≤ 4 * ouC / ouLam}) :=
  ⟨3, by rintro _ ⟨p, ⟨-, -, hp⟩, rfl⟩; exact lyapunovPair_ou_dist_le hp⟩

/-- Bounds `2 ≤ R₁ ≤ 3` on the Lyapunov pair diameter `R₁ = lyapunovPairDiam Set.univ ouV 2 C`. -/
theorem lyapunovPairDiam_ou_bounds :
    2 ≤ lyapunovPairDiam Set.univ ouV ouLam ouC ∧
      lyapunovPairDiam Set.univ ouV ouLam ouC ≤ 3 := by
  refine ⟨?_, ?_⟩
  · rw [lyapunovPairDiam_def]
    have hmem : ouV 1 + ouV (-1) ≤ 4 * ouC / ouLam := by
      simp only [ouV_apply, ouC_def, ouLam_def, ouK_def]; norm_num
    exact (by norm_num : (2 : ℝ) ≤ ‖(1 : ℝ) - (-1)‖).trans (le_csSup bddAbove_lyapunovPairDiam_ou
      ⟨(1, -1), ⟨Set.mem_univ _, Set.mem_univ _, hmem⟩, rfl⟩)
  · rw [lyapunovPairDiam_def]
    exact Real.sSup_le (by rintro _ ⟨p, ⟨-, -, hp⟩, rfl⟩; exact lyapunovPair_ou_dist_le hp)
      (by norm_num)

/-- Exact ball pair diameter `R₂ = ballPairDiam Set.univ ouM = 20`. -/
theorem ballPairDiam_ou_eq : ballPairDiam (Set.univ : Set ℝ) ouM = 20 := by
  refine le_antisymm ?_ ?_
  · exact (ballPairDiam_le_two_mul (Set.univ : Set ℝ) (M := ouM)
      (by rw [ouM_def]; norm_num)).trans_eq (by rw [ouM_def]; norm_num)
  · have hbdd : BddAbove ((fun p : ℝ × ℝ ↦ ‖p.1 - p.2‖) ''
        {p : ℝ × ℝ | p.1 ∈ Set.univ ∧ p.2 ∈ Set.univ ∧ ‖p.1‖ ≤ ouM ∧ ‖p.2‖ ≤ ouM}) :=
      ⟨20, by rintro _ ⟨p, ⟨-, -, h1, h2⟩, rfl⟩; have hm := ouM_def
              exact (norm_sub_le p.1 p.2).trans (by linarith)⟩
    have h1 : ‖(10 : ℝ)‖ ≤ ouM := by rw [ouM_def]; norm_num
    have h2 : ‖(-10 : ℝ)‖ ≤ ouM := by rw [ouM_def]; norm_num
    rw [ballPairDiam_def]
    exact (by norm_num : (20 : ℝ) ≤ ‖(10 : ℝ) - (-10)‖).trans
      (le_csSup hbdd ⟨(10, -10), ⟨Set.mem_univ _, Set.mem_univ _, h1, h2⟩, rfl⟩)

/-- Linear growth assumption `eq:linGrowth` for `ouV` beyond `‖x‖ ≥ ouM = 10`. -/
theorem ou_linGrowth :
    ∀ x ∈ (Set.univ : Set ℝ), ouM ≤ ‖x‖ →
      max ((2 / ouLam) * (ouAlpha * ‖x‖ + ouC))
        ((4 * ouC / ouLam) * (2 * ‖x‖ + 1)) ≤ ouV x := by
  intro x _ hx
  rw [ouM_def] at hx
  have hx_abs : 10 ≤ |x| := by simpa [Real.norm_eq_abs] using hx
  have hx2 : 10 * |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
  rw [ouLam_def, ouAlpha_def, ouC_def, ouV_apply, ouK_def, Real.norm_eq_abs]
  exact max_le (by nlinarith) (by linarith)

/-- **Joint Non-Vacuity Theorem**: every standing hypothesis of `GenContractionWassersteinClaim`
holds simultaneously on `(ℝ, Set.univ, ouHdrift, ouG, ouV, ouPhi, ouKappaConst, ouAlpha,
ouLam, ouC, ouM)`. -/
theorem section3_standing_hypotheses_nonvacuous :
    (Set.univ : Set ℝ).Nonempty ∧ IsClosed (Set.univ : Set ℝ) ∧ Convex ℝ (Set.univ : Set ℝ) ∧
    (∃ L : ℝ≥0, LipschitzWith L ouHdrift) ∧
    HasOneSidedGrowth Set.univ ouHdrift ouKappaConst ouAlpha ∧
    HasFosterLyapunovGen Set.univ ouHdrift ouG ouV ouLam ouC ∧
    StrictMono ouPhi ∧ (∀ x : ℝ, ouV x = ouPhi ‖x‖) ∧
    0 < ouM ∧ lyapunovPairDiam Set.univ ouV ouLam ouC ≤ ouM ∧
    (∀ x ∈ (Set.univ : Set ℝ), ouM ≤ ‖x‖ →
      max ((2 / ouLam) * (ouAlpha * ‖x‖ + ouC)) ((4 * ouC / ouLam) * (2 * ‖x‖ + 1)) ≤ ouV x) ∧
    0 < lyapunovPairDiam Set.univ ouV ouLam ouC ∧ 0 < ballPairDiam (Set.univ : Set ℝ) ouM := by
  have hR₁ := lyapunovPairDiam_ou_bounds
  refine ⟨Set.univ_nonempty, isClosed_univ, convex_univ,
    ⟨1, fun x y ↦ by simp [ouHdrift_apply]⟩, hasOneSidedGrowth_ou, hasFosterLyapunovGen_ou,
    strictMono_ouPhi, ouV_eq_ouPhi_norm, by rw [ouM_def]; norm_num,
    hR₁.2.trans (by rw [ouM_def]; norm_num), ou_linGrowth,
    by linarith [hR₁.1], by rw [ballPairDiam_ou_eq]; norm_num⟩

end StandingHypotheses

/-! ### 3. Chernoff tail bounds and coupling lower bound at `t₀ = 1 / 1000` -/

section ChernoffAndCoupling

private lemma ouTestTime_coe : (ouTestTime : ℝ) = 1 / 1000 := rfl

private lemma ornsteinUhlenbeckVar_ou_le :
    (ProbabilityTheory.ornsteinUhlenbeckVar 1 1 (ouTestTime : ℝ) : ℝ) ≤ 1 / 1000 := by
  rw [ProbabilityTheory.coe_ornsteinUhlenbeckVar one_pos ouTestTime.coe_nonneg 1, ouTestTime_coe]
  have h_exp := Real.add_one_le_exp (-2 * (1 / 1000 : ℝ))
  linarith

/-- Upper Chernoff tail bound `P_{t₀}((1/4, ∞)) ≤ exp(-31)` for `X_0 = 0`. -/
theorem ou_zero_tail_le :
    (ProbabilityTheory.stdWienerInfinitePi.map
      (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 0
        ProbabilityTheory.gluedWienerProcess ouTestTime)).real {x | 1 / 4 < x} ≤
      Real.exp (-31) := by
  have hlaw :=
    (ProbabilityTheory.isBrownianReal_gluedWienerProcess.hasLaw_ornsteinUhlenbeckPathwise
      one_pos 0 1 0 ouTestTime).map_eq
  rw [ProbabilityTheory.ornsteinUhlenbeckMean_apply] at hlaw
  simp only [sub_zero, mul_zero, add_zero] at hlaw
  rw [hlaw]
  refine (measureReal_mono Set.Ioi_subset_Ici_self (measure_ne_top _ _)).trans ?_
  have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (μ := ProbabilityTheory.gaussianReal 0
      (ProbabilityTheory.ornsteinUhlenbeckVar 1 1 (ouTestTime : ℝ)))
    (X := id) (t := 250) (1 / 4) (by norm_num)
    (ProbabilityTheory.integrable_exp_mul_gaussianReal 250)
  rw [ProbabilityTheory.mgf_id_gaussianReal, ← Real.exp_add] at hch
  exact hch.trans (Real.exp_le_exp.mpr (by linarith [ornsteinUhlenbeckVar_ou_le]))

/-- Lower Chernoff tail bound `Q_{t₀}((-∞, 1/4]) ≤ exp(-31)` for `Y_0 = 1/2`. -/
theorem ou_half_tail_le :
    (ProbabilityTheory.stdWienerInfinitePi.map
      (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 (1 / 2)
        ProbabilityTheory.gluedWienerProcess ouTestTime)).real {y | y ≤ 1 / 4} ≤
      Real.exp (-31) := by
  have hlaw :=
    (ProbabilityTheory.isBrownianReal_gluedWienerProcess.hasLaw_ornsteinUhlenbeckPathwise
      one_pos 0 1 (1 / 2) ouTestTime).map_eq
  rw [ProbabilityTheory.ornsteinUhlenbeckMean_apply] at hlaw
  simp only [neg_one_mul, zero_add, sub_zero] at hlaw
  rw [hlaw]
  have hch := ProbabilityTheory.measure_le_le_exp_mul_mgf
    (μ := ProbabilityTheory.gaussianReal (Real.exp (-(ouTestTime : ℝ)) * (1 / 2))
      (ProbabilityTheory.ornsteinUhlenbeckVar 1 1 (ouTestTime : ℝ)))
    (X := id) (t := -250) (1 / 4) (by norm_num)
    (ProbabilityTheory.integrable_exp_mul_gaussianReal (-250))
  rw [ProbabilityTheory.mgf_id_gaussianReal, ← Real.exp_add] at hch
  have hexp := Real.add_one_le_exp (-(ouTestTime : ℝ))
  have hvar : (ProbabilityTheory.ornsteinUhlenbeckVar 1 1 (1 / 1000 : ℝ) : ℝ) ≤ 1 / 1000 :=
    ouTestTime_coe ▸ ornsteinUhlenbeckVar_ou_le
  rw [ouTestTime_coe] at hexp hch
  exact hch.trans (Real.exp_le_exp.mpr (by linarith))

/-- Universal coupling lower bound at `t₀ = 1 / 1000`: every coupling `Γ` of `P_{t₀}` and
`Q_{t₀}` puts at least `1 - 2 · exp(-31)` mass on `(-∞, 1/4] × (1/4, ∞) ⊆ {x ≠ y}`. -/
theorem ou_coupling_lower_bound {Γ : Measure (ℝ × ℝ)}
    (hΓ : TauCeti.IsCoupling Γ
      (ProbabilityTheory.stdWienerInfinitePi.map
        (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 0
          ProbabilityTheory.gluedWienerProcess ouTestTime))
      (ProbabilityTheory.stdWienerInfinitePi.map
        (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 (1 / 2)
          ProbabilityTheory.gluedWienerProcess ouTestTime))) :
    1 - 2 * ENNReal.ofReal (Real.exp (-31)) ≤ Γ (Set.Iic (1 / 4) ×ˢ Set.Ioi (1 / 4)) ∧
      Γ (Set.Iic (1 / 4) ×ˢ Set.Ioi (1 / 4)) ≤ Γ {z : ℝ × ℝ | z.1 ≠ z.2} := by
  set Pt := ProbabilityTheory.stdWienerInfinitePi.map
    (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 0
      ProbabilityTheory.gluedWienerProcess ouTestTime)
  set Qt := ProbabilityTheory.stdWienerInfinitePi.map
    (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 (1 / 2)
      ProbabilityTheory.gluedWienerProcess ouTestTime)
  have hPt_eq : Pt = ProbabilityTheory.gaussianReal 0
      (ProbabilityTheory.ornsteinUhlenbeckVar 1 1 (ouTestTime : ℝ)) := by
    simpa [Pt, ProbabilityTheory.ornsteinUhlenbeckMean_apply] using
      (ProbabilityTheory.isBrownianReal_gluedWienerProcess.hasLaw_ornsteinUhlenbeckPathwise
        one_pos 0 1 0 ouTestTime).map_eq
  have hQt_eq : Qt =
      ProbabilityTheory.gaussianReal (Real.exp (-(ouTestTime : ℝ)) * (1 / 2))
        (ProbabilityTheory.ornsteinUhlenbeckVar 1 1 (ouTestTime : ℝ)) := by
    simpa [Qt, ProbabilityTheory.ornsteinUhlenbeckMean_apply] using
      (ProbabilityTheory.isBrownianReal_gluedWienerProcess.hasLaw_ornsteinUhlenbeckPathwise
        one_pos 0 1 (1 / 2) ouTestTime).map_eq
  have hPt_prob : IsProbabilityMeasure Pt := hPt_eq ▸ inferInstance
  have hQt_prob : IsProbabilityMeasure Qt := hQt_eq ▸ inferInstance
  have hΓ_prob : IsProbabilityMeasure Γ := hΓ.isProbabilityMeasure
  have hPt_le : Pt (Set.Ioi (1 / 4)) ≤ ENNReal.ofReal (Real.exp (-31)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Pt _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal ou_zero_tail_le
  have hQt_le : Qt (Set.Iic (1 / 4)) ≤ ENNReal.ofReal (Real.exp (-31)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Qt _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal ou_half_tail_le
  have hcover : (Set.univ : Set (ℝ × ℝ)) ⊆ (Set.Iic (1 / 4) ×ˢ Set.Ioi (1 / 4)) ∪
      ((Set.Ioi (1 / 4) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic (1 / 4))) := by
    rintro ⟨x, y⟩ -
    by_cases hx : x ≤ 1 / 4 <;> [by_cases hy : 1 / 4 < y; skip]
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr (Or.inr ⟨Set.mem_univ _, not_lt.mp hy⟩)
    · exact Or.inr (Or.inl ⟨not_le.mp hx, Set.mem_univ _⟩)
  have hsum : 1 ≤ Γ (Set.Iic (1 / 4) ×ˢ Set.Ioi (1 / 4)) +
      2 * ENNReal.ofReal (Real.exp (-31)) := by
    calc (1 : ℝ≥0∞) = Γ Set.univ := measure_univ.symm
      _ ≤ Γ (Set.Iic (1 / 4) ×ˢ Set.Ioi (1 / 4)) +
            (Γ (Set.Ioi (1 / 4) ×ˢ Set.univ) + Γ (Set.univ ×ˢ Set.Iic (1 / 4))) :=
          (measure_mono hcover).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_union_le _ _)))
      _ = Γ (Set.Iic (1 / 4) ×ˢ Set.Ioi (1 / 4)) +
            (Pt (Set.Ioi (1 / 4)) + Qt (Set.Iic (1 / 4))) := by
          rw [hΓ.measure_prod_univ measurableSet_Ioi, hΓ.measure_univ_prod measurableSet_Iic]
      _ ≤ Γ (Set.Iic (1 / 4) ×ˢ Set.Ioi (1 / 4)) + 2 * ENNReal.ofReal (Real.exp (-31)) := by
          rw [two_mul]; exact add_le_add le_rfl (add_le_add hPt_le hQt_le)
  refine ⟨tsub_le_iff_right.mpr hsum, measure_mono fun z hz ↦ ne_of_lt (lt_of_le_of_lt hz.1 hz.2)⟩

private lemma exp_neg_31_lt : Real.exp (-31) < 1 / (10 : ℝ) ^ 12 := by
  have h1 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h31 : (10 : ℝ) ^ 12 < Real.exp 31 := by
    have hmul : (Real.exp 1) ^ 31 = Real.exp 31 := by rw [← Real.exp_nat_mul]; norm_num
    rw [← hmul]
    exact (by norm_num : (10 : ℝ) ^ 12 < (5 / 2 : ℝ) ^ 31).trans
      (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num))
  rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by positivity) h31

/-- Wasserstein lower bound `W_ρ(P_{t₀}, Q_{t₀}) ≥ 2 φ(M) (1 - 2 exp(-31))`. -/
theorem ou_wasserstein_target_ge :
    ENNReal.ofReal (2 * ouPhi ouM * (1 - 2 * Real.exp (-31))) ≤
      metricWassersteinOneEDist
        (paperMetric (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
          (lyapunovPairDiam Set.univ ouV ouLam ouC) (ballPairDiam (Set.univ : Set ℝ) ouM)
          ouC ouKappaConst ouV ouPhi)
        (ProbabilityTheory.stdWienerInfinitePi.map
          (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 0
            ProbabilityTheory.gluedWienerProcess ouTestTime))
        (ProbabilityTheory.stdWienerInfinitePi.map
          (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 (1 / 2)
            ProbabilityTheory.gluedWienerProcess ouTestTime)) := by
  set ρ := paperMetric (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
    (lyapunovPairDiam Set.univ ouV ouLam ouC) (ballPairDiam (Set.univ : Set ℝ) ouM)
    ouC ouKappaConst ouV ouPhi
  have hR₁ := lyapunovPairDiam_ou_bounds
  have hR₂ : 0 < ballPairDiam (Set.univ : Set ℝ) ouM := by rw [ballPairDiam_ou_eq]; norm_num
  have hS_meas : MeasurableSet (Set.Iic (1 / 4 : ℝ) ×ˢ Set.Ioi (1 / 4 : ℝ)) :=
    measurableSet_Iic.prod measurableSet_Ioi
  have hphi_nn : 0 ≤ 2 * ouPhi ouM := by rw [ouPhi_apply, ouM_def, ouK_def]; norm_num
  rw [metricWassersteinOneEDist_def]
  refine TauCeti.le_transportCost fun Γ hΓ ↦ ?_
  have hprod : ENNReal.ofReal (2 * ouPhi ouM * (1 - 2 * Real.exp (-31))) =
      ENNReal.ofReal (2 * ouPhi ouM) * (1 - 2 * ENNReal.ofReal (Real.exp (-31))) := by
    rw [ENNReal.ofReal_mul hphi_nn, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  calc ENNReal.ofReal (2 * ouPhi ouM * (1 - 2 * Real.exp (-31)))
      = ENNReal.ofReal (2 * ouPhi ouM) * (1 - 2 * ENNReal.ofReal (Real.exp (-31))) := hprod
    _ ≤ ENNReal.ofReal (2 * ouPhi ouM) * Γ (Set.Iic (1 / 4) ×ˢ Set.Ioi (1 / 4)) :=
        mul_le_mul_of_nonneg_left (ou_coupling_lower_bound hΓ).1 (by positivity)
    _ = ∫⁻ _ in Set.Iic (1 / 4) ×ˢ Set.Ioi (1 / 4), ENNReal.ofReal (2 * ouPhi ouM) ∂Γ :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in Set.Iic (1 / 4) ×ˢ Set.Ioi (1 / 4), ENNReal.ofReal (ρ z.1 z.2) ∂Γ := by
        refine lintegral_mono_ae (ae_restrict_of_forall_mem hS_meas fun z hz ↦ ?_)
        exact ENNReal.ofReal_le_ofReal (two_mul_phi_le_paperMetric (by rw [ouAlpha_def])
          (by rw [ouM_def]; norm_num) (by linarith [hR₁.1]) hR₂
          (by rw [ouC_def, ouK_def]; norm_num) (fun _ _ ↦ by rw [ouKappaConst_apply])
          (fun r _ ↦ by simp [ouKappaConst_apply])
          (ne_of_lt (lt_of_le_of_lt hz.1 hz.2)) (ouV_nonneg z.1) (ouV_nonneg z.2))
    _ ≤ ∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂Γ := setLIntegral_le_lintegral _ _

end ChernoffAndCoupling

/-! ### 4. Contraction rate, initial Wasserstein upper bound, and refutation -/

section Refutation

private lemma minSingularValue_ouG :
    MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ) = 1 := by
  change MonotoneEquation.minSingularValue (ContinuousLinearMap.id ℝ ℝ) = 1
  exact MonotoneEquation.minSingularValue_id

private lemma auxVarphi_ou_eq_one (r : ℝ) :
    auxVarphi (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ))
      ouAlpha ouM ouKappaConst r = 1 := by
  rw [auxVarphi_apply, auxH_apply, ouAlpha_def]; simp [ouKappaConst_apply]

private lemma auxPhi_ou_eq (r : ℝ) :
    auxPhi (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ))
      ouAlpha ouM ouKappaConst r = r := by
  rw [auxPhi_apply]; simp_rw [auxVarphi_ou_eq_one]; simp

private lemma auxXi_ou_eq :
    auxXi (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
      (lyapunovPairDiam Set.univ ouV ouLam ouC) ouKappaConst =
      (lyapunovPairDiam Set.univ ouV ouLam ouC)⁻¹ := by
  rw [auxXi_def]; simp_rw [auxVarphi_ou_eq_one]; simp

private lemma auxBeta_ou_eq :
    auxBeta (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
      (ballPairDiam (Set.univ : Set ℝ) ouM) ouKappaConst = 1 / 200 := by
  rw [auxBeta_def, ballPairDiam_ou_eq]
  simp_rw [auxPhi_ou_eq, auxVarphi_ou_eq_one, div_one, integral_id]; norm_num

/-- Exact value `contractionRate = 1 / 400` for the OU counterexample parameters. -/
theorem contractionRate_ou_eq :
    contractionRate (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
      (lyapunovPairDiam Set.univ ouV ouLam ouC) (ballPairDiam (Set.univ : Set ℝ) ouM)
      ouLam ouKappaConst = 1 / 400 := by
  have hR₁ := lyapunovPairDiam_ou_bounds
  rw [contractionRate_def, auxXi_ou_eq, auxBeta_ou_eq, minSingularValue_ouG]
  have hxi : (1 / 3 : ℝ) ≤ (lyapunovPairDiam Set.univ ouV ouLam ouC)⁻¹ := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by linarith [hR₁.1]) hR₁.2
  rw [one_pow, mul_one, mul_one, min_eq_right (by linarith : (1 / 200 : ℝ) ≤ _), ouLam_def,
    min_eq_right (by norm_num)]
  norm_num

/-- Upper bound `contractionRate ≤ 1 / 4` for the OU counterexample parameters. -/
theorem contractionRate_ou_le :
    contractionRate (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
      (lyapunovPairDiam Set.univ ouV ouLam ouC) (ballPairDiam (Set.univ : Set ℝ) ouM)
      ouLam ouKappaConst ≤ 1 / 4 := by
  rw [contractionRate_ou_eq]; norm_num

private lemma ou_init_map_zero :
    ProbabilityTheory.stdWienerInfinitePi.map
      (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 0
        ProbabilityTheory.gluedWienerProcess 0) = Measure.dirac 0 := by
  simpa [ProbabilityTheory.ornsteinUhlenbeckMean_apply] using
    (ProbabilityTheory.isBrownianReal_gluedWienerProcess.hasLaw_ornsteinUhlenbeckPathwise
      one_pos 0 1 0 0).map_eq

private lemma ou_init_map_half :
    ProbabilityTheory.stdWienerInfinitePi.map
      (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 (1 / 2)
        ProbabilityTheory.gluedWienerProcess 0) = Measure.dirac (1 / 2) := by
  simpa [ProbabilityTheory.ornsteinUhlenbeckMean_apply] using
    (ProbabilityTheory.isBrownianReal_gluedWienerProcess.hasLaw_ornsteinUhlenbeckPathwise
      one_pos 0 1 (1 / 2) 0).map_eq

/-- Upper bound `W_ρ(P₀, Q₀) ≤ 2 φ(M) + 1` via the product coupling of `δ₀` and `δ_{1/2}`. -/
theorem ou_wasserstein_init_le :
    metricWassersteinOneEDist
      (paperMetric (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
        (lyapunovPairDiam Set.univ ouV ouLam ouC) (ballPairDiam (Set.univ : Set ℝ) ouM)
        ouC ouKappaConst ouV ouPhi)
      (ProbabilityTheory.stdWienerInfinitePi.map
        (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 0
          ProbabilityTheory.gluedWienerProcess 0))
      (ProbabilityTheory.stdWienerInfinitePi.map
        (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 (1 / 2)
          ProbabilityTheory.gluedWienerProcess 0)) ≤
      ENNReal.ofReal (2 * ouPhi ouM + 1) := by
  rw [ou_init_map_zero, ou_init_map_half]
  refine (metricWassersteinOneEDist_le_of_isCoupling
    (TauCeti.isCoupling_prod (Measure.dirac (0 : ℝ)) (Measure.dirac (1 / 2 : ℝ)))).trans ?_
  rw [Measure.dirac_prod_dirac, lintegral_dirac]; dsimp only
  refine ENNReal.ofReal_le_ofReal ?_
  have hR₁ := lyapunovPairDiam_ou_bounds
  have hR₂ : 0 < ballPairDiam (Set.univ : Set ℝ) ouM := by rw [ballPairDiam_ou_eq]; norm_num
  rw [paperMetric_of_ne _ _ _ _ _ _ _ _ _ (by norm_num : (0 : ℝ) ≠ 1 / 2)]
  have hf : auxF (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
      (lyapunovPairDiam Set.univ ouV ouLam ouC) (ballPairDiam (Set.univ : Set ℝ) ouM) ouKappaConst
      ‖(0 : ℝ) - 1 / 2‖ ≤ 1 / 2 :=
    (auxF_le_self (σMin := MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ))
      (by rw [ouAlpha_def]) (by rw [ouM_def]; norm_num) (by linarith [hR₁.1]) hR₂
      (fun _ _ ↦ by rw [ouKappaConst_apply]) (fun r _ ↦ by simp [ouKappaConst_apply])
      (norm_nonneg _)).trans_eq (by norm_num)
  have hCpos : 0 < ouC := by rw [ouC_def, ouK_def]; norm_num
  have hgamma : auxGamma (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
      (lyapunovPairDiam Set.univ ouV ouLam ouC) ouC ouKappaConst ≤ 1 / (8 * ouC) := by
    rw [auxGamma_def, auxXi_ou_eq, minSingularValue_ouG, one_pow, mul_one]
    have hinv : (lyapunovPairDiam Set.univ ouV ouLam ouC)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hR₁.1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans_eq (by ring)
  have hV0 : ouV 0 ≤ ouC := by rw [ouV_apply, ouC_def, ouK_def]; norm_num
  have hVh : ouV (1 / 2) ≤ ouC := by rw [ouV_apply, ouC_def, ouK_def]; norm_num
  have hmax0 : max (ouV 0) (ouPhi ouM) = ouPhi ouM :=
    max_eq_right (by rw [ouV_apply, ouPhi_apply, ouM_def, ouK_def]; norm_num)
  have hmaxh : max (ouV (1 / 2)) (ouPhi ouM) = ouPhi ouM :=
    max_eq_right (by rw [ouV_apply, ouPhi_apply, ouM_def, ouK_def]; norm_num)
  have hgV0 : auxGamma (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
      (lyapunovPairDiam Set.univ ouV ouLam ouC) ouC ouKappaConst * ouV 0 ≤ 1 / 8 :=
    (mul_le_mul hgamma hV0 (ouV_nonneg 0) (by positivity)).trans_eq (by field_simp)
  have hgVh : auxGamma (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
      (lyapunovPairDiam Set.univ ouV ouLam ouC) ouC ouKappaConst * ouV (1 / 2) ≤ 1 / 8 :=
    (mul_le_mul hgamma hVh (ouV_nonneg (1 / 2)) (by positivity)).trans_eq (by field_simp)
  rw [hmax0, hmaxh]; linarith

private lemma ou_exp_gap_lt :
    Real.exp (-(contractionRate (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
      (lyapunovPairDiam Set.univ ouV ouLam ouC) (ballPairDiam (Set.univ : Set ℝ) ouM)
      ouLam ouKappaConst) * (ouTestTime : ℝ)) * (2 * ouPhi ouM + 1) <
      2 * ouPhi ouM * (1 - 2 * Real.exp (-31)) := by
  rw [contractionRate_ou_eq, ouTestTime_coe]
  have hexp_a : Real.exp (-(1 / 400 : ℝ) * (1 / 1000 : ℝ)) ≤ 400000 / 400001 := by
    rw [show -(1 / 400 : ℝ) * (1 / 1000 : ℝ) = -(1 / 400000 : ℝ) by norm_num, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) (Real.add_one_le_exp (1 / 400000 : ℝ))).trans_eq (by norm_num)
  rw [show ouPhi ouM = (10 : ℝ) ^ 9 + 1 by rw [ouPhi_apply, ouM_def, ouK_def]; norm_num]
  have hlhs := mul_le_mul_of_nonneg_right hexp_a
    (by norm_num : 0 ≤ 2 * ((10 : ℝ) ^ 9 + 1) + 1)
  have hrhs : 2 * ((10 : ℝ) ^ 9 + 1) * (1 - 2 * (1 / (10 : ℝ) ^ 12)) <
      2 * ((10 : ℝ) ^ 9 + 1) * (1 - 2 * Real.exp (-31)) := by gcongr; exact exp_neg_31_lt
  linarith

/-- **Explicit Contraction Violation**: at `t₀ = 1 / 1000`, the Ornstein–Uhlenbeck RSDE laws
satisfy `exp(-a t₀) · W_ρ(P₀, Q₀) < W_ρ(P_{t₀}, Q_{t₀})`, reversing the claimed bound of
Theorem `\label{thm:genContraction}` Part 2 (`general.tex:124–133`). -/
theorem ou_counterexample_violates_thm_genContraction :
    ENNReal.ofReal (Real.exp
      (-(contractionRate (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
        (lyapunovPairDiam Set.univ ouV ouLam ouC) (ballPairDiam (Set.univ : Set ℝ) ouM)
        ouLam ouKappaConst) * (ouTestTime : ℝ))) *
    metricWassersteinOneEDist
      (paperMetric (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
        (lyapunovPairDiam Set.univ ouV ouLam ouC) (ballPairDiam (Set.univ : Set ℝ) ouM)
        ouC ouKappaConst ouV ouPhi)
      (ProbabilityTheory.stdWienerInfinitePi.map
        (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 0
          ProbabilityTheory.gluedWienerProcess 0))
      (ProbabilityTheory.stdWienerInfinitePi.map
        (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 (1 / 2)
          ProbabilityTheory.gluedWienerProcess 0)) <
    metricWassersteinOneEDist
      (paperMetric (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
        (lyapunovPairDiam Set.univ ouV ouLam ouC) (ballPairDiam (Set.univ : Set ℝ) ouM)
        ouC ouKappaConst ouV ouPhi)
      (ProbabilityTheory.stdWienerInfinitePi.map
        (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 0
          ProbabilityTheory.gluedWienerProcess ouTestTime))
      (ProbabilityTheory.stdWienerInfinitePi.map
        (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 (1 / 2)
          ProbabilityTheory.gluedWienerProcess ouTestTime)) := by
  set a := contractionRate (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
    (lyapunovPairDiam Set.univ ouV ouLam ouC) (ballPairDiam (Set.univ : Set ℝ) ouM)
    ouLam ouKappaConst
  set ρ := paperMetric (MonotoneEquation.minSingularValue (ouG : ℝ →L[ℝ] ℝ)) ouAlpha ouM
    (lyapunovPairDiam Set.univ ouV ouLam ouC) (ballPairDiam (Set.univ : Set ℝ) ouM)
    ouC ouKappaConst ouV ouPhi
  have h1 : ENNReal.ofReal (Real.exp (-a * (ouTestTime : ℝ))) *
      metricWassersteinOneEDist ρ
        (ProbabilityTheory.stdWienerInfinitePi.map
          (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 0
            ProbabilityTheory.gluedWienerProcess 0))
        (ProbabilityTheory.stdWienerInfinitePi.map
          (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 (1 / 2)
            ProbabilityTheory.gluedWienerProcess 0)) ≤
      ENNReal.ofReal (Real.exp (-a * (ouTestTime : ℝ)) * (2 * ouPhi ouM + 1)) :=
    (mul_le_mul_of_nonneg_left ou_wasserstein_init_le (by positivity)).trans_eq
      (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
  have hrhs_pos : 0 < 2 * ouPhi ouM * (1 - 2 * Real.exp (-31)) :=
    mul_pos (by rw [ouPhi_apply, ouM_def, ouK_def]; norm_num) (by linarith [exp_neg_31_lt])
  exact ((h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr ou_exp_gap_lt)).trans_le
    ou_wasserstein_target_ge)

/-- **Refutation of Theorem 1 Part 2**: `GenContractionWassersteinClaim`
(`general.tex:124–133`, `arXiv:2109.12198v1`) is false under standard Lean axioms. -/
theorem not_thm_genContraction_wasserstein_contraction :
    ¬ GenContractionWassersteinClaim := by
  intro hclaim
  obtain ⟨hne, hclosed, hconv, hLip, hgrow, hfly, hphi_mono, hV_phi, hM_pos, hR₁M, hlin,
    hR₁_pos, hR₂_pos⟩ := section3_standing_hypotheses_nonvacuous
  have hX : IsReflectedSDESolution Set.univ ouHdrift ouG ProbabilityTheory.gluedWienerProcess
      ProbabilityTheory.stdWienerInfinitePi
      (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 0
        ProbabilityTheory.gluedWienerProcess) := by
    rw [ouHdrift_def, ouG_def]
    exact isReflectedSDESolution_ornsteinUhlenbeckPathwise
      isStdHilbertBrownianMotion_gluedWienerProcess 0
  have hY : IsReflectedSDESolution Set.univ ouHdrift ouG ProbabilityTheory.gluedWienerProcess
      ProbabilityTheory.stdWienerInfinitePi
      (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 (1 / 2)
        ProbabilityTheory.gluedWienerProcess) := by
    rw [ouHdrift_def, ouG_def]
    exact isReflectedSDESolution_ornsteinUhlenbeckPathwise
      isStdHilbertBrownianMotion_gluedWienerProcess (1 / 2)
  have hVX : Integrable ouV (ProbabilityTheory.stdWienerInfinitePi.map
      (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 0
        ProbabilityTheory.gluedWienerProcess 0)) := by
    rw [ou_init_map_zero]; exact integrable_dirac eNorm_lt_top
  have hVY : Integrable ouV (ProbabilityTheory.stdWienerInfinitePi.map
      (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 (1 / 2)
        ProbabilityTheory.gluedWienerProcess 0)) := by
    rw [ou_init_map_half]; exact integrable_dirac eNorm_lt_top
  exact not_le_of_gt ou_counterexample_violates_thm_genContraction
    (hclaim Set.univ ouHdrift ouG ouV ouPhi ouKappaConst ouAlpha ouLam ouC ouM
      hne hclosed hconv hLip hgrow hfly hphi_mono hV_phi hM_pos hR₁M hlin hR₁_pos hR₂_pos
      _ ProbabilityTheory.gluedWienerProcess ProbabilityTheory.stdWienerInfinitePi
      (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 0
        ProbabilityTheory.gluedWienerProcess)
      isStdHilbertBrownianMotion_gluedWienerProcess hX
      _ ProbabilityTheory.gluedWienerProcess ProbabilityTheory.stdWienerInfinitePi
      (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 (1 / 2)
        ProbabilityTheory.gluedWienerProcess)
      isStdHilbertBrownianMotion_gluedWienerProcess hY hVX hVY ouTestTime)

end Refutation

end Papers.arxiv_2109_12198
