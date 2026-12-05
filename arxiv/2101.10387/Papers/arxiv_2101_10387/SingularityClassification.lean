module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjeeva Balasuriya, Erik Bollt, "Globally
   optimal stretching foliations of dynamical systems reveal the organizing skeleton of
   intensive instabilities", arXiv:2101.10387 (v1), https://arxiv.org/abs/2101.10387. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_10387.Singularities

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Set.Card

/-!
# Sharp Linearized Singularity Classification (Lemon, Monstar, and 3-Prong Regimes)

Sharp linearized radial-prong classification across nondegenerate right-handed ($\det > 0$,
splitting into $1$-prong lemon and $3$-prong monstar regimes) and left-handed ($\det < 0$,
always $3$-prong) singularities, together with the general antipodal involution between
$\theta^+$ and $\theta^-$ prongs. Companion to the nonlinear $C^\infty$ monstar counterexample in
`Papers/arxiv_2101_10387/MonstarObstruction.lean`.

## Main declarations

* `Papers.arxiv_2101_10387.linearProngSetPlus`,
  `Papers.arxiv_2101_10387.linearProngSetMinus`,
  `Papers.arxiv_2101_10387.linearProngSetMinus_eq_antipodal`,
  `Papers.arxiv_2101_10387.ncard_linearProngSetMinus_eq`.
* `Papers.arxiv_2101_10387.ncard_linearProngSet_of_leftHanded`,
  `Papers.arxiv_2101_10387.ncard_linearProngSet_of_lemon`,
  `Papers.arxiv_2101_10387.ncard_linearProngSet_of_conformal`,
  `Papers.arxiv_2101_10387.linearProngSetPlus_diag_lemon`,
  `Papers.arxiv_2101_10387.linearProngSetPlus_diag_monstar`,
  `Papers.arxiv_2101_10387.ncard_linearProngSet_monstar_linear`.

## Source correspondence

Addresses and sharpens Property 1 (``, lines 597--633) and
Appendix E (``, lines 1581--1633) of
`optimize_stretching_012531.tex` (`arXiv:2101.10387v1`), under
standard Lean axioms.

## Formalization Notes

* Property 1 (``) claims that every nondegenerate right-handed
  singularity ($\det D(\phi, \psi) > 0$) is a $1$-pronged singularity. This holds in the
  conformal/lemon regime (`ncard_linearProngSet_of_lemon`, `linearProngSetPlus_diag_lemon`) but
  fails in the monstar regime (`linearProngSetPlus_diag_monstar`,
  `ncard_linearProngSet_monstar_linear`); see `Papers/arxiv_2101_10387/MonstarObstruction.lean`
  for the nonlinear $C^\infty$ counterexample.
-/

public section

namespace Papers.arxiv_2101_10387

open EuclideanGeometry Filter Real Set Topology TopologicalSpace
open scoped EuclideanGeometry InnerProductSpace Real

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp; ring

private lemma norm_fin_two (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ = √(u 0 ^ 2 + u 1 ^ 2) := by
  rw [← norm_sq_fin_two, Real.sqrt_sq (norm_nonneg u)]

private lemma unitDir_eq_unitDir_iff {θ₁ θ₂ : ℝ} :
    unitDir θ₁ = unitDir θ₂ ↔ ∃ k : ℤ, θ₁ - θ₂ = k * (2 * π) := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hcos : cos (θ₁ - θ₂) = 1 := by
      rw [← inner_unitDir_unitDir, h, real_inner_self_eq_norm_sq, norm_unitDir, one_pow]
    rcases (cos_eq_one_iff (θ₁ - θ₂)).mp hcos with ⟨k, hk⟩; exact ⟨k, hk.symm⟩
  · rw [show θ₁ = θ₂ + k * (2 * π) by linarith]; exact unitDir_periodic.int_mul k θ₂

private lemma unitDir_atan2HalfOpen_neg {y x : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    unitDir (atan2HalfOpen (-y) (-x)) = -unitDir (atan2HalfOpen y x) := by
  have hneg : -x ≠ 0 ∨ -y ≠ 0 :=
    h.elim (fun hx ↦ Or.inl (neg_ne_zero.mpr hx)) (fun hy ↦ Or.inr (neg_ne_zero.mpr hy))
  rw [unitDir_atan2HalfOpen hneg, unitDir_atan2HalfOpen h]
  apply planar_ext <;> simp [inv_mul_eq_div]

private lemma radial_plus_iff {φ ψ α : ℝ} (hne : φ ≠ 0 ∨ ψ ≠ 0) :
    unitDir (atan2HalfOpen ψ φ) = unitDir (2 * α) ↔
      sin (2 * α) * φ - cos (2 * α) * ψ = 0 ∧ 0 < cos (2 * α) * φ + sin (2 * α) * ψ := by
  have hr2 : 0 < φ ^ 2 + ψ ^ 2 := by rcases hne with h | h <;> positivity
  have hr : 0 < √(φ ^ 2 + ψ ^ 2) := sqrt_pos.mpr hr2
  rw [unitDir_atan2HalfOpen hne]
  constructor
  · intro heq
    have h0 := congrArg (· 0) heq
    have h1 := congrArg (· 1) heq
    simp only [PiLp.smul_apply, planarPoint_apply_zero, planarPoint_apply_one, smul_eq_mul,
      unitDir_apply_zero, unitDir_apply_one, inv_mul_eq_div] at h0 h1
    set R : ℝ := √(φ ^ 2 + ψ ^ 2)
    have hφ : φ = R * cos (2 * α) :=
      ((div_eq_iff hr.ne').mp h0).trans (mul_comm _ _)
    have hψ : ψ = R * sin (2 * α) :=
      ((div_eq_iff hr.ne').mp h1).trans (mul_comm _ _)
    refine ⟨by rw [hφ, hψ]; ring, ?_⟩
    rw [hφ, hψ, show cos (2 * α) * (R * cos (2 * α)) + sin (2 * α) * (R * sin (2 * α)) =
        R * (cos (2 * α) ^ 2 + sin (2 * α) ^ 2) by ring, cos_sq_add_sin_sq, mul_one]
    exact hr
  · rintro ⟨hzero, hpos⟩
    let D : ℝ := cos (2 * α) * φ + sin (2 * α) * ψ
    have hφ : φ = D * cos (2 * α) := calc
      φ = φ * (cos (2 * α) ^ 2 + sin (2 * α) ^ 2) := by rw [cos_sq_add_sin_sq, mul_one]
      _ = D * cos (2 * α) + sin (2 * α) * (sin (2 * α) * φ - cos (2 * α) * ψ) := by
          dsimp only [D]; ring
      _ = D * cos (2 * α) := by rw [hzero, mul_zero, add_zero]
    have hψ : ψ = D * sin (2 * α) := calc
      ψ = ψ * (cos (2 * α) ^ 2 + sin (2 * α) ^ 2) := by rw [cos_sq_add_sin_sq, mul_one]
      _ = D * sin (2 * α) - cos (2 * α) * (sin (2 * α) * φ - cos (2 * α) * ψ) := by
          dsimp only [D]; ring
      _ = D * sin (2 * α) := by rw [hzero, mul_zero, sub_zero]
    have hsq : φ ^ 2 + ψ ^ 2 = D ^ 2 := by
      rw [hφ, hψ]; linear_combination D ^ 2 * cos_sq_add_sin_sq (2 * α)
    have hR : √(φ ^ 2 + ψ ^ 2) = D := by rw [hsq, sqrt_sq hpos.le]
    apply planar_ext
    · simp only [PiLp.smul_apply, planarPoint_apply_zero, smul_eq_mul, unitDir_apply_zero,
        inv_mul_eq_div, hR]
      rw [hφ, mul_div_cancel_left₀ _ hpos.ne']
    · simp only [PiLp.smul_apply, planarPoint_apply_one, smul_eq_mul, unitDir_apply_one,
        inv_mul_eq_div, hR]
      rw [hψ, mul_div_cancel_left₀ _ hpos.ne']

/-! ### Section 1: Sharp Linearized Singularity Classification (Lemon, Monstar, and 3-Prong) -/

section LinearClassification

/-- Radial separatrix directions in $[-\pi, \pi)$ of $\theta^+$ for the general linearized
anisotropy--shear model $(\phi, \psi)(r\cos\alpha, r\sin\alpha) =
r(a\cos\alpha + b\sin\alpha,\; c\cos\alpha + d\sin\alpha)$. -/
def linearProngSetPlus (a b c d : ℝ) : Set ℝ :=
  {α ∈ Ico (-π) π |
    unitDir (2 * (atan2HalfOpen (c * cos α + d * sin α) (a * cos α + b * sin α) / 2)) =
      unitDir (2 * α)}

/-- Definitional unfolding of `linearProngSetPlus`. -/
theorem linearProngSetPlus_def (a b c d : ℝ) : linearProngSetPlus a b c d = {α ∈ Ico (-π) π |
    unitDir (2 * (atan2HalfOpen (c * cos α + d * sin α) (a * cos α + b * sin α) / 2)) =
      unitDir (2 * α)} := by rfl

/-- Radial separatrix directions in $[-\pi, \pi)$ of $\theta^-$ for the general linearized
anisotropy--shear model. -/
def linearProngSetMinus (a b c d : ℝ) : Set ℝ :=
  {α ∈ Ico (-π) π |
    -unitDir (2 * (atan2HalfOpen (c * cos α + d * sin α) (a * cos α + b * sin α) / 2)) =
      unitDir (2 * α)}

/-- Definitional unfolding of `linearProngSetMinus`. -/
theorem linearProngSetMinus_def (a b c d : ℝ) : linearProngSetMinus a b c d = {α ∈ Ico (-π) π |
    -unitDir (2 * (atan2HalfOpen (c * cos α + d * sin α) (a * cos α + b * sin α) / 2)) =
      unitDir (2 * α)} := by rfl

/-- Compatibility between `rightHandedProngSet β` and `linearProngSetPlus`. -/
theorem rightHandedProngSet_eq_linearProngSetPlus (β : ℝ) :
    rightHandedProngSet β = linearProngSetPlus (cos β) (sin β) (-sin β) (cos β) := by
  ext α
  simp only [rightHandedProngSet_def, linearProngSetPlus_def, mem_ofPred_eq, sin_sub, cos_sub]
  refine and_congr_right fun _ ↦ ?_
  rw [show sin α * cos β - cos α * sin β = -sin β * cos α + cos β * sin α by ring,
    show cos α * cos β + sin α * sin β = cos β * cos α + sin β * sin α by ring]

/-- Compatibility between `leftHandedProngSet β` and `linearProngSetPlus`. -/
theorem leftHandedProngSet_eq_linearProngSetPlus (β : ℝ) :
    leftHandedProngSet β = linearProngSetPlus (cos β) (sin β) (sin β) (-cos β) := by
  ext α
  simp only [leftHandedProngSet_def, linearProngSetPlus_def, mem_ofPred_eq, sin_sub, cos_sub]
  refine and_congr_right fun _ ↦ ?_
  rw [show -(sin α * cos β - cos α * sin β) = sin β * cos α + -cos β * sin α by ring,
    show cos α * cos β + sin α * sin β = cos β * cos α + sin β * sin α by ring]

private lemma linear_nonvanishing {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) (α : ℝ) :
    a * cos α + b * sin α ≠ 0 ∨ c * cos α + d * sin α ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : (a * d - b * c) * cos α = 0 := by linear_combination d * h.1 - b * h.2
  have h2 : (a * d - b * c) * sin α = 0 := by linear_combination -c * h.1 + a * h.2
  have hc0 : cos α = 0 := (mul_eq_zero.mp h1).resolve_left hdet
  have hs0 : sin α = 0 := (mul_eq_zero.mp h2).resolve_left hdet
  have hcs := cos_sq_add_sin_sq α
  rw [hc0, hs0] at hcs
  norm_num at hcs

/-- **General antipodal $\theta^+$ / $\theta^-$ correspondence**: for every invertible linear
$(\phi, \psi)$-matrix (`a * d - b * c ≠ 0`), `linearProngSetMinus a b c d` is the exact
antipodal image of `linearProngSetPlus a b c d` under $\alpha \mapsto \alpha \pm \pi$. -/
theorem linearProngSetMinus_eq_antipodal {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    linearProngSetMinus a b c d =
      {α ∈ Ico (-π) π | (if α < 0 then α + π else α - π) ∈ linearProngSetPlus a b c d} := by
  ext α
  simp only [linearProngSetMinus_def, linearProngSetPlus_def, mem_ofPred_eq]
  refine and_congr_right fun hαI ↦ ?_
  set σ : ℝ := if α < 0 then α + π else α - π
  have hσI : σ ∈ Ico (-π) π := by
    dsimp only [σ]; split_ifs with hlt
    · exact ⟨by linarith [hαI.1, pi_pos], by linarith⟩
    · exact ⟨by linarith [not_lt.mp hlt], by linarith [hαI.2, pi_pos]⟩
  have hcosσ : cos σ = -cos α := by
    dsimp only [σ]; split_ifs <;> simp [cos_add_pi, cos_sub_pi]
  have hsinσ : sin σ = -sin α := by
    dsimp only [σ]; split_ifs <;> simp [sin_add_pi, sin_sub_pi]
  have h2σ : unitDir (2 * σ) = unitDir (2 * α) := by
    rw [unitDir_eq_unitDir_iff]; dsimp only [σ]; split_ifs
    · exact ⟨1, by push_cast; ring⟩
    · exact ⟨-1, by push_cast; ring⟩
  have hne := linear_nonvanishing hdet α
  have heq : unitDir (2 * (atan2HalfOpen (c * cos σ + d * sin σ) (a * cos σ + b * sin σ) / 2)) =
      -unitDir (2 * (atan2HalfOpen (c * cos α + d * sin α) (a * cos α + b * sin α) / 2)) := by
    rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero, hcosσ, hsinσ,
      show c * -cos α + d * -sin α = -(c * cos α + d * sin α) by ring,
      show a * -cos α + b * -sin α = -(a * cos α + b * sin α) by ring,
      unitDir_atan2HalfOpen_neg hne]
  rw [heq, h2σ]
  exact ⟨fun h ↦ ⟨hσI, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- For every invertible linear $(\phi, \psi)$-model, `linearProngSetMinus a b c d` and
`linearProngSetPlus a b c d` have the same cardinality. -/
theorem ncard_linearProngSetMinus_eq {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (linearProngSetMinus a b c d).ncard = (linearProngSetPlus a b c d).ncard := by
  let σ : ℝ → ℝ := fun α ↦ if α < 0 then α + π else α - π
  have hσ_inv : ∀ α ∈ Ico (-π) π, σ (σ α) = α := fun α hαI ↦ by
    dsimp only [σ]; split_ifs with h1 h2
    · linarith [hαI.1]
    · linarith
    · linarith
    · linarith [not_lt.mp h1, hαI.2]
  rw [linearProngSetMinus_eq_antipodal hdet]
  refine Set.ncard_congr (fun α _ ↦ σ α) (fun _ h ↦ h.2) (fun α β hα hβ hσ ↦ ?_)
    fun β hβ ↦ ⟨σ β, ⟨?_, ?_⟩, hσ_inv β hβ.1⟩
  · have := congrArg σ hσ
    rwa [hσ_inv α hα.1, hσ_inv β hβ.1] at this
  · dsimp only [σ]; split_ifs with hlt
    · exact ⟨by linarith [hβ.1.1, pi_pos], by linarith⟩
    · exact ⟨by linarith [not_lt.mp hlt], by linarith [hβ.1.2, pi_pos]⟩
  · change σ (σ β) ∈ linearProngSetPlus a b c d
    rwa [hσ_inv β hβ.1]

private lemma sin_sub_const_mul_eq_zero_eventually {h : ℝ → ℝ} {α₀ : ℝ}
    (hh_cont : ContinuousAt h α₀) (hh_sin : ∀ᶠ α in 𝓝 α₀, sin (h α) = 0) :
    ∀ᶠ α in 𝓝 α₀, h α = h α₀ := by
  have hdist : ∀ᶠ α in 𝓝 α₀, |h α - h α₀| < π / 2 :=
    hh_cont.eventually (Metric.ball_mem_nhds (h α₀) (half_pos pi_pos)) |>.mono
      fun α hα ↦ by simpa [Real.dist_eq] using hα
  have hh0 : sin (h α₀) = 0 := hh_sin.self_of_nhds
  rcases Real.sin_eq_zero_iff.mp hh0 with ⟨k₀, hk₀⟩
  filter_upwards [hh_sin, hdist] with α hsin hlt
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  have hdiff : |(k : ℝ) - k₀| * π < π / 2 := by
    conv_lhs => rw [← abs_of_pos pi_pos, ← abs_mul,
      show ((k : ℝ) - k₀) * π = h α - h α₀ by linarith]
    exact hlt
  have hk_eq : k = k₀ := by
    by_contra hne
    have hge : (1 : ℝ) ≤ |(k : ℝ) - k₀| := by
      have : (1 : ℤ) ≤ |k - k₀| := Int.one_le_abs (sub_ne_zero.mpr hne)
      exact_mod_cast this
    nlinarith [pi_pos]
  rw [← hk, ← hk₀, hk_eq]

private lemma hasDerivAt_halfAngleLift_linear {a b c d : ℝ} (hdet : a * d - b * c ≠ 0)
    {Θ : ℝ → ℝ} (hΘ_cont : Continuous Θ)
    (hΘ_dir : ∀ α, unitDir (2 * Θ α) =
      ‖planarPoint (a * cos α + b * sin α) (c * cos α + d * sin α)‖⁻¹ •
        planarPoint (a * cos α + b * sin α) (c * cos α + d * sin α)) (α₀ : ℝ) :
    HasDerivAt Θ
      ((a * d - b * c) /
        (2 * ((a * cos α₀ + b * sin α₀) ^ 2 + (c * cos α₀ + d * sin α₀) ^ 2))) α₀ := by
  let φ : ℝ → ℝ := fun α ↦ a * cos α + b * sin α
  let ψ : ℝ → ℝ := fun α ↦ c * cos α + d * sin α
  have hφ_cont : Continuous φ :=
    (continuous_const.mul continuous_cos).add (continuous_const.mul continuous_sin)
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul continuous_cos).add (continuous_const.mul continuous_sin)
  have hφ' : ∀ α, HasDerivAt φ (-a * sin α + b * cos α) α := fun α ↦ by
    convert ((hasDerivAt_cos α).const_mul a).add ((hasDerivAt_sin α).const_mul b) using 1
    ring
  have hψ' : ∀ α, HasDerivAt ψ (-c * sin α + d * cos α) α := fun α ↦ by
    convert ((hasDerivAt_cos α).const_mul c).add ((hasDerivAt_sin α).const_mul d) using 1
    ring
  have hR_pos : ∀ α, 0 < √(φ α ^ 2 + ψ α ^ 2) := fun α ↦ sqrt_pos.mpr <| by
    rcases linear_nonvanishing hdet α with h1 | h2 <;> positivity
  have hcosΘ : ∀ α, cos (2 * Θ α) = φ α / √(φ α ^ 2 + ψ α ^ 2) := fun α ↦ by
    have h0 := congrArg (· 0) (hΘ_dir α)
    simpa [norm_fin_two, inv_mul_eq_div, φ, ψ] using h0
  have hsinΘ : ∀ α, sin (2 * Θ α) = ψ α / √(φ α ^ 2 + ψ α ^ 2) := fun α ↦ by
    have h1 := congrArg (· 1) (hΘ_dir α)
    simpa [norm_fin_two, inv_mul_eq_div, φ, ψ] using h1
  by_cases hφ₀ : φ α₀ ≠ 0
  · let h : ℝ → ℝ := fun α ↦ 2 * Θ α - arctan (ψ α / φ α)
    have hh_cont : ContinuousAt h α₀ := (continuousAt_const.mul hΘ_cont.continuousAt).sub
      (Real.continuous_arctan.continuousAt.comp (hψ_cont.continuousAt.div hφ_cont.continuousAt hφ₀))
    have hh_sin : ∀ᶠ α in 𝓝 α₀, sin (h α) = 0 := by
      filter_upwards [hφ_cont.continuousAt.eventually_ne hφ₀] with α hφα
      dsimp only [h]
      rw [sin_sub, hsinΘ α, hcosΘ α, Real.cos_arctan, Real.sin_arctan]
      have hs1 : 0 < √(1 + (ψ α / φ α) ^ 2) := sqrt_pos.mpr (by positivity)
      field_simp [(hR_pos α).ne', hs1.ne', hφα]
      ring
    have hev := sin_sub_const_mul_eq_zero_eventually hh_cont hh_sin
    have hΘ_ev : (fun α ↦ (arctan (ψ α / φ α) + h α₀) / 2) =ᶠ[𝓝 α₀] Θ := by
      filter_upwards [hev] with α hα
      dsimp only [h] at hα ⊢
      linarith
    have hd := (((Real.hasDerivAt_arctan (ψ α₀ / φ α₀)).comp α₀
      ((hψ' α₀).div (hφ' α₀) hφ₀)).add_const (h α₀)).div_const 2
    refine (hd.congr_of_eventuallyEq hΘ_ev.symm).congr_deriv ?_
    have hsum : φ α₀ ^ 2 + ψ α₀ ^ 2 ≠ 0 := by positivity
    have hden : 1 + (ψ α₀ / φ α₀) ^ 2 = (φ α₀ ^ 2 + ψ α₀ ^ 2) / φ α₀ ^ 2 := by
      field_simp [hφ₀]
    have hnum : (-c * sin α₀ + d * cos α₀) * φ α₀ - ψ α₀ * (-a * sin α₀ + b * cos α₀) =
        a * d - b * c := by
      dsimp only [φ, ψ]; linear_combination (a * d - b * c) * cos_sq_add_sin_sq α₀
    rw [hden, hnum]
    change 1 / ((φ α₀ ^ 2 + ψ α₀ ^ 2) / φ α₀ ^ 2) * ((a * d - b * c) / φ α₀ ^ 2) / 2 =
      (a * d - b * c) / (2 * (φ α₀ ^ 2 + ψ α₀ ^ 2))
    field_simp [hφ₀, hsum]
  · have hψ₀ : ψ α₀ ≠ 0 := (linear_nonvanishing hdet α₀).resolve_left hφ₀
    let h : ℝ → ℝ := fun α ↦ 2 * Θ α + arctan (φ α / ψ α) - π / 2
    have hh_cont : ContinuousAt h α₀ := ((continuousAt_const.mul hΘ_cont.continuousAt).add
      (Real.continuous_arctan.continuousAt.comp
        (hφ_cont.continuousAt.div hψ_cont.continuousAt hψ₀))).sub continuousAt_const
    have hh_sin : ∀ᶠ α in 𝓝 α₀, sin (h α) = 0 := by
      filter_upwards [hψ_cont.continuousAt.eventually_ne hψ₀] with α hψα
      dsimp only [h]
      rw [sin_sub_pi_div_two, neg_eq_zero, cos_add, hcosΘ α, hsinΘ α, Real.cos_arctan,
        Real.sin_arctan]
      have hs1 : 0 < √(1 + (φ α / ψ α) ^ 2) := sqrt_pos.mpr (by positivity)
      field_simp [(hR_pos α).ne', hs1.ne', hψα]
      ring
    have hev := sin_sub_const_mul_eq_zero_eventually hh_cont hh_sin
    have hΘ_ev : (fun α ↦ (π / 2 - arctan (φ α / ψ α) + h α₀) / 2) =ᶠ[𝓝 α₀] Θ := by
      filter_upwards [hev] with α hα
      dsimp only [h] at hα ⊢
      linarith
    have hd := ((hasDerivAt_const α₀ (π / 2)).sub ((Real.hasDerivAt_arctan (φ α₀ / ψ α₀)).comp α₀
      ((hφ' α₀).div (hψ' α₀) hψ₀)) |>.add_const (h α₀)).div_const 2
    refine (hd.congr_of_eventuallyEq hΘ_ev.symm).congr_deriv ?_
    have hsum : φ α₀ ^ 2 + ψ α₀ ^ 2 ≠ 0 := by positivity
    have hden : 1 + (φ α₀ / ψ α₀) ^ 2 = (φ α₀ ^ 2 + ψ α₀ ^ 2) / ψ α₀ ^ 2 := by
      field_simp [hψ₀]; ring
    have hnum : (-a * sin α₀ + b * cos α₀) * ψ α₀ - φ α₀ * (-c * sin α₀ + d * cos α₀) =
        -(a * d - b * c) := by
      dsimp only [φ, ψ]; linear_combination -(a * d - b * c) * cos_sq_add_sin_sq α₀
    rw [hden, hnum]
    change (0 - 1 / ((φ α₀ ^ 2 + ψ α₀ ^ 2) / ψ α₀ ^ 2) * (-(a * d - b * c) / ψ α₀ ^ 2)) / 2 =
      (a * d - b * c) / (2 * (φ α₀ ^ 2 + ψ α₀ ^ 2))
    field_simp [hψ₀, hsum]; ring

private lemma ncard_linearProngSetPlus_of_strictAnti {a b c d : ℝ} (hdet : a * d - b * c ≠ 0)
    (m : ℕ) {Θ : ℝ → ℝ} (hΘ_cont : Continuous Θ)
    (hΘ_dir : ∀ α, unitDir (2 * Θ α) =
      ‖planarPoint (a * cos α + b * sin α) (c * cos α + d * sin α)‖⁻¹ •
        planarPoint (a * cos α + b * sin α) (c * cos α + d * sin α))
    (hΘ_shift : ∀ α, Θ (α + 2 * π) - Θ α = (2 - (m : ℝ)) * π)
    (hanti : StrictAnti (fun α ↦ Θ α - α)) :
    (linearProngSetPlus a b c d).ncard = m := by
  let g : ℝ → ℝ := fun α ↦ Θ α - α
  have hg_cont : Continuous g := hΘ_cont.sub continuous_id
  have hg_pi : g π = g (-π) - (m : ℝ) * π := by
    have h := hΘ_shift (-π)
    rw [show (-π : ℝ) + 2 * π = π by ring] at h
    dsimp only [g]; linarith
  have hset : linearProngSetPlus a b c d = {α ∈ Ico (-π) π | ∃ k : ℤ, g α = k * π} := by
    ext α; rw [linearProngSetPlus_def]
    refine and_congr_right fun _ ↦ ?_
    have hne := linear_nonvanishing hdet α
    have hnorm : √((a * cos α + b * sin α) ^ 2 + (c * cos α + d * sin α) ^ 2) =
        ‖planarPoint (a * cos α + b * sin α) (c * cos α + d * sin α)‖ := by
      rw [norm_fin_two, planarPoint_apply_zero, planarPoint_apply_one]
    rw [mul_div_cancel₀ _ two_ne_zero, unitDir_atan2HalfOpen hne, hnorm, ← hΘ_dir α,
      unitDir_eq_unitDir_iff]
    exact exists_congr fun k ↦ ⟨fun hk ↦ by dsimp only [g]; linarith,
      fun hk ↦ by dsimp only [g] at hk; linarith⟩
  set k₀ : ℤ := Int.floor (g (-π) / π)
  have hlo : (k₀ : ℝ) * π ≤ g (-π) := (le_div_iff₀ pi_pos).mp (Int.floor_le _)
  have hhi : g (-π) < ((k₀ : ℝ) + 1) * π := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one _)
  have hmem_target : ∀ j : Fin m, ((k₀ - (j : ℤ) : ℤ) : ℝ) * π ∈ Ioc (g π) (g (-π)) := by
    intro j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hj1 : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
    constructor
    · rw [hg_pi]; push_cast; nlinarith [pi_pos]
    · push_cast; nlinarith [pi_pos]
  have hpick : ∀ j : Fin m, ∃ α ∈ Ico (-π) π, g α = ((k₀ - (j : ℤ) : ℤ) : ℝ) * π := by
    intro j
    rcases hmem_target j with ⟨hgt, hle⟩
    obtain ⟨α, ⟨hα1, hα2⟩, hαeq⟩ := intermediate_value_Icc'
      (by linarith [pi_pos] : -π ≤ π) hg_cont.continuousOn ⟨hgt.le, hle⟩
    have hne : α ≠ π := fun h ↦ by rw [h] at hαeq; linarith
    exact ⟨α, ⟨hα1, lt_of_le_of_ne hα2 hne⟩, hαeq⟩
  choose φ hφI hφeq using hpick
  have hφ_inj : Function.Injective φ := fun j₁ j₂ h ↦ by
    have he := congrArg g h
    rw [hφeq j₁, hφeq j₂, mul_left_inj' pi_ne_zero] at he
    have hz : k₀ - (j₁ : ℤ) = k₀ - (j₂ : ℤ) := Int.cast_injective he
    exact Fin.ext (by omega)
  have hrange : Set.range φ = linearProngSetPlus a b c d := by
    rw [hset]; ext α; constructor
    · rintro ⟨j, rfl⟩; exact ⟨hφI j, k₀ - j, hφeq j⟩
    · rintro ⟨hαI, k, hk⟩
      have hgt : g π < g α := hanti hαI.2
      have hle : g α ≤ g (-π) := by
        rcases eq_or_lt_of_le hαI.1 with rfl | hlt
        · exact le_rfl
        · exact (hanti hlt).le
      have hk_hi : (k : ℝ) * π < ((k₀ : ℝ) + 1) * π := hk ▸ hle.trans_lt hhi
      have hk_lo : ((k₀ : ℝ) - m) * π < (k : ℝ) * π := by
        have : ((k₀ : ℝ) - m) * π ≤ g π := by rw [hg_pi]; nlinarith [pi_pos]
        exact this.trans_lt (hk ▸ hgt)
      have hkz_hi : k ≤ k₀ := by
        have : (k : ℝ) < (k₀ : ℝ) + 1 := lt_of_mul_lt_mul_right hk_hi pi_pos.le
        have : k < k₀ + 1 := Int.cast_lt.mp (by exact_mod_cast this)
        omega
      have hkz_lo : k₀ - (m : ℤ) < k := by
        have : (k₀ : ℝ) - m < (k : ℝ) := lt_of_mul_lt_mul_right hk_lo pi_pos.le
        have : k₀ - (m : ℤ) < k := Int.cast_lt.mp (by exact_mod_cast this)
        exact this
      set j : Fin m := ⟨(k₀ - k).toNat, by omega⟩
      have hj_eq : g (φ j) = g α := by
        rw [hφeq j, hk]; congr 1
        have : (j : ℤ) = k₀ - k := by simp [j]; omega
        push_cast [this]; ring
      exact ⟨j, hanti.injective hj_eq⟩
  rw [← hrange, Set.ncard_range_of_injective hφ_inj, Nat.card_fin]

/-- **Sharp $3$-prong theorem (all left-handed linearizations)**: for every linear
$(\phi, \psi)$-model with $a d - b c < 0$, both `linearProngSetPlus a b c d` and
`linearProngSetMinus a b c d` have exact cardinality `3`. -/
theorem ncard_linearProngSet_of_leftHanded {a b c d : ℝ} (hdet : a * d - b * c < 0) :
    (linearProngSetPlus a b c d).ncard = 3 ∧ (linearProngSetMinus a b c d).ncard = 3 := by
  obtain ⟨Θ, hΘ_c, hΘ_d, hΘ_s⟩ := exists_halfAngleLift_linear hdet.ne (s := -1) (by ring)
    (by linarith)
  have hanti : StrictAnti (fun α ↦ Θ α - α) := strictAnti_of_deriv_neg fun α ↦ by
    have hd := (hasDerivAt_halfAngleLift_linear hdet.ne hΘ_c hΘ_d α).sub (hasDerivAt_id α)
    rw [show (fun α ↦ Θ α - α) = Θ - id from rfl, hd.deriv]
    have hpos : 0 < 2 * ((a * cos α + b * sin α) ^ 2 + (c * cos α + d * sin α) ^ 2) := by
      rcases linear_nonvanishing hdet.ne α with h1 | h2 <;> positivity
    linarith [div_neg_of_neg_of_pos hdet hpos]
  have hp := ncard_linearProngSetPlus_of_strictAnti hdet.ne 3 hΘ_c hΘ_d
    (fun α ↦ by rw [show (2 - ((3 : ℕ) : ℝ)) * π = -1 * π by norm_num]; exact hΘ_s α) hanti
  exact ⟨hp, (ncard_linearProngSetMinus_eq hdet.ne).trans hp⟩

/-- **Lemon $1$-prong theorem (right-handed elliptic/near-conformal regime)**: whenever
$0 < a d - b c$ and $a^2 + b^2 + c^2 + d^2 < \frac{5}{2}(a d - b c)$, both
`linearProngSetPlus a b c d` and `linearProngSetMinus a b c d` have exact cardinality `1`. -/
theorem ncard_linearProngSet_of_lemon {a b c d : ℝ} (hdet : 0 < a * d - b * c)
    (hle : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 < 5 / 2 * (a * d - b * c)) :
    (linearProngSetPlus a b c d).ncard = 1 ∧ (linearProngSetMinus a b c d).ncard = 1 := by
  obtain ⟨Θ, hΘ_c, hΘ_d, hΘ_s⟩ := exists_halfAngleLift_linear hdet.ne' (s := 1) (by ring)
    (by linarith)
  have hanti : StrictAnti (fun α ↦ Θ α - α) := strictAnti_of_deriv_neg fun α ↦ by
    have hd := (hasDerivAt_halfAngleLift_linear hdet.ne' hΘ_c hΘ_d α).sub (hasDerivAt_id α)
    rw [show (fun α ↦ Θ α - α) = Θ - id from rfl, hd.deriv]
    set R := (a * cos α + b * sin α) ^ 2 + (c * cos α + d * sin α) ^ 2
    set R' := (-a * sin α + b * cos α) ^ 2 + (-c * sin α + d * cos α) ^ 2
    have hR : 0 < R := by rcases linear_nonvanishing hdet.ne' α with h1 | h2 <;> positivity
    have hsum : R + R' = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
      dsimp only [R, R']
      linear_combination (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * cos_sq_add_sin_sq α
    have hmul : (a * d - b * c) ^ 2 ≤ R * R' := by
      have hid : R * R' = ((a * cos α + b * sin α) * (-a * sin α + b * cos α) +
          (c * cos α + d * sin α) * (-c * sin α + d * cos α)) ^ 2 +
          ((a * d - b * c) * (cos α ^ 2 + sin α ^ 2)) ^ 2 := by dsimp only [R, R']; ring
      rw [hid, cos_sq_add_sin_sq, mul_one]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hlt2R : a * d - b * c < 2 * R := by
      by_contra hge; push Not at hge
      have hfac : 0 ≤ (2 * R - (a * d - b * c)) * (R - 2 * (a * d - b * c)) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hineq : 2 * R * (R + R') ≥ 2 * R ^ 2 + 2 * (a * d - b * c) ^ 2 := by nlinarith
      rw [hsum] at hineq
      nlinarith
    exact sub_neg.mpr ((div_lt_one (by positivity)).mpr hlt2R)
  have hp := ncard_linearProngSetPlus_of_strictAnti hdet.ne' 1 hΘ_c hΘ_d
    (fun α ↦ by rw [show (2 - ((1 : ℕ) : ℝ)) * π = 1 * π by norm_num]; exact hΘ_s α) hanti
  exact ⟨hp, (ncard_linearProngSetMinus_eq hdet.ne').trans hp⟩

/-- Every nonzero conformal right-handed linearization `(a, b; -b, a)` lies in the lemon regime
and therefore has exact prong count `1` for both $\theta^+$ and $\theta^-$. -/
theorem ncard_linearProngSet_of_conformal {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (linearProngSetPlus a b (-b) a).ncard = 1 ∧ (linearProngSetMinus a b (-b) a).ncard = 1 := by
  have hdet : 0 < a * a - b * -b := by
    rw [show a * a - b * -b = a ^ 2 + b ^ 2 by ring]
    rcases hab with h | h <;> positivity
  exact ncard_linearProngSet_of_lemon hdet (by nlinarith)

private lemma diag_radial_plus_iff {k α : ℝ} :
    unitDir (2 * (atan2HalfOpen (0 * cos α + k * sin α) (1 * cos α + 0 * sin α) / 2)) =
      unitDir (2 * α) ↔
      sin α * (2 * (1 - k) * cos α ^ 2 + k) = 0 ∧
        0 < cos α * (2 * cos α ^ 2 - 1 + 2 * k * sin α ^ 2) := by
  by_cases hne : 1 * cos α + 0 * sin α ≠ 0 ∨ 0 * cos α + k * sin α ≠ 0
  · rw [mul_div_cancel₀ _ two_ne_zero, radial_plus_iff hne]
    simp only [one_mul, zero_mul, add_zero, zero_add]
    rw [sin_two_mul, cos_two_mul']
    refine and_congr ?_ ?_
    · rw [show 2 * sin α * cos α * cos α - (cos α ^ 2 - sin α ^ 2) * (k * sin α) =
          sin α * (2 * (1 - k) * cos α ^ 2 + k) by
        linear_combination k * sin α * cos_sq_add_sin_sq α]
    · rw [show (cos α ^ 2 - sin α ^ 2) * cos α + 2 * sin α * cos α * (k * sin α) =
          cos α * (2 * cos α ^ 2 - 1 + 2 * k * sin α ^ 2) by
        linear_combination -cos α * cos_sq_add_sin_sq α]
  · push Not at hne
    have hc : cos α = 0 := by linarith [hne.1]
    have hks : k * sin α = 0 := by linarith [hne.2]
    simp only [zero_mul, add_zero, hc, hks, atan2HalfOpen_zero_zero, zero_div, mul_zero]
    constructor
    · intro heq
      have h0 := congrArg (· 0) heq
      simp only [unitDir_apply_zero, cos_zero, cos_two_mul', hc, zero_pow two_ne_zero,
        zero_sub] at h0
      have hs2 : sin α ^ 2 = 1 := by have hcs := cos_sq_add_sin_sq α; rw [hc] at hcs; linarith
      linarith
    · rintro ⟨_, hpos⟩; exact absurd hpos (by norm_num)

private lemma int_mul_pi_eq_zero_of_cos_pos {α : ℝ} (hαI : α ∈ Ico (-π) π)
    (hs0 : sin α = 0) (hc_pos : 0 < cos α) : α = 0 := by
  rcases Real.sin_eq_zero_iff.mp hs0 with ⟨m, hm⟩
  have hne : α ≠ -π := fun h ↦ by rw [h, cos_neg, cos_pi] at hc_pos; linarith
  have hα_gt : -π < α := lt_of_le_of_ne hαI.1 hne.symm
  have hm_gt : (-1 : ℝ) < m := by nlinarith [pi_pos, hα_gt, hm]
  have hm_lt : (m : ℝ) < 1 := by nlinarith [pi_pos, hαI.2, hm]
  have hm0 : m = 0 := by
    have h1 : (-1 : ℤ) < m := Int.cast_lt.mp (by exact_mod_cast hm_gt)
    have h2 : m < 1 := Int.cast_lt.mp (by exact_mod_cast hm_lt)
    omega
  rw [← hm, hm0]; simp

/-- **Diagonal lemon classification (`0 < k < 2`)**: for $(\phi, \psi) = (x, k y)$ with
$0 < k < 2$, `linearProngSetPlus 1 0 0 k = {0}` and both prong sets have cardinality `1`. -/
theorem linearProngSetPlus_diag_lemon {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2) :
    linearProngSetPlus 1 0 0 k = {0} ∧ (linearProngSetPlus 1 0 0 k).ncard = 1 ∧
      (linearProngSetMinus 1 0 0 k).ncard = 1 := by
  have hset : linearProngSetPlus 1 0 0 k = {0} := by
    ext α; rw [linearProngSetPlus_def, mem_ofPred_eq, mem_singleton_iff, diag_radial_plus_iff]
    constructor
    · rintro ⟨hαI, hzero, hpos⟩
      have hs0 : sin α = 0 := by
        rcases mul_eq_zero.mp hzero with h | h
        · exact h
        · exfalso
          rcases le_or_gt k 1 with hk1 | hk1
          · have : 0 < 2 * (1 - k) * cos α ^ 2 + k := by nlinarith [sq_nonneg (cos α)]
            linarith
          · have hc2_gt : 1 < cos α ^ 2 := by
              have hdiv : cos α ^ 2 = k / (2 * (k - 1)) :=
                (eq_div_iff (by linarith)).mpr (by linarith)
              rw [hdiv, one_lt_div (by linarith)]; linarith
            linarith [cos_sq_add_sin_sq α, sq_nonneg (sin α)]
      have hc_pos : 0 < cos α := by
        have hsq : sin α ^ 2 = 0 := by simp [hs0]
        have hc2 : cos α ^ 2 = 1 := by linarith [cos_sq_add_sin_sq α]
        rw [hsq, hc2] at hpos; nlinarith
      exact int_mul_pi_eq_zero_of_cos_pos hαI hs0 hc_pos
    · rintro rfl; exact ⟨⟨by linarith [pi_pos], pi_pos⟩, by simp⟩
  refine ⟨hset, by rw [hset, ncard_singleton], ?_⟩
  rw [ncard_linearProngSetMinus_eq (by linarith : (1 : ℝ) * k - 0 * 0 ≠ 0), hset, ncard_singleton]

/-- **Diagonal monstar classification (`2 < k`)**: for $(\phi, \psi) = (x, k y)$ with $k > 2$,
`linearProngSetPlus 1 0 0 k` consists of the three distinct rays
$\{-\arccos\sqrt{\frac{k}{2(k-1)}},\; 0,\; \arccos\sqrt{\frac{k}{2(k-1)}}\}$, and both
`linearProngSetPlus` and `linearProngSetMinus` have exact cardinality `3`. -/
theorem linearProngSetPlus_diag_monstar {k : ℝ} (hk2 : 2 < k) :
    let α₀ := arccos √(k / (2 * (k - 1)))
    linearProngSetPlus 1 0 0 k = {-α₀, 0, α₀} ∧ (linearProngSetPlus 1 0 0 k).ncard = 3 ∧
      (linearProngSetMinus 1 0 0 k).ncard = 3 := by
  intro α₀
  have hk_pos : 0 < k := by linarith
  have hk1_pos : 0 < 2 * (k - 1) := by linarith
  have hc₀_pos : 0 < √(k / (2 * (k - 1))) := sqrt_pos.mpr (div_pos hk_pos hk1_pos)
  have hc₀_sq : √(k / (2 * (k - 1))) ^ 2 = k / (2 * (k - 1)) :=
    sq_sqrt (div_pos hk_pos hk1_pos).le
  have hc₀_lt1 : √(k / (2 * (k - 1))) < 1 := by
    have : √(k / (2 * (k - 1))) ^ 2 < 1 ^ 2 := by
      rw [hc₀_sq, one_pow, div_lt_one hk1_pos]; linarith
    nlinarith [hc₀_pos]
  have hcos_α₀ : cos α₀ = √(k / (2 * (k - 1))) :=
    cos_arccos (by linarith) hc₀_lt1.le
  have hα₀_pos : 0 < α₀ := by
    by_contra hle; push Not at hle
    have h0 : α₀ = 0 := le_antisymm hle (arccos_nonneg _)
    have : cos α₀ = 1 := by rw [h0, cos_zero]
    linarith
  have hα₀_lt : α₀ < π / 2 :=
    arccos_lt_pi_div_two.mpr (by linarith)
  have hradial : ∀ α, α ∈ Ico (-π) π ∧ sin α * (2 * (1 - k) * cos α ^ 2 + k) = 0 ∧
      0 < cos α * (2 * cos α ^ 2 - 1 + 2 * k * sin α ^ 2) ↔ α = -α₀ ∨ α = 0 ∨ α = α₀ := by
    intro α; constructor
    · rintro ⟨hαI, hzero, hpos⟩
      by_cases hs : sin α = 0
      · have hc_pos : 0 < cos α := by
          have hsq : sin α ^ 2 = 0 := by simp [hs]
          have hc2 : cos α ^ 2 = 1 := by linarith [cos_sq_add_sin_sq α]
          rw [hsq, hc2] at hpos; nlinarith
        exact Or.inr (Or.inl (int_mul_pi_eq_zero_of_cos_pos hαI hs hc_pos))
      · have hc2 : cos α ^ 2 = k / (2 * (k - 1)) := by
          have hfac := (mul_eq_zero.mp hzero).resolve_left hs
          exact (eq_div_iff hk1_pos.ne').mpr (by linarith)
        have hs2 : sin α ^ 2 = 1 - cos α ^ 2 := by linarith [cos_sq_add_sin_sq α]
        have hbracket : 2 * cos α ^ 2 - 1 + 2 * k * sin α ^ 2 = k - 1 := by
          rw [hs2, hc2]; field_simp [show k - 1 ≠ 0 by linarith]; ring
        rw [hbracket] at hpos
        have hc_pos : 0 < cos α := (mul_pos_iff_of_pos_right (by linarith)).mp hpos
        have hc_eq : cos α = cos α₀ := by
          rw [hcos_α₀, ← sqrt_sq hc_pos.le, hc2]
        rcases le_or_gt 0 α with h0 | hneg
        · exact Or.inr (Or.inr (Real.injOn_cos ⟨h0, hαI.2.le⟩
            ⟨hα₀_pos.le, by linarith [pi_pos]⟩ hc_eq))
        · have hneg_mem : -α ∈ Icc 0 π := ⟨by linarith, by linarith [hαI.1]⟩
          have heq := Real.injOn_cos hneg_mem ⟨hα₀_pos.le, by linarith [pi_pos]⟩
            (by rw [cos_neg]; exact hc_eq)
          exact Or.inl (by linarith)
    · rintro (rfl | rfl | rfl)
      · have hc2 : cos (-α₀) ^ 2 = k / (2 * (k - 1)) := by rw [cos_neg, hcos_α₀, hc₀_sq]
        have hs2 : sin (-α₀) ^ 2 = 1 - cos (-α₀) ^ 2 := by linarith [cos_sq_add_sin_sq (-α₀)]
        refine ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_, ?_⟩
        · have : 2 * (1 - k) * cos (-α₀) ^ 2 + k = 0 := by
            rw [hc2]; field_simp [show k - 1 ≠ 0 by linarith]; ring
          rw [this, mul_zero]
        · rw [hs2, hc2, cos_neg, hcos_α₀]
          have : 2 * (k / (2 * (k - 1))) - 1 + 2 * k * (1 - k / (2 * (k - 1))) = k - 1 := by
            field_simp [show k - 1 ≠ 0 by linarith]; ring
          rw [this]; exact mul_pos hc₀_pos (by linarith)
      · exact ⟨⟨by linarith [pi_pos], pi_pos⟩, by simp⟩
      · have hc2 : cos α₀ ^ 2 = k / (2 * (k - 1)) := by rw [hcos_α₀, hc₀_sq]
        have hs2 : sin α₀ ^ 2 = 1 - cos α₀ ^ 2 := by linarith [cos_sq_add_sin_sq α₀]
        refine ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_, ?_⟩
        · have : 2 * (1 - k) * cos α₀ ^ 2 + k = 0 := by
            rw [hc2]; field_simp [show k - 1 ≠ 0 by linarith]; ring
          rw [this, mul_zero]
        · rw [hs2, hc2, hcos_α₀]
          have : 2 * (k / (2 * (k - 1))) - 1 + 2 * k * (1 - k / (2 * (k - 1))) = k - 1 := by
            field_simp [show k - 1 ≠ 0 by linarith]; ring
          rw [this]; exact mul_pos hc₀_pos (by linarith)
  have hset : linearProngSetPlus 1 0 0 k = {-α₀, 0, α₀} := by
    ext α; rw [linearProngSetPlus_def, mem_ofPred_eq, diag_radial_plus_iff]
    exact (hradial α).trans (by simp only [mem_insert_iff, mem_singleton_iff])
  have hcard : (linearProngSetPlus 1 0 0 k).ncard = 3 := by
    rw [hset, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_singleton]
    · simp only [mem_singleton_iff]; linarith
    · simp only [mem_insert_iff, mem_singleton_iff]; push Not; exact ⟨by linarith, by linarith⟩
  exact ⟨hset, hcard, (ncard_linearProngSetMinus_eq (by linarith : (1 : ℝ) * k - 0 * 0 ≠ 0)).trans
    hcard⟩

/-- Linearization of `monstarMap` at the origin has `(a, b, c, d) = (1, 0, 0, 4)` ($\det = 4 > 0$)
and exhibits `3` distinct radial rays for both `thetaPlus` and `thetaMinus`. -/
theorem ncard_linearProngSet_monstar_linear :
    (linearProngSetPlus 1 0 0 4).ncard = 3 ∧ (linearProngSetMinus 1 0 0 4).ncard = 3 :=
  ⟨(linearProngSetPlus_diag_monstar (k := 4) (by norm_num)).2.1,
    (linearProngSetPlus_diag_monstar (k := 4) (by norm_num)).2.2⟩

end LinearClassification

end Papers.arxiv_2101_10387

end
