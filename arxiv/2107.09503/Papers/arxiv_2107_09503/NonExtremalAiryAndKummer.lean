module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Özlem Yeşiltaş, "Spin 1/2 Particle Dynamics
   Near Reissner-Nordstrom Black Holes: Extremal and Non-Extremal Cases", arXiv:2107.09503 (v1),
   https://arxiv.org/abs/2107.09503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09503.DiracRadialSystem
public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Non-Extremal Near-Origin Radial Dirac ODE, Airy and Kummer Solutions

Formalizes Section 3.1 (near-origin `(z15)`, Cases I and II, lines 207–305) of Özlem Yeşiltaş,
*Spin 1/2 Particle Dynamics Near Reissner-Nordstrom Black Holes: Extremal and Non-Extremal Cases*
(`arXiv:2107.09503v1`), under standard Lean axioms (`NonExtremalPhi1ODE`, Case I Airy reduction &
quantization, Case II Kummer reduction & repairs, and joint non-vacuity witness).
-/

public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2107_09503

/-! ### 1. Near-Origin Non-Extremal Radial Equation `(z15)` -/

/-- Near-origin limit `λ(r) = Q² / r²` of the non-extremal Reissner–Nordström metric function. -/
def nonExtremalNearOriginLambda (Q r : ℝ) : ℝ := Q ^ 2 / r ^ 2

theorem nonExtremalNearOriginLambda_def (Q : ℝ) :
    nonExtremalNearOriginLambda Q = fun r ↦ Q ^ 2 / r ^ 2 := by rfl
@[simp, grind =] theorem nonExtremalNearOriginLambda_apply (Q r : ℝ) :
    nonExtremalNearOriginLambda Q r = Q ^ 2 / r ^ 2 := by rfl
theorem nonExtremalNearOriginLambda_pos {Q r : ℝ} (hQ : Q ≠ 0) (hr : r ≠ 0) :
    0 < nonExtremalNearOriginLambda Q r := div_pos (sq_pos_of_ne_zero hQ) (sq_pos_of_ne_zero hr)
theorem sqrt_nonExtremalNearOriginLambda {Q r : ℝ} (hQ : 0 ≤ Q) (hr : 0 < r) :
    Real.sqrt (nonExtremalNearOriginLambda Q r) = Q / r := by
  rw [nonExtremalNearOriginLambda_apply, ← div_pow, Real.sqrt_sq (div_nonneg hQ hr.le)]
theorem hasDerivAt_nonExtremalNearOriginLambda {Q r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (nonExtremalNearOriginLambda Q) (-2 * Q ^ 2 / r ^ 3) r := by
  rw [nonExtremalNearOriginLambda_def]
  exact ((hasDerivAt_const r (Q ^ 2)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)).congr_deriv
    (by field_simp; ring)
theorem deriv_nonExtremalNearOriginLambda {Q r : ℝ} (hr : r ≠ 0) :
    deriv (nonExtremalNearOriginLambda Q) r = -2 * Q ^ 2 / r ^ 3 :=
  (hasDerivAt_nonExtremalNearOriginLambda hr).deriv
theorem contDiffAt_nonExtremalNearOriginLambda {Q r : ℝ} (hr : r ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n (nonExtremalNearOriginLambda Q) r := by
  rw [nonExtremalNearOriginLambda_def]
  exact contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero 2 hr)

/-- Near-origin second-order radial ODE `(z15)` (`main.tex` lines 208–214) for `φ₁` with
`λ(r) = Q² / r²` and `√λ(r) = Q / r`. -/
def NonExtremalPhi1ODE (E e m k Q : ℝ) (φ φ₁ : ℝ → ℝ) (r : ℝ) : Prop :=
  -deriv (deriv φ₁) r + ((2 * (E + e * φ r) + m * Q / r + e * r * deriv φ r) /
      (m * Q + (E + e * φ r) * r)) * deriv φ₁ r +
    (k ^ 2 / Q ^ 2 - k / (Q * r) + 2 * m * r ^ 2 * (m + r * (E + e * φ r) / Q) / Q ^ 2 -
      r ^ 2 * (m + r * (E + e * φ r) / Q) ^ 2 / Q ^ 2 -
      k * (E + e * φ r + e * r * deriv φ r) / (Q ^ 2 * (m + r * (E + e * φ r) / Q))) * φ₁ r = 0
theorem nonExtremalPhi1ODE_def (E e m k Q : ℝ) (φ φ₁ : ℝ → ℝ) (r : ℝ) :
    NonExtremalPhi1ODE E e m k Q φ φ₁ r = (-deriv (deriv φ₁) r +
      ((2 * (E + e * φ r) + m * Q / r + e * r * deriv φ r) /
        (m * Q + (E + e * φ r) * r)) * deriv φ₁ r +
      (k ^ 2 / Q ^ 2 - k / (Q * r) + 2 * m * r ^ 2 * (m + r * (E + e * φ r) / Q) / Q ^ 2 -
        r ^ 2 * (m + r * (E + e * φ r) / Q) ^ 2 / Q ^ 2 -
        k * (E + e * φ r + e * r * deriv φ r) /
          (Q ^ 2 * (m + r * (E + e * φ r) / Q))) * φ₁ r = 0) := by rfl

/-- Exact equivalence between `(z15)` and `RadialPhi1ODE` divided by `λ(r) = Q² / r²`
on `0 < Q, 0 < r`. -/
theorem nonExtremalPhi1ODE_iff_radialPhi1ODE {E e m k Q : ℝ} {φ φ₁ : ℝ → ℝ} {r : ℝ}
    (hQ : 0 < Q) (hr : 0 < r) (hU : diracU E e m φ (nonExtremalNearOriginLambda Q) r ≠ 0)
    (hφ : DifferentiableAt ℝ φ r) :
    NonExtremalPhi1ODE E e m k Q φ φ₁ r ↔ RadialPhi1ODE (nonExtremalNearOriginLambda Q)
      (diracU E e m φ (nonExtremalNearOriginLambda Q)) m k φ₁ r := by
  have hU_eq : diracU E e m φ (nonExtremalNearOriginLambda Q) =ᶠ[𝓝 r]
      fun s ↦ m + s * (E + e * φ s) / Q := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    rw [diracU_apply, sqrt_nonExtremalNearOriginLambda hQ.le hs]; field_simp [hQ.ne', hs.ne']; ring
  have hUd : deriv (diracU E e m φ (nonExtremalNearOriginLambda Q)) r =
      (E + e * φ r + e * r * deriv φ r) / Q :=
    (hU_eq.hasDerivAt_iff.mpr ((((hasDerivAt_id' r).mul ((hφ.hasDerivAt.const_mul e).const_add
      E)).div_const Q |>.const_add m).congr_deriv (by field_simp [hQ.ne']))).deriv
  have hUr := hU_eq.eq_of_nhds
  rw [nonExtremalPhi1ODE_def, radialPhi1ODE_def, sqrt_nonExtremalNearOriginLambda hQ.le hr,
    nonExtremalNearOriginLambda_apply, deriv_nonExtremalNearOriginLambda hr.ne', hUd, hUr]
  set Eφ := E + e * φ r; set dφ := deriv φ r; set D := m * Q + Eφ * r
  have hU_frac : m + r * Eφ / Q = D / Q := by dsimp only [D, Eφ]; field_simp [hQ.ne']
  have hden2 : D ≠ 0 := fun h0 ↦ hU (by rw [hUr, hU_frac, h0, zero_div])
  rw [hU_frac, show -(Q ^ 2 / r ^ 2) * deriv (deriv φ₁) r + ((Q ^ 2 / r ^ 2) *
        ((Eφ + e * r * dφ) / Q) / (D / Q) - (-2 * Q ^ 2 / r ^ 3) / 2) * deriv φ₁ r +
      (k ^ 2 / r ^ 2 - k * (Q / r) / r ^ 2 + 2 * m * (D / Q) - (D / Q) ^ 2 -
        k * (Q / r) * ((Eφ + e * r * dφ) / Q) / (r * (D / Q))) * φ₁ r =
      (Q ^ 2 / r ^ 2) * (-deriv (deriv φ₁) r + ((2 * Eφ + m * Q / r + e * r * dφ) / D) *
        deriv φ₁ r + (k ^ 2 / Q ^ 2 - k / (Q * r) + 2 * m * r ^ 2 * (D / Q) / Q ^ 2 -
        r ^ 2 * (D / Q) ^ 2 / Q ^ 2 - k * (Eφ + e * r * dφ) / (Q ^ 2 * (D / Q))) * φ₁ r) by
    field_simp [hQ.ne', hr.ne', hden2]; ring,
    mul_eq_zero, or_iff_right (div_ne_zero (pow_ne_zero 2 hQ.ne') (pow_ne_zero 2 hr.ne'))]

/-! ### 2. Section 3.1 Case I: Airy Solutions `(z16)–(z21)` and Table 1 -/

/-- Case I potential `(z17)`: `φ(r) = C₁ / r² - m Q / (e r) - E / e`. -/
def caseOnePhi (C₁ E e m Q r : ℝ) : ℝ := C₁ / r ^ 2 - m * Q / (e * r) - E / e
theorem caseOnePhi_def (C₁ E e m Q : ℝ) :
    caseOnePhi C₁ E e m Q = fun r ↦ C₁ / r ^ 2 - m * Q / (e * r) - E / e := by rfl
@[simp, grind =] theorem caseOnePhi_apply (C₁ E e m Q r : ℝ) :
    caseOnePhi C₁ E e m Q r = C₁ / r ^ 2 - m * Q / (e * r) - E / e := by rfl
theorem hasDerivAt_caseOnePhi {C₁ E e m Q r : ℝ} (he : e ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (caseOnePhi C₁ E e m Q) (-2 * C₁ / r ^ 3 + m * Q / (e * r ^ 2)) r := by
  rw [caseOnePhi_def]
  exact ((((hasDerivAt_const r C₁).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)).sub
    ((hasDerivAt_const r (m * Q)).div ((hasDerivAt_id' r).const_mul e)
      (mul_ne_zero he hr))).sub (hasDerivAt_const r (E / e))).congr_deriv
    (by field_simp [he, hr]; ring)
theorem deriv_caseOnePhi {C₁ E e m Q r : ℝ} (he : e ≠ 0) (hr : r ≠ 0) :
    deriv (caseOnePhi C₁ E e m Q) r = -2 * C₁ / r ^ 3 + m * Q / (e * r ^ 2) :=
  (hasDerivAt_caseOnePhi he hr).deriv
theorem contDiffAt_caseOnePhi {C₁ E e m Q r : ℝ} (he : e ≠ 0) (hr : r ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n (caseOnePhi C₁ E e m Q) r := by
  rw [caseOnePhi_def]
  exact (((contDiffAt_const (c := C₁)).div (contDiffAt_id.pow 2) (pow_ne_zero 2 hr)).sub
    ((contDiffAt_const (c := m * Q)).div (contDiffAt_const.mul contDiffAt_id)
      (mul_ne_zero he hr))).sub contDiffAt_const
theorem caseOnePhi_denom_eq {C₁ E e m Q r : ℝ} (he : e ≠ 0) (hr : r ≠ 0) :
    m * Q + (E + e * caseOnePhi C₁ E e m Q r) * r = e * C₁ / r := by
  rw [caseOnePhi_apply]; field_simp [he, hr]; ring

/-- Case I potential `(z17)` keeps `m Q + (E + e φ) r ≠ 0` and annihilates `(z16)`. -/
theorem caseOnePhi_kills_firstDeriv {C₁ E e m Q r : ℝ} (he : e ≠ 0) (hC₁ : C₁ ≠ 0) (hr : r ≠ 0) :
    m * Q + (E + e * caseOnePhi C₁ E e m Q r) * r ≠ 0 ∧
      (2 * (E + e * caseOnePhi C₁ E e m Q r) + m * Q / r +
          e * r * deriv (caseOnePhi C₁ E e m Q) r) /
        (m * Q + (E + e * caseOnePhi C₁ E e m Q r) * r) = 0 := by
  rw [deriv_caseOnePhi he hr, caseOnePhi_denom_eq he hr, caseOnePhi_apply]
  exact ⟨div_ne_zero (mul_ne_zero he hC₁) hr,
    div_eq_zero_iff.mpr (Or.inl (by field_simp [he, hr]; ring))⟩

/-- Case I reduced Airy-type radial ODE `(z18)` (`main.tex` line 229). -/
def CaseOneAiryODE (C₁ e m k Q : ℝ) (φ₁ : ℝ → ℝ) (r : ℝ) : Prop :=
  -deriv (deriv φ₁) r +
    (k ^ 2 / Q ^ 2 - e ^ 2 * C₁ ^ 2 / Q ^ 4 + 2 * e * m * C₁ / Q ^ 3 * r) * φ₁ r = 0
theorem caseOneAiryODE_def (C₁ e m k Q : ℝ) (φ₁ : ℝ → ℝ) (r : ℝ) :
    CaseOneAiryODE C₁ e m k Q φ₁ r = (-deriv (deriv φ₁) r + (k ^ 2 / Q ^ 2 -
      e ^ 2 * C₁ ^ 2 / Q ^ 4 + 2 * e * m * C₁ / Q ^ 3 * r) * φ₁ r = 0) := by rfl

/-- Substitution of `caseOnePhi` reduces `(z15)` identically to `(z18)` (`CaseOneAiryODE`). -/
theorem nonExtremalPhi1ODE_caseOnePhi_iff {C₁ E e m k Q : ℝ} {φ₁ : ℝ → ℝ} {r : ℝ}
    (hQ : 0 < Q) (he : e ≠ 0) (hC₁ : C₁ ≠ 0) (hr : r ≠ 0) :
    NonExtremalPhi1ODE E e m k Q (caseOnePhi C₁ E e m Q) φ₁ r ↔ CaseOneAiryODE C₁ e m k Q φ₁ r := by
  rw [nonExtremalPhi1ODE_def, caseOneAiryODE_def, (caseOnePhi_kills_firstDeriv he hC₁ hr).2,
    zero_mul, add_zero,
    show m + r * (E + e * caseOnePhi C₁ E e m Q r) / Q = e * C₁ / (Q * r) by
      rw [caseOnePhi_apply]; field_simp [hQ.ne', he, hr]; ring,
    show E + e * caseOnePhi C₁ E e m Q r + e * r * deriv (caseOnePhi C₁ E e m Q) r =
      -(e * C₁ / r ^ 2) by rw [caseOnePhi_apply, deriv_caseOnePhi he hr]; field_simp [he, hr]; ring,
    show k ^ 2 / Q ^ 2 - k / (Q * r) + 2 * m * r ^ 2 * (e * C₁ / (Q * r)) / Q ^ 2 -
      r ^ 2 * (e * C₁ / (Q * r)) ^ 2 / Q ^ 2 -
      k * -(e * C₁ / r ^ 2) / (Q ^ 2 * (e * C₁ / (Q * r))) =
      k ^ 2 / Q ^ 2 - e ^ 2 * C₁ ^ 2 / Q ^ 4 + 2 * e * m * C₁ / Q ^ 3 * r by
    field_simp [hQ.ne', he, hC₁, hr]; ring]

/-- Scaling parameter `α = (2 e m E)^(1/3) / Q` from `main.tex` line 231. -/
def caseOneAlpha (e m E Q : ℝ) : ℝ := (2 * e * m * E) ^ (1 / 3 : ℝ) / Q
theorem caseOneAlpha_def (e m E Q : ℝ) :
    caseOneAlpha e m E Q = (2 * e * m * E) ^ (1 / 3 : ℝ) / Q := by rfl
@[simp, grind =] theorem caseOneAlpha_apply (e m E Q : ℝ) :
    caseOneAlpha e m E Q = (2 * e * m * E) ^ (1 / 3 : ℝ) / Q := by rfl
theorem caseOneAlpha_pos {e m E Q : ℝ} (hpos : 0 < 2 * e * m * E) (hQ : 0 < Q) :
    0 < caseOneAlpha e m E Q := div_pos (Real.rpow_pos_of_pos hpos _) hQ
theorem caseOneAlpha_cube {e m E Q : ℝ} (hnn : 0 ≤ 2 * e * m * E) :
    caseOneAlpha e m E Q ^ 3 = 2 * e * m * E / Q ^ 3 := by
  rw [caseOneAlpha_apply, div_pow, ← Real.rpow_natCast ((2 * e * m * E) ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_mul hnn, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- Spectral shift parameter `ϵ² = (k² Q² - e² E²) / (Q⁴ α²)` from `main.tex` line 231. -/
def caseOneEpsSq (k Q e E α : ℝ) : ℝ := (k ^ 2 * Q ^ 2 - e ^ 2 * E ^ 2) / (Q ^ 4 * α ^ 2)
theorem caseOneEpsSq_def (k Q e E α : ℝ) :
    caseOneEpsSq k Q e E α = (k ^ 2 * Q ^ 2 - e ^ 2 * E ^ 2) / (Q ^ 4 * α ^ 2) := by rfl
@[simp, grind =] theorem caseOneEpsSq_apply (k Q e E α : ℝ) :
    caseOneEpsSq k Q e E α = (k ^ 2 * Q ^ 2 - e ^ 2 * E ^ 2) / (Q ^ 4 * α ^ 2) := by rfl

/-- Exact Airy reduction `(z18) ↔ (z19)` under `C₁ = E` and `z = α r + ϵ²`. -/
theorem caseOneAiryODE_iff_airy {e m E k Q α epsSq : ℝ} {ψ : ℝ → ℝ} {r : ℝ}
    (hQ : Q ≠ 0) (hα : 0 < α) (hα3 : α ^ 3 = 2 * e * m * E / Q ^ 3)
    (hϵ : epsSq = caseOneEpsSq k Q e E α) (hψ : ContDiffAt ℝ 2 ψ (α * r + epsSq)) :
    CaseOneAiryODE E e m k Q (fun s ↦ ψ (α * s + epsSq)) r ↔
      -deriv (deriv ψ) (α * r + epsSq) + (α * r + epsSq) * ψ (α * r + epsSq) = 0 := by
  have hd1 : deriv (fun s ↦ ψ (α * s + epsSq)) =ᶠ[𝓝 r] fun s ↦ α * deriv ψ (α * s + epsSq) :=
    ((by fun_prop : ContinuousAt (fun s ↦ α * s + epsSq) r).eventually
      (hψ.eventually_differentiableAt (by norm_num))).mono fun s hs ↦
        ((hs.hasDerivAt.comp s (((hasDerivAt_id' s).const_mul α).add_const epsSq)).congr_deriv
          (by ring)).deriv
  have h1 : HasDerivAt (deriv ψ ∘ fun x ↦ α * x + epsSq)
      (deriv (deriv ψ) (α * r + epsSq) * (α * 1)) r :=
    hψ.differentiableAt_deriv_two.hasDerivAt.comp r (((hasDerivAt_id' r).const_mul α).add_const _)
  have hd2 : HasDerivAt (fun s ↦ α * deriv ψ (α * s + epsSq))
      (α ^ 2 * deriv (deriv ψ) (α * r + epsSq)) r := (h1.const_mul α).congr_deriv (by ring)
  rw [caseOneAiryODE_def, (hd1.hasDerivAt_iff.mpr hd2).deriv, show k ^ 2 / Q ^ 2 -
      e ^ 2 * E ^ 2 / Q ^ 4 + 2 * e * m * E / Q ^ 3 * r = α ^ 2 * (α * r + epsSq) by
    rw [hϵ, caseOneEpsSq_apply, ← hα3]; field_simp [hQ, hα.ne']; ring,
    show -(α ^ 2 * deriv (deriv ψ) (α * r + epsSq)) +
      α ^ 2 * (α * r + epsSq) * ψ (α * r + epsSq) =
      α ^ 2 * (-deriv (deriv ψ) (α * r + epsSq) + (α * r + epsSq) * ψ (α * r + epsSq)) by ring,
    mul_eq_zero, or_iff_right (pow_ne_zero 2 hα.ne')]

/-- Every global solution of Airy's equation `(z19)` is uniquely `a * Ai(z) + b * Bi(z)`. -/
theorem caseOne_general_solution_span {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (hψ' : Differentiable ℝ (deriv ψ)) (hode : ∀ z : ℝ, -deriv (deriv ψ) z + z * ψ z = 0) :
    ψ ∈ Submodule.span ℝ ({Real.airyAi, Real.airyBi} : Set (ℝ → ℝ)) ∧
      ∃! ab : ℝ × ℝ, ∀ z : ℝ, ψ z = ab.1 * Real.airyAi z + ab.2 * Real.airyBi z :=
  have hode' : ∀ z : ℝ, deriv (deriv ψ) z = z * ψ z := fun z ↦ by linarith [hode z]
  ⟨(Real.mem_span_airyAi_airyBi_iff ψ).mpr ⟨hψ, hψ', hode'⟩,
    Real.existsUnique_airyAi_airyBi_of_deriv_deriv_eq hψ hψ' hode'⟩

/-- Linear lower bound `Bi(z) ≥ Bi(0) + Bi'(0) z` on `[0, ∞)`. -/
theorem airyBi_linear_lower_bound {z : ℝ} (hz : 0 ≤ z) :
    Real.airyBi 0 + deriv Real.airyBi 0 * z ≤ Real.airyBi z := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos; · simp
  have hd2 : Differentiable ℝ (deriv Real.airyBi) :=
    fun x ↦ (Real.contDiff_airyBi.contDiffAt.of_le (by simp)).differentiableAt_deriv_two
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (Real.contDiff_airyBi.continuous_deriv (by simp)).continuousOn hd2.differentiableOn
    fun x hx ↦ by
      rw [interior_Ici] at hx; rw [Real.deriv_deriv_airyBi]
      exact mul_nonneg hx.le (Real.airyBi_pos hx.le).le
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.airyBi (deriv Real.airyBi) hz_pos
    Real.continuous_airyBi.continuousOn fun x _ ↦ (Real.differentiable_airyBi x).hasDerivAt
  have h0c := hmono (le_refl 0) hc.1.le hc.1.le
  rw [hslope, sub_zero, le_div_iff₀ hz_pos] at h0c; linarith

/-- Divergence `Real.airyBi z → +∞` as `z → +∞`. -/
theorem tendsto_airyBi_atTop : Tendsto Real.airyBi atTop atTop :=
  tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun _ ↦ airyBi_linear_lower_bound)
    (tendsto_atTop_add_const_left atTop (Real.airyBi 0)
      (Tendsto.const_mul_atTop (Real.deriv_airyBi_pos le_rfl) tendsto_id))

/-- Any Airy combination `a * Ai(z) + b * Bi(z)` bounded as `z → +∞` has `b = 0`. -/
theorem caseOne_bi_unbounded {a b C R : ℝ}
    (hbd : ∀ z ≥ R, |a * Real.airyAi z + b * Real.airyBi z| ≤ C) : b = 0 := by
  by_contra hb
  have hAi : Tendsto (fun z ↦ |a * Real.airyAi z|) atTop (𝓝 0) := by
    simpa using (Real.tendsto_airyAi_atTop.const_mul a).abs
  have hlow : ∀ᶠ z in atTop, C + 1 ≤ |a * Real.airyAi z + b * Real.airyBi z| := by
    filter_upwards [(Tendsto.const_mul_atTop (abs_pos.mpr hb)
      tendsto_airyBi_atTop).eventually_ge_atTop (C + 2),
      hAi.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop (0 : ℝ)] with z hzBi hzAi hz0
    have htri := abs_add_le (a * Real.airyAi z + b * Real.airyBi z) (-(a * Real.airyAi z))
    rw [add_neg_cancel_comm, abs_neg, abs_mul, abs_of_pos (Real.airyBi_pos hz0)] at htri; linarith
  obtain ⟨z, hbig, hzR⟩ := (hlow.and (eventually_ge_atTop R)).exists; linarith [hbd z hzR]

/-- Boundary condition `Ai(α * 0 + ϵ²) = 0` holds iff `ϵ² = -Real.airyAiNegZero n` (`n ≥ 1`). -/
theorem caseOne_airy_boundary_quantization (α epsSq : ℝ) :
    Real.airyAi (α * 0 + epsSq) = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ epsSq = -Real.airyAiNegZero n := by
  rw [mul_zero, zero_add, show Real.airyAi epsSq = Real.airyAi (-(-epsSq)) by ring_nf,
    Real.airyAi_neg_eq_zero_iff]
  exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, by linarith⟩, fun ⟨n, hn, h⟩ ↦ ⟨n, hn, by linarith⟩⟩

/-- For `α ≥ 0` and `ϵ² > 0`, `Ai(α r + ϵ²) > 0` for all `r ≥ 0`. -/
theorem caseOne_airyAi_pos_of_pos_epsSq {α r epsSq : ℝ}
    (hα : 0 ≤ α) (hr : 0 ≤ r) (hϵ : 0 < epsSq) : 0 < Real.airyAi (α * r + epsSq) :=
  Real.airyAi_pos_of_nonneg (add_nonneg (mul_nonneg hα hr) hϵ.le)

/-- Strict monotonicity of the first seven negated Airy zeros in Table 1 (`main.tex` l.242–260). -/
theorem tableOne_airyZeros_strictMono :
    StrictMono (fun i : Fin 7 ↦ Real.airyAiNegZero (i.1 + 1)) :=
  fun _ _ hij ↦ Real.strictMono_airyAiNegZero (Nat.succ_lt_succ hij)

/-- Repaired `(z21)` algebraic equivalence: under `0 < Q` and `0 < 2 e m E`,
`caseOneEpsSq k Q e E (caseOneAlpha e m E Q) = ϵ² ↔ (k² Q² - e² E²)³ = 4 (ϵ²)³ e² m² Q⁶ E²`. -/
theorem caseOne_energy_polynomial_iff {e m E k Q epsSq : ℝ}
    (hQ : 0 < Q) (hpos : 0 < 2 * e * m * E) :
    caseOneEpsSq k Q e E (caseOneAlpha e m E Q) = epsSq ↔
      (k ^ 2 * Q ^ 2 - e ^ 2 * E ^ 2) ^ 3 = 4 * epsSq ^ 3 * e ^ 2 * m ^ 2 * Q ^ 6 * E ^ 2 := by
  have he : e ≠ 0 := fun h ↦ by simp [h] at hpos
  have hm : m ≠ 0 := fun h ↦ by simp [h] at hpos
  have hE : E ≠ 0 := fun h ↦ by simp [h] at hpos
  have hcube : caseOneEpsSq k Q e E (caseOneAlpha e m E Q) ^ 3 =
      (k ^ 2 * Q ^ 2 - e ^ 2 * E ^ 2) ^ 3 / (4 * e ^ 2 * m ^ 2 * Q ^ 6 * E ^ 2) := by
    rw [caseOneEpsSq_apply, div_pow, mul_pow, show (caseOneAlpha e m E Q ^ 2) ^ 3 =
      (caseOneAlpha e m E Q ^ 3) ^ 2 by ring, caseOneAlpha_cube hpos.le]
    field_simp [hQ.ne', he, hm, hE]; ring
  have hden : 4 * e ^ 2 * m ^ 2 * Q ^ 6 * E ^ 2 ≠ 0 := by positivity
  constructor
  · intro h; have hc := congrArg (· ^ 3) h; rw [hcube, div_eq_iff hden] at hc; linarith
  · intro h; apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    change _ ^ 3 = _; rw [hcube, div_eq_iff hden]; linarith

/-- Printed `(z21)` counterexample: `E₁ = 2 / √(1 + 9.3524 / 4)` at `k = 1, Q = 2, e = 1, m = 1`
does not yield `ϵ² = 2.33810`. -/
theorem caseOne_printed_z21_counterexample :
    let E₁ : ℝ := 2 / Real.sqrt (1 + 9.3524 / 4)
    caseOneEpsSq 1 2 1 E₁ (caseOneAlpha 1 1 E₁ 2) ≠ 2.33810 := by
  intro E₁ h
  have hE₁ : 0 < E₁ := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hsq : E₁ ^ 2 = 4 / (1 + 9.3524 / 4) := by
    dsimp only [E₁]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hp := (caseOne_energy_polynomial_iff (by norm_num) (by nlinarith)).mp h
  rw [show (1 ^ 2 * 2 ^ 2 - 1 ^ 2 * E₁ ^ 2) = 4 - E₁ ^ 2 by ring, hsq] at hp; norm_num at hp

/-- Existence of a positive real energy `E` (`|k Q| < |e E|`) solving the exact Case I
boundary-quantized sextic equation for every Airy zero `-Real.airyAiNegZero n` (`n ≥ 1`). -/
theorem exists_caseOne_energy_of_airyZero {e m k Q : ℝ} {n : ℕ}
    (he : e ≠ 0) (hm : m ≠ 0) (hQ : 0 < Q) (hn : 1 ≤ n) :
    ∃ E : ℝ, 0 < E ∧ |k * Q| < |e * E| ∧
      (k ^ 2 * Q ^ 2 - e ^ 2 * E ^ 2) ^ 3 =
        4 * (-Real.airyAiNegZero n) ^ 3 * e ^ 2 * m ^ 2 * Q ^ 6 * E ^ 2 := by
  let a := Real.airyAiNegZero n; have ha : 0 < a := Real.airyAiNegZero_pos hn
  by_cases hk : k = 0
  · let E := (4 * a ^ 3 * m ^ 2 * Q ^ 6 / e ^ 4) ^ (1 / 4 : ℝ)
    have hE : 0 < E := Real.rpow_pos_of_pos (by positivity) _
    have hE4 : E ^ 4 = 4 * a ^ 3 * m ^ 2 * Q ^ 6 / e ^ 4 := by
      dsimp only [E]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
        show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
    refine ⟨E, hE, by simp [hk, abs_pos.mpr he, abs_pos.mpr hE.ne'], ?_⟩
    rw [hk, zero_pow two_ne_zero, zero_mul, zero_sub,
      show (-(e ^ 2 * E ^ 2)) ^ 3 = -(e ^ 6 * E ^ 2 * E ^ 4) by ring, hE4]; field_simp [he]; ring
  · let P : ℝ → ℝ := fun E ↦
      (k ^ 2 * Q ^ 2 - e ^ 2 * E ^ 2) ^ 3 + 4 * a ^ 3 * e ^ 2 * m ^ 2 * Q ^ 6 * E ^ 2
    let E₀ := |k * Q| / |e|; let M := 32 * a ^ 3 * m ^ 2 * Q ^ 6 / e ^ 4
    let E₁ := max (2 * E₀ + 1) (M + 1)
    have hE₀ : 0 < E₀ := div_pos (abs_pos.mpr (mul_ne_zero hk hQ.ne')) (abs_pos.mpr he)
    have hP0 : 0 < P E₀ := by
      have hsq : e ^ 2 * E₀ ^ 2 = k ^ 2 * Q ^ 2 := by
        dsimp only [E₀]; rw [div_pow, sq_abs, sq_abs]; field_simp [he]
      dsimp only [P]; rw [hsq, sub_self]; norm_num; positivity
    have hkq : 0 ≤ k ^ 2 * Q ^ 2 := by positivity
    have hE₁_k : 2 * (k ^ 2 * Q ^ 2) ≤ e ^ 2 * E₁ ^ 2 := by
      have hle : 2 * |k * Q| ≤ |e| * E₁ := by
        rw [← div_le_iff₀' (abs_pos.mpr he), mul_div_assoc]
        linarith [le_max_left (2 * E₀ + 1) (M + 1)]
      rw [show k ^ 2 * Q ^ 2 = |k * Q| ^ 2 by rw [sq_abs]; ring,
        show e ^ 2 * E₁ ^ 2 = (|e| * E₁) ^ 2 by rw [mul_pow, sq_abs]]
      nlinarith [hle, abs_nonneg (k * Q)]
    have hP1 : P E₁ < 0 := by
      have hcube := (Odd.strictMono_pow (by decide : Odd 3)).monotone
        (by linarith : k ^ 2 * Q ^ 2 - e ^ 2 * E₁ ^ 2 ≤ -(e ^ 2 * E₁ ^ 2 / 2))
      have hM : M < E₁ ^ 4 := ((lt_add_one M).trans_le (le_max_right _ _)).trans_le
        (le_self_pow₀ ((le_add_of_nonneg_left (by positivity : 0 ≤ M)).trans (le_max_right _ _))
          (by norm_num))
      have hneg : -(e ^ 6 * E₁ ^ 6 / 8) + 4 * a ^ 3 * e ^ 2 * m ^ 2 * Q ^ 6 * E₁ ^ 2 < 0 := by
        rw [show -(e ^ 6 * E₁ ^ 6 / 8) + 4 * a ^ 3 * e ^ 2 * m ^ 2 * Q ^ 6 * E₁ ^ 2 =
          -(e ^ 6 * E₁ ^ 2 / 8) * (E₁ ^ 4 - M) by dsimp only [M]; field_simp [he]; ring]
        exact mul_neg_of_neg_of_pos (by linarith [show 0 < e ^ 6 * E₁ ^ 2 / 8 by positivity])
          (sub_pos.mpr hM)
      dsimp only [P]; linarith [show (-(e ^ 2 * E₁ ^ 2 / 2)) ^ 3 = -(e ^ 6 * E₁ ^ 6 / 8) by ring]
    obtain ⟨E, hE_mem, hPE⟩ := intermediate_value_Icc'
      (by linarith [le_max_left (2 * E₀ + 1) (M + 1)])
      (by fun_prop : Continuous P).continuousOn ⟨hP1.le, hP0.le⟩
    have hE_gt : E₀ < E := lt_of_le_of_ne hE_mem.1 fun h ↦ by rw [← h] at hPE; linarith
    refine ⟨E, hE₀.trans hE_gt, ?_, by dsimp only [P] at hPE; linear_combination hPE⟩
    rwa [abs_mul e E, abs_of_pos (hE₀.trans hE_gt), ← div_lt_iff₀' (abs_pos.mpr he)]

/-- Existence of a real energy `E` satisfying `0 < 2 e m E`, `|k Q| < |e E|`,
`caseOneEpsSq k Q e E (caseOneAlpha e m E Q) = -Real.airyAiNegZero n`, and
`Ai(caseOneEpsSq k Q e E (caseOneAlpha e m E Q)) = 0`. -/
theorem exists_caseOne_airyRoot_energy {e m k Q : ℝ} {n : ℕ}
    (he : e ≠ 0) (hm : m ≠ 0) (hQ : 0 < Q) (hn : 1 ≤ n) :
    ∃ E : ℝ, 0 < 2 * e * m * E ∧ |k * Q| < |e * E| ∧
      caseOneEpsSq k Q e E (caseOneAlpha e m E Q) = -Real.airyAiNegZero n ∧
      Real.airyAi (caseOneEpsSq k Q e E (caseOneAlpha e m E Q)) = 0 := by
  obtain ⟨E₀, _, h_abs0, hpoly0⟩ := exists_caseOne_energy_of_airyZero (k := k) he hm hQ hn
  rcases lt_or_gt_of_ne (mul_ne_zero he hm) with hem | hem
  · have hE : caseOneEpsSq k Q e (-E₀) (caseOneAlpha e m (-E₀) Q) = -Real.airyAiNegZero n :=
      (caseOne_energy_polynomial_iff hQ (by nlinarith)).mpr (by simpa using hpoly0)
    exact ⟨-E₀, by nlinarith, by simpa using h_abs0, hE,
      hE ▸ Real.airyAi_neg_airyAiNegZero hn⟩
  · have hE : caseOneEpsSq k Q e E₀ (caseOneAlpha e m E₀ Q) = -Real.airyAiNegZero n :=
      (caseOne_energy_polynomial_iff hQ (by nlinarith)).mpr hpoly0
    exact ⟨E₀, by nlinarith, h_abs0, hE,
      hE ▸ Real.airyAi_neg_airyAiNegZero hn⟩

/-- Existence of the `n`-th quantized real energy `E` (`0 < 2 e m E`, `|k Q| < |e E|`,
`ϵ² = -Real.airyAiNegZero n`) whose Airy mode `φ₁(r) = Ai(α r + ϵ²)` vanishes at `r = 0` and
solves both `NonExtremalPhi1ODE` `(z15)` and `RadialPhi1ODE` for all `0 < r`. -/
theorem exists_caseOne_airyRoot_solution {e m k Q : ℝ} {n : ℕ}
    (he : e ≠ 0) (hm : m ≠ 0) (hQ : 0 < Q) (hn : 1 ≤ n) :
    ∃ E : ℝ, 0 < 2 * e * m * E ∧ |k * Q| < |e * E| ∧
      let α := caseOneAlpha e m E Q
      let epsSq := caseOneEpsSq k Q e E α
      let φ₁ : ℝ → ℝ := fun r ↦ Real.airyAi (α * r + epsSq)
      epsSq = -Real.airyAiNegZero n ∧
      Real.airyAi (α * 0 + epsSq) = 0 ∧
      ∀ r : ℝ, 0 < r →
        NonExtremalPhi1ODE E e m k Q (caseOnePhi E E e m Q) φ₁ r ∧
        RadialPhi1ODE (nonExtremalNearOriginLambda Q)
          (diracU E e m (caseOnePhi E E e m Q) (nonExtremalNearOriginLambda Q)) m k φ₁ r := by
  obtain ⟨E, hpos, habs, hϵ, hroot⟩ := exists_caseOne_airyRoot_energy (k := k) he hm hQ hn
  have hE : E ≠ 0 := fun h ↦ by simp [h] at hpos
  refine ⟨E, hpos, habs, hϵ, by simpa using hroot, fun r hr ↦ ?_⟩
  have hAiry : CaseOneAiryODE E e m k Q
      (fun s ↦ Real.airyAi (caseOneAlpha e m E Q * s +
        caseOneEpsSq k Q e E (caseOneAlpha e m E Q))) r :=
    (caseOneAiryODE_iff_airy hQ.ne' (caseOneAlpha_pos hpos hQ) (caseOneAlpha_cube hpos.le) rfl
      (Real.contDiff_airyAi.contDiffAt.of_le (by simp))).mpr
      (by rw [Real.deriv_deriv_airyAi]; ring)
  have hNE : NonExtremalPhi1ODE E e m k Q (caseOnePhi E E e m Q)
      (fun s ↦ Real.airyAi (caseOneAlpha e m E Q * s +
        caseOneEpsSq k Q e E (caseOneAlpha e m E Q))) r :=
    (nonExtremalPhi1ODE_caseOnePhi_iff hQ he hE hr.ne').mpr hAiry
  have hU : diracU E e m (caseOnePhi E E e m Q) (nonExtremalNearOriginLambda Q) r ≠ 0 := by
    rw [diracU_apply, sqrt_nonExtremalNearOriginLambda hQ.le hr,
      show (E + e * caseOnePhi E E e m Q r) / (Q / r) + m = e * E / (Q * r) by
        rw [caseOnePhi_apply]; field_simp [hQ.ne', he, hr.ne']; ring]
    exact div_ne_zero (mul_ne_zero he hE) (mul_ne_zero hQ.ne' hr.ne')
  exact ⟨hNE, (nonExtremalPhi1ODE_iff_radialPhi1ODE hQ hr hU
    (contDiffAt_caseOnePhi he hr.ne').differentiableAt_one).mp hNE⟩

/-! ### 3. Section 3.1 Case II: Kummer Confluent Hypergeometric Solutions `(z16)–(z22)` -/

/-- Case II potential `(z17)` (`main.tex` line 274): `φ(r) = -E / e + C₁ / r`. -/
def caseTwoPhi (C₁ E e r : ℝ) : ℝ := -E / e + C₁ / r
theorem caseTwoPhi_def (C₁ E e : ℝ) : caseTwoPhi C₁ E e = fun r ↦ -E / e + C₁ / r := by rfl
@[simp, grind =] theorem caseTwoPhi_apply (C₁ E e r : ℝ) :
    caseTwoPhi C₁ E e r = -E / e + C₁ / r := by rfl
theorem hasDerivAt_caseTwoPhi {C₁ E e r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (caseTwoPhi C₁ E e) (-C₁ / r ^ 2) r := by
  rw [caseTwoPhi_def]
  exact ((hasDerivAt_const r (-E / e)).add ((hasDerivAt_inv hr).const_mul C₁)).congr_deriv
    (by field_simp [hr]; ring)
theorem deriv_caseTwoPhi {C₁ E e r : ℝ} (hr : r ≠ 0) :
    deriv (caseTwoPhi C₁ E e) r = -C₁ / r ^ 2 := (hasDerivAt_caseTwoPhi hr).deriv
theorem contDiffAt_caseTwoPhi {C₁ E e r : ℝ} (hr : r ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n (caseTwoPhi C₁ E e) r := by
  rw [caseTwoPhi_def]; exact contDiffAt_const.add (contDiffAt_const.div contDiffAt_id hr)

/-- Verification of `(z16)` (`main.tex` line 270): `caseTwoPhi` sets the first-derivative
coefficient in `(z15)` identically to `1 / r`. -/
theorem caseTwoPhi_eq_inv_r {C₁ E e m Q r : ℝ}
    (he : e ≠ 0) (hmQ : m * Q + e * C₁ ≠ 0) (hr : r ≠ 0) :
    (2 * (E + e * caseTwoPhi C₁ E e r) + m * Q / r + e * r * deriv (caseTwoPhi C₁ E e) r) /
      (m * Q + (E + e * caseTwoPhi C₁ E e r) * r) = 1 / r := by
  rw [deriv_caseTwoPhi hr, caseTwoPhi_apply]; field_simp [he, hr, hmQ]; ring

/-- Transformed Case II radial ODE `(z18)` (`main.tex` lines 278–279) under `φ₁ = y * exp μ * w`. -/
def CaseTwoTransODE (C₁ e m k Q : ℝ) (y μ w : ℝ → ℝ) (r : ℝ) : Prop :=
  -deriv (deriv w) r + (1 / r - 2 * deriv y r / y r - 2 * deriv μ r) * deriv w r +
    (k ^ 2 / Q ^ 2 - k / (Q * r) + (m ^ 2 * Q ^ 2 - e ^ 2 * C₁ ^ 2) / Q ^ 4 * r ^ 2 +
      deriv y r / (r * y r) + deriv μ r / r - 2 * deriv y r * deriv μ r / y r -
      deriv μ r ^ 2 - deriv (deriv y) r / y r - deriv (deriv μ) r) * w r = 0
theorem caseTwoTransODE_def (C₁ e m k Q : ℝ) (y μ w : ℝ → ℝ) (r : ℝ) :
    CaseTwoTransODE C₁ e m k Q y μ w r = (-deriv (deriv w) r +
      (1 / r - 2 * deriv y r / y r - 2 * deriv μ r) * deriv w r + (k ^ 2 / Q ^ 2 - k / (Q * r) +
        (m ^ 2 * Q ^ 2 - e ^ 2 * C₁ ^ 2) / Q ^ 4 * r ^ 2 + deriv y r / (r * y r) + deriv μ r / r -
        2 * deriv y r * deriv μ r / y r - deriv μ r ^ 2 - deriv (deriv y) r / y r -
        deriv (deriv μ) r) * w r = 0) := by rfl

private lemma deriv_deriv_mul_local {A v : ℝ → ℝ} {r : ℝ}
    (hA_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ A s) (hA' : DifferentiableAt ℝ (deriv A) r)
    (hv_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ v s) (hv' : DifferentiableAt ℝ (deriv v) r) :
    deriv (fun s ↦ A s * v s) r = deriv A r * v r + A r * deriv v r ∧
      deriv (deriv (fun s ↦ A s * v s)) r =
        deriv (deriv A) r * v r + 2 * deriv A r * deriv v r + A r * deriv (deriv v) r := by
  have heq : deriv (fun s ↦ A s * v s) =ᶠ[𝓝 r] fun s ↦ deriv A s * v s + A s * deriv v s := by
    filter_upwards [hA_nhd, hv_nhd] with s hAs hvs; exact (hAs.hasDerivAt.mul hvs.hasDerivAt).deriv
  have h2 : HasDerivAt (fun s ↦ deriv A s * v s + A s * deriv v s)
      (deriv (deriv A) r * v r + 2 * deriv A r * deriv v r + A r * deriv (deriv v) r) r :=
    ((hA'.hasDerivAt.mul hv_nhd.self_of_nhds.hasDerivAt).add
      (hA_nhd.self_of_nhds.hasDerivAt.mul hv'.hasDerivAt)).congr_deriv (by ring)
  exact ⟨heq.eq_of_nhds, (heq.hasDerivAt_iff.mpr h2).deriv⟩

/-- Exact equivalence between `(z15)` at `caseTwoPhi` and `CaseTwoTransODE` under
`φ₁(r) = y(r) exp(μ(r)) w(r)` (fixing the self-substitution typo in `main.tex` line 276). -/
theorem nonExtremalPhi1ODE_caseTwoPhi_iff_transODE {C₁ E e m k Q : ℝ} {y μ w : ℝ → ℝ} {r : ℝ}
    (hQ : Q ≠ 0) (he : e ≠ 0) (hmQ : m * Q + e * C₁ ≠ 0) (hr : r ≠ 0) (hy_ne : y r ≠ 0)
    (hy : ContDiffAt ℝ 2 y r) (hμ : ContDiffAt ℝ 2 μ r) (hw : ContDiffAt ℝ 2 w r) :
    NonExtremalPhi1ODE E e m k Q (caseTwoPhi C₁ E e) (fun s ↦ y s * Real.exp (μ s) * w s) r ↔
      CaseTwoTransODE C₁ e m k Q y μ w r := by
  let A : ℝ → ℝ := fun s ↦ y s * Real.exp (μ s)
  have hA_ne : A r ≠ 0 := mul_ne_zero hy_ne (Real.exp_pos (μ r)).ne'
  have hA_c2 : ContDiffAt ℝ 2 A r := hy.mul hμ.exp
  have hA_d1 : deriv A =ᶠ[𝓝 r] fun s ↦ (deriv y s + y s * deriv μ s) * Real.exp (μ s) := by
    filter_upwards [hy.eventually_differentiableAt (by norm_num),
      hμ.eventually_differentiableAt (by norm_num)] with s hys hμs
    exact ((hys.hasDerivAt.mul hμs.hasDerivAt.exp).congr_deriv (by ring)).deriv
  have h1 : HasDerivAt (fun s ↦ deriv y s + y s * deriv μ s)
      (deriv (deriv y) r + (deriv y r * deriv μ r + y r * deriv (deriv μ) r)) r :=
    hy.differentiableAt_deriv_two.hasDerivAt.add
      ((hy.differentiableAt (by norm_num)).hasDerivAt.mul hμ.differentiableAt_deriv_two.hasDerivAt)
  have hA_d2 : HasDerivAt (fun s ↦ (deriv y s + y s * deriv μ s) * Real.exp (μ s))
      ((deriv (deriv y) r + 2 * deriv y r * deriv μ r +
        y r * (deriv μ r ^ 2 + deriv (deriv μ) r)) * Real.exp (μ r)) r :=
    (h1.mul (hμ.differentiableAt (by norm_num)).hasDerivAt.exp).congr_deriv (by ring)
  have hprod := deriv_deriv_mul_local (hA_c2.eventually_differentiableAt (by norm_num))
    hA_c2.differentiableAt_deriv_two (hw.eventually_differentiableAt (by norm_num))
    hw.differentiableAt_deriv_two
  rw [nonExtremalPhi1ODE_def, caseTwoTransODE_def]
  change -deriv (deriv (fun s ↦ A s * w s)) r + _ * deriv (fun s ↦ A s * w s) r +
      _ * (A r * w r) = 0 ↔ _
  rw [caseTwoPhi_eq_inv_r he hmQ hr,
    show m + r * (E + e * caseTwoPhi C₁ E e r) / Q = (m * Q + e * C₁) / Q by
      rw [caseTwoPhi_apply]; field_simp [hQ, he, hr]; ring,
    show E + e * caseTwoPhi C₁ E e r + e * r * deriv (caseTwoPhi C₁ E e) r = 0 by
      rw [caseTwoPhi_apply, deriv_caseTwoPhi hr]; field_simp [he, hr]; ring,
    mul_zero, zero_div, sub_zero, hprod.1, hprod.2, hA_d1.eq_of_nhds,
    (hA_d1.hasDerivAt_iff.mpr hA_d2).deriv]
  set y1 := deriv y r; set y2 := deriv (deriv y) r; set μ1 := deriv μ r
  set μ2 := deriv (deriv μ) r; set w1 := deriv w r; set w2 := deriv (deriv w) r
  rw [show -((y2 + 2 * y1 * μ1 + y r * (μ1 ^ 2 + μ2)) * Real.exp (μ r) * w r +
        2 * ((y1 + y r * μ1) * Real.exp (μ r)) * w1 + A r * w2) +
      1 / r * ((y1 + y r * μ1) * Real.exp (μ r) * w r + A r * w1) +
      (k ^ 2 / Q ^ 2 - k / (Q * r) + 2 * m * r ^ 2 * ((m * Q + e * C₁) / Q) / Q ^ 2 -
        r ^ 2 * ((m * Q + e * C₁) / Q) ^ 2 / Q ^ 2) * (A r * w r) =
      A r * (-w2 + (1 / r - 2 * y1 / y r - 2 * μ1) * w1 + (k ^ 2 / Q ^ 2 - k / (Q * r) +
        (m ^ 2 * Q ^ 2 - e ^ 2 * C₁ ^ 2) / Q ^ 4 * r ^ 2 + y1 / (r * y r) + μ1 / r -
        2 * y1 * μ1 / y r - μ1 ^ 2 - y2 / y r - μ2) * w r) by
    dsimp only [A]; field_simp [hQ, hr, hy_ne]; ring, mul_eq_zero, or_iff_right hA_ne]

/-- Integrating factor `y(r) = r^((1 - b₂)/2) * exp(-(b₁ r / 2 + μ(r)))` from `(z19)`. -/
def caseTwoY (b₁ b₂ : ℝ) (μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ ((1 - b₂) / 2) * Real.exp (-(b₁ * r / 2 + μ r))
theorem caseTwoY_def (b₁ b₂ : ℝ) (μ : ℝ → ℝ) :
    caseTwoY b₁ b₂ μ = fun r ↦ r ^ ((1 - b₂) / 2) * Real.exp (-(b₁ * r / 2 + μ r)) := by rfl
@[simp, grind =] theorem caseTwoY_apply (b₁ b₂ : ℝ) (μ : ℝ → ℝ) (r : ℝ) :
    caseTwoY b₁ b₂ μ r = r ^ ((1 - b₂) / 2) * Real.exp (-(b₁ * r / 2 + μ r)) := by rfl
theorem caseTwoY_pos {b₁ b₂ : ℝ} {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) : 0 < caseTwoY b₁ b₂ μ r :=
  mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)
theorem caseTwoY_mul_exp (b₁ b₂ : ℝ) (μ : ℝ → ℝ) (r : ℝ) :
    caseTwoY b₁ b₂ μ r * Real.exp (μ r) = r ^ ((1 - b₂) / 2) * Real.exp (-(b₁ * r / 2)) := by
  rw [caseTwoY_apply, mul_assoc, ← Real.exp_add]; congr 2; ring
theorem hasDerivAt_caseTwoY {b₁ b₂ : ℝ} {μ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hμ : DifferentiableAt ℝ μ r) :
    HasDerivAt (caseTwoY b₁ b₂ μ)
      (((1 - b₂) / (2 * r) - b₁ / 2 - deriv μ r) * caseTwoY b₁ b₂ μ r) r := by
  have hp : HasDerivAt (fun s ↦ s ^ ((1 - b₂) / 2))
      (((1 - b₂) / 2) * r ^ ((1 - b₂) / 2 - 1)) r := Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have he : HasDerivAt (fun s ↦ Real.exp (-(b₁ * s / 2 + μ s)))
      ((-(b₁ / 2 + deriv μ r)) * Real.exp (-(b₁ * r / 2 + μ r))) r := by
    simpa [mul_comm] using
      ((((hasDerivAt_id' r).const_mul b₁).div_const 2).add hμ.hasDerivAt).neg.exp
  refine (hp.mul he).congr_deriv ?_
  rw [Real.rpow_sub hr, Real.rpow_one, caseTwoY_apply]; field_simp [hr.ne']; ring
theorem contDiffAt_caseTwoY {b₁ b₂ : ℝ} {μ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hμ : ContDiffAt ℝ 2 μ r) : ContDiffAt ℝ 2 (caseTwoY b₁ b₂ μ) r :=
  (contDiffAt_id.rpow contDiffAt_const hr.ne').mul
    ((((contDiffAt_const.mul contDiffAt_id).div_const 2).add hμ).neg.exp)

/-- Repaired `(z18)` first-derivative coefficient (`main.tex` line 283): `1/r - 2 y'/y - 2 μ'`
equals `+(b₁ + b₂ / r)` (not `-(b₁ + b₂ / r)`). -/
theorem caseTwo_repaired_firstDeriv_coeff {b₁ b₂ : ℝ} {μ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hμ : DifferentiableAt ℝ μ r) :
    1 / r - 2 * deriv (caseTwoY b₁ b₂ μ) r / caseTwoY b₁ b₂ μ r - 2 * deriv μ r = b₁ + b₂ / r := by
  rw [(hasDerivAt_caseTwoY hr hμ).deriv]
  have hy_ne : caseTwoY b₁ b₂ μ r ≠ 0 := (caseTwoY_pos hr).ne'; field_simp [hr.ne', hy_ne]; ring

/-- Case II pre-Kummer radial ODE `(z20)` (`main.tex` lines 291–292). -/
def CaseTwoKummerPreODE (b₁ b₂ C₁ e m k Q : ℝ) (w : ℝ → ℝ) (r : ℝ) : Prop :=
  -r * deriv (deriv w) r + (b₂ + b₁ * r) * deriv w r +
    (-b₁ * b₂ / 2 - k / Q + (1 - b₂) * (3 + b₂) / (4 * r) + (-b₁ ^ 2 / 4 + k ^ 2 / Q ^ 2) * r +
      (m ^ 2 / Q ^ 2 - e ^ 2 * C₁ ^ 2 / Q ^ 4) * r ^ 3) * w r = 0
theorem caseTwoKummerPreODE_def (b₁ b₂ C₁ e m k Q : ℝ) (w : ℝ → ℝ) (r : ℝ) :
    CaseTwoKummerPreODE b₁ b₂ C₁ e m k Q w r = (-r * deriv (deriv w) r + (b₂ + b₁ * r) * deriv w r +
      (-b₁ * b₂ / 2 - k / Q + (1 - b₂) * (3 + b₂) / (4 * r) + (-b₁ ^ 2 / 4 + k ^ 2 / Q ^ 2) * r +
        (m ^ 2 / Q ^ 2 - e ^ 2 * C₁ ^ 2 / Q ^ 4) * r ^ 3) * w r = 0) := by rfl

/-- Exact equivalence `(z18) ↔ (z20)` (`main.tex` lines 278–292) under `caseTwoY`. -/
theorem caseTwoTransODE_caseTwoY_iff {b₁ b₂ C₁ e m k Q : ℝ} {μ w : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hμ : ContDiffAt ℝ 2 μ r) :
    CaseTwoTransODE C₁ e m k Q (caseTwoY b₁ b₂ μ) μ w r ↔
      CaseTwoKummerPreODE b₁ b₂ C₁ e m k Q w r := by
  have hd1 : deriv (caseTwoY b₁ b₂ μ) =ᶠ[𝓝 r]
      fun s ↦ ((1 - b₂) / (2 * s) - b₁ / 2 - deriv μ s) * caseTwoY b₁ b₂ μ s := by
    filter_upwards [isOpen_Ioi.mem_nhds hr, hμ.eventually_differentiableAt (by norm_num)] with
      s hs hμs; exact (hasDerivAt_caseTwoY hs hμs).deriv
  have hcoeff : HasDerivAt (fun s ↦ (1 - b₂) / (2 * s) - b₁ / 2 - deriv μ s)
      (-(1 - b₂) / (2 * r ^ 2) - deriv (deriv μ) r) r :=
    ((((hasDerivAt_const r (1 - b₂)).div ((hasDerivAt_id' r).const_mul 2)
      (mul_ne_zero two_ne_zero hr.ne')).sub (hasDerivAt_const r (b₁ / 2))).sub
      hμ.differentiableAt_deriv_two.hasDerivAt).congr_deriv (by field_simp [hr.ne']; ring)
  have hy2 : deriv (deriv (caseTwoY b₁ b₂ μ)) r = (-(1 - b₂) / (2 * r ^ 2) - deriv (deriv μ) r +
      ((1 - b₂) / (2 * r) - b₁ / 2 - deriv μ r) ^ 2) * caseTwoY b₁ b₂ μ r := by
    rw [(hd1.hasDerivAt_iff.mpr (hcoeff.mul (hasDerivAt_caseTwoY (b₁ := b₁) (b₂ := b₂) hr
      (hμ.differentiableAt (by norm_num))))).deriv]; ring
  have hy_ne : caseTwoY b₁ b₂ μ r ≠ 0 := (caseTwoY_pos hr).ne'
  have hc2 : ∀ X : ℝ, X + deriv (caseTwoY b₁ b₂ μ) r / (r * caseTwoY b₁ b₂ μ r) +
      deriv μ r / r - 2 * deriv (caseTwoY b₁ b₂ μ) r * deriv μ r / caseTwoY b₁ b₂ μ r -
      deriv μ r ^ 2 - deriv (deriv (caseTwoY b₁ b₂ μ)) r / caseTwoY b₁ b₂ μ r -
      deriv (deriv μ) r = X + ((1 - b₂) * (3 + b₂) / (4 * r ^ 2) - b₁ * b₂ / (2 * r) -
      b₁ ^ 2 / 4) := fun X ↦ by rw [hd1.eq_of_nhds, hy2]; field_simp [hr.ne', hy_ne]; ring
  rw [caseTwoTransODE_def, caseTwoKummerPreODE_def,
    caseTwo_repaired_firstDeriv_coeff hr (hμ.differentiableAt (by norm_num)), hc2]
  have hmul : -r * deriv (deriv w) r + (b₂ + b₁ * r) * deriv w r +
      (-b₁ * b₂ / 2 - k / Q + (1 - b₂) * (3 + b₂) / (4 * r) + (-b₁ ^ 2 / 4 + k ^ 2 / Q ^ 2) * r +
        (m ^ 2 / Q ^ 2 - e ^ 2 * C₁ ^ 2 / Q ^ 4) * r ^ 3) * w r =
      r * (-deriv (deriv w) r + (b₁ + b₂ / r) * deriv w r +
        (k ^ 2 / Q ^ 2 - k / (Q * r) + (m ^ 2 * Q ^ 2 - e ^ 2 * C₁ ^ 2) / Q ^ 4 * r ^ 2 +
          ((1 - b₂) * (3 + b₂) / (4 * r ^ 2) - b₁ * b₂ / (2 * r) - b₁ ^ 2 / 4)) * w r) := by
    by_cases hQ : Q = 0 <;> [simp [hQ]; skip] <;> field_simp [hr.ne'] <;> ring
  rw [hmul, mul_eq_zero, or_iff_right hr.ne']

/-- Repaired `(z21)–(z22)` parameter specialization (`C₁ = Q m / e`,
`a = -(b₁ b₂ / 2 + k / Q) = (3 - sgn) / 2 ∈ {1, 2}`): `CaseTwoKummerPreODE` becomes
`r w'' + (3 - r) w' - a w = 0`. -/
theorem caseTwoKummerPreODE_repaired_iff {C₁ e m k Q sgn : ℝ} {w : ℝ → ℝ} {r : ℝ}
    (hQ : Q ≠ 0) (he : e ≠ 0) (hsgn : sgn = 1 ∨ sgn = -1)
    (hk : k = sgn * Q / 2) (hC₁ : C₁ = Q * m / e) :
    CaseTwoKummerPreODE 1 (-3) C₁ e m k Q w r ↔
      r * deriv (deriv w) r + (3 - r) * deriv w r - ((3 - sgn) / 2) * w r = 0 := by
  have hs1 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  rw [caseTwoKummerPreODE_def, hk, hC₁, show -r * deriv (deriv w) r + (-3 + 1 * r) * deriv w r +
      (-1 * -3 / 2 - sgn * Q / 2 / Q + (1 - -3) * (3 + -3) / (4 * r) +
        (-(1 ^ 2) / 4 + (sgn * Q / 2) ^ 2 / Q ^ 2) * r +
        (m ^ 2 / Q ^ 2 - e ^ 2 * (Q * m / e) ^ 2 / Q ^ 4) * r ^ 3) * w r =
      -(r * deriv (deriv w) r + (3 - r) * deriv w r - ((3 - sgn) / 2) * w r) by
    rw [show (sgn * Q / 2) ^ 2 / Q ^ 2 = 1 / 4 by
        rw [div_pow, mul_pow, hs1, one_mul]; field_simp; norm_num,
      show e ^ 2 * (Q * m / e) ^ 2 / Q ^ 4 = m ^ 2 / Q ^ 2 by
        rw [div_pow, mul_pow]; field_simp [he, hQ]]; field_simp [hQ]; ring,
    neg_eq_zero]

private lemma caseTwo_kummerM_nonExtremalPhi1ODE_iff {E e m k Q C₁ a r : ℝ}
    (hQ : Q ≠ 0) (he : e ≠ 0) (hmQ : m * Q + e * C₁ ≠ 0) (hr : 0 < r) :
    NonExtremalPhi1ODE E e m k Q (caseTwoPhi C₁ E e)
        (fun s ↦ s ^ 2 * Real.exp (-s / 2) * Real.kummerM a 3 s) r ↔
      CaseTwoKummerPreODE 1 (-3) C₁ e m k Q (Real.kummerM a 3) r := by
  have hb3 : ∀ n : ℕ, (3 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hphi_eq : (fun s ↦ s ^ 2 * Real.exp (-s / 2) * Real.kummerM a 3 s) =ᶠ[𝓝 r]
      (fun s ↦ caseTwoY 1 (-3) (fun _ ↦ 0) s * Real.exp 0 * Real.kummerM a 3 s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s _
    rw [caseTwoY_apply, show (1 - (-3 : ℝ)) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    simp only [Real.exp_zero, mul_one, add_zero]; ring_nf
  rw [nonExtremalPhi1ODE_def, hphi_eq.deriv.eq_of_nhds, hphi_eq.deriv.deriv_eq, hphi_eq.eq_of_nhds,
    ← nonExtremalPhi1ODE_def, nonExtremalPhi1ODE_caseTwoPhi_iff_transODE hQ he hmQ hr.ne'
      (caseTwoY_pos hr).ne' (contDiffAt_caseTwoY hr contDiffAt_const) contDiffAt_const
      ((Real.contDiff_kummerM a hb3).contDiffAt.of_le (by simp)),
    caseTwoTransODE_caseTwoY_iff hr contDiffAt_const]

/-- Repaired Case II Kummer solution `(z22)`: for `0 < Q`, `e ≠ 0`, `m ≠ 0`, `0 < r`,
`k = sgn * Q / 2`, `C₁ = Q m / e`, `a = (3 - sgn) / 2 ∈ {1, 2}`,
`r ↦ r² exp(-r / 2) M(a, 3, r)` solves `(z15)`. -/
theorem caseTwo_kummerM_solves_nonExtremalPhi1ODE
    {E e m k Q C₁ sgn : ℝ} {r : ℝ} (hQ : 0 < Q) (he : e ≠ 0) (hm : m ≠ 0)
    (hr : 0 < r) (hsgn : sgn = 1 ∨ sgn = -1) (hk : k = sgn * Q / 2) (hC₁ : C₁ = Q * m / e) :
    NonExtremalPhi1ODE E e m k Q (caseTwoPhi C₁ E e)
      (fun s ↦ s ^ 2 * Real.exp (-s / 2) * Real.kummerM ((3 - sgn) / 2) 3 s) r := by
  have hmQ : m * Q + e * C₁ ≠ 0 := by
    rw [hC₁, mul_div_cancel₀ _ he, show m * Q + Q * m = 2 * m * Q by ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hm) hQ.ne'
  rw [caseTwo_kummerM_nonExtremalPhi1ODE_iff hQ.ne' he hmQ hr,
    caseTwoKummerPreODE_repaired_iff hQ.ne' he hsgn hk hC₁]
  exact Real.kummerM_ode ((3 - sgn) / 2) (fun n ↦ by positivity) r

/-- Repaired Case II Kummer solution solves `RadialPhi1ODE` for all `0 < r`. -/
theorem caseTwo_kummerM_solves_radialPhi1ODE
    {E e m k Q C₁ sgn : ℝ} {r : ℝ} (hQ : 0 < Q) (he : e ≠ 0) (hm : m ≠ 0)
    (hr : 0 < r) (hsgn : sgn = 1 ∨ sgn = -1) (hk : k = sgn * Q / 2) (hC₁ : C₁ = Q * m / e) :
    RadialPhi1ODE (nonExtremalNearOriginLambda Q)
      (diracU E e m (caseTwoPhi C₁ E e) (nonExtremalNearOriginLambda Q)) m k
      (fun s ↦ s ^ 2 * Real.exp (-s / 2) * Real.kummerM ((3 - sgn) / 2) 3 s) r := by
  have hmQ : m * Q + e * C₁ ≠ 0 := by
    rw [hC₁, mul_div_cancel₀ _ he, show m * Q + Q * m = 2 * m * Q by ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hm) hQ.ne'
  have hU : diracU E e m (caseTwoPhi C₁ E e) (nonExtremalNearOriginLambda Q) r ≠ 0 := by
    rw [diracU_apply, sqrt_nonExtremalNearOriginLambda hQ.le hr, caseTwoPhi_apply,
      show (E + e * (-E / e + C₁ / r)) / (Q / r) + m = (m * Q + e * C₁) / Q by
        field_simp [hQ.ne', he, hr.ne']; ring]
    exact div_ne_zero hmQ hQ.ne'
  exact (nonExtremalPhi1ODE_iff_radialPhi1ODE hQ hr hU
    (contDiffAt_caseTwoPhi hr.ne').differentiableAt_one).mp
    (caseTwo_kummerM_solves_nonExtremalPhi1ODE hQ he hm hr hsgn hk hC₁)

/-- Degeneracy of the negative sign branch `C₁ = -(Q m / e)` in Case II: `m Q + e C₁ = 0`, so
the `(z15)` denominator `m Q + (E + e φ(r)) r` vanishes identically and `U(r) ≡ 0`. -/
theorem caseTwo_neg_branch_degenerate {E e m Q r : ℝ} (hQ : 0 < Q) (he : e ≠ 0) (hr : 0 < r) :
    let C₁ := -(Q * m / e)
    m * Q + e * C₁ = 0 ∧
      m * Q + (E + e * caseTwoPhi C₁ E e r) * r = 0 ∧
      diracU E e m (caseTwoPhi C₁ E e) (nonExtremalNearOriginLambda Q) r = 0 := by
  intro C₁
  refine ⟨by dsimp only [C₁]; field_simp [he]; ring, ?_, ?_⟩
  · rw [caseTwoPhi_apply]; dsimp only [C₁]; field_simp [he, hr.ne']; ring
  · rw [diracU_apply, sqrt_nonExtremalNearOriginLambda hQ.le hr, caseTwoPhi_apply]
    dsimp only [C₁]; field_simp [hQ.ne', he, hr.ne']; ring

/-- Printed `(z21)–(z22)` counterexample: with printed `C₁ = Q² m / e = 4` and `a = -1`
at `E = 1, e = 1, m = 1, k = 1, Q = 2, r = 1`, `r² exp(-r / 2) M(-1, 3, r)` fails `(z15)`. -/
theorem caseTwo_printed_z21_counterexample :
    ¬ NonExtremalPhi1ODE 1 1 1 1 2 (caseTwoPhi 4 1 1)
      (fun s ↦ s ^ 2 * Real.exp (-s / 2) * Real.kummerM (-1) 3 s) 1 := by
  rw [caseTwo_kummerM_nonExtremalPhi1ODE_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), caseTwoKummerPreODE_def]
  have hb3 : ∀ n : ℕ, (3 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hd1 : deriv (Real.kummerM (-1) 3) = fun _ : ℝ ↦ (-1 / 3 : ℝ) := by
    ext s; rw [Real.deriv_kummerM (-1) hb3]
    simp [show (-1 : ℝ) + 1 = 0 by norm_num, Real.kummerM_zero_left]
  have hd2 : deriv (deriv (Real.kummerM (-1) 3)) 1 = 0 := by rw [hd1]; simp
  have hval : Real.kummerM (-1) 3 1 = 2 / 3 := by
    have hode := Real.kummerM_ode (-1) hb3 1; rw [hd2, hd1] at hode; linarith
  rw [hd2, hd1, hval]; norm_num

/-! ### 4. Joint Non-Vacuity Witness -/

/-- Explicit non-vacuity witness at `Q = 2, e = 1, m = 1, k = 1, r = 1` exhibiting joint
solutions for both Case I (Airy `Ai` + quantized energy) and Case II (Kummer `₁F₁(1, 3, r)`). -/
theorem nonExtremalAiryAndKummer_nonvacuous_witness :
    let α := caseOneAlpha 1 1 1 2; let epsSq := caseOneEpsSq 1 2 1 1 α
    CaseOneAiryODE 1 1 1 1 2 (fun s ↦ Real.airyAi (α * s + epsSq)) 1 ∧
      NonExtremalPhi1ODE 1 1 1 1 2 (caseOnePhi 1 1 1 1 2)
        (fun s ↦ Real.airyAi (α * s + epsSq)) 1 ∧
      RadialPhi1ODE (nonExtremalNearOriginLambda 2)
        (diracU 1 1 1 (caseOnePhi 1 1 1 1 2) (nonExtremalNearOriginLambda 2)) 1 1
        (fun s ↦ Real.airyAi (α * s + epsSq)) 1 ∧
      (∃ E₁ : ℝ, 0 < E₁ ∧ |(1 : ℝ) * 2| < |1 * E₁| ∧
        let α₁ := caseOneAlpha 1 1 E₁ 2
        let epsSq₁ := caseOneEpsSq 1 2 1 E₁ α₁
        let φ₁ : ℝ → ℝ := fun r ↦ Real.airyAi (α₁ * r + epsSq₁)
        epsSq₁ = -Real.airyAiNegZero 1 ∧
        Real.airyAi (α₁ * 0 + epsSq₁) = 0 ∧
        ∀ r : ℝ, 0 < r →
          NonExtremalPhi1ODE E₁ 1 1 1 2 (caseOnePhi E₁ E₁ 1 1 2) φ₁ r ∧
          RadialPhi1ODE (nonExtremalNearOriginLambda 2)
            (diracU E₁ 1 1 (caseOnePhi E₁ E₁ 1 1 2) (nonExtremalNearOriginLambda 2))
            1 1 φ₁ r) ∧
      NonExtremalPhi1ODE 1 1 1 1 2 (caseTwoPhi 2 1 1)
        (fun s ↦ s ^ 2 * Real.exp (-s / 2) * Real.kummerM 1 3 s) 1 ∧
      RadialPhi1ODE (nonExtremalNearOriginLambda 2)
        (diracU 1 1 1 (caseTwoPhi 2 1 1) (nonExtremalNearOriginLambda 2)) 1 1
        (fun s ↦ s ^ 2 * Real.exp (-s / 2) * Real.kummerM 1 3 s) 1 := by
  intro α epsSq; have hQ : (0 : ℝ) < 2 := by norm_num
  have h2 : (0 : ℝ) < 2 * 1 * 1 * 1 := by norm_num
  have hC1 : CaseOneAiryODE 1 1 1 1 2 (fun s ↦ Real.airyAi (α * s + epsSq)) 1 :=
    (caseOneAiryODE_iff_airy (by norm_num) (caseOneAlpha_pos h2 hQ) (caseOneAlpha_cube h2.le) rfl
      (Real.contDiff_airyAi.contDiffAt.of_le (by simp))).mpr (by rw [Real.deriv_deriv_airyAi]; ring)
  have hNE1 :=
    (nonExtremalPhi1ODE_caseOnePhi_iff (E := 1) hQ one_ne_zero one_ne_zero one_ne_zero).mpr hC1
  have hU1 : diracU 1 1 1 (caseOnePhi 1 1 1 1 2) (nonExtremalNearOriginLambda 2) 1 ≠ 0 := by
    rw [diracU_apply, sqrt_nonExtremalNearOriginLambda hQ.le one_pos, caseOnePhi_apply]; norm_num
  have hR1 := (nonExtremalPhi1ODE_iff_radialPhi1ODE hQ one_pos hU1
    (contDiffAt_caseOnePhi one_ne_zero one_ne_zero).differentiableAt_one).mp hNE1
  obtain ⟨E₁, hE₁_pos2, hE₁_abs, hE₁_eps, hE₁_root, hE₁_sol⟩ :=
    exists_caseOne_airyRoot_solution (k := 1) one_ne_zero one_ne_zero hQ (n := 1) le_rfl
  have h1 : ((3 : ℝ) - 1) / 2 = 1 := by norm_num
  have hK1 := caseTwo_kummerM_solves_nonExtremalPhi1ODE (E := 1) (e := 1) (m := 1) (k := 1)
    (Q := 2) (C₁ := 2) (sgn := 1) hQ one_ne_zero one_ne_zero one_pos (Or.inl rfl)
    (by norm_num) (by norm_num)
  have hK2 := caseTwo_kummerM_solves_radialPhi1ODE (E := 1) (e := 1) (m := 1) (k := 1) (Q := 2)
    (C₁ := 2) (sgn := 1) hQ one_ne_zero one_ne_zero one_pos (Or.inl rfl)
    (by norm_num) (by norm_num)
  rw [h1] at hK1 hK2
  exact ⟨hC1, hNE1, hR1, ⟨E₁, by linarith, hE₁_abs, hE₁_eps, hE₁_root, hE₁_sol⟩, hK1, hK2⟩

end Papers.arxiv_2107_09503
end
