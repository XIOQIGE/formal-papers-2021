module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Özlem YeŞiltaŞ, "Spin 1/2 Particle Dynamics
   Near Reissner-Nordstrom Black Holes: Extremal and Non-Extremal Cases", arXiv:2107.09503 (v1),
   https://arxiv.org/abs/2107.09503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09503.DiracRadialSystem
public import PaperLib.Analysis.SpecialFunctions.Whittaker
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Non-Extremal Near-Origin Asymptotic and Case 3 Whittaker Solutions (`(z12)–(z14)`, `(z23)–(z30)`)

Formalizes Section 3.1 (`(z12)–(z14)` and Case 3 `(z23)–(z30)`) of YeŞiltaŞ (`arXiv:2107.09503v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
near-origin `k = 0` Bessel `K_2`/`I_2` `(z12)` and refutation, repaired `(z13)–(z14)` Whittaker
`M_{1/2, 1}`/`W_{1/2, 1}` at `c = ± mQ/e` and refutation of `c = 2mQ/e`, and Case 3 `(z23)–(z30)`
with complex `M_{κ, β}`/`W_{κ, β}` (`β = i C₁ / Q`), real solutions, and `(z28)–(z29)`.
-/

public section
noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2107_09503

/-! ### 1. Near-Origin `k = 0` Asymptotic `(z12)` (lines 195–199) -/

private lemma deriv_const_div_sq {A r : ℝ} (hr : r ≠ 0) :
    deriv (fun s : ℝ ↦ A / s ^ 2) r = -2 * A / r ^ 3 :=
  (((hasDerivAt_const r A).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)).congr_deriv
    (by field_simp; ring)).deriv

private lemma deriv_deriv_const_div_sq {A r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (fun s : ℝ ↦ A / s ^ 2)) r = 6 * A / r ^ 4 :=
  (((hasDerivAt_const r (-2 * A)).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr)
    |>.congr_of_eventuallyEq (eventually_of_mem (isOpen_ne.mem_nhds hr) fun _ hs ↦
      deriv_const_div_sq hs)).congr_deriv (by field_simp; ring)).deriv

/-- With `λ(r) = Q²/r²` (`Q > 0`) and `φ(r) = c/r`, `(Ur)` evaluates to `(E r + c e + m Q) / Q`. -/
theorem diracU_coulomb_nearOrigin {E e m c Q r : ℝ} (hQ : 0 < Q) (hr : 0 < r) :
    diracU E e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2) r = (E * r + c * e + m * Q) / Q := by
  rw [diracU_apply, show Q ^ 2 / r ^ 2 = (Q / r) ^ 2 by ring, Real.sqrt_sq (div_pos hQ hr).le]
  field_simp

private lemma deriv_diracU_coulomb_nearOrigin {E e m c Q r : ℝ} (hQ : 0 < Q) (hr : 0 < r) :
    deriv (diracU E e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2)) r = E / Q :=
  (((((hasDerivAt_id' r).const_mul E).add_const (c * e)).add_const (m * Q)).div_const Q
    |>.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hs ↦
      diracU_coulomb_nearOrigin hQ hs)).congr_deriv (by simp) |>.deriv

private lemma deriv_deriv_diracU_coulomb_nearOrigin {E e m c Q r : ℝ} (hQ : 0 < Q) (hr : 0 < r) :
    deriv (deriv (diracU E e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2))) r = 0 := by
  have h : deriv (diracU E e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2)) =ᶠ[𝓝 r] fun _ ↦ E / Q :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hs ↦ deriv_diracU_coulomb_nearOrigin hQ hs
  rw [h.deriv_eq, deriv_const]

/-- Exact `r → 0` asymptotic `k = 0` ODE (`(z12)`) for `φ̄₁`. -/
def AsymptoticK0PhiBarODE (E e m c Q : ℝ) (φbar₁ : ℝ → ℝ) (r : ℝ) : Prop :=
  deriv (deriv φbar₁) r - (2 / r) * deriv φbar₁ r +
    (5 / (4 * r ^ 2) - E / (2 * (c * e + m * Q) * r)) * φbar₁ r = 0
/-- Formula-level unfolding of `AsymptoticK0PhiBarODE`. -/
theorem asymptoticK0PhiBarODE_def (E e m c Q : ℝ) (φbar₁ : ℝ → ℝ) (r : ℝ) :
    AsymptoticK0PhiBarODE E e m c Q φbar₁ r = (deriv (deriv φbar₁) r - (2 / r) * deriv φbar₁ r +
      (5 / (4 * r ^ 2) - E / (2 * (c * e + m * Q) * r)) * φbar₁ r = 0) := by rfl
/-- Pointwise equivalence for `AsymptoticK0PhiBarODE`. -/
@[simp, grind =] theorem asymptoticK0PhiBarODE_iff (E e m c Q : ℝ) (φbar₁ : ℝ → ℝ) (r : ℝ) :
    AsymptoticK0PhiBarODE E e m c Q φbar₁ r ↔ deriv (deriv φbar₁) r - (2 / r) * deriv φbar₁ r +
      (5 / (4 * r ^ 2) - E / (2 * (c * e + m * Q) * r)) * φbar₁ r = 0 := by rfl

private lemma gaugePhi1ODE_k0_coulomb_lhs {E e m c Q r : ℝ} (φbar₁ : ℝ → ℝ)
    (hQ : 0 < Q) (hr : 0 < r) (hA : c * e + m * Q ≠ 0) (hEA : E * r + c * e + m * Q ≠ 0) :
    let lam : ℝ → ℝ := fun s ↦ Q ^ 2 / s ^ 2; let U := diracU E e m (fun s ↦ c / s) lam
    (-(Q ^ 2 / r ^ 2) * deriv (deriv φbar₁) r - deriv lam r * deriv φbar₁ r +
      (2 * m * U r - U r ^ 2 + 3 * (Q ^ 2 / r ^ 2) * (deriv U r) ^ 2 / (4 * (U r) ^ 2) -
        deriv U r * deriv lam r / (4 * U r) + (deriv lam r) ^ 2 / (16 * (Q ^ 2 / r ^ 2)) -
        Q ^ 2 / r ^ 2 * deriv (deriv U) r / (2 * U r) - deriv (deriv lam) r / 4) * φbar₁ r) =
    -(Q ^ 2 / r ^ 2) * ((deriv (deriv φbar₁) r - (2 / r) * deriv φbar₁ r +
        (5 / (4 * r ^ 2) - E / (2 * (c * e + m * Q) * r)) * φbar₁ r) +
      (E ^ 2 * (2 * E * r - (c * e + m * Q)) /
        (4 * (c * e + m * Q) * (E * r + c * e + m * Q) ^ 2) - (r ^ 2 / Q ^ 2) *
        (2 * m * ((E * r + c * e + m * Q) / Q) - ((E * r + c * e + m * Q) / Q) ^ 2)) *
        φbar₁ r) := by
  intro lam U; dsimp only [U, lam]
  rw [diracU_coulomb_nearOrigin hQ hr, deriv_diracU_coulomb_nearOrigin hQ hr,
    deriv_deriv_diracU_coulomb_nearOrigin hQ hr, deriv_const_div_sq hr.ne',
    deriv_deriv_const_div_sq hr.ne']
  set A := c * e + m * Q; set S := E * r + c * e + m * Q
  field_simp [hQ.ne', hr.ne', hA, hEA]; dsimp only [A, S]; ring

/-- Regular-remainder equivalence between `GaugePhi1ODE` (`k = 0`) and `AsymptoticK0PhiBarODE`. -/
theorem gaugePhi1ODE_k0_coulomb_iff {E e m c Q r : ℝ} {φbar₁ : ℝ → ℝ}
    (hQ : 0 < Q) (hr : 0 < r) (hA : c * e + m * Q ≠ 0) (hEA : E * r + c * e + m * Q ≠ 0) :
    GaugePhi1ODE (fun s ↦ Q ^ 2 / s ^ 2)
        (diracU E e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2)) m 0 φbar₁ r ↔
      (deriv (deriv φbar₁) r - (2 / r) * deriv φbar₁ r +
        (5 / (4 * r ^ 2) - E / (2 * (c * e + m * Q) * r)) * φbar₁ r) +
      (E ^ 2 * (2 * E * r - (c * e + m * Q)) /
        (4 * (c * e + m * Q) * (E * r + c * e + m * Q) ^ 2) - (r ^ 2 / Q ^ 2) *
        (2 * m * ((E * r + c * e + m * Q) / Q) - ((E * r + c * e + m * Q) / Q) ^ 2)) *
        φbar₁ r = 0 := by
  have hU : diracU E e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2) r ≠ 0 := by
    rw [diracU_coulomb_nearOrigin hQ hr]; exact div_ne_zero hEA hQ.ne'
  rw [gaugePhi1ODE_def]
  simp only [hr.ne', ne_eq, not_false_eq_true, div_pos (sq_pos_of_pos hQ) (sq_pos_of_pos hr), hU,
    true_and, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, sub_zero, zero_add]
  rw [gaugePhi1ODE_k0_coulomb_lhs φbar₁ hQ hr hA hEA, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (div_pos (sq_pos_of_pos hQ) (sq_pos_of_pos hr)).ne')]

/-- Polynomial identity `4 A Q² r² (E r + A)² (LHS(Gauge) - (-Q²/r²) LHS(Asymp))` (`O(1)`). -/
theorem gaugePhi1ODE_k0_asymptotic_poly_diff {E e m c Q r : ℝ} (φbar₁ : ℝ → ℝ)
    (hQ : 0 < Q) (hr : 0 < r) (hA : c * e + m * Q ≠ 0) (hEA : E * r + c * e + m * Q ≠ 0) :
    let A := c * e + m * Q; let lam : ℝ → ℝ := fun s ↦ Q ^ 2 / s ^ 2
    let U := diracU E e m (fun s ↦ c / s) lam
    4 * A * Q ^ 2 * r ^ 2 * (E * r + A) ^ 2 *
      ((-lam r * deriv (deriv φbar₁) r - deriv lam r * deriv φbar₁ r +
        (2 * m * U r - U r ^ 2 + 3 * lam r * (deriv U r) ^ 2 / (4 * (U r) ^ 2) -
          deriv U r * deriv lam r / (4 * U r) + (deriv lam r) ^ 2 / (16 * lam r) -
          lam r * deriv (deriv U) r / (2 * U r) - deriv (deriv lam) r / 4) * φbar₁ r) -
        -(Q ^ 2 / r ^ 2) * (deriv (deriv φbar₁) r - (2 / r) * deriv φbar₁ r +
          (5 / (4 * r ^ 2) - E / (2 * A * r)) * φbar₁ r)) =
      (E ^ 2 * Q ^ 4 * (A - 2 * E * r) + 4 * A * r ^ 2 * (E * r + A) ^ 2 *
        (2 * m * Q * (E * r + A) - (E * r + A) ^ 2)) * φbar₁ r := by
  intro A lam U; have hl := gaugePhi1ODE_k0_coulomb_lhs φbar₁ hQ hr hA hEA
  dsimp only [lam] at hl ⊢; rw [hl]; dsimp only [A]
  rw [show E * r + (c * e + m * Q) = E * r + c * e + m * Q by ring]
  set S := E * r + c * e + m * Q; field_simp [hQ.ne', hr.ne', hA, hEA]; dsimp only [S]; ring

private lemma rpow_mul_besselODE_asymptotic_lhs {p E e m c Q r : ℝ} {Z : ℝ → ℝ}
    (hr : 0 < r) (hα : 0 < E / (c * e + m * Q))
    (hZ_diff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ Z x)
    (hZ'_diff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (deriv Z) x)
    (hZ_ode : ∀ x : ℝ, 0 < x → x ^ 2 * deriv (deriv Z) x + x * deriv Z x -
      (x ^ 2 + 2 ^ 2) * Z x = 0) :
    let α := E / (c * e + m * Q); let u := Real.sqrt (2 * α * r)
    let f : ℝ → ℝ := fun s ↦ s ^ p * Z (Real.sqrt (2 * E * s / (c * e + m * Q)))
    deriv (deriv f) r - (2 / r) * deriv f r + (5 / (4 * r ^ 2) - E / (2 * (c * e + m * Q) * r)) *
      f r = r ^ (p - 2) * (p - 3 / 2) * (u * deriv Z u + (p - 3 / 2) * Z u) := by
  intro α u0 f; let u : ℝ → ℝ := fun s ↦ Real.sqrt (2 * α * s)
  have hu_pos : ∀ {s : ℝ}, 0 < s → 0 < u s := fun hs ↦ Real.sqrt_pos.mpr (by positivity)
  have hu_deriv : ∀ {s : ℝ}, 0 < s → HasDerivAt u (u s / (2 * s)) s := fun {s} hs ↦ by
    refine (((hasDerivAt_id' s).const_mul (2 * α)).sqrt (by positivity)).congr_deriv ?_
    change 2 * α * 1 / (2 * u s) = u s / (2 * s)
    field_simp [(hu_pos hs).ne', hs.ne']; exact (Real.sq_sqrt (by positivity)).symm
  have hf_eq : f = fun s ↦ s ^ p * Z (u s) :=
    funext fun s ↦ congrArg (fun t ↦ s ^ p * Z (Real.sqrt t)) (by dsimp only [α]; ring)
  have hd1_at : ∀ s : ℝ, 0 < s → HasDerivAt (fun t ↦ t ^ p * Z (u t))
      (p * s ^ (p - 1) * Z (u s) + 1 / 2 * s ^ (p - 1) * (u s * deriv Z (u s))) s := fun s hs ↦ by
    refine (((hasDerivAt_id' s).rpow_const (Or.inl hs.ne')).mul
      ((hZ_diff _ (hu_pos hs)).hasDerivAt.comp s (hu_deriv hs))).congr_deriv ?_
    dsimp only [Function.comp_def]; rw [Real.rpow_sub hs, Real.rpow_one]; field_simp [hs.ne']
  have hp1 := (hasDerivAt_id' r).rpow_const (p := p - 1) (Or.inl hr.ne')
  have hd2 := (((hp1.const_mul p).mul ((hZ_diff _ (hu_pos hr)).hasDerivAt.comp r (hu_deriv hr))).add
    ((hp1.const_mul (1 / 2 : ℝ)).mul ((hu_deriv hr).mul ((hZ'_diff _ (hu_pos hr)).hasDerivAt.comp
      r (hu_deriv hr))))).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hs ↦ hf_eq ▸ (hd1_at _ hs).deriv)
  have hr1 : r ^ (p - 1) = r * r ^ (p - 2) := by
    conv_lhs => rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hr, Real.rpow_one]
  have hr2 : r ^ p = r ^ 2 * r ^ (p - 2) := by
    conv_lhs => rw [show p = 2 + (p - 2) by ring, Real.rpow_add hr, Real.rpow_two]
  have hZ'' : deriv (deriv Z) (u r) =
      ((u r ^ 2 + 2 ^ 2) * Z (u r) - u r * deriv Z (u r)) / u r ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 (hu_pos hr).ne')]; linear_combination hZ_ode _ (hu_pos hr)
  have hce : c * e + m * Q ≠ 0 := fun h ↦ lt_irrefl (0 : ℝ) (by rwa [h, div_zero] at hα)
  have hE : E ≠ 0 := fun h ↦ lt_irrefl (0 : ℝ) (by rwa [h, zero_div] at hα)
  have hu0 : u r = u0 := rfl; have hu0_sq : u0 ^ 2 = 2 * α * r := Real.sq_sqrt (by positivity)
  rw [hd2.deriv, show deriv f r = _ from hf_eq ▸ (hd1_at r hr).deriv, hf_eq]
  dsimp only [Function.comp_def, Pi.mul_apply]; rw [show p - 1 - 1 = p - 2 by ring, hr2, hr1, hZ'',
    hu0, hu0_sq]
  dsimp only [α]; field_simp [hr.ne', hce, hE, hu0 ▸ (hu_pos hr).ne']; ring_nf
  simp only [show u0 ^ 3 = u0 ^ 2 * u0 by ring, hu0_sq]; dsimp only [α]; field_simp [hce]; ring
private lemma rpow_mul_besselK2_asymptotic_lhs {p E e m c Q r : ℝ} (hr : 0 < r)
    (hα : 0 < E / (c * e + m * Q)) : let u := Real.sqrt (2 * (E / (c * e + m * Q)) * r)
    let f : ℝ → ℝ := fun s ↦ s ^ p * Real.besselK 2 (Real.sqrt (2 * E * s / (c * e + m * Q)))
    deriv (deriv f) r - (2 / r) * deriv f r + (5 / (4 * r ^ 2) - E / (2 * (c * e + m * Q) * r)) *
      f r = r ^ (p - 2) * (p - 3 / 2) * (u * deriv (Real.besselK 2) u +
        (p - 3 / 2) * Real.besselK 2 u) :=
  rpow_mul_besselODE_asymptotic_lhs (p := p) (E := E) (e := e) (m := m) (c := c) (Q := Q) hr hα
    (fun _ hx ↦ (Real.hasDerivAt_besselK 2 hx).differentiableAt)
    (fun _ hx ↦ ((((Real.hasDerivAt_besselK (2 - 1) hx).add (Real.hasDerivAt_besselK (2 + 1)
      hx)).neg.div_const 2).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hx)
        fun _ hy ↦ Real.deriv_besselK_eq_neg_add_div 2 hy)).differentiableAt)
    (fun _ hx ↦ Real.sq_mul_deriv_deriv_besselK_sub 2 hx)

/-- Repaired `(z12)` second-kind solution `r^(3/2) K_2(√(2 E r / (ce + mQ)))`. -/
theorem besselK_two_solves_asymptoticK0PhiBarODE {E e m c Q r : ℝ}
    (hr : 0 < r) (hα : 0 < E / (c * e + m * Q)) :
    AsymptoticK0PhiBarODE E e m c Q
      (fun s ↦ s ^ (3 / 2 : ℝ) * Real.besselK 2 (Real.sqrt (2 * E * s / (c * e + m * Q)))) r := by
  rw [asymptoticK0PhiBarODE_iff, rpow_mul_besselK2_asymptotic_lhs hr hα]; norm_num
/-- Repaired `(z12)` first-kind solution `r^(3/2) I_2(√(2 E r / (ce + mQ)))`. -/
theorem besselI_two_solves_asymptoticK0PhiBarODE {E e m c Q r : ℝ}
    (hr : 0 < r) (hα : 0 < E / (c * e + m * Q)) :
    AsymptoticK0PhiBarODE E e m c Q
      (fun s ↦ s ^ (3 / 2 : ℝ) * Real.besselI 2 (Real.sqrt (2 * E * s / (c * e + m * Q)))) r := by
  rw [asymptoticK0PhiBarODE_iff, rpow_mul_besselODE_asymptotic_lhs (p := 3 / 2) (E := E) (e := e)
    (m := m) (c := c) (Q := Q) hr hα
    (fun _ hx ↦ (Real.hasDerivAt_besselI_div 2 hx.ne').differentiableAt)
    (fun _ hx ↦ ((((Real.hasDerivAt_besselI_div (2 - 1) hx.ne').add
      (Real.hasDerivAt_besselI_div (2 + 1) hx.ne')).div_const 2).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ne.mem_nhds hx.ne') fun _ hy ↦
        Real.deriv_besselI_eq_add_div 2 hy)).differentiableAt)
    (fun _ hx ↦ Real.sq_mul_deriv_deriv_besselI_sub 2 hx.ne')]; norm_num

/-- Refutation of printed `(z12)` prefactor `r^(-1/2) K_2(√(2 E r / (ce + mQ)))`. -/
theorem z12_printed_besselK_not_asymptoticK0PhiBarODE {E e m c Q r : ℝ}
    (hr : 0 < r) (hα : 0 < E / (c * e + m * Q)) :
    ¬ AsymptoticK0PhiBarODE E e m c Q
      (fun s ↦ s ^ (-1 / 2 : ℝ) * Real.besselK 2 (Real.sqrt (2 * E * s / (c * e + m * Q)))) r := by
  rw [asymptoticK0PhiBarODE_iff, rpow_mul_besselK2_asymptotic_lhs hr hα]
  set u := Real.sqrt (2 * (E / (c * e + m * Q)) * r)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  rw [Real.deriv_besselK 2 hu, show (2 : ℝ) + 1 = 3 by norm_num, show u * (2 / u * Real.besselK 2 u
      - Real.besselK 3 u) + (-1 / 2 - 3 / 2) * Real.besselK 2 u = -(u * Real.besselK 3 u) by
    field_simp [hu.ne']; ring]
  exact (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hr _) (by norm_num))
    (neg_lt_zero.mpr (mul_pos hu (Real.besselK_pos 3 hu)))).ne'

/-- Near the origin (`r → 0⁺`), the dropped remainder `R(r)` in `gaugePhi1ODE_k0_coulomb_iff`
tends to `-E² / (4 (c e + m Q)²)` (`O(1)`), while `r * R(r) → 0` and `r² * R(r) → 0`. -/
theorem k0_coulomb_remainder_tendsto {E e m c Q : ℝ} (hQ : Q ≠ 0) (hA : c * e + m * Q ≠ 0) :
    let R : ℝ → ℝ := fun r ↦
      E ^ 2 * (2 * E * r - (c * e + m * Q)) /
        (4 * (c * e + m * Q) * (E * r + c * e + m * Q) ^ 2) -
      (r ^ 2 / Q ^ 2) * (2 * m * ((E * r + c * e + m * Q) / Q) -
        ((E * r + c * e + m * Q) / Q) ^ 2)
    Tendsto R (𝓝 0) (𝓝 (-E ^ 2 / (4 * (c * e + m * Q) ^ 2))) ∧
      Tendsto R (𝓝[>] 0) (𝓝 (-E ^ 2 / (4 * (c * e + m * Q) ^ 2))) ∧
      Tendsto (fun r ↦ r * R r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r ↦ r ^ 2 * R r) (𝓝[>] 0) (𝓝 0) := by
  intro R
  have hc1 : ContinuousAt (fun r : ℝ ↦ E ^ 2 * (2 * E * r - (c * e + m * Q)) /
      (4 * (c * e + m * Q) * (E * r + c * e + m * Q) ^ 2)) 0 := by
    fun_prop (disch := simp [hA])
  have hc2 : ContinuousAt (fun r : ℝ ↦ (r ^ 2 / Q ^ 2) *
      (2 * m * ((E * r + c * e + m * Q) / Q) - ((E * r + c * e + m * Q) / Q) ^ 2)) 0 := by
    fun_prop (disch := exact pow_ne_zero 2 hQ)
  have hval : R 0 = -E ^ 2 / (4 * (c * e + m * Q) ^ 2) := by
    dsimp only [R]; field_simp [hQ, hA]; ring
  have ht0 : Tendsto R (𝓝 0) (𝓝 (-E ^ 2 / (4 * (c * e + m * Q) ^ 2))) :=
    hval ▸ (hc1.sub hc2).tendsto
  have ht_gt : Tendsto R (𝓝[>] 0) (𝓝 (-E ^ 2 / (4 * (c * e + m * Q) ^ 2))) :=
    ht0.mono_left nhdsWithin_le_nhds
  have ht_r : Tendsto (fun r ↦ r * R r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul ht_gt
  have ht_r2 : Tendsto (fun r ↦ r ^ 2 * R r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds).mul ht_gt
  exact ⟨ht0, ht_gt, ht_r, ht_r2⟩

/-- Explicit near-origin upper bound `x² K₂(x) ≤ 2` for `0 < x`, proved from the
Basset–Macdonald integral representation. -/
theorem sq_mul_besselK_two_le {x : ℝ} (hx : 0 < x) : x ^ 2 * Real.besselK 2 x ≤ 2 := by
  let F : ℝ → ℝ := fun u ↦ -(2 * u / x + 4 / x ^ 2) * Real.exp (-(x / 2) * u)
  have hF : ∀ u : ℝ, HasDerivAt F (u * Real.exp (-(x / 2) * u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(2 * t / x + 4 / x ^ 2)) (-(2 / x)) u :=
      (((((hasDerivAt_id' u).const_mul 2).div_const x).add_const (4 / x ^ 2)).neg).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(x / 2) * t))
        (-(x / 2) * Real.exp (-(x / 2) * u)) u :=
      (((hasDerivAt_id' u).const_mul (-(x / 2))).exp).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hx.ne']; ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hmul : Tendsto (fun u : ℝ ↦ x / 2 * u) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (half_pos hx) tendsto_id
    have h1 : Tendsto (fun u : ℝ ↦ (x / 2 * u) ^ 1 * Real.exp (-(x / 2 * u))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul
    have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-(x / 2 * u))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    have hlim := (h1.const_mul (-(4 / x ^ 2))).add (h2.const_mul (-(4 / x ^ 2)))
    rw [mul_zero, add_zero] at hlim
    refine hlim.congr fun u ↦ ?_
    dsimp only [F]; field_simp [hx.ne']; ring
  have hint_rhs : MeasureTheory.IntegrableOn (fun u ↦ u * Real.exp (-(x / 2) * u)) (Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg (hF 0).continuousAt.continuousWithinAt
      (fun u _ ↦ hF u) (fun u (hu : 0 < u) ↦ mul_nonneg hu.le (Real.exp_pos _).le) hF_lim
  have heval : ∫ u in Ioi (0 : ℝ), u * Real.exp (-(x / 2) * u) = 4 / x ^ 2 := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hF u) hint_rhs hF_lim]
    dsimp only [F]; simp
  have hle : ∫ u in Ioi (0 : ℝ), u ^ ((2 : ℝ) - 1) * Real.exp (-(x / 2) * (u + u⁻¹)) ≤
      ∫ u in Ioi (0 : ℝ), u * Real.exp (-(x / 2) * u) := by
    refine MeasureTheory.setIntegral_mono_on (Real.integrableOn_bassetMacdonald 2 hx) hint_rhs
      measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hu.le
    have hinv : 0 < u⁻¹ := inv_pos.mpr hu
    nlinarith
  rw [heval] at hle
  have hk : Real.besselK 2 x ≤ 2 / x ^ 2 := by
    rw [Real.besselK_eq_basset_integral 2 hx]
    calc (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ),
            u ^ ((2 : ℝ) - 1) * Real.exp (-(x / 2) * (u + u⁻¹))
        ≤ (1 / 2 : ℝ) * (4 / x ^ 2) := mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = 2 / x ^ 2 := by ring
  calc x ^ 2 * Real.besselK 2 x ≤ x ^ 2 * (2 / x ^ 2) :=
        mul_le_mul_of_nonneg_left hk (sq_nonneg x)
    _ = 2 := by field_simp [hx.ne']

private lemma gaugePhi1ODE_k0_coulomb_lhs_of_asymptotic {E e m c Q : ℝ} {φbar₁ : ℝ → ℝ}
    (hQ : 0 < Q) (hA : c * e + m * Q ≠ 0)
    (h_asymp : ∀ r : ℝ, 0 < r → AsymptoticK0PhiBarODE E e m c Q φbar₁ r) :
    let lam : ℝ → ℝ := fun s ↦ Q ^ 2 / s ^ 2
    let U := diracU E e m (fun s ↦ c / s) lam
    (fun r ↦ -lam r * deriv (deriv φbar₁) r - deriv lam r * deriv φbar₁ r +
      (2 * m * U r - U r ^ 2 + 3 * lam r * (deriv U r) ^ 2 / (4 * (U r) ^ 2) -
        deriv U r * deriv lam r / (4 * U r) + (deriv lam r) ^ 2 / (16 * lam r) -
        lam r * deriv (deriv U) r / (2 * U r) - deriv (deriv lam) r / 4) * φbar₁ r) =ᶠ[𝓝[>] 0]
      fun r ↦ -(Q ^ 2 / r ^ 2) * ((E ^ 2 * (2 * E * r - (c * e + m * Q)) /
        (4 * (c * e + m * Q) * (E * r + c * e + m * Q) ^ 2) - (r ^ 2 / Q ^ 2) *
        (2 * m * ((E * r + c * e + m * Q) / Q) - ((E * r + c * e + m * Q) / Q) ^ 2)) *
        φbar₁ r) := by
  have hEA_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), E * r + c * e + m * Q ≠ 0 := by
    have hc : ContinuousAt (fun r : ℝ ↦ E * r + c * e + m * Q) 0 := by fun_prop
    exact (hc.eventually_ne (by simpa using hA)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hEA_ev] with r (hr : 0 < r) hEA
  rw [gaugePhi1ODE_k0_coulomb_lhs φbar₁ hQ hr hA hEA,
    (asymptoticK0PhiBarODE_iff E e m c Q φbar₁ r).mp (h_asymp r hr), zero_add]

/-- For `φ_K(r) = r^{3/2} K₂(√(2 E r / (c e + m Q)))`, `φ_K(r) → 0` and the `(z12)` rescaled
`GaugePhi1ODE` (`k = 0`) residual `-(r² / Q²) LHS(φ_K, r)` tends to `0` as `r → 0⁺`. -/
theorem besselK_two_asymptotic_residual_tendsto {E e m c Q : ℝ}
    (hQ : 0 < Q) (hα : 0 < E / (c * e + m * Q)) :
    let lam : ℝ → ℝ := fun s ↦ Q ^ 2 / s ^ 2
    let U := diracU E e m (fun s ↦ c / s) lam
    let φK : ℝ → ℝ := fun s ↦
      s ^ (3 / 2 : ℝ) * Real.besselK 2 (Real.sqrt (2 * E * s / (c * e + m * Q)))
    Tendsto φK (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r ↦ -(r ^ 2 / Q ^ 2) *
        (-lam r * deriv (deriv φK) r - deriv lam r * deriv φK r +
          (2 * m * U r - U r ^ 2 + 3 * lam r * (deriv U r) ^ 2 / (4 * (U r) ^ 2) -
            deriv U r * deriv lam r / (4 * U r) + (deriv lam r) ^ 2 / (16 * lam r) -
            lam r * deriv (deriv U) r / (2 * U r) - deriv (deriv lam) r / 4) * φK r))
        (𝓝[>] 0) (𝓝 0) := by
  intro lam U φK
  have hA : c * e + m * Q ≠ 0 := fun h ↦ lt_irrefl (0 : ℝ) (by rwa [h, div_zero] at hα)
  set α := E / (c * e + m * Q)
  have hbound : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ φK s ∧ φK s ≤ (1 / α) * s ^ (1 / 2 : ℝ) := by
    intro s (hs : 0 < s)
    let x := Real.sqrt (2 * α * s)
    have hx : 0 < x := Real.sqrt_pos.mpr (by positivity)
    have hx_arg : Real.sqrt (2 * E * s / (c * e + m * Q)) = x :=
      congrArg Real.sqrt (by dsimp only [α]; ring)
    have hk_le : Real.besselK 2 x ≤ 1 / (α * s) := by
      have hsq := sq_mul_besselK_two_le hx
      rw [show x ^ 2 = 2 * α * s from Real.sq_sqrt (by positivity)] at hsq
      have h2 := (le_div_iff₀' (by positivity : 0 < 2 * α * s)).mpr hsq
      exact h2.trans_eq (by field_simp [hα.ne', hs.ne'])
    refine ⟨?_, ?_⟩
    · dsimp only [φK]; rw [hx_arg]
      exact mul_nonneg (Real.rpow_pos_of_pos hs _).le (Real.besselK_pos 2 hx).le
    · dsimp only [φK]; rw [hx_arg]
      calc s ^ (3 / 2 : ℝ) * Real.besselK 2 x
          ≤ s ^ (3 / 2 : ℝ) * (1 / (α * s)) :=
            mul_le_mul_of_nonneg_left hk_le (Real.rpow_pos_of_pos hs _).le
        _ = (1 / α) * s ^ (1 / 2 : ℝ) := by
            rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hs, Real.rpow_one]
            field_simp [hα.ne', hs.ne']
  have hpow0 : Tendsto (fun s : ℝ ↦ (1 / α) * s ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc0 : Tendsto (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (1 / 2 : ℝ))) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto
    rw [Real.zero_rpow (by norm_num)] at hc0
    simpa using (hc0.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).const_mul (1 / α)
  have hφK : Tendsto φK (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hbound s hs).1)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hbound s hs).2)
  have hev := gaugePhi1ODE_k0_coulomb_lhs_of_asymptotic (φbar₁ := φK) hQ hA
    (fun _ hr ↦ besselK_two_solves_asymptoticK0PhiBarODE hr hα)
  have hprod : Tendsto (fun r ↦
      (E ^ 2 * (2 * E * r - (c * e + m * Q)) /
        (4 * (c * e + m * Q) * (E * r + c * e + m * Q) ^ 2) - (r ^ 2 / Q ^ 2) *
        (2 * m * ((E * r + c * e + m * Q) / Q) - ((E * r + c * e + m * Q) / Q) ^ 2)) *
        φK r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (k0_coulomb_remainder_tendsto hQ.ne' hA).2.1.mul hφK
  refine ⟨hφK, hprod.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, hev] with r (hr : 0 < r) hr_eq
  dsimp only [lam, U] at hr_eq ⊢
  rw [hr_eq]; field_simp [hQ.ne', hr.ne']

/-- For `φ_I(r) = r^{3/2} I₂(√(2 E r / (c e + m Q)))`, `φ_I(r) / r² → 0`, `φ_I(r) → 0`, and both
the unrescaled `GaugePhi1ODE` (`k = 0`) left-hand side and the `-(r² / Q²)` rescaled residual
tend to `0` as `r → 0⁺`. -/
theorem besselI_two_asymptotic_residual_tendsto {E e m c Q : ℝ}
    (hQ : 0 < Q) (hα : 0 < E / (c * e + m * Q)) :
    let lam : ℝ → ℝ := fun s ↦ Q ^ 2 / s ^ 2
    let U := diracU E e m (fun s ↦ c / s) lam
    let φI : ℝ → ℝ := fun s ↦
      s ^ (3 / 2 : ℝ) * Real.besselI 2 (Real.sqrt (2 * E * s / (c * e + m * Q)))
    Tendsto (fun r ↦ φI r / r ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto φI (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r ↦ -lam r * deriv (deriv φI) r - deriv lam r * deriv φI r +
        (2 * m * U r - U r ^ 2 + 3 * lam r * (deriv U r) ^ 2 / (4 * (U r) ^ 2) -
          deriv U r * deriv lam r / (4 * U r) + (deriv lam r) ^ 2 / (16 * lam r) -
          lam r * deriv (deriv U) r / (2 * U r) - deriv (deriv lam) r / 4) * φI r)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r ↦ -(r ^ 2 / Q ^ 2) *
        (-lam r * deriv (deriv φI) r - deriv lam r * deriv φI r +
          (2 * m * U r - U r ^ 2 + 3 * lam r * (deriv U r) ^ 2 / (4 * (U r) ^ 2) -
            deriv U r * deriv lam r / (4 * U r) + (deriv lam r) ^ 2 / (16 * lam r) -
            lam r * deriv (deriv U) r / (2 * U r) - deriv (deriv lam) r / 4) * φI r))
        (𝓝[>] 0) (𝓝 0) := by
  intro lam U φI
  have hA : c * e + m * Q ≠ 0 := fun h ↦ lt_irrefl (0 : ℝ) (by rwa [h, div_zero] at hα)
  set α := E / (c * e + m * Q)
  let u : ℝ → ℝ := fun s ↦ Real.sqrt (2 * α * s)
  have hd0 : HasDerivAt (Real.besselI ((2 : ℤ) : ℝ)) 0 0 := by
    have h := Real.hasDerivAt_besselI_int 2 0
    have h1 : Real.besselI (((2 : ℤ) : ℝ) - 1) 0 = 0 := by
      rw [show ((2 : ℤ) : ℝ) - 1 = 1 by norm_num, Real.besselI_zero]; norm_num
    have h3 : Real.besselI (((2 : ℤ) : ℝ) + 1) 0 = 0 := by
      rw [show ((2 : ℤ) : ℝ) + 1 = 3 by norm_num, Real.besselI_zero]; norm_num
    rwa [h1, h3, add_zero, zero_div] at h
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.besselI 2 t) (𝓝[≠] 0) (𝓝 0) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hd0
    have h20 : Real.besselI (2 : ℝ) 0 = 0 := by rw [Real.besselI_zero]; norm_num
    simpa [h20] using h
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝[≠] 0) := by
    have hc : Continuous u := (continuous_id.const_mul (2 * α)).sqrt
    have hu0 : u 0 = 0 := by simp [u]
    have ht : Tendsto u (𝓝 0) (𝓝 0) := by
      have h := (hc.continuousAt (x := 0)).tendsto
      rwa [hu0] at h
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u
      (ht.mono_left nhdsWithin_le_nhds) ?_
    exact eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦
      (Real.sqrt_pos.mpr (by positivity)).ne'
  have h_inv_u : Tendsto (fun s ↦ Real.sqrt (2 * α) * ((u s)⁻¹ * Real.besselI 2 (u s)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hslope.comp hu_tend).const_mul (Real.sqrt (2 * α))
  have hφI_div : Tendsto (fun r ↦ φI r / r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine h_inv_u.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
    have hus : 0 < u s := Real.sqrt_pos.mpr (by positivity)
    have harg : 2 * E * s / (c * e + m * Q) = 2 * α * s := by dsimp only [α]; ring
    have hu_eq : u s = Real.sqrt (2 * α) * s ^ (1 / 2 : ℝ) := by
      dsimp only [u]; rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow s]
    have hrw : s ^ (3 / 2 : ℝ) / s ^ 2 * u s = Real.sqrt (2 * α) := by
      rw [show (3 / 2 : ℝ) = -1 / 2 + 2 by norm_num, Real.rpow_add hs, Real.rpow_two,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 hs.ne'), hu_eq, ← mul_assoc,
        mul_comm (s ^ (-1 / 2 : ℝ)) _, mul_assoc, ← Real.rpow_add hs,
        show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero, mul_one]
    dsimp only [φI]; rw [harg, ← hrw]
    change s ^ (3 / 2 : ℝ) / s ^ 2 * u s * ((u s)⁻¹ * Real.besselI 2 (u s)) = _
    rw [mul_assoc (s ^ (3 / 2 : ℝ) / s ^ 2), mul_inv_cancel_left₀ hus.ne']; ring
  have hφI : Tendsto φI (𝓝[>] 0) (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ ↦ r ^ 2 * (φI r / r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds).mul hφI_div
    refine hsq.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
    field_simp [hr.ne']
  have hev := gaugePhi1ODE_k0_coulomb_lhs_of_asymptotic (φbar₁ := φI) hQ hA
    (fun _ hr ↦ besselI_two_solves_asymptoticK0PhiBarODE hr hα)
  have h_unrescaled : Tendsto (fun r ↦ -lam r * deriv (deriv φI) r - deriv lam r * deriv φI r +
      (2 * m * U r - U r ^ 2 + 3 * lam r * (deriv U r) ^ 2 / (4 * (U r) ^ 2) -
        deriv U r * deriv lam r / (4 * U r) + (deriv lam r) ^ 2 / (16 * lam r) -
        lam r * deriv (deriv U) r / (2 * U r) - deriv (deriv lam) r / 4) * φI r)
      (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun r ↦ (-Q ^ 2) *
        (E ^ 2 * (2 * E * r - (c * e + m * Q)) /
          (4 * (c * e + m * Q) * (E * r + c * e + m * Q) ^ 2) - (r ^ 2 / Q ^ 2) *
          (2 * m * ((E * r + c * e + m * Q) / Q) - ((E * r + c * e + m * Q) / Q) ^ 2)) *
        (φI r / r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((k0_coulomb_remainder_tendsto hQ.ne' hA).2.1.const_mul (-Q ^ 2)).mul hφI_div)
    refine hlim.congr' (hev.mono fun r hr_eq ↦ ?_)
    dsimp only [lam, U] at hr_eq ⊢
    rw [hr_eq]; ring
  have h_rescaled : Tendsto (fun r ↦ -(r ^ 2 / Q ^ 2) *
      (-lam r * deriv (deriv φI) r - deriv lam r * deriv φI r +
        (2 * m * U r - U r ^ 2 + 3 * lam r * (deriv U r) ^ 2 / (4 * (U r) ^ 2) -
          deriv U r * deriv lam r / (4 * U r) + (deriv lam r) ^ 2 / (16 * lam r) -
          lam r * deriv (deriv U) r / (2 * U r) - deriv (deriv lam) r / 4) * φI r))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuousAt_id.pow 2).div_const (Q ^ 2)).neg.tendsto.mono_left
      nhdsWithin_le_nhds).mul h_unrescaled
  exact ⟨hφI_div, hφI, h_unrescaled, h_rescaled⟩

/-! ### 2. Repaired `(z13)` and `(z14)` (lines 199–206) -/

/-- Repaired zero-energy `(z13)` ODE for `χ(r) = φ̄₁(r) / r`. -/
def ChiZeroEnergyODE (k Q m c e : ℝ) (χ : ℝ → ℝ) (r : ℝ) : Prop :=
  -deriv (deriv χ) r + (k ^ 2 / Q ^ 2 + 3 / (4 * r ^ 2) - k / (Q * r) +
    (m ^ 2 * Q ^ 2 - c ^ 2 * e ^ 2) / Q ^ 4 * r ^ 2) * χ r = 0
/-- Formula-level unfolding of `ChiZeroEnergyODE`. -/
theorem chiZeroEnergyODE_def (k Q m c e : ℝ) (χ : ℝ → ℝ) (r : ℝ) :
    ChiZeroEnergyODE k Q m c e χ r = (-deriv (deriv χ) r + (k ^ 2 / Q ^ 2 + 3 / (4 * r ^ 2) -
      k / (Q * r) + (m ^ 2 * Q ^ 2 - c ^ 2 * e ^ 2) / Q ^ 4 * r ^ 2) * χ r = 0) := by rfl
/-- Pointwise equivalence for `ChiZeroEnergyODE`. -/
@[simp, grind =] theorem chiZeroEnergyODE_iff (k Q m c e : ℝ) (χ : ℝ → ℝ) (r : ℝ) :
    ChiZeroEnergyODE k Q m c e χ r ↔ -deriv (deriv χ) r + (k ^ 2 / Q ^ 2 + 3 / (4 * r ^ 2) -
      k / (Q * r) + (m ^ 2 * Q ^ 2 - c ^ 2 * e ^ 2) / Q ^ 4 * r ^ 2) * χ r = 0 := by rfl

/-- Equivalence `(z11) ↔ repaired (z13)` at `E = 0` under `φ̄₁(r) = r χ(r)`. -/
theorem chi_gauge_ode_zero_energy {e m k c Q r : ℝ} {χ : ℝ → ℝ}
    (hQ : 0 < Q) (hr : 0 < r) (hA : c * e + m * Q ≠ 0)
    (hχ_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ χ s) (hχ' : DifferentiableAt ℝ (deriv χ) r) :
    GaugePhi1ODE (fun s ↦ Q ^ 2 / s ^ 2)
        (diracU 0 e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2)) m k (fun s ↦ s * χ s) r ↔
      ChiZeroEnergyODE k Q m c e χ r := by
  have hU : diracU 0 e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2) r ≠ 0 := by
    rw [diracU_coulomb_nearOrigin hQ hr, zero_mul, zero_add]
    exact div_ne_zero hA hQ.ne'
  have hd1 : ∀ {s : ℝ}, DifferentiableAt ℝ χ s →
      HasDerivAt (fun t ↦ t * χ t) (χ s + s * deriv χ s) s := fun hs ↦
    ((hasDerivAt_id' _).mul hs.hasDerivAt).congr_deriv (by ring)
  have h2 := ((hχ_nhd.self_of_nhds.hasDerivAt.add ((hasDerivAt_id' r).mul
    hχ'.hasDerivAt)).congr_of_eventuallyEq (hχ_nhd.mono fun _ hs ↦ (hd1 hs).deriv)).deriv
  rw [gaugePhi1ODE_def, chiZeroEnergyODE_iff]
  simp only [hr.ne', ne_eq, not_false_eq_true, div_pos (sq_pos_of_pos hQ) (sq_pos_of_pos hr), hU,
    true_and]
  rw [(hd1 hχ_nhd.self_of_nhds).deriv, h2, diracU_coulomb_nearOrigin hQ hr,
    deriv_diracU_coulomb_nearOrigin hQ hr, deriv_deriv_diracU_coulomb_nearOrigin hQ hr,
    deriv_const_div_sq hr.ne', deriv_deriv_const_div_sq hr.ne',
    show Real.sqrt (Q ^ 2 / r ^ 2) = Q / r by
      rw [show Q ^ 2 / r ^ 2 = (Q / r) ^ 2 by ring, Real.sqrt_sq (div_pos hQ hr).le]]
  refine ⟨fun h ↦ (mul_eq_zero.mp ?_).resolve_left (div_pos (sq_pos_of_pos hQ) hr).ne', fun h ↦ ?_⟩
  · rw [← h]; field_simp [hQ.ne', hr.ne']; ring
  · (conv_rhs => rw [← mul_zero (Q ^ 2 / r), ← h]); field_simp [hQ.ne', hr.ne']; ring

/-- Vanishing of quartic `(m² Q² - c² e²) / Q⁴` in repaired `(z13)` holds iff `c = ± m Q / e`. -/
theorem caseZ13_quartic_vanish_iff {m Q c e : ℝ} (hQ : Q ≠ 0) (he : e ≠ 0) :
    (m ^ 2 * Q ^ 2 - c ^ 2 * e ^ 2) / Q ^ 4 = 0 ↔ c = m * Q / e ∨ c = -(m * Q / e) := by
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 4 hQ),
    show m ^ 2 * Q ^ 2 - c ^ 2 * e ^ 2 = (m * Q - c * e) * (m * Q + c * e) by ring,
    mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  exact ⟨Or.imp (fun h ↦ (eq_div_iff he).mpr h.symm) (fun h ↦ by field_simp [he]; linarith),
    Or.imp (fun h ↦ by subst h; field_simp [he]) (fun h ↦ by subst h; field_simp [he])⟩

private lemma whittakerScaled_derivs {W : ℝ → ℝ} {a r : ℝ} (hr : 0 < r)
    (hW_diff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ W x)
    (hW'_diff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (deriv W) x) (ha_pos : 0 < a * r) :
    (∀ᶠ s in 𝓝 r, DifferentiableAt ℝ (fun t ↦ W (a * t)) s) ∧
      DifferentiableAt ℝ (deriv (fun t ↦ W (a * t))) r ∧
      deriv (deriv (fun t ↦ W (a * t))) r = a ^ 2 * deriv (deriv W) (a * r) := by
  have hd1 : ∀ {s : ℝ}, 0 < s → HasDerivAt (fun t ↦ W (a * t)) (a * deriv W (a * s)) s := fun hs ↦
    ((hW_diff _ (mul_pos (pos_of_mul_pos_left ha_pos hr.le) hs)).hasDerivAt.comp _
      ((hasDerivAt_id' _).const_mul a)).congr_deriv (by ring)
  have hd2 := (((hW'_diff _ ha_pos).hasDerivAt.comp r ((hasDerivAt_id' r).const_mul a)).const_mul
    a).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hs ↦ (hd1 hs).deriv)
  exact ⟨eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hs ↦ (hd1 hs).differentiableAt,
    hd2.differentiableAt, (hd2.congr_deriv (by ring)).deriv⟩
private lemma differentiableAt_deriv_whittaker_real {f g : ℝ → ℝ} {c₀ c₁ d x : ℝ} (hx : 0 < x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (heq : ∀ y : ℝ, 0 < y → deriv f y = (c₀ - c₁ / y) * f y + (d / y) * g y) :
    DifferentiableAt ℝ (deriv f) x :=
  (((((differentiableAt_const c₀).sub ((differentiableAt_const c₁).div differentiableAt_id
    hx.ne')).mul hf).add (((differentiableAt_const d).div differentiableAt_id hx.ne').mul
      hg)).hasDerivAt.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ hy ↦ heq _ hy)).differentiableAt
private lemma differentiableAt_deriv_whittakerM_real {κ μ x : ℝ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0)
    (hx : 0 < x) : DifferentiableAt ℝ (deriv (Real.whittakerM κ μ)) x :=
  differentiableAt_deriv_whittaker_real hx (Real.hasDerivAt_whittakerM κ hμ hx).differentiableAt
    (Real.hasDerivAt_whittakerM (κ + 1) hμ hx).differentiableAt
    (fun _ hy ↦ Real.deriv_whittakerM κ hμ hy)
private lemma differentiableAt_deriv_whittakerW_real {κ μ x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (deriv (Real.whittakerW κ μ)) x :=
  differentiableAt_deriv_whittaker_real (c₀ := 1 / 2) (c₁ := κ) (d := -1) hx
    (Real.hasDerivAt_whittakerW κ μ hx).differentiableAt
    (Real.hasDerivAt_whittakerW (κ + 1) μ hx).differentiableAt
    (fun _ hy ↦ by rw [Real.deriv_whittakerW κ μ hy]; ring)
private lemma chiZeroEnergyODE_of_whittaker {k Q m c e r : ℝ} {W : ℝ → ℝ} (hQ : 0 < Q)
    (hk : 0 < k) (hr : 0 < r) (he : e ≠ 0) (hc : c = m * Q / e ∨ c = -(m * Q / e))
    (hW_diff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ W x)
    (hW'_diff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (deriv W) x) (hW_ode : ∀ x : ℝ, 0 < x →
      deriv (deriv W) x + (-1 / 4 + (1 / 2 : ℝ) / x + (1 / 4 - (1 : ℝ) ^ 2) / x ^ 2) * W x = 0) :
    ChiZeroEnergyODE k Q m c e (fun s ↦ W (2 * k * s / Q)) r := by
  have ha_pos : 0 < 2 * k / Q := div_pos (mul_pos two_pos hk) hQ
  have hds := whittakerScaled_derivs hr hW_diff hW'_diff (mul_pos ha_pos hr)
  rw [chiZeroEnergyODE_iff, show (fun s ↦ W (2 * k * s / Q)) = fun s ↦ W ((2 * k / Q) * s) by
      ext s; congr 1; ring, hds.2.2, (caseZ13_quartic_vanish_iff hQ.ne' he).mpr hc, zero_mul,
    add_zero, show 2 * k * r / Q = (2 * k / Q) * r by ring, eq_neg_of_add_eq_zero_left
      (hW_ode ((2 * k / Q) * r) (mul_pos ha_pos hr))]
  field_simp [hQ.ne', hk.ne', hr.ne']; ring

/-- Repaired `(z14)` solution `M_{1/2, 1}(2 k r / Q)` solves `ChiZeroEnergyODE` (`c = ± mQ/e`). -/
theorem whittakerM_solves_chiZeroEnergyODE {k Q m c e r : ℝ} (hQ : 0 < Q) (hk : 0 < k) (hr : 0 < r)
    (he : e ≠ 0) (hc : c = m * Q / e ∨ c = -(m * Q / e)) :
    ChiZeroEnergyODE k Q m c e (fun s ↦ Real.whittakerM (1 / 2) 1 (2 * k * s / Q)) r :=
  have hμ : ∀ n : ℕ, 1 + 2 * (1 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
  chiZeroEnergyODE_of_whittaker hQ hk hr he hc
    (fun _ hx ↦ (Real.hasDerivAt_whittakerM (1 / 2) hμ hx).differentiableAt)
    (fun _ hx ↦ differentiableAt_deriv_whittakerM_real hμ hx)
    (fun _ hx ↦ Real.whittakerM_ode _ hμ hx)
/-- Repaired `(z14)` solution `W_{1/2, 1}(2 k r / Q)` solves `ChiZeroEnergyODE` (`c = ± mQ/e`). -/
theorem whittakerW_solves_chiZeroEnergyODE {k Q m c e r : ℝ} (hQ : 0 < Q) (hk : 0 < k) (hr : 0 < r)
    (he : e ≠ 0) (hc : c = m * Q / e ∨ c = -(m * Q / e)) :
    ChiZeroEnergyODE k Q m c e (fun s ↦ Real.whittakerW (1 / 2) 1 (2 * k * s / Q)) r :=
  chiZeroEnergyODE_of_whittaker hQ hk hr he hc
    (fun _ hx ↦ (Real.hasDerivAt_whittakerW (1 / 2) 1 hx).differentiableAt)
    (fun _ hx ↦ differentiableAt_deriv_whittakerW_real hx) (fun _ hx ↦ Real.whittakerW_ode _ _ hx)

private lemma gaugePhi1ODE_zero_energy_of_whittaker {k Q m c e r : ℝ} {W : ℝ → ℝ} (hQ : 0 < Q)
    (hk : 0 < k) (hr : 0 < r) (he : e ≠ 0) (hm : m ≠ 0) (hc : c = m * Q / e)
    (hW_diff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ W x)
    (hW'_diff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (deriv W) x)
    (hchi : ChiZeroEnergyODE k Q m c e (fun s ↦ W (2 * k * s / Q)) r) :
    GaugePhi1ODE (fun s ↦ Q ^ 2 / s ^ 2) (diracU 0 e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2)) m
      k (fun s ↦ s * W (2 * k * s / Q)) r := by
  have hA : c * e + m * Q ≠ 0 := by
    rw [hc, div_mul_cancel₀ _ he, ← two_mul]; exact mul_ne_zero two_ne_zero (mul_ne_zero hm hQ.ne')
  have hds := whittakerScaled_derivs hr hW_diff hW'_diff
    (mul_pos (div_pos (mul_pos two_pos hk) hQ) hr)
  have hsc : (fun s ↦ W (2 * k * s / Q)) = fun s ↦ W ((2 * k / Q) * s) := by ext s; congr 1; ring
  rw [congrArg (fun g s ↦ s * g s) hsc]
  exact (chi_gauge_ode_zero_energy hQ hr hA hds.1 hds.2.1).mpr (hsc ▸ hchi)

/-- Hence `r * M_{1/2, 1}(2 k r / Q)` solves `GaugePhi1ODE` (`(z11)`) at `E = 0`, `c = m Q / e`. -/
theorem whittakerM_solves_gaugePhi1ODE_zero_energy {k Q m c e r : ℝ} (hQ : 0 < Q) (hk : 0 < k)
    (hr : 0 < r) (he : e ≠ 0) (hm : m ≠ 0) (hc : c = m * Q / e) :
    GaugePhi1ODE (fun s ↦ Q ^ 2 / s ^ 2) (diracU 0 e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2)) m
      k (fun s ↦ s * Real.whittakerM (1 / 2) 1 (2 * k * s / Q)) r :=
  have hμ : ∀ n : ℕ, 1 + 2 * (1 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
  gaugePhi1ODE_zero_energy_of_whittaker hQ hk hr he hm hc
    (fun _ hx ↦ (Real.hasDerivAt_whittakerM (1 / 2) hμ hx).differentiableAt)
    (fun _ hx ↦ differentiableAt_deriv_whittakerM_real hμ hx)
    (whittakerM_solves_chiZeroEnergyODE hQ hk hr he (Or.inl hc))
/-- Hence `r * W_{1/2, 1}(2 k r / Q)` solves `GaugePhi1ODE` (`(z11)`) at `E = 0`, `c = m Q / e`. -/
theorem whittakerW_solves_gaugePhi1ODE_zero_energy {k Q m c e r : ℝ} (hQ : 0 < Q) (hk : 0 < k)
    (hr : 0 < r) (he : e ≠ 0) (hm : m ≠ 0) (hc : c = m * Q / e) :
    GaugePhi1ODE (fun s ↦ Q ^ 2 / s ^ 2) (diracU 0 e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2)) m
      k (fun s ↦ s * Real.whittakerW (1 / 2) 1 (2 * k * s / Q)) r :=
  gaugePhi1ODE_zero_energy_of_whittaker hQ hk hr he hm hc
    (fun _ hx ↦ (Real.hasDerivAt_whittakerW (1 / 2) 1 hx).differentiableAt)
    (fun _ hx ↦ differentiableAt_deriv_whittakerW_real hx)
    (whittakerW_solves_chiZeroEnergyODE hQ hk hr he (Or.inl hc))

private lemma contDiffAt_re_of_complex_differentiableOn {F : ℂ → ℂ} {x : ℝ}
    (hx : 0 < x) (hd : DifferentiableOn ℂ F {z : ℂ | 0 < z.re}) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ (F (t : ℂ)).re) x := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have ha : AnalyticAt ℂ F (x : ℂ) :=
    (hd.analyticOnNhd hopen) (x : ℂ) (by simpa using hx)
  have hc : ContDiffAt ℝ 2 F (x : ℂ) := (ha.contDiffAt (n := 2)).restrict_scalars ℝ
  exact (Complex.reCLM.contDiff.contDiffAt.comp (x : ℂ) hc).comp x
    Complex.ofRealCLM.contDiff.contDiffAt

private lemma contDiffAt_whittakerM_real {κ μ x : ℝ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0)
    (hx : 0 < x) : ContDiffAt ℝ 2 (Real.whittakerM κ μ) x := by
  have hμC : ∀ n : ℕ, (1 : ℂ) + 2 * (μ : ℂ) + (n : ℂ) ≠ 0 := fun n ↦ by
    exact_mod_cast hμ n
  have hd : DifferentiableOn ℂ (Complex.whittakerM (κ : ℂ) (μ : ℂ)) {z : ℂ | 0 < z.re} :=
    fun _ hz ↦ (Complex.hasDerivAt_whittakerM (κ : ℂ) hμC (Or.inl hz)).differentiableAt
      |>.differentiableWithinAt
  have heq : Real.whittakerM κ μ = fun t : ℝ ↦ (Complex.whittakerM (κ : ℂ) (μ : ℂ) (t : ℂ)).re :=
    funext fun t ↦ Real.whittakerM_def κ μ t
  rw [heq]
  exact contDiffAt_re_of_complex_differentiableOn hx hd

private lemma contDiffAt_whittakerW_real {κ μ x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 2 (Real.whittakerW κ μ) x := by
  have hd : DifferentiableOn ℂ (Complex.whittakerW (κ : ℂ) (μ : ℂ)) {z : ℂ | 0 < z.re} :=
    fun _ hz ↦ (Complex.hasDerivAt_whittakerW (κ : ℂ) (μ : ℂ) hz).differentiableAt
      |>.differentiableWithinAt
  have heq : Real.whittakerW κ μ = fun t : ℝ ↦ (Complex.whittakerW (κ : ℂ) (μ : ℂ) (t : ℂ)).re :=
    funext fun t ↦ Real.whittakerW_def κ μ t
  rw [heq]
  exact contDiffAt_re_of_complex_differentiableOn hx hd

private lemma radialPhi1ODE_zero_energy_of_gauge {k Q m c e r : ℝ} {W : ℝ → ℝ}
    (hQ : 0 < Q) (hk : 0 < k) (hr : 0 < r) (he : e ≠ 0) (hm : m ≠ 0) (hc : c = m * Q / e)
    (hW : ∀ x : ℝ, 0 < x → ContDiffAt ℝ 2 W x)
    (hg : GaugePhi1ODE (fun s ↦ Q ^ 2 / s ^ 2)
      (diracU 0 e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2)) m k
      (fun s ↦ s * W (2 * k * s / Q)) r) :
    RadialPhi1ODE (fun s ↦ Q ^ 2 / s ^ 2)
      (diracU 0 e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2)) m k
      (fun s ↦ s ^ (1 / 2 : ℝ) * W (2 * k * s / Q)) r := by
  let lam : ℝ → ℝ := fun s ↦ Q ^ 2 / s ^ 2
  let U := diracU 0 e m (fun s ↦ c / s) lam
  have hU_pos : ∀ {s : ℝ}, 0 < s → U s = 2 * m := fun {s} hs ↦ by
    dsimp only [U, lam]
    rw [diracU_coulomb_nearOrigin hQ hs, zero_mul, zero_add, hc, div_mul_cancel₀ _ he]
    field_simp [hQ.ne']; ring
  have hU_ev : U =ᶠ[𝓝 r] fun _ ↦ 2 * m :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hs ↦ hU_pos hs
  have hU_ne : U r ≠ 0 := by rw [hU_pos hr]; exact mul_ne_zero two_ne_zero hm
  have hlam_pos : 0 < lam r := div_pos (sq_pos_of_pos hQ) (sq_pos_of_pos hr)
  have hlam_c2 : ContDiffAt ℝ 2 lam r :=
    contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero 2 hr.ne')
  have hU_c2 : ContDiffAt ℝ 2 U r := contDiffAt_const.congr_of_eventuallyEq hU_ev
  have hφbar_c2 : ContDiffAt ℝ 2 (fun s ↦ s * W (2 * k * s / Q)) r :=
    contDiffAt_id.mul ((hW (2 * k * r / Q) (by positivity)).comp r
      (((contDiffAt_const (c := 2 * k)).mul contDiffAt_id).div contDiffAt_const hQ.ne'))
  let A : ℝ → ℝ := fun s ↦ s ^ (-1 / 2 : ℝ)
  have hA_ne : A r ≠ 0 := (Real.rpow_pos_of_pos hr (-1 / 2)).ne'
  have hA_nhd : ∀ᶠ s in 𝓝 r, HasDerivAt A (muGauge lam U s * A s) s := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s (hs : 0 < s)
    have hUs_ev : U =ᶠ[𝓝 s] fun _ ↦ 2 * m :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun _ ht ↦ hU_pos ht
    have hUs_deriv : deriv U s = 0 := by rw [hUs_ev.deriv_eq, deriv_const]
    have hmu_eq : muGauge lam U s = -1 / (2 * s) := by
      rw [muGauge_apply, hUs_deriv, deriv_const_div_sq hs.ne', hU_pos hs]
      dsimp only [lam]
      field_simp [hQ.ne', hs.ne', hm]; ring
    rw [hmu_eq]
    refine ((hasDerivAt_id' s).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hs.ne')).congr_deriv ?_
    dsimp only [A]
    rw [show (-1 / 2 : ℝ) - 1 = -1 + (-1 / 2) by ring, Real.rpow_add hs, Real.rpow_neg hs.le,
      Real.rpow_one]
    ring
  have hrad := (gaugePhi1ODE_iff_radialPhi1ODE hr.ne' hlam_pos hU_ne hA_ne hlam_c2 hU_c2
    hφbar_c2 hA_nhd).mp hg
  have heq : (fun s ↦ A s * (s * W (2 * k * s / Q))) =ᶠ[𝓝 r]
      fun s ↦ s ^ (1 / 2 : ℝ) * W (2 * k * s / Q) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s (hs : 0 < s)
    dsimp only [A]
    calc s ^ (-1 / 2 : ℝ) * (s * W (2 * k * s / Q))
        = (s ^ (-1 / 2 : ℝ) * s ^ (1 : ℝ)) * W (2 * k * s / Q) := by
            rw [Real.rpow_one]; ring
      _ = s ^ (1 / 2 : ℝ) * W (2 * k * s / Q) := by
            rw [← Real.rpow_add hs]; norm_num
  rw [radialPhi1ODE_def] at hrad ⊢
  rwa [← heq.eq_of_nhds, ← heq.deriv_eq, ← heq.deriv.deriv_eq]

/-- Hence `r^(1/2) * M_{1/2, 1}(2 k r / Q)` solves `RadialPhi1ODE` (`(z15)`) at `E = 0`,
`c = m Q / e`. -/
theorem whittakerM_solves_radialPhi1ODE_zero_energy {k Q m c e r : ℝ} (hQ : 0 < Q) (hk : 0 < k)
    (hr : 0 < r) (he : e ≠ 0) (hm : m ≠ 0) (hc : c = m * Q / e) :
    RadialPhi1ODE (fun s ↦ Q ^ 2 / s ^ 2) (diracU 0 e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2)) m
      k (fun s ↦ s ^ (1 / 2 : ℝ) * Real.whittakerM (1 / 2) 1 (2 * k * s / Q)) r :=
  have hμ : ∀ n : ℕ, 1 + 2 * (1 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
  radialPhi1ODE_zero_energy_of_gauge hQ hk hr he hm hc
    (fun _ hx ↦ contDiffAt_whittakerM_real hμ hx)
    (whittakerM_solves_gaugePhi1ODE_zero_energy hQ hk hr he hm hc)

/-- Hence `r^(1/2) * W_{1/2, 1}(2 k r / Q)` solves `RadialPhi1ODE` (`(z15)`) at `E = 0`,
`c = m Q / e`. -/
theorem whittakerW_solves_radialPhi1ODE_zero_energy {k Q m c e r : ℝ} (hQ : 0 < Q) (hk : 0 < k)
    (hr : 0 < r) (he : e ≠ 0) (hm : m ≠ 0) (hc : c = m * Q / e) :
    RadialPhi1ODE (fun s ↦ Q ^ 2 / s ^ 2) (diracU 0 e m (fun s ↦ c / s) (fun s ↦ Q ^ 2 / s ^ 2)) m
      k (fun s ↦ s ^ (1 / 2 : ℝ) * Real.whittakerW (1 / 2) 1 (2 * k * s / Q)) r :=
  radialPhi1ODE_zero_energy_of_gauge hQ hk hr he hm hc
    (fun _ hx ↦ contDiffAt_whittakerW_real hx)
    (whittakerW_solves_gaugePhi1ODE_zero_energy hQ hk hr he hm hc)

/-- Refutation of printed `(z14)` choice `c = 2 m Q / e` when `m ≠ 0`. -/
theorem z14_printed_c_not_chiZeroEnergyODE {k Q m c e r : ℝ}
    (hQ : 0 < Q) (hk : 0 < k) (hr : 0 < r) (he : e ≠ 0) (hm : m ≠ 0) (hc : c = 2 * m * Q / e) :
    ¬ ChiZeroEnergyODE k Q m c e (fun s ↦ Real.whittakerM (1 / 2) 1 (2 * k * s / Q)) r := by
  have hbase := whittakerM_solves_chiZeroEnergyODE (c := m * Q / e) hQ hk hr he (Or.inl rfl)
  rw [chiZeroEnergyODE_iff, show (m ^ 2 * Q ^ 2 - (m * Q / e) ^ 2 * e ^ 2) / Q ^ 4 = 0 by
    field_simp [hQ.ne', he]; ring, zero_mul, add_zero] at hbase
  set x : ℝ := 2 * k * r / Q; have hx_pos : 0 < x := by positivity
  have hM_pos : 0 < Real.whittakerM (1 / 2) 1 x := by
    rw [Real.whittakerM_def, Complex.whittakerM_def, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num,
      Complex.ofReal_one, show -(x : ℂ) / 2 = ((-x / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, show (1 : ℂ) + 1 / 2 = ((3 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hx_pos.le, ← Complex.ofReal_mul, show Complex.kummerM
        ((1 : ℂ) - 1 / 2 + 1 / 2) (1 + 2 * (1 : ℂ)) (x : ℂ) = Complex.kummerM 1 3 (x : ℂ) by
        congr 1 <;> norm_num, Complex.re_ofReal_mul]
    let p3 (n : ℕ) : ℕ := (ascPochhammer ℕ n).eval 3
    have hsum := Complex.reCLM.hasSum (Complex.hasSum_kummerM 1 (b := (3 : ℂ))
      (fun n ↦ by exact_mod_cast (by positivity : 3 + n ≠ 0)) (x : ℂ))
    have hterm (n : ℕ) : Complex.reCLM (Polynomial.eval (1 : ℂ) (ascPochhammer ℂ n) /
          (Polynomial.eval (3 : ℂ) (ascPochhammer ℂ n) * (n.factorial : ℂ)) * (x : ℂ) ^ n) =
        x ^ n / (p3 n : ℝ) := by
      have h30 : (p3 n : ℝ) ≠ 0 := by exact_mod_cast (ascPochhammer_pos n 3 (by positivity)).ne'
      rw [ascPochhammer_eval_one, show Polynomial.eval (3 : ℂ) (ascPochhammer ℂ n) =
        ((p3 n : ℝ) : ℂ) by rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
          ← ascPochhammer_eval_cast, Complex.ofReal_natCast], show (n.factorial : ℂ) /
          (((p3 n : ℝ) : ℂ) * (n.factorial : ℂ)) * (x : ℂ) ^ n = (x : ℂ) ^ n / ((p3 n : ℝ) : ℂ)
        by field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), h30],
        Complex.reCLM_apply, Complex.div_ofReal_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [hterm] at hsum; change 0 < _ * Complex.reCLM (Complex.kummerM 1 3 (x : ℂ))
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx_pos _)) (hsum.tsum_eq ▸
      hsum.summable.tsum_pos (fun n ↦ div_nonneg (pow_nonneg hx_pos.le n) (Nat.cast_nonneg _)) 0
        (by simp [p3]))
  rw [chiZeroEnergyODE_iff]; intro hfalse
  have hdiff : (3 * m ^ 2 / Q ^ 2 * r ^ 2) * Real.whittakerM (1 / 2) 1 x = 0 := by
    rw [show 3 * m ^ 2 / Q ^ 2 * r ^ 2 = -((m ^ 2 * Q ^ 2 - c ^ 2 * e ^ 2) / Q ^ 4 * r ^ 2) by
      rw [hc]; field_simp [hQ.ne', he]; ring]
    change _ = 0 at hfalse hbase; linear_combination hbase - hfalse
  exact (mul_pos (by positivity) hM_pos).ne' hdiff

/-! ### 3. Section 3.1 Case 3: Whittaker Solutions `(z23)–(z30)` (lines 306–350) -/

/-- Case 3 electrostatic potential `(z30)`: `φ(r) = -E / e + C₁ Q / (e r³) - m Q / (e r)`. -/
def caseThreePot (E e C₁ m Q r : ℝ) : ℝ := -E / e + C₁ * Q / (e * r ^ 3) - m * Q / (e * r)
/-- Function-level unfolding of `caseThreePot`. -/
theorem caseThreePot_def (E e C₁ m Q : ℝ) :
    caseThreePot E e C₁ m Q = fun r ↦ -E / e + C₁ * Q / (e * r ^ 3) - m * Q / (e * r) := by rfl
/-- Pointwise evaluation of `caseThreePot`. -/
@[simp, grind =] theorem caseThreePot_apply (E e C₁ m Q r : ℝ) :
    caseThreePot E e C₁ m Q r = -E / e + C₁ * Q / (e * r ^ 3) - m * Q / (e * r) := by rfl

/-- With `λ(r) = Q²/r²` (`Q > 0`) and `φ = caseThreePot`, `(Ur)` evaluates to `C₁ / r²`. -/
theorem diracU_caseThreePot {E e C₁ m Q r : ℝ} (hQ : 0 < Q) (he : e ≠ 0) (hr : 0 < r) :
    diracU E e m (caseThreePot E e C₁ m Q) (fun s ↦ Q ^ 2 / s ^ 2) r = C₁ / r ^ 2 := by
  rw [diracU_apply, caseThreePot_apply, show Q ^ 2 / r ^ 2 = (Q / r) ^ 2 by ring,
    Real.sqrt_sq (div_pos hQ hr).le]; field_simp [hQ.ne', he, hr.ne']; ring

/-- Repaired `(z25)` gauge ODE (`C₂ = 1`, `1 / Q²` restored on `r³ (U² - 2 m U)`). -/
def RepairedCaseThreeGaugeODE (Q a m k : ℝ) (U μ χ₁ : ℝ → ℝ) (r : ℝ) : Prop :=
  r * deriv (deriv χ₁) r + (-1 + 2 * a + 2 * r * μ r - r * deriv U r / U r) * deriv χ₁ r +
    (k / Q + a * (a - 2) / r - k ^ 2 * r / Q ^ 2 + r ^ 3 * (U r ^ 2 - 2 * m * U r) / Q ^ 2 +
      μ r * (2 * a - 1) + r * μ r ^ 2 - a * deriv U r / U r +
      k * r * deriv U r / (Q * U r) - r * μ r * deriv U r / U r + r * deriv μ r) * χ₁ r = 0
/-- Formula-level unfolding of `RepairedCaseThreeGaugeODE`. -/
theorem repairedCaseThreeGaugeODE_def (Q a m k : ℝ) (U μ χ₁ : ℝ → ℝ) (r : ℝ) :
    RepairedCaseThreeGaugeODE Q a m k U μ χ₁ r = (r * deriv (deriv χ₁) r +
      (-1 + 2 * a + 2 * r * μ r - r * deriv U r / U r) * deriv χ₁ r +
      (k / Q + a * (a - 2) / r - k ^ 2 * r / Q ^ 2 + r ^ 3 * (U r ^ 2 - 2 * m * U r) / Q ^ 2 +
        μ r * (2 * a - 1) + r * μ r ^ 2 - a * deriv U r / U r + k * r * deriv U r / (Q * U r) -
        r * μ r * deriv U r / U r + r * deriv μ r) * χ₁ r = 0) := by rfl
/-- Pointwise equivalence for `RepairedCaseThreeGaugeODE`. -/
@[simp, grind =] theorem repairedCaseThreeGaugeODE_iff (Q a m k : ℝ) (U μ χ₁ : ℝ → ℝ) (r : ℝ) :
    RepairedCaseThreeGaugeODE Q a m k U μ χ₁ r ↔ r * deriv (deriv χ₁) r +
      (-1 + 2 * a + 2 * r * μ r - r * deriv U r / U r) * deriv χ₁ r +
      (k / Q + a * (a - 2) / r - k ^ 2 * r / Q ^ 2 + r ^ 3 * (U r ^ 2 - 2 * m * U r) / Q ^ 2 +
        μ r * (2 * a - 1) + r * μ r ^ 2 - a * deriv U r / U r + k * r * deriv U r / (Q * U r) -
        r * μ r * deriv U r / U r + r * deriv μ r) * χ₁ r = 0 := by rfl

/-- Repaired `(z24)–(z25)` transformation `RadialPhi1ODE ↔ RepairedCaseThreeGaugeODE`. -/
theorem radialPhi1ODE_iff_repairedCaseThreeGaugeODE {Q a m k r : ℝ} {U μ A χ₁ : ℝ → ℝ}
    (hQ : 0 < Q) (hr : 0 < r) (hU : U r ≠ 0) (hA : A r ≠ 0) (hμ_diff : DifferentiableAt ℝ μ r)
    (hA_nhd : ∀ᶠ s in 𝓝 r, HasDerivAt A (μ s * A s) s)
    (hχ_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ χ₁ s) (hχ' : DifferentiableAt ℝ (deriv χ₁) r) :
    RadialPhi1ODE (fun s ↦ Q ^ 2 / s ^ 2) U m k (fun s ↦ s ^ a * A s * χ₁ s) r ↔
      RepairedCaseThreeGaugeODE Q a m k U μ χ₁ r := by
  let w : ℝ → ℝ := fun s ↦ s ^ a * A s
  have hw_nhd : ∀ᶠ s in 𝓝 r, HasDerivAt w ((a / s + μ s) * w s) s := by
    filter_upwards [hA_nhd, isOpen_Ioi.mem_nhds hr] with s hAs (hs : 0 < s)
    refine (((hasDerivAt_id' s).rpow_const (p := a) (Or.inl hs.ne')).mul hAs).congr_deriv ?_
    dsimp only [w]; rw [Real.rpow_sub hs, Real.rpow_one]; field_simp [hs.ne']
  have hdw_at : HasDerivAt (deriv w) ((-a / r ^ 2 + deriv μ r + (a / r + μ r) ^ 2) * w r) r :=
    ((((hasDerivAt_const r a).div (hasDerivAt_id' r) hr.ne').add hμ_diff.hasDerivAt).mul
      hw_nhd.self_of_nhds).congr_of_eventuallyEq (hw_nhd.mono fun _ h ↦ h.deriv) |>.congr_deriv
      (by dsimp only [Pi.add_apply, Pi.div_apply]; ring)
  have hprod1 : deriv (fun s ↦ w s * χ₁ s) r = (a / r + μ r) * w r * χ₁ r + w r * deriv χ₁ r :=
    ((hw_nhd.self_of_nhds.mul hχ_nhd.self_of_nhds.hasDerivAt).congr_deriv (by ring)).deriv
  have hprod2 : deriv (deriv (fun s ↦ w s * χ₁ s)) r = _ :=
    (((hdw_at.mul hχ_nhd.self_of_nhds.hasDerivAt).add (hw_nhd.self_of_nhds.mul
      hχ'.hasDerivAt)).congr_of_eventuallyEq (by
        filter_upwards [hw_nhd, hχ_nhd] with s hws hχs
        exact ((hws.mul hχs.hasDerivAt).congr_deriv
          (by dsimp only [Pi.add_apply, Pi.mul_apply]; rw [hws.deriv])).deriv)).deriv
  change RadialPhi1ODE (fun s ↦ Q ^ 2 / s ^ 2) U m k (fun s ↦ w s * χ₁ s) r ↔ _
  rw [radialPhi1ODE_def, repairedCaseThreeGaugeODE_iff, hprod1, hprod2, hw_nhd.self_of_nhds.deriv,
    deriv_const_div_sq hr.ne', show Real.sqrt (Q ^ 2 / r ^ 2) = Q / r by
      rw [show Q ^ 2 / r ^ 2 = (Q / r) ^ 2 by ring, Real.sqrt_sq (div_pos hQ hr).le]]
  have hc0 : -(Q ^ 2 * w r / r ^ 3) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero
    (pow_ne_zero 2 hQ.ne') (mul_ne_zero (Real.rpow_pos_of_pos hr a).ne' hA)) (pow_ne_zero 3 hr.ne'))
  refine ⟨fun h ↦ (mul_eq_zero.mp ?_).resolve_left hc0, fun h ↦ ?_⟩
  · rw [← h]; field_simp [hQ.ne', hr.ne', hU]; ring
  · (conv_rhs => rw [← mul_zero (-(Q ^ 2 * w r / r ^ 3)), ← h]); field_simp [hQ.ne', hr.ne', hU]
    ring

/-- Real `(z26)` Whittaker ODE for `χ₁`. -/
def CaseThreeChiODE (Q C₁ m k : ℝ) (χ₁ : ℝ → ℝ) (r : ℝ) : Prop :=
  r ^ 2 * deriv (deriv χ₁) r + (1 / 4 + C₁ ^ 2 / Q ^ 2 - (k / Q) * r -
    (k ^ 2 / Q ^ 2 + 2 * C₁ * m / Q ^ 2) * r ^ 2) * χ₁ r = 0
/-- Formula-level unfolding of `CaseThreeChiODE`. -/
theorem caseThreeChiODE_def (Q C₁ m k : ℝ) (χ₁ : ℝ → ℝ) (r : ℝ) :
    CaseThreeChiODE Q C₁ m k χ₁ r = (r ^ 2 * deriv (deriv χ₁) r + (1 / 4 + C₁ ^ 2 / Q ^ 2 -
      (k / Q) * r - (k ^ 2 / Q ^ 2 + 2 * C₁ * m / Q ^ 2) * r ^ 2) * χ₁ r = 0) := by rfl
/-- Pointwise equivalence for `CaseThreeChiODE`. -/
@[simp, grind =] theorem caseThreeChiODE_iff (Q C₁ m k : ℝ) (χ₁ : ℝ → ℝ) (r : ℝ) :
    CaseThreeChiODE Q C₁ m k χ₁ r ↔ r ^ 2 * deriv (deriv χ₁) r + (1 / 4 + C₁ ^ 2 / Q ^ 2 -
      (k / Q) * r - (k ^ 2 / Q ^ 2 + 2 * C₁ * m / Q ^ 2) * r ^ 2) * χ₁ r = 0 := by rfl

/-- Complexified `(z26)` Whittaker ODE for `χ₁ : ℝ → ℂ`. -/
def ComplexCaseThreeChiODE (Q C₁ m k : ℝ) (χ₁ : ℝ → ℂ) (r : ℝ) : Prop :=
  ((r : ℂ) ^ 2) * deriv (deriv χ₁) r + ((1 / 4 + C₁ ^ 2 / Q ^ 2 - (k / Q) * r -
    (k ^ 2 / Q ^ 2 + 2 * C₁ * m / Q ^ 2) * r ^ 2 : ℝ) : ℂ) * χ₁ r = 0
/-- Formula-level unfolding of `ComplexCaseThreeChiODE`. -/
theorem complexCaseThreeChiODE_def (Q C₁ m k : ℝ) (χ₁ : ℝ → ℂ) (r : ℝ) :
    ComplexCaseThreeChiODE Q C₁ m k χ₁ r = (((r : ℂ) ^ 2) * deriv (deriv χ₁) r + ((1 / 4 +
      C₁ ^ 2 / Q ^ 2 - (k / Q) * r - (k ^ 2 / Q ^ 2 + 2 * C₁ * m / Q ^ 2) * r ^ 2 : ℝ) : ℂ) *
      χ₁ r = 0) := by rfl
/-- Pointwise equivalence for `ComplexCaseThreeChiODE`. -/
@[simp, grind =] theorem complexCaseThreeChiODE_iff (Q C₁ m k : ℝ) (χ₁ : ℝ → ℂ) (r : ℝ) :
    ComplexCaseThreeChiODE Q C₁ m k χ₁ r ↔ ((r : ℂ) ^ 2) * deriv (deriv χ₁) r + ((1 / 4 +
      C₁ ^ 2 / Q ^ 2 - (k / Q) * r - (k ^ 2 / Q ^ 2 + 2 * C₁ * m / Q ^ 2) * r ^ 2 : ℝ) : ℂ) *
      χ₁ r = 0 := by rfl

/-- Exact `(z26)` reduction from `RadialPhi1ODE` (`(z15)`) for `U(r) = C₁ / r²`. -/
theorem radialPhi1ODE_iff_caseThreeChiODE {Q C₁ m k r : ℝ} {χ₁ : ℝ → ℝ}
    (hQ : 0 < Q) (hr : 0 < r) (hC₁ : C₁ ≠ 0)
    (hχ_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ χ₁ s) (hχ' : DifferentiableAt ℝ (deriv χ₁) r) :
    RadialPhi1ODE (fun s ↦ Q ^ 2 / s ^ 2) (fun s ↦ C₁ / s ^ 2) m k
        (fun s ↦ s ^ (-1 / 2 : ℝ) * χ₁ s) r ↔ CaseThreeChiODE Q C₁ m k χ₁ r := by
  let μ : ℝ → ℝ := fun s ↦ -1 / (2 * s); let A : ℝ → ℝ := fun s ↦ s ^ (-1 / 2 : ℝ)
  have hA_nhd : ∀ᶠ s in 𝓝 r, HasDerivAt A (μ s * A s) s := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s (hs : 0 < s)
    refine ((hasDerivAt_id' s).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hs.ne')).congr_deriv ?_
    dsimp only [μ, A]; rw [Real.rpow_sub hs, Real.rpow_one]; field_simp [hs.ne']
  have hμ_deriv : HasDerivAt μ (1 / (2 * r ^ 2)) r :=
    (((hasDerivAt_const r (-1 : ℝ)).div ((hasDerivAt_id' r).const_mul 2)
      (by positivity)).congr_deriv (by field_simp [hr.ne']; ring))
  rw [show (fun s ↦ s ^ (-1 / 2 : ℝ) * χ₁ s) = fun s ↦ s ^ (0 : ℝ) * A s * χ₁ s by ext s; simp [A],
    radialPhi1ODE_iff_repairedCaseThreeGaugeODE (U := fun s ↦ C₁ / s ^ 2) (A := A) hQ hr
      (div_ne_zero hC₁ (pow_ne_zero 2 hr.ne')) (Real.rpow_pos_of_pos hr (-1 / 2)).ne'
      hμ_deriv.differentiableAt hA_nhd hχ_nhd hχ',
    repairedCaseThreeGaugeODE_iff, caseThreeChiODE_iff, deriv_const_div_sq hr.ne', hμ_deriv.deriv]
  refine ⟨fun h ↦ (mul_eq_zero.mp ?_).resolve_left (inv_ne_zero hr.ne'), fun h ↦ ?_⟩
  · rw [← h]; dsimp only [μ]; field_simp [hQ.ne', hr.ne', hC₁]; ring
  · (conv_rhs => rw [← mul_zero r⁻¹, ← h]); dsimp only [μ]; field_simp [hQ.ne', hr.ne', hC₁]; ring

/-- Case 3 equivalence for `RadialPhi1ODE` with the explicit `(z30)` potential `caseThreePot`. -/
theorem radialPhi1ODE_caseThreePot_iff_caseThreeChiODE {E e C₁ m Q k r : ℝ} {χ₁ : ℝ → ℝ}
    (hQ : 0 < Q) (he : e ≠ 0) (hr : 0 < r) (hC₁ : C₁ ≠ 0)
    (hχ_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ χ₁ s) (hχ' : DifferentiableAt ℝ (deriv χ₁) r) :
    RadialPhi1ODE (fun s ↦ Q ^ 2 / s ^ 2) (diracU E e m (caseThreePot E e C₁ m Q)
        (fun s ↦ Q ^ 2 / s ^ 2)) m k (fun s ↦ s ^ (-1 / 2 : ℝ) * χ₁ s) r ↔
      CaseThreeChiODE Q C₁ m k χ₁ r := by
  have hev : diracU E e m (caseThreePot E e C₁ m Q) (fun s ↦ Q ^ 2 / s ^ 2) =ᶠ[𝓝 r]
      fun s ↦ C₁ / s ^ 2 :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hs ↦ diracU_caseThreePot hQ he hs
  rw [← radialPhi1ODE_iff_caseThreeChiODE hQ hr hC₁ hχ_nhd hχ', radialPhi1ODE_def,
    radialPhi1ODE_def, diracU_caseThreePot hQ he hr, hev.deriv_eq]

/-- Purely imaginary `β = i x` avoids all Kummer poles `1 + 2 β + n = 0` (`n : ℕ`). -/
theorem forall_add_two_mul_imaginary_ne_zero (x : ℝ) (n : ℕ) :
    (1 : ℂ) + 2 * (Complex.I * (x : ℂ)) + (n : ℂ) ≠ 0 := by
  intro h; have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Case 3 Whittaker first parameter `κ = -k / (2 √(k² + 2 C₁ m))`. -/
def caseThreeKappa (k C₁ m : ℝ) : ℂ := -(k : ℂ) / (2 * (Real.sqrt (k ^ 2 + 2 * C₁ * m) : ℂ))
/-- Function-level unfolding of `caseThreeKappa`. -/
theorem caseThreeKappa_def : caseThreeKappa = fun (k C₁ m : ℝ) ↦
    -(k : ℂ) / (2 * (Real.sqrt (k ^ 2 + 2 * C₁ * m) : ℂ)) := by rfl
/-- Pointwise evaluation of `caseThreeKappa`. -/
@[simp, grind =] theorem caseThreeKappa_apply (k C₁ m : ℝ) :
    caseThreeKappa k C₁ m = -(k : ℂ) / (2 * (Real.sqrt (k ^ 2 + 2 * C₁ * m) : ℂ)) := by rfl

/-- Case 3 Whittaker purely imaginary second parameter `β = i C₁ / Q`. -/
def caseThreeBeta (C₁ Q : ℝ) : ℂ := Complex.I * (C₁ : ℂ) / (Q : ℂ)
/-- Function-level unfolding of `caseThreeBeta`. -/
theorem caseThreeBeta_def :
    caseThreeBeta = fun (C₁ Q : ℝ) ↦ Complex.I * (C₁ : ℂ) / (Q : ℂ) := by rfl
/-- Pointwise evaluation of `caseThreeBeta`. -/
@[simp, grind =] theorem caseThreeBeta_apply (C₁ Q : ℝ) :
    caseThreeBeta C₁ Q = Complex.I * (C₁ : ℂ) / (Q : ℂ) := by rfl

/-- Case 3 Whittaker argument scale factor `2 √(k² + 2 C₁ m) / Q`. -/
def caseThreeScale (k C₁ m Q : ℝ) : ℝ := 2 * Real.sqrt (k ^ 2 + 2 * C₁ * m) / Q
/-- Function-level unfolding of `caseThreeScale`. -/
theorem caseThreeScale_def :
    caseThreeScale = fun k C₁ m Q ↦ 2 * Real.sqrt (k ^ 2 + 2 * C₁ * m) / Q := by rfl
/-- Pointwise evaluation of `caseThreeScale`. -/
@[simp, grind =] theorem caseThreeScale_apply (k C₁ m Q : ℝ) :
    caseThreeScale k C₁ m Q = 2 * Real.sqrt (k ^ 2 + 2 * C₁ * m) / Q := by rfl

private abbrev c3fn (W : ℂ → ℂ) (k C₁ m Q : ℝ) : ℝ → ℂ :=
  fun t ↦ W ((caseThreeScale k C₁ m Q * t : ℝ) : ℂ)
private lemma complexCaseThreeChiODE_of_whittaker {Q C₁ m k r : ℝ} {W : ℂ → ℂ} (hQ : 0 < Q)
    (hr : 0 < r) (hpos : 0 < k ^ 2 + 2 * C₁ * m)
    (hW_diff : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ W z)
    (hW'_diff : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ (deriv W) z)
    (hW_ode : ∀ z : ℂ, 0 < z.re → deriv (deriv W) z + (-1 / 4 + caseThreeKappa k C₁ m / z +
      (1 / 4 - caseThreeBeta C₁ Q ^ 2) / z ^ 2) * W z = 0) :
    (∀ᶠ s in 𝓝 r, DifferentiableAt ℝ (c3fn W k C₁ m Q) s) ∧
      DifferentiableAt ℝ (deriv (c3fn W k C₁ m Q)) r ∧
      ComplexCaseThreeChiODE Q C₁ m k (c3fn W k C₁ m Q) r := by
  let sc := caseThreeScale k C₁ m Q
  have hω_pos : 0 < Real.sqrt (k ^ 2 + 2 * C₁ * m) := Real.sqrt_pos.mpr hpos
  have hsc_pos : 0 < sc := div_pos (mul_pos two_pos hω_pos) hQ
  have hfun : c3fn W k C₁ m Q = fun t : ℝ ↦ W ((sc : ℂ) * (t : ℂ)) :=
    funext fun t ↦ congrArg W (Complex.ofReal_mul sc t)
  have hre : ∀ {s : ℝ}, 0 < s → 0 < ((sc : ℂ) * (s : ℂ)).re := fun hs ↦ by
    rw [← Complex.ofReal_mul]; simpa using mul_pos hsc_pos hs
  have hd1 : ∀ {s : ℝ}, 0 < s → HasDerivAt (fun t : ℝ ↦ W ((sc : ℂ) * (t : ℂ)))
      ((sc : ℂ) * deriv W ((sc : ℂ) * (s : ℂ))) s := fun hs ↦
    (((hW_diff _ (hre hs)).hasDerivAt.comp _ ((hasDerivAt_id' _).const_mul (sc : ℂ))).congr_deriv
      (by ring)).comp_ofReal
  have hd2 : HasDerivAt (deriv (fun t : ℝ ↦ W ((sc : ℂ) * (t : ℂ))))
      ((sc : ℂ) ^ 2 * deriv (deriv W) ((sc : ℂ) * (r : ℂ))) r :=
    ((((hW'_diff _ (hre hr)).hasDerivAt.comp (r : ℂ) ((hasDerivAt_id' (r : ℂ)).const_mul
      (sc : ℂ))).const_mul (sc : ℂ)).congr_deriv (by ring)).comp_ofReal.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hs ↦ (hd1 hs).deriv)
  refine ⟨eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hs ↦ hfun ▸ (hd1 hs).differentiableAt,
    hfun ▸ hd2.differentiableAt, ?_⟩
  rw [hfun, complexCaseThreeChiODE_iff, hd2.deriv,
    eq_neg_of_add_eq_zero_left (hW_ode ((sc : ℂ) * (r : ℂ)) (hre hr))]
  dsimp only [sc, caseThreeScale, caseThreeKappa, caseThreeBeta]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hQ.ne', Complex.ofReal_ne_zero.mpr hω_pos.ne',
    Complex.ofReal_ne_zero.mpr hr.ne']
  rw [Complex.I_sq, show ((Real.sqrt (k ^ 2 + 2 * C₁ * m) : ℝ) : ℂ) ^ 2 =
    (k : ℂ) ^ 2 + 2 * (C₁ : ℂ) * (m : ℂ) by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]; push_cast; rfl]; ring
private lemma differentiableAt_deriv_whittaker_complex {f g : ℂ → ℂ} {c₀ c₁ d z : ℂ} (hz : 0 < z.re)
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (heq : ∀ u : ℂ, 0 < u.re → deriv f u = (c₀ - c₁ / u) * f u + (d / u) * g u) :
    DifferentiableAt ℂ (deriv f) z :=
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero (Or.inl hz)
  (((((differentiableAt_const c₀).sub ((differentiableAt_const c₁).div differentiableAt_id
    hz0)).mul hf).add (((differentiableAt_const d).div differentiableAt_id hz0).mul
      hg)).hasDerivAt.congr_of_eventuallyEq (eventually_of_mem
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz) fun _ hu ↦
      heq _ hu)).differentiableAt
private lemma complexCaseThreeChiODE_whittakerM_aux {Q C₁ m k r : ℝ} (hQ : 0 < Q) (hr : 0 < r)
    (hpos : 0 < k ^ 2 + 2 * C₁ * m) :
    let f := c3fn (Complex.whittakerM (caseThreeKappa k C₁ m) (caseThreeBeta C₁ Q)) k C₁ m Q
    (∀ᶠ s in 𝓝 r, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) r ∧
      ComplexCaseThreeChiODE Q C₁ m k f r := by
  have hβ : ∀ n : ℕ, 1 + 2 * caseThreeBeta C₁ Q + (n : ℂ) ≠ 0 := fun n ↦ by
    rw [caseThreeBeta_apply, show Complex.I * (C₁ : ℂ) / (Q : ℂ) = Complex.I * ((C₁ / Q : ℝ) : ℂ)
      by push_cast; ring]; exact forall_add_two_mul_imaginary_ne_zero (C₁ / Q) n
  exact complexCaseThreeChiODE_of_whittaker hQ hr hpos
    (fun _ hz ↦ (Complex.hasDerivAt_whittakerM _ hβ (Or.inl hz)).differentiableAt)
    (fun _ hz ↦ differentiableAt_deriv_whittaker_complex (c₀ := 1 / 2)
      (c₁ := caseThreeKappa k C₁ m) (d := 1 / 2 + caseThreeKappa k C₁ m + caseThreeBeta C₁ Q) hz
      (Complex.hasDerivAt_whittakerM _ hβ (Or.inl hz)).differentiableAt
      (Complex.hasDerivAt_whittakerM (caseThreeKappa k C₁ m + 1) hβ (Or.inl hz)).differentiableAt
      (fun _ hu ↦ Complex.deriv_whittakerM _ hβ (Or.inl hu)))
    (fun _ hz ↦ Complex.whittakerM_ode _ hβ (Or.inl hz))
private lemma complexCaseThreeChiODE_whittakerW_aux {Q C₁ m k r : ℝ} (hQ : 0 < Q) (hr : 0 < r)
    (hpos : 0 < k ^ 2 + 2 * C₁ * m) :
    let f := c3fn (Complex.whittakerW (caseThreeKappa k C₁ m) (caseThreeBeta C₁ Q)) k C₁ m Q
    (∀ᶠ s in 𝓝 r, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) r ∧
      ComplexCaseThreeChiODE Q C₁ m k f r :=
  complexCaseThreeChiODE_of_whittaker hQ hr hpos
    (fun _ hz ↦ (Complex.hasDerivAt_whittakerW _ _ hz).differentiableAt)
    (fun _ hz ↦ differentiableAt_deriv_whittaker_complex (c₀ := 1 / 2)
      (c₁ := caseThreeKappa k C₁ m) (d := -1) hz
      (Complex.hasDerivAt_whittakerW _ _ hz).differentiableAt
      (Complex.hasDerivAt_whittakerW (caseThreeKappa k C₁ m + 1) _ hz).differentiableAt
      (fun _ hu ↦ by rw [Complex.deriv_whittakerW _ _ hu]; ring))
    (fun _ hz ↦ Complex.whittakerW_ode _ _ hz)

/-- Complex `(z27)` solution `M_{κ, β}` solves `ComplexCaseThreeChiODE` (`(z26)`). -/
theorem whittakerM_solves_complexCaseThreeChiODE {Q C₁ m k r : ℝ} (hQ : 0 < Q) (hr : 0 < r)
    (hpos : 0 < k ^ 2 + 2 * C₁ * m) : ComplexCaseThreeChiODE Q C₁ m k (fun s : ℝ ↦
      Complex.whittakerM (caseThreeKappa k C₁ m) (caseThreeBeta C₁ Q)
        ((caseThreeScale k C₁ m Q * s : ℝ) : ℂ)) r :=
  (complexCaseThreeChiODE_whittakerM_aux hQ hr hpos).2.2
/-- Complex `(z27)` solution `W_{κ, β}` solves `ComplexCaseThreeChiODE` (`(z26)`). -/
theorem whittakerW_solves_complexCaseThreeChiODE {Q C₁ m k r : ℝ} (hQ : 0 < Q) (hr : 0 < r)
    (hpos : 0 < k ^ 2 + 2 * C₁ * m) : ComplexCaseThreeChiODE Q C₁ m k (fun s : ℝ ↦
      Complex.whittakerW (caseThreeKappa k C₁ m) (caseThreeBeta C₁ Q)
        ((caseThreeScale k C₁ m Q * s : ℝ) : ℂ)) r :=
  (complexCaseThreeChiODE_whittakerW_aux hQ hr hpos).2.2

private lemma caseThreeChiODE_clm_of_complex {Q C₁ m k r : ℝ} {g : ℝ → ℂ} (L : ℂ →L[ℝ] ℝ)
    (hg_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ g s) (hg' : DifferentiableAt ℝ (deriv g) r)
    (hode : ComplexCaseThreeChiODE Q C₁ m k g r) :
    (∀ᶠ s in 𝓝 r, DifferentiableAt ℝ (fun t ↦ L (g t)) s) ∧
      DifferentiableAt ℝ (deriv (fun t ↦ L (g t))) r ∧
      CaseThreeChiODE Q C₁ m k (fun s ↦ L (g s)) r := by
  have hd2 : HasDerivAt (deriv (fun t ↦ L (g t))) (L (deriv (deriv g) r)) r :=
    (L.hasFDerivAt.comp_hasDerivAt r hg'.hasDerivAt).congr_of_eventuallyEq
      (hg_nhd.mono fun s hs ↦ (L.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv)
  have hL := congrArg L ((complexCaseThreeChiODE_iff Q C₁ m k g r).mp hode)
  rw [map_add, show ((r : ℂ) ^ 2) = (((r ^ 2 : ℝ) : ℂ)) by push_cast; rfl] at hL
  simp_rw [← Complex.real_smul, L.map_smul, map_zero] at hL
  exact ⟨hg_nhd.mono fun _ hs ↦ L.differentiableAt.comp _ hs, hd2.differentiableAt,
    by rw [caseThreeChiODE_iff, hd2.deriv]; exact hL⟩

/-- Real and imaginary parts of a `ComplexCaseThreeChiODE` solution satisfy `CaseThreeChiODE`. -/
theorem caseThreeChiODE_re_im_of_complex {Q C₁ m k r : ℝ} {g : ℝ → ℂ}
    (hg_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ g s) (hg' : DifferentiableAt ℝ (deriv g) r)
    (hode : ComplexCaseThreeChiODE Q C₁ m k g r) :
    CaseThreeChiODE Q C₁ m k (fun s ↦ (g s).re) r ∧
      CaseThreeChiODE Q C₁ m k (fun s ↦ (g s).im) r :=
  ⟨(caseThreeChiODE_clm_of_complex Complex.reCLM hg_nhd hg' hode).2.2,
    (caseThreeChiODE_clm_of_complex Complex.imCLM hg_nhd hg' hode).2.2⟩

private lemma radialPhi1ODE_caseThree_of_complex {E e C₁ m Q k r : ℝ} {g : ℝ → ℂ}
    (hQ : 0 < Q) (he : e ≠ 0) (hr : 0 < r) (hC₁ : C₁ ≠ 0)
    (hg_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ g s) (hg' : DifferentiableAt ℝ (deriv g) r)
    (hode : ComplexCaseThreeChiODE Q C₁ m k g r) :
    RadialPhi1ODE (fun s ↦ Q ^ 2 / s ^ 2) (diracU E e m (caseThreePot E e C₁ m Q)
        (fun s ↦ Q ^ 2 / s ^ 2)) m k (fun s ↦ s ^ (-1 / 2 : ℝ) * (g s).re) r ∧
      RadialPhi1ODE (fun s ↦ Q ^ 2 / s ^ 2) (diracU E e m (caseThreePot E e C₁ m Q)
        (fun s ↦ Q ^ 2 / s ^ 2)) m k (fun s ↦ s ^ (-1 / 2 : ℝ) * (g s).im) r :=
  ⟨have h := caseThreeChiODE_clm_of_complex Complex.reCLM hg_nhd hg' hode
   (radialPhi1ODE_caseThreePot_iff_caseThreeChiODE hQ he hr hC₁ h.1 h.2.1).mpr h.2.2,
   have h := caseThreeChiODE_clm_of_complex Complex.imCLM hg_nhd hg' hode
   (radialPhi1ODE_caseThreePot_iff_caseThreeChiODE hQ he hr hC₁ h.1 h.2.1).mpr h.2.2⟩

/-- Real and imaginary parts of `r^(-1/2) M_{κ, β}(scale * r)` solve `RadialPhi1ODE` (`(z15)`). -/
theorem whittakerM_solves_radialPhi1ODE_caseThree {E e C₁ m Q k r : ℝ}
    (hQ : 0 < Q) (he : e ≠ 0) (hr : 0 < r) (hC₁ : C₁ ≠ 0) (hpos : 0 < k ^ 2 + 2 * C₁ * m) :
    RadialPhi1ODE (fun s ↦ Q ^ 2 / s ^ 2)
        (diracU E e m (caseThreePot E e C₁ m Q) (fun s ↦ Q ^ 2 / s ^ 2)) m k
        (fun s ↦ s ^ (-1 / 2 : ℝ) * (Complex.whittakerM (caseThreeKappa k C₁ m)
          (caseThreeBeta C₁ Q) ((caseThreeScale k C₁ m Q * s : ℝ) : ℂ)).re) r ∧
      RadialPhi1ODE (fun s ↦ Q ^ 2 / s ^ 2)
        (diracU E e m (caseThreePot E e C₁ m Q) (fun s ↦ Q ^ 2 / s ^ 2)) m k
        (fun s ↦ s ^ (-1 / 2 : ℝ) * (Complex.whittakerM (caseThreeKappa k C₁ m)
          (caseThreeBeta C₁ Q) ((caseThreeScale k C₁ m Q * s : ℝ) : ℂ)).im) r :=
  have h := complexCaseThreeChiODE_whittakerM_aux hQ hr hpos
  radialPhi1ODE_caseThree_of_complex hQ he hr hC₁ h.1 h.2.1 h.2.2
/-- Real and imaginary parts of `r^(-1/2) W_{κ, β}(scale * r)` solve `RadialPhi1ODE` (`(z15)`). -/
theorem whittakerW_solves_radialPhi1ODE_caseThree {E e C₁ m Q k r : ℝ}
    (hQ : 0 < Q) (he : e ≠ 0) (hr : 0 < r) (hC₁ : C₁ ≠ 0) (hpos : 0 < k ^ 2 + 2 * C₁ * m) :
    RadialPhi1ODE (fun s ↦ Q ^ 2 / s ^ 2)
        (diracU E e m (caseThreePot E e C₁ m Q) (fun s ↦ Q ^ 2 / s ^ 2)) m k
        (fun s ↦ s ^ (-1 / 2 : ℝ) * (Complex.whittakerW (caseThreeKappa k C₁ m)
          (caseThreeBeta C₁ Q) ((caseThreeScale k C₁ m Q * s : ℝ) : ℂ)).re) r ∧
      RadialPhi1ODE (fun s ↦ Q ^ 2 / s ^ 2)
        (diracU E e m (caseThreePot E e C₁ m Q) (fun s ↦ Q ^ 2 / s ^ 2)) m k
        (fun s ↦ s ^ (-1 / 2 : ℝ) * (Complex.whittakerW (caseThreeKappa k C₁ m)
          (caseThreeBeta C₁ Q) ((caseThreeScale k C₁ m Q * s : ℝ) : ℂ)).im) r :=
  have h := complexCaseThreeChiODE_whittakerW_aux hQ hr hpos
  radialPhi1ODE_caseThree_of_complex hQ he hr hC₁ h.1 h.2.1 h.2.2

/-- Repaired `(z29)` complex quantization (`C₁ = E²`): `α² = ν² ↔ E² = k²(1 - 4ν²)/(8mν²)`. -/
theorem caseThree_energy_complex_iff {k m ν E : ℂ} (hk : k ≠ 0) (hm : m ≠ 0) (hν : ν ≠ 0) :
    (k ^ 2 + 2 * E ^ 2 * m ≠ 0 ∧ k ^ 2 / (4 * (k ^ 2 + 2 * E ^ 2 * m)) = ν ^ 2) ↔
      E ^ 2 = k ^ 2 * (1 - 4 * ν ^ 2) / (8 * m * ν ^ 2) := by
  refine ⟨fun ⟨hd, h⟩ ↦ (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hm)
      (pow_ne_zero 2 hν))).mpr (by
    linear_combination -((div_eq_iff (mul_ne_zero (by norm_num) hd)).mp h)), fun hE ↦ ?_⟩
  have hd_eq : k ^ 2 + 2 * E ^ 2 * m = k ^ 2 / (4 * ν ^ 2) := by rw [hE]; field_simp [hm, hν]; ring
  exact ⟨hd_eq ▸ div_ne_zero (pow_ne_zero 2 hk) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hν)),
    by rw [hd_eq]; field_simp [hk, hν]⟩

/-- Under `(z29)` with `ν ≥ 1`, `m > 0`, `k ≠ 0`, no real energy `E` satisfies `α² = ν²`. -/
theorem caseThree_no_real_energy_of_pos {ν m k E : ℝ} (hν : 1 ≤ ν) (hm : 0 < m) (hk : k ≠ 0) :
    (-k) ^ 2 / (4 * (k ^ 2 + 2 * E ^ 2 * m)) ≠ ν ^ 2 := by
  have h1 : (-k) ^ 2 / (4 * (k ^ 2 + 2 * E ^ 2 * m)) ≤ k ^ 2 / (4 * k ^ 2) := by
    rw [neg_sq]; exact div_le_div_of_nonneg_left (sq_nonneg k) (by positivity) (by nlinarith)
  nlinarith [show k ^ 2 / (4 * k ^ 2) = 1 / 4 by field_simp [hk]]

/-- `(z28)` (`E² = k²(1 - ν²)/(2mν²)`) differs from `(z29)` for all `k, m, ν ≠ 0`. -/
theorem caseThree_z28_ne_z29 {k m ν : ℂ} (hk : k ≠ 0) (hm : m ≠ 0) (hν : ν ≠ 0) :
    k ^ 2 * (1 - ν ^ 2) / (2 * m * ν ^ 2) ≠ k ^ 2 * (1 - 4 * ν ^ 2) / (8 * m * ν ^ 2) := by
  intro h; field_simp [hk, hm, hν] at h
  exact (by norm_num : (6 : ℂ) ≠ 0) (by linear_combination h)

/-- Real-energy negative-`C₁` branch (`C₁ = -E²`) for `k < 0`, `m > 0`, `ν ≥ 1`. -/
theorem caseThree_real_energy_neg_C1 {k m ν E : ℝ} (hk : k < 0) (hm : 0 < m) (hν : 1 ≤ ν)
    (hE : E ^ 2 = k ^ 2 * (4 * ν ^ 2 - 1) / (8 * m * ν ^ 2)) :
    0 < k ^ 2 + 2 * (-E ^ 2) * m ∧ -k / (2 * Real.sqrt (k ^ 2 + 2 * (-E ^ 2) * m)) = ν := by
  have hq_pos : 0 < -k / (2 * ν) := div_pos (neg_pos.mpr hk) (by linarith)
  rw [show k ^ 2 + 2 * (-E ^ 2) * m = (-k / (2 * ν)) ^ 2 by
    rw [hE]; field_simp [hm.ne', (by linarith : (0 : ℝ) < ν).ne']; ring, Real.sqrt_sq hq_pos.le]
  exact ⟨sq_pos_of_pos hq_pos, by field_simp [hk.ne, (by linarith : (0 : ℝ) < ν).ne']⟩

/-! ### 4. Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness inhabiting `(z12)`, `(z14)`, `(z27)`, and negative-`C₁` branch. -/
theorem nonExtremalWhittaker_nonvacuous_witness :
    AsymptoticK0PhiBarODE 1 1 1 2 2
        (fun s ↦ s ^ (3 / 2 : ℝ) * Real.besselK 2 (Real.sqrt (2 * 1 * s / (2 * 1 + 1 * 2)))) 1 ∧
      AsymptoticK0PhiBarODE 1 1 1 2 2
        (fun s ↦ s ^ (3 / 2 : ℝ) * Real.besselI 2 (Real.sqrt (2 * 1 * s / (2 * 1 + 1 * 2)))) 1 ∧
      ChiZeroEnergyODE 1 2 1 2 1 (fun s ↦ Real.whittakerW (1 / 2) 1 (2 * 1 * s / 2)) 1 ∧
      GaugePhi1ODE (fun s ↦ (2 : ℝ) ^ 2 / s ^ 2)
        (diracU 0 1 1 (fun s ↦ 2 / s) (fun s ↦ (2 : ℝ) ^ 2 / s ^ 2)) 1 1
        (fun s ↦ s * Real.whittakerW (1 / 2) 1 (2 * 1 * s / 2)) 1 ∧
      RadialPhi1ODE (fun s ↦ (2 : ℝ) ^ 2 / s ^ 2)
        (diracU 0 1 1 (fun s ↦ 2 / s) (fun s ↦ (2 : ℝ) ^ 2 / s ^ 2)) 1 1
        (fun s ↦ s ^ (1 / 2 : ℝ) * Real.whittakerW (1 / 2) 1 (2 * 1 * s / 2)) 1 ∧
      RadialPhi1ODE (fun s ↦ (2 : ℝ) ^ 2 / s ^ 2)
        (diracU 1 1 1 (caseThreePot 1 1 1 1 2) (fun s ↦ (2 : ℝ) ^ 2 / s ^ 2)) 1 1
        (fun s ↦ s ^ (-1 / 2 : ℝ) * (Complex.whittakerW (caseThreeKappa 1 1 1)
          (caseThreeBeta 1 2) ((caseThreeScale 1 1 1 2 * s : ℝ) : ℂ)).re) 1 ∧
      (0 < (-2 : ℝ) ^ 2 + 2 * (-(Real.sqrt (3 / 2)) ^ 2) * 1 ∧
        -(-2 : ℝ) / (2 * Real.sqrt ((-2 : ℝ) ^ 2 + 2 * (-(Real.sqrt (3 / 2)) ^ 2) * 1)) = 1) :=
  ⟨besselK_two_solves_asymptoticK0PhiBarODE one_pos (by norm_num),
    besselI_two_solves_asymptoticK0PhiBarODE one_pos (by norm_num),
    whittakerW_solves_chiZeroEnergyODE two_pos one_pos one_pos one_ne_zero (Or.inl (by norm_num)),
    whittakerW_solves_gaugePhi1ODE_zero_energy two_pos one_pos one_pos one_ne_zero one_ne_zero
      (by norm_num),
    whittakerW_solves_radialPhi1ODE_zero_energy two_pos one_pos one_pos one_ne_zero one_ne_zero
      (by norm_num),
    (whittakerW_solves_radialPhi1ODE_caseThree two_pos one_ne_zero one_pos one_ne_zero
      (by norm_num)).1,
    caseThree_real_energy_neg_C1 (by norm_num) one_pos le_rfl
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)⟩

end Papers.arxiv_2107_09503

end
