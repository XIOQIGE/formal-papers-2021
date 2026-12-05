module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Sickotra, "Solitons: Kinks,
   Collisions and Breathers", arXiv:2103.12916 (v1), https://arxiv.org/abs/2103.12916. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2103_12916.Defs
public import Papers.arxiv_2103_12916.DiscreteSG
public import Papers.arxiv_2103_12916.SingleKinks
public import Papers.arxiv_2103_12916.StaticAndBogomolnyi

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2103_12916.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Formalization Notes: Counterexamples and Sharp Repairs for `arXiv:2103.12916v1`

This module formalizes concrete, standard-Lean-axiom counterexamples and sharp repairs for the
compiled typographical/algebraic slips in *Solitons: Kinks, Collisions and Breathers*
(`arXiv:2103.12916v1`):

1. **Section 4.1.2 (line 284)**: `erratum_phi4_vacuum_deriv` shows `V'(0) = 0` while `0` is a
   local maximum (`V(0) = 1 / 2 ≠ 0`), not a vacuum of `V(u) = (1 - u²)² / 2`.
2. **Section 4.2.1, eq. \eqref{momsg} (line 406)**: `erratum_momsg_sign` and
   `erratum_momsg_sign_half` refute `P_sg = -8 γ v` for every non-zero kink speed `v ∈ (-1, 1)`
   (the true momentum is `+8 γ v`).
3. **Section 4.2.1, eq. \eqref{specialrel} (line 418)**: `erratum_specialrel_c_pow` refutes
   `E² - P² c² = m₀² c²` at `(m₀, c, v) = (1, 2, 0)`, and `relativistic_energy_momentum_sq`
   proves the dimensionally consistent identity `E² - P² c² = m₀² c⁴`.
4. **Section 4.3.2 (line 602)**: `erratum_phi4_static_integral` refutes `d/du tanh(u) = (1 - u²)⁻¹`
   at `u = 1 / 2`, and `hasDerivAt_artanh_formula` proves
   `d/du ((1/2) ln((1+u)/(1-u))) = (1 - u²)⁻¹` on `(-1, 1)`.
5. **Section 4.4 (line 653)**: `erratum_bogomolnyi_kink_sign` shows `(u_x + F'(u))² = 16 ≠ 0` at
   `x = 0` for the static Sine–Gordon kink (the vanishing kink quantity is `(u_x - F'(u))² = 0`).
6. **Section 5.1, eq. \eqref{transformedsg} (line 775)**: `erratum_transformed_sg_pde` refutes
   `φ_tt - φ_xx - φ(1 - φ²)/(1 + φ²)² = 0` for `φ = tan(u/4)` with `u = sgKink 0`, and
   `transformed_sg_pde_kink_zero` verifies the corrected transformed Sine–Gordon PDE.
7. **Section 5.1.1 (line 854)**: `erratum_kinkkink_gamma_factor` proves that substituting
   `(1 - v)⁻¹/²` for `γ = (1 - v²)⁻¹/²` in the two-kink ansatz fails to solve the Sine–Gordon
   equation at `v = 1 / 2`.
8. **Section 6.3 (line 1165)**: `erratum_phonon_cutoff_ineq` refutes the strict inequality
   `ω_π > √(1 + 4 / h²)` since `ω_π = √(1 + 4 / h²)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_12916

open Filter Set
open scoped Topology

/-! ### §4.1.2 `φ⁴` Vacuum Derivative Slip -/

section Phi4VacuumErratum

/-- **Section 4.1.2 (line 284) counterexample**: `u = 0` satisfies `V'(0) = 0` for the `φ⁴`
potential `V(u) = (1 - u²)² / 2`, but `V(0) = 1 / 2 ≠ 0`, so `0` is not a vacuum. -/
theorem erratum_phi4_vacuum_deriv :
    deriv phi4Potential 0 = 0 ∧ ¬ IsVacuum phi4Potential 0 := by
  refine ⟨by simp, ?_⟩
  simp [phi4Potential_apply]

end Phi4VacuumErratum

/-! ### §4.2.1 Sine–Gordon Momentum Sign & Relativistic Dispersion Exponent -/

section MomentumAndDispersionErrata

/-- **Section 4.2.1, eq. \eqref{momsg} (line 406) counterexample**: for every non-zero velocity
`v ∈ (-1, 1)` and time `t ∈ ℝ`, the Sine–Gordon kink momentum `P_sg = 8 γ v` is unequal to the
printed `-8 γ v`. -/
theorem erratum_momsg_sign {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (hv0 : v ≠ 0) (t : ℝ) :
    totalMomentum (sgKink v) t ≠ -8 * lorentzGamma v * v := by
  rw [totalMomentum_sgKink hv t]
  intro heq
  have h16 : 16 * lorentzGamma v * v = 0 := by linarith
  rcases mul_eq_zero.mp h16 with h1 | hv_zero
  · rcases mul_eq_zero.mp h1 with h16_zero | hgamma_zero
    · norm_num at h16_zero
    · exact lorentzGamma_ne_zero hv hgamma_zero
  · exact hv0 hv_zero

/-- Concrete instantiation of `erratum_momsg_sign` at `v = 1 / 2` and `t = 0`. -/
theorem erratum_momsg_sign_half :
    totalMomentum (sgKink (1 / 2)) 0 ≠ -8 * lorentzGamma (1 / 2) * (1 / 2) :=
  erratum_momsg_sign (by norm_num) (by norm_num) 0

/-- **Section 4.2.1, eq. \eqref{specialrel} (line 418) counterexample**: at rest (`P = 0`) with
`m₀ = 1`, `c = 2`, and `E = m₀ c² = 4`, we have `E² - P² c² = m₀² c⁴ = 16 ≠ 4 = m₀² c²`. -/
theorem erratum_specialrel_c_pow :
    let m₀ : ℝ := 1
    let c : ℝ := 2
    let E : ℝ := m₀ * c ^ 2
    let P : ℝ := 0
    E ^ 2 - P ^ 2 * c ^ 2 = m₀ ^ 2 * c ^ 4 ∧
      E ^ 2 - P ^ 2 * c ^ 2 ≠ m₀ ^ 2 * c ^ 2 := by
  norm_num

/-- **Corrected relativistic energy–momentum dispersion relation**
(repair of eq. \eqref{specialrel}): for `c > 0`, `|v| < c`, `γ = (1 - (v / c)²)⁻¹/²`,
`E = γ m₀ c²`, and `P = γ m₀ v`, one has `E² - P² c² = m₀² c⁴`. -/
theorem relativistic_energy_momentum_sq {m₀ c v : ℝ} (hc : 0 < c) (hv : |v| < c) :
    let γ : ℝ := (1 - (v / c) ^ 2) ^ (-(1 / 2 : ℝ))
    let E : ℝ := γ * m₀ * c ^ 2
    let P : ℝ := γ * m₀ * v
    E ^ 2 - P ^ 2 * c ^ 2 = m₀ ^ 2 * c ^ 4 := by
  have hv_bounds := abs_lt.mp hv
  have hvc : v / c ∈ Set.Ioo (-1) 1 := by
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hc]
      linarith [hv_bounds.1]
    · rw [div_lt_one hc]
      exact hv_bounds.2
  have hγ_eq : (1 - (v / c) ^ 2) ^ (-(1 / 2 : ℝ)) = lorentzGamma (v / c) :=
    (lorentzGamma_eq_rpow hvc).symm
  have hγ_sq : lorentzGamma (v / c) ^ 2 * (1 - (v / c) ^ 2) = 1 :=
    lorentzGamma_sq_mul hvc
  dsimp only
  rw [hγ_eq]
  have hc_ne : c ≠ 0 := hc.ne'
  calc (lorentzGamma (v / c) * m₀ * c ^ 2) ^ 2 - (lorentzGamma (v / c) * m₀ * v) ^ 2 * c ^ 2
      = m₀ ^ 2 * c ^ 4 * (lorentzGamma (v / c) ^ 2 * (1 - (v / c) ^ 2)) := by field_simp
    _ = m₀ ^ 2 * c ^ 4 := by rw [hγ_sq, mul_one]

end MomentumAndDispersionErrata

/-! ### §4.3.2 `φ⁴` Separation-of-Variables Antiderivative & §4.4 Bogomol'nyi Sign -/

section StaticIntegralAndBogomolnyiErrata

/-- **Section 4.3.2 (line 602) counterexample**: `tanh` is not an antiderivative of `(1 - u²)⁻¹`
(at `u = 1 / 2`, `d/du tanh(1 / 2) = sech²(1 / 2) < 1 < 4 / 3 = (1 - (1 / 2)²)⁻¹`). -/
theorem erratum_phi4_static_integral :
    deriv Real.tanh (1 / 2) ≠ (1 - (1 / 2 : ℝ) ^ 2)⁻¹ := by
  rw [(Real.hasDerivAt_tanh (1 / 2 : ℝ)).deriv]
  have hsinh_ne : Real.sinh (1 / 2 : ℝ) ≠ 0 := by
    intro h0
    have h1 := Real.sinh_eq_zero.mp h0
    norm_num at h1
  have hcosh_sq : Real.cosh (1 / 2 : ℝ) ^ 2 = Real.sinh (1 / 2 : ℝ) ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (1 / 2 : ℝ)]
  have hsq_gt : 1 < Real.cosh (1 / 2 : ℝ) ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hsinh_ne]
  have hinv_lt : (Real.cosh (1 / 2 : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq_gt
  intro heq
  norm_num at heq
  linarith

/-- **Sharp repair of Section 4.3.2 (line 602)**: on `(-1, 1)`, the logarithmic inverse hyperbolic
tangent `(1 / 2) ln((1 + u) / (1 - u))` has derivative `(1 - u²)⁻¹`. -/
theorem hasDerivAt_artanh_formula {u : ℝ} (hu : u ∈ Set.Ioo (-1) 1) :
    HasDerivAt (fun w ↦ (1 / 2 : ℝ) * Real.log ((1 + w) / (1 - w))) (1 - u ^ 2)⁻¹ u := by
  have h1p : 0 < 1 + u := by linarith [hu.1]
  have h1m : 0 < 1 - u := by linarith [hu.2]
  have hd_num : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 u :=
    (hasDerivAt_id' u).const_add (1 : ℝ)
  have hd_den : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) u := by
    convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1
    ring
  have hd_div : HasDerivAt (fun w : ℝ ↦ (1 + w) / (1 - w))
      ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) u :=
    hd_num.div hd_den h1m.ne'
  have hratio_ne : (1 + u) / (1 - u) ≠ 0 := (div_pos h1p h1m).ne'
  have hd_log : HasDerivAt (fun w : ℝ ↦ Real.log ((1 + w) / (1 - w)))
      (((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) / ((1 + u) / (1 - u))) u :=
    hd_div.log hratio_ne
  refine (hd_log.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have h1p_ne : 1 + u ≠ 0 := h1p.ne'
  have h1m_ne : 1 - u ≠ 0 := h1m.ne'
  have h1u2_ne : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  field_simp
  ring

/-- **Section 4.4 (line 653) counterexample**: for the static Sine–Gordon kink `u = staticSGKink 0`,
the printed sum `(u_x + F'(u))²` evaluates to `16 ≠ 0` at `x = 0` (the vanishing quantity in the
Bogomol'nyi kink argument is `(u_x - F'(u))² = 0`). -/
theorem erratum_bogomolnyi_kink_sign :
    (deriv (staticSGKink 0) 0 +
        deriv (bogomolnyiSuperpotential sgPotential 0) (staticSGKink 0 0)) ^ 2 = 16 ∧
      (deriv (staticSGKink 0) 0 +
        deriv (bogomolnyiSuperpotential sgPotential 0) (staticSGKink 0 0)) ^ 2 ≠ 0 := by
  have hkink0 : staticSGKink 0 0 = Real.pi := by
    simp only [staticSGKink_apply, add_zero, Real.exp_zero, Real.arctan_one]
    ring
  have hVpi : sgPotential Real.pi = 2 := by
    simp only [sgPotential_apply, Real.cos_pi]
    norm_num
  have hdu : deriv (staticSGKink 0) 0 = 2 := by
    rw [deriv_staticSGKink_eq 0 0, hkink0, hVpi,
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdF : deriv (bogomolnyiSuperpotential sgPotential 0) (staticSGKink 0 0) = 2 := by
    rw [(hasDerivAt_bogomolnyiSuperpotential (contDiff_sgPotential (n := ⊤)).continuous 0
      (staticSGKink 0 0)).deriv, hkink0, hVpi,
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hdu, hdF]
  norm_num

end StaticIntegralAndBogomolnyiErrata

/-! ### §5.1 Transformed Sine–Gordon PDE & §5.1.1 Two-Kink Lorentz Factor -/

section TransformedSGAndTwoKinkErrata

private theorem tan_quarter_sgKink_zero (x t : ℝ) :
    Real.tan (sgKink 0 x t / 4) = Real.exp x := by
  simp only [sgKink_apply, lorentzGamma_zero, zero_mul, sub_zero, one_mul]
  rw [show 4 * Real.arctan (Real.exp x) / 4 = Real.arctan (Real.exp x) by ring,
    Real.tan_arctan]

/-- **Section 5.1, eq. \eqref{transformedsg} (line 775) counterexample**: for the static
Sine–Gordon kink `u = sgKink 0`, `φ = tan(u / 4) = exp x` fails the printed transformed PDE
`φ_tt - φ_xx - φ(1 - φ²)/(1 + φ²)² = 0` at `(0, 0)`, yielding `-1 ≠ 0`. -/
theorem erratum_transformed_sg_pde :
    let u := sgKink 0
    let φ : ℝ → ℝ → ℝ := fun x t ↦ Real.tan (u x t / 4)
    IsSineGordonSol u ∧
      deriv (fun s ↦ deriv (fun r ↦ φ 0 r) s) 0 -
        deriv (fun y ↦ deriv (fun z ↦ φ z 0) y) 0 -
        φ 0 0 * (1 - φ 0 0 ^ 2) / (1 + φ 0 0 ^ 2) ^ 2 = -1 ∧
      deriv (fun s ↦ deriv (fun r ↦ φ 0 r) s) 0 -
        deriv (fun y ↦ deriv (fun z ↦ φ z 0) y) 0 -
        φ 0 0 * (1 - φ 0 0 ^ 2) / (1 + φ 0 0 ^ 2) ^ 2 ≠ 0 := by
  dsimp only
  have hsol : IsSineGordonSol (sgKink 0) := isSineGordonSol_sgKink (by norm_num)
  have hφ : ∀ x t : ℝ, Real.tan (sgKink 0 x t / 4) = Real.exp x := tan_quarter_sgKink_zero
  have hφtt : deriv (fun s ↦ deriv (fun r ↦ Real.tan (sgKink 0 0 r / 4)) s) 0 = 0 := by
    simp only [hφ, deriv_const]
  have hφx : (fun y ↦ deriv (fun z ↦ Real.tan (sgKink 0 z 0 / 4)) y) = Real.exp := by
    ext y
    simp only [hφ, Real.deriv_exp]
  have hφxx : deriv (fun y ↦ deriv (fun z ↦ Real.tan (sgKink 0 z 0 / 4)) y) 0 = 1 := by
    rw [hφx, Real.deriv_exp, Real.exp_zero]
  have hval : Real.tan (sgKink 0 0 0 / 4) = 1 := by
    rw [hφ, Real.exp_zero]
  refine ⟨hsol, ?_, ?_⟩
  · rw [hφtt, hφxx, hval]
    norm_num
  · rw [hφtt, hφxx, hval]
    norm_num

/-- **Corrected transformed Sine–Gordon PDE (repair of eq. \eqref{transformedsg})**: for
`φ(x, t) = tan(sgKink 0 x t / 4) = exp x`, the exact transformed PDE
`(1 + φ²)(φ_tt - φ_xx) - 2 φ (φ_t² - φ_x²) + φ (1 - φ²) = 0` holds identically on `ℝ × ℝ`. -/
theorem transformed_sg_pde_kink_zero (x t : ℝ) :
    let φ : ℝ → ℝ → ℝ := fun x t ↦ Real.tan (sgKink 0 x t / 4)
    (1 + φ x t ^ 2) *
        (deriv (fun s ↦ deriv (fun r ↦ φ x r) s) t -
          deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x) -
      2 * φ x t *
        (deriv (fun s ↦ φ x s) t ^ 2 - deriv (fun y ↦ φ y t) x ^ 2) +
      φ x t * (1 - φ x t ^ 2) = 0 := by
  dsimp only
  have hφ : ∀ y s : ℝ, Real.tan (sgKink 0 y s / 4) = Real.exp y := tan_quarter_sgKink_zero
  have hφt : deriv (fun s ↦ Real.tan (sgKink 0 x s / 4)) t = 0 := by
    simp only [hφ, deriv_const]
  have hφtt : deriv (fun s ↦ deriv (fun r ↦ Real.tan (sgKink 0 x r / 4)) s) t = 0 := by
    simp only [hφ, deriv_const]
  have hφx : deriv (fun y ↦ Real.tan (sgKink 0 y t / 4)) x = Real.exp x := by
    simp only [hφ, Real.deriv_exp]
  have hφxx : deriv (fun y ↦ deriv (fun z ↦ Real.tan (sgKink 0 z t / 4)) y) x = Real.exp x := by
    have hfn : (fun y ↦ deriv (fun z ↦ Real.tan (sgKink 0 z t / 4)) y) = Real.exp := by
      ext y
      simp only [hφ, Real.deriv_exp]
    rw [hfn, Real.deriv_exp]
  rw [hφtt, hφxx, hφt, hφx, hφ]
  ring

/-- **Section 5.1.1 (line 854) counterexample**: replacing `γ = (1 - v²)⁻¹/²` by `(1 - v)⁻¹/²` in
the two-kink profile `u(x, t) = 4 arctan(v sinh(x / √(1 - v)) / cosh(v t / √(1 - v)))` at
`v = 1 / 2` yields a function that does not solve the Sine–Gordon equation. -/
theorem erratum_kinkkink_gamma_factor :
    let v : ℝ := 1 / 2
    let u_bad : ℝ → ℝ → ℝ := fun x t ↦
      4 * Real.arctan
        (v * Real.sinh (x / Real.sqrt (1 - v)) / Real.cosh (v * t / Real.sqrt (1 - v)))
    ¬ IsSineGordonSol u_bad := by
  dsimp only
  set a : ℝ := (Real.sqrt (1 - (1 / 2 : ℝ)))⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have ha_sq : a ^ 2 = 2 := by
    dsimp only [a]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  set u_bad : ℝ → ℝ → ℝ := fun x t ↦
    4 * Real.arctan
      ((1 / 2 : ℝ) * Real.sinh (x / Real.sqrt (1 - (1 / 2 : ℝ))) /
        Real.cosh ((1 / 2 : ℝ) * t / Real.sqrt (1 - (1 / 2 : ℝ))))
  let g : ℝ → ℝ → ℝ := fun x t ↦
    (1 / 2 : ℝ) * Real.sinh (a * x) * (Real.cosh ((1 / 2 : ℝ) * a * t))⁻¹
  have hu_eq : ∀ x t, u_bad x t = 4 * Real.arctan (g x t) := fun x t ↦ by
    simp only [u_bad, g, a, div_eq_mul_inv]
    ring_nf
  have hgt (x s : ℝ) :
      HasDerivAt (fun r ↦ g x r)
        (-((1 / 4 : ℝ) * a * Real.sinh (a * x)) *
          (Real.tanh ((1 / 2 : ℝ) * a * s) * (Real.cosh ((1 / 2 : ℝ) * a * s))⁻¹)) s := by
    have hlin : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * a * r) ((1 / 2 : ℝ) * a) s := by
      simpa using (hasDerivAt_id' s).const_mul ((1 / 2 : ℝ) * a)
    have hsech : HasDerivAt (fun r : ℝ ↦ (Real.cosh ((1 / 2 : ℝ) * a * r))⁻¹)
        (-Real.tanh ((1 / 2 : ℝ) * a * s) * (Real.cosh ((1 / 2 : ℝ) * a * s))⁻¹ *
          ((1 / 2 : ℝ) * a)) s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_inv_cosh ((1 / 2 : ℝ) * a * s)).comp s hlin
    convert hsech.const_mul ((1 / 2 : ℝ) * Real.sinh (a * x)) using 1
    ring
  have hut (x s : ℝ) :
      HasDerivAt (fun r ↦ u_bad x r)
        (4 * (1 + g x s ^ 2)⁻¹ *
          (-((1 / 4 : ℝ) * a * Real.sinh (a * x)) *
            (Real.tanh ((1 / 2 : ℝ) * a * s) * (Real.cosh ((1 / 2 : ℝ) * a * s))⁻¹))) s := by
    have hfn : (fun r ↦ u_bad x r) = fun r ↦ 4 * Real.arctan (g x r) := funext (hu_eq x)
    rw [hfn]
    convert ((hgt x s).arctan.const_mul 4) using 1
    ring
  have hutt0 (x : ℝ) :
      HasDerivAt (fun s ↦ deriv (fun r ↦ u_bad x r) s)
        (-(1 / 2 : ℝ) * a ^ 2 * Real.sinh (a * x) *
          (1 + ((1 / 2 : ℝ) * Real.sinh (a * x)) ^ 2)⁻¹) 0 := by
    have hderiv_eq : (fun s ↦ deriv (fun r ↦ u_bad x r) s) =
        fun s ↦ (4 * (1 + g x s ^ 2)⁻¹ * (-((1 / 4 : ℝ) * a * Real.sinh (a * x)))) *
          (Real.tanh ((1 / 2 : ℝ) * a * s) * (Real.cosh ((1 / 2 : ℝ) * a * s))⁻¹) := by
      ext s
      rw [(hut x s).deriv]
      ring
    rw [hderiv_eq]
    have hd1 : DifferentiableAt ℝ
        (fun s ↦ 4 * (1 + g x s ^ 2)⁻¹ * (-((1 / 4 : ℝ) * a * Real.sinh (a * x)))) 0 := by
      have hg_diff : DifferentiableAt ℝ (fun s ↦ g x s) 0 := (hgt x 0).differentiableAt
      have hden_ne : 1 + g x 0 ^ 2 ≠ 0 := by positivity
      exact (((hg_diff.pow 2).const_add 1).inv hden_ne |>.const_mul 4).mul_const _
    have hd2 : HasDerivAt
        (fun s ↦ Real.tanh ((1 / 2 : ℝ) * a * s) * (Real.cosh ((1 / 2 : ℝ) * a * s))⁻¹)
        ((1 / 2 : ℝ) * a) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * a * s) ((1 / 2 : ℝ) * a) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul ((1 / 2 : ℝ) * a)
      have htanh : HasDerivAt (fun s ↦ Real.tanh ((1 / 2 : ℝ) * a * s)) ((1 / 2 : ℝ) * a) 0 := by
        have ht := (Real.hasDerivAt_tanh ((1 / 2 : ℝ) * a * 0)).comp (0 : ℝ) hlin
        simpa [Function.comp_def] using ht
      have hsech : HasDerivAt (fun s ↦ (Real.cosh ((1 / 2 : ℝ) * a * s))⁻¹) 0 0 := by
        have hs := (Real.hasDerivAt_inv_cosh ((1 / 2 : ℝ) * a * 0)).comp (0 : ℝ) hlin
        simpa [Function.comp_def] using hs
      convert htanh.mul hsech using 1
      simp
    convert hd1.hasDerivAt.mul hd2 using 1
    simp only [g, mul_zero, Real.tanh_zero, Real.cosh_zero, inv_one, mul_one]
    ring
  have hgx0 (y : ℝ) :
      HasDerivAt (fun z ↦ g z 0) ((1 / 2 : ℝ) * a * Real.cosh (a * y)) y := by
    have hfn : (fun z ↦ g z 0) = fun z ↦ (1 / 2 : ℝ) * Real.sinh (a * z) := by
      ext z
      simp [g]
    rw [hfn]
    have hlin : HasDerivAt (fun z : ℝ ↦ a * z) a y := by
      simpa using (hasDerivAt_id' y).const_mul a
    simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using
      (((Real.hasDerivAt_sinh (a * y)).comp y hlin).const_mul (1 / 2 : ℝ))
  have hux0 (y : ℝ) :
      HasDerivAt (fun z ↦ u_bad z 0)
        (4 * (1 + ((1 / 2 : ℝ) * Real.sinh (a * y)) ^ 2)⁻¹ *
          ((1 / 2 : ℝ) * a * Real.cosh (a * y))) y := by
    have hfn : (fun z ↦ u_bad z 0) = fun z ↦ 4 * Real.arctan (g z 0) :=
      funext fun z ↦ hu_eq z 0
    rw [hfn]
    have hg0 : g y 0 = (1 / 2 : ℝ) * Real.sinh (a * y) := by simp [g]
    convert ((hgx0 y).arctan.const_mul 4) using 1
    rw [hg0]
    ring
  have huxx0 (x : ℝ) :
      HasDerivAt (fun y ↦ deriv (fun z ↦ u_bad z 0) y)
        (4 * (-((1 + ((1 / 2 : ℝ) * Real.sinh (a * x)) ^ 2) ^ 2)⁻¹ *
            (2 * ((1 / 2 : ℝ) * Real.sinh (a * x)) * ((1 / 2 : ℝ) * a * Real.cosh (a * x)))) *
          ((1 / 2 : ℝ) * a * Real.cosh (a * x)) +
          4 * (1 + ((1 / 2 : ℝ) * Real.sinh (a * x)) ^ 2)⁻¹ *
            ((1 / 2 : ℝ) * a ^ 2 * Real.sinh (a * x))) x := by
    have hderiv_eq : (fun y ↦ deriv (fun z ↦ u_bad z 0) y) =
        fun y ↦ 4 * (1 + ((1 / 2 : ℝ) * Real.sinh (a * y)) ^ 2)⁻¹ *
          ((1 / 2 : ℝ) * a * Real.cosh (a * y)) :=
      funext fun y ↦ (hux0 y).deriv
    rw [hderiv_eq]
    have hlin : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
      simpa using (hasDerivAt_id' x).const_mul a
    have hsinh : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.sinh (a * y))
        ((1 / 2 : ℝ) * a * Real.cosh (a * x)) x := by
      simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using
        (((Real.hasDerivAt_sinh (a * x)).comp x hlin).const_mul (1 / 2 : ℝ))
    have hcosh : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * a * Real.cosh (a * y))
        ((1 / 2 : ℝ) * a ^ 2 * Real.sinh (a * x)) x := by
      simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm, sq] using
        (((Real.hasDerivAt_cosh (a * x)).comp x hlin).const_mul ((1 / 2 : ℝ) * a))
    have hden_ne : 1 + ((1 / 2 : ℝ) * Real.sinh (a * x)) ^ 2 ≠ 0 := by positivity
    have hsq : HasDerivAt (fun y : ℝ ↦ ((1 / 2 : ℝ) * Real.sinh (a * y)) ^ 2)
        (2 * ((1 / 2 : ℝ) * Real.sinh (a * x)) * ((1 / 2 : ℝ) * a * Real.cosh (a * x))) x := by
      convert hsinh.pow 2 using 1
      ring
    have hinv : HasDerivAt (fun y : ℝ ↦ 4 * (1 + ((1 / 2 : ℝ) * Real.sinh (a * y)) ^ 2)⁻¹)
        (4 * (-((1 + ((1 / 2 : ℝ) * Real.sinh (a * x)) ^ 2) ^ 2)⁻¹ *
          (2 * ((1 / 2 : ℝ) * Real.sinh (a * x)) * ((1 / 2 : ℝ) * a * Real.cosh (a * x))))) x := by
      convert ((hsq.const_add 1).inv hden_ne).const_mul 4 using 1
      ring
    exact hinv.mul hcosh
  intro hsol
  have hpde := ((isSineGordonSolOn_iff _ _).mp ((isSineGordonSol_iff _).mp hsol) (1 / 2) 0
    (Set.mem_univ (1 / 2, 0))).2.2.2.2
  rw [(hutt0 (1 / 2)).deriv, (huxx0 (1 / 2)).deriv, hu_eq (1 / 2) 0] at hpde
  have hg_val : g (1 / 2) 0 = Real.sinh (a * (1 / 2)) / 2 := by
    simp [g, div_eq_mul_inv, mul_comm]
  rw [hg_val, sin_four_mul_arctan] at hpde
  set S : ℝ := Real.sinh (a * (1 / 2))
  set Ch : ℝ := Real.cosh (a * (1 / 2))
  have hCh2 : Ch ^ 2 = S ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (a * (1 / 2))]
  have hden3 : 4 + S ^ 2 ≠ 0 := by positivity
  have hres : 4 * S * (S ^ 2 - 4) / (4 + S ^ 2) ^ 2 = 0 := by
    have h1 : 1 + (1 / 2 * S) ^ 2 = (4 + S ^ 2) / 4 := by ring
    have h2 : (S / 2) ^ 2 + 1 = (4 + S ^ 2) / 4 := by ring
    have hcalc : -(1 / 2 : ℝ) * a ^ 2 * S * (1 + (1 / 2 * S) ^ 2)⁻¹ -
        (4 * (-((1 + (1 / 2 * S) ^ 2) ^ 2)⁻¹ * (2 * (1 / 2 * S) * (1 / 2 * a * Ch))) *
          (1 / 2 * a * Ch) +
          4 * (1 + (1 / 2 * S) ^ 2)⁻¹ * (1 / 2 * a ^ 2 * S)) +
        (4 * (S / 2) - 4 * (S / 2) ^ 3) / ((S / 2) ^ 2 + 1) ^ 2 =
        4 * S * (S ^ 2 - 4) / (4 + S ^ 2) ^ 2 := by
      rw [h1, h2]
      field_simp
      rw [ha_sq, hCh2]
      ring
    linarith
  have hnum : 4 * S * (S ^ 2 - 4) = 0 :=
    (div_eq_zero_iff.mp hres).resolve_right (pow_ne_zero 2 hden3)
  have hS_pos : 0 < S := Real.sinh_pos_iff.mpr (mul_pos ha_pos (by norm_num))
  have ha_half_lt_one : a * (1 / 2) < 1 := by
    have hsq : (a * (1 / 2)) ^ 2 < 1 ^ 2 := by
      calc (a * (1 / 2)) ^ 2 = a ^ 2 * (1 / 4) := by ring
        _ = 2 * (1 / 4) := by rw [ha_sq]
        _ < 1 ^ 2 := by norm_num
    nlinarith [mul_pos ha_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hS_lt_two : S < 2 := by
    have hlt1 : S < Real.sinh 1 := Real.sinh_lt_sinh.mpr ha_half_lt_one
    have hexp_neg_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.exp_add]
        simp
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      nlinarith
    have hexp1 : Real.exp 1 ≤ 4 := by
      have h1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]
        norm_num
      have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
      nlinarith
    have hexp_neg_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hsinh1 : Real.sinh 1 < 2 := by
      rw [Real.sinh_eq]
      linarith
    linarith
  have hS2_ne : S ^ 2 - 4 ≠ 0 := by nlinarith
  rcases mul_eq_zero.mp hnum with h4S | hS2
  · linarith
  · exact hS2_ne hS2

end TransformedSGAndTwoKinkErrata

/-! ### §6.3 Discrete Phonon Cutoff Frequency Inequality -/

section DiscretePhononErratum

/-- **Section 6.3 (line 1165) counterexample**: the Debye cutoff frequency at `κ = π` equals
`√(1 + 4 / h²)`, refuting the printed strict inequality `ω_π > √(1 + 4 / h²)`. -/
theorem erratum_phonon_cutoff_ineq (h : ℝ) :
    ¬ (discretePhononFreq h Real.pi > Real.sqrt (1 + 4 / h ^ 2)) := by
  rw [discretePhononFreq_pi]
  exact lt_irrefl _

end DiscretePhononErratum

end Papers.arxiv_2103_12916
