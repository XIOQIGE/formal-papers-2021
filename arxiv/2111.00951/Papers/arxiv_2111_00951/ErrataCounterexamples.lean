module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Freire, Xiangru Xu, "Flatness-based
   Quadcopter Trajectory Planning and Tracking with Continuous-time Safety Guarantees",
   arXiv:2111.00951 (v1), https://arxiv.org/abs/2111.00951, DOI:
   https://doi.org/10.1109/TCST.2023.3250954. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00951.QuadcopterModel
public import Papers.arxiv_2111_00951.FlatnessConeAndReduced
public import Papers.arxiv_2111_00951.SafetyTrackingQP

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FinCases

/-!
# Formalization Notes Counterexamples (`arXiv:2111.00951v1`)

This module establishes compiling counterexamples on genuine paper carriers for the three
discrepancies found in `main.tex` (`arXiv:2111.00951v1`):

1. **Erratum 1 (`Eq. (50b)` / `\eqref{inverpsi2}` `cos θ` placement)**:
   `erratum1_invPsiPaper_ne` (right-inverse failure `Ψ(Ψ⁻¹_paper(μ, ψ)) ≠ μ` while the repaired
   `invPsi` recovers `μ` exactly) and `erratum1_prop3_violation` (full Proposition 3 violation under
   `invPsiPaper` along an exact constant-acceleration trajectory satisfying all reference bounds).
2. **Erratum 2 (`Corollary 2` and `Proposition 3` missing initial velocity bound)**:
   `erratum2_cor2_and_prop3_violation`, an explicit `C^∞` closed-loop trajectory satisfying every
   hypothesis of Theorem 2 and Proposition 3 (`satprop_T` and `satprop_eul`) with `μ(s)` equal to
   the exact unique `CBF-QP` optimizer `cbfQpSol`, yet violating Corollary 2
   (`|μ*(0) - r''^{ref}(0)| > 4 δ a₂`) and Proposition 3 (both `T(0) > TMax` and `|θ(0)| > ε`)
   when Corollary 1's initial velocity bound is omitted.
3. **Erratum 3 (`Eq. (4f)` vs `Eq. (1c)` yaw-rate term `-θ̇ sin φ`)**:
   `erratum3_flatR_ne_angVelMap`, a smooth trajectory `(r(t), 0)` whose flatness-induced Euler
   curves `(φ(t), θ(t), 0)` satisfy `HasDerivAt` at `t = 0` with
   `(N(ξ(0)) ξ'(0))₂ ≠ flatR g (r''(0)) 0` and `(N(ξ(0)) ξ'(0))₂ = flatRRepaired`.
-/

@[expose] public section

open Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2111_00951

/-! ### 1. Erratum 1: Eq. `(50b)` (`\eqref{inverpsi2}`) `cos θ` Placement in `invPsiPaper` -/

/-- **Erratum 1a**: `invPsiPaper` (Eq. `(50b)`, `cos θ` in the denominator) fails the
right-inverse identity `Ψ(Ψ⁻¹(μ, ψ)) = μ` even at `g = 9.81`, `μ = (1, 1, 1 - g)`, `ψ = 0`,
whereas `invPsi` recovers `μ` exactly. -/
theorem erratum1_invPsiPaper_ne :
    let g : ℝ := 9.81
    let μ : Vec3 := vec3 1 1 (1 - g)
    0 < μ 2 + g ∧
      psiMap g (invPsiPaper g μ 0) ≠ μ ∧
      psiMap g (invPsi g μ 0) = μ := by
  intro g μ
  have hz : 0 < μ 2 + g := by simp [μ]
  refine ⟨hz, ?_, psiMap_invPsi g hz 0⟩
  intro heq
  have h1 := congrArg (fun v : Vec3 ↦ v 1) heq
  have hT : √(μ 0 ^ 2 + μ 1 ^ 2 + (μ 2 + g) ^ 2) = √3 := by
    simp only [μ, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    norm_num
  have hθ : cos (arctan ((μ 0 * cos 0 + μ 1 * sin 0) / (μ 2 + g))) = 1 / √2 := by
    simp only [μ, vec3_apply_zero, vec3_apply_one, vec3_apply_two, cos_zero, sin_zero, mul_one,
      mul_zero, add_zero, sub_add_cancel, div_one, cos_arctan]
    norm_num
  have hφ_sin : sin (arctan ((μ 0 * sin 0 - μ 1 * cos 0) / ((μ 2 + g) * (1 / √2)))) =
      -√2 / √3 := by
    have harg : (μ 0 * sin 0 - μ 1 * cos 0) / ((μ 2 + g) * (1 / √2)) = -√2 := by
      simp only [μ, vec3_apply_zero, vec3_apply_one, vec3_apply_two, sin_zero, cos_zero, mul_zero,
        mul_one, zero_sub, sub_add_cancel, one_mul, one_div, div_inv_eq_mul]
      ring
    rw [harg, sin_arctan]
    have hden : √(1 + (-√2) ^ 2) = √3 := by
      rw [neg_sq, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hden]
  have hval : (psiMap g (invPsiPaper g μ 0)) 1 = √2 := by
    rw [psiMap_def, invPsiPaper_def]
    change √(μ 0 ^ 2 + μ 1 ^ 2 + (μ 2 + g) ^ 2) *
        (cos (arctan _) * sin (arctan _) * sin 0 -
          sin (arctan ((μ 0 * sin 0 - μ 1 * cos 0) / ((μ 2 + g) *
            cos (arctan ((μ 0 * cos 0 + μ 1 * sin 0) / (μ 2 + g)))))) * cos 0) - g * 0 = √2
    rw [hT, hθ, hφ_sin]
    simp only [sin_zero, cos_zero, mul_zero, sub_zero, zero_sub, mul_one]
    have h3 : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3]
  have hmu1 : μ 1 = 1 := rfl
  rw [hval, hmu1] at h1
  have hsq : (√2) ^ 2 = (1 : ℝ) ^ 2 := congrArg (fun x : ℝ ↦ x ^ 2) h1
  rw [Real.sq_sqrt (by norm_num), one_pow] at hsq
  norm_num at hsq

/-- **Erratum 1b**: Full Proposition 3 violation under Eq. `(50b)` (`\eqref{inverpsi2}`,
`invPsiPaper`): along the exact constant-acceleration trajectory
`r^{ref}(t) = (t^2 / 2) • (12, -12, 10 - g)` with exact tracking, every hypothesis of
Proposition 3 holds (`ε = π / 3`, `TMax = 25`, `δ = 0.001`, `a₂ = 8`), yet
`|(invPsiPaper g accel 0) 1| > ε`. -/
theorem erratum1_prop3_violation :
    let g : ℝ := 9.81
    let ε : ℝ := π / 3
    let TMax : ℝ := 25
    let a₂ : ℝ := 8
    let δ : ℝ := 0.001
    let accel : Vec3 := vec3 12 (-12) (10 - g)
    0 < ε ∧ ε < π / 2 ∧
      flatThrust g accel ≤ TMax - 4 * √3 * δ * a₂ ∧
      ‖coneMatrixAMul ε accel‖ ≤ accel 2 + g - 4 * δ * a₂ * (1 + |cos ε / sin ε| * √2) ∧
      ε < |(invPsiPaper g accel 0) 1| := by
  intro g ε TMax a₂ δ accel
  have hε0 : 0 < ε := by positivity
  have hεpi : ε < π / 2 := by dsimp [ε]; linarith [pi_pos]
  have hcot : |cos ε / sin ε| = 1 / √3 := by
    dsimp [ε]
    rw [cos_pi_div_three, sin_pi_div_three, abs_of_pos (by positivity)]
    field_simp
  have hT_le : flatThrust g accel ≤ TMax - 4 * √3 * δ * a₂ := by
    have hT : flatThrust g accel = √388 := by
      rw [flatThrust_def]
      simp only [accel, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      norm_num
    have h388 : √388 < 20 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
    have h4 : 4 * √3 * δ * a₂ < 1 := by
      have hsq : (4 * √3 * δ * a₂) ^ 2 < 1 ^ 2 := by
        dsimp [δ, a₂]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq
    rw [hT]; dsimp [TMax] at *; linarith
  have heul_le : ‖coneMatrixAMul ε accel‖ ≤
      accel 2 + g - 4 * δ * a₂ * (1 + |cos ε / sin ε| * √2) := by
    have hcone_eq : ‖coneMatrixAMul ε accel‖ = √96 := by
      have hsq : ‖coneMatrixAMul ε accel‖ ^ 2 = 96 := by
        rw [norm_sq_coneMatrixAMul]
        have hcot2 : (cos ε / sin ε) ^ 2 = 1 / 3 := by
          rw [← sq_abs, hcot, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        simp only [accel, vec3_apply_zero, vec3_apply_one, hcot2]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    have h96 : √96 < 9.8 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
    have h2 : √2 < 1.5 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
    have h3 : 1.7 < √3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hfrac : 1 / √3 < 0.6 := (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)
    have hmarg : 4 * δ * a₂ * (1 + |cos ε / sin ε| * √2) < 0.2 := by
      rw [hcot]
      have hmul : 1 / √3 * √2 < 0.6 * 1.5 :=
        mul_lt_mul' hfrac.le h2 (Real.sqrt_nonneg _) (by positivity)
      dsimp [δ, a₂]; linarith
    have hz : accel 2 + g = 10 := by simp [accel]
    rw [hcone_eq, hz]; linarith
  have hphi_gt : ε < |(invPsiPaper g accel 0) 1| := by
    have hθ_cos : cos (arctan ((accel 0 * cos 0 + accel 1 * sin 0) / (accel 2 + g))) =
        10 / √244 := by
      simp only [accel, vec3_apply_zero, vec3_apply_one, vec3_apply_two, cos_zero, sin_zero,
        mul_one, mul_zero, add_zero, sub_add_cancel, cos_arctan]
      have h1 : 1 + ((12 : ℝ) / 10) ^ 2 = (√244 / 10) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [h1, Real.sqrt_sq (by positivity), one_div_div]
    have hφ_eq : (invPsiPaper g accel 0) 1 = arctan (12 * √244 / 100) := by
      rw [invPsiPaper_def, mkQuadInput_one]
      dsimp only
      rw [hθ_cos]
      simp only [accel, vec3_apply_zero, vec3_apply_one, vec3_apply_two, sin_zero, cos_zero,
        mul_zero, mul_one, zero_sub, neg_neg, sub_add_cancel]
      congr 1
      have h244 : √244 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h244]; ring
    have htan_lt : √3 < 12 * √244 / 100 := by
      have hsq : (√3) ^ 2 < (12 * √244 / 100) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq
    have htan_pi3 : arctan (√3) = π / 3 := by
      rw [show (√3 : ℝ) = tan (π / 3) from tan_pi_div_three.symm]
      exact arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])
    have hpos : 0 < (invPsiPaper g accel 0) 1 := by
      rw [hφ_eq, ← arctan_zero]
      exact Real.arctan_strictMono (by positivity)
    rw [abs_of_pos hpos, hφ_eq, show ε = arctan (√3) from htan_pi3.symm]
    exact Real.arctan_strictMono htan_lt
  exact ⟨hε0, hεpi, hT_le, heul_le, hphi_gt⟩

/-! ### 2. Erratum 2: Omission of Corollary 1's Initial Velocity Bound in Cor. 2 & Prop. 3 -/

/-- **Erratum 2**: Explicit smooth closed-loop trajectory on `[0, 1)` satisfying every condition of
Theorem 2 (`CBF_QP_Feasibility`) and Proposition 3's reference inequalities (`\eqref{satprop_T}`,
`\eqref{satprop_eul}` with `a₁ = 11, a₂ = 10, λ₁ = 10, λ₂ = 1, δ = 1, ε = π / 3, TMax = 150`),
without Corollary 1's initial velocity bound `|v(0) - r'(0)| ≤ 2 δ a₂ / a₁`. Here `μ(s)` is
literally the unique `cbfQpSol` minimizer for `μNom := μ`, yet at `t = 0`:
- `|μ(0) 0 - r''^{ref}(0) 0| = 210 > 40 = 4 δ a₂` (violating Corollary 2),
- `(invPsi g (μ 0) 0) 0 > TMax` (violating Proposition 3 thrust bound), and
- `|(invPsi g (μ 0) 0) 2| > ε` (violating Proposition 3 attitude bound). -/
theorem erratum2_cor2_and_prop3_violation :
    let τ₀ : ℝ := 0
    let τv : ℝ := 1
    let g : ℝ := 9.81
    let a₁ : ℝ := 11
    let a₂ : ℝ := 10
    let lam₁ : ℝ := 10
    let lam₂ : ℝ := 1
    let δ : ℝ := 1
    let TMax : ℝ := 150
    let ε : ℝ := π / 3
    let rRef : ℝ → Vec3 := fun t ↦ (t ^ 2 / 2) • vec3 0 0 (80 - g)
    let rRef' : ℝ → Vec3 := fun t ↦ t • vec3 0 0 (80 - g)
    let rRef'' : ℝ → Vec3 := fun _ ↦ vec3 0 0 (80 - g)
    let e : ℝ → ℝ := fun t ↦ (19 / 9) * Real.exp (-10 * t) - (10 / 9) * Real.exp (-t)
    let e' : ℝ → ℝ := fun t ↦ -(190 / 9) * Real.exp (-10 * t) + (10 / 9) * Real.exp (-t)
    let e'' : ℝ → ℝ := fun t ↦ (1900 / 9) * Real.exp (-10 * t) - (10 / 9) * Real.exp (-t)
    let r : ℝ → Vec3 := fun t ↦ rRef t + e t • xW
    let v : ℝ → Vec3 := fun t ↦ rRef' t + e' t • xW
    let μ : ℝ → Vec3 := fun t ↦ rRef'' t + e'' t • xW
    (lam₁ + lam₂ = a₁ ∧ lam₁ * lam₂ = a₂) ∧
    (∀ s, HasDerivAt r (v s) s ∧ HasDerivAt v (μ s) s ∧
      HasDerivAt rRef (rRef' s) s ∧ HasDerivAt rRef' (rRef'' s) s) ∧
    (∀ s, μ s = cbfQpSol a₁ a₂ δ (by norm_num) (by norm_num) rRef rRef' rRef''
      (fun t _ ↦ μ t) s (mkReducedState (r s) (v s))) ∧
    (∀ s, μ s ∈ cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' s (mkReducedState (r s) (v s))) ∧
    (∀ q : Fin 3, |r τ₀ q - rRef τ₀ q| ≤ δ) ∧
    (∀ q : Fin 3, |v τ₀ q - rRef' τ₀ q + lam₁ * (r τ₀ q - rRef τ₀ q)| ≤ lam₁ * δ) ∧
    (∀ t ∈ Set.Ico τ₀ τv, flatThrust g (rRef'' t) ≤ TMax - 4 * √3 * δ * a₂) ∧
    (∀ t ∈ Set.Ico τ₀ τv, ‖coneMatrixAMul ε (rRef'' t)‖ ≤
      rRef'' t 2 + g - 4 * δ * a₂ * (1 + |cos ε / sin ε| * √2)) ∧
    (4 * δ * a₂ < |μ τ₀ 0 - rRef'' τ₀ 0|) ∧
    (TMax < (invPsi g (μ τ₀) 0) 0) ∧
    (ε < |(invPsi g (μ τ₀) 0) 2|) := by
  intro τ₀ τv g a₁ a₂ lam₁ lam₂ δ TMax ε rRef rRef' rRef'' e e' e'' r v μ
  have he_d : ∀ s, HasDerivAt e (e' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun t ↦ (19 / 9 : ℝ) * Real.exp (-10 * t))
        (-(190 / 9) * Real.exp (-10 * s)) s := by
      have hd := (((hasDerivAt_id' s).const_mul (-10 : ℝ)).exp).const_mul (19 / 9 : ℝ)
      refine hd.congr_deriv ?_
      simp [mul_comm]; ring
    have h2 : HasDerivAt (fun t ↦ (10 / 9 : ℝ) * Real.exp (-t))
        (-((10 / 9 : ℝ) * Real.exp (-s))) s := by
      have hd := ((hasDerivAt_id' s).neg.exp).const_mul (10 / 9 : ℝ)
      refine hd.congr_deriv ?_
      simp
    exact (h1.sub h2).congr_deriv (by dsimp [e']; ring)
  have he'_d : ∀ s, HasDerivAt e' (e'' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun t ↦ -(190 / 9 : ℝ) * Real.exp (-10 * t))
        ((1900 / 9) * Real.exp (-10 * s)) s := by
      have hd := (((hasDerivAt_id' s).const_mul (-10 : ℝ)).exp).const_mul (-(190 / 9 : ℝ))
      refine hd.congr_deriv ?_
      simp [mul_comm]; ring
    have h2 : HasDerivAt (fun t ↦ (10 / 9 : ℝ) * Real.exp (-t))
        (-((10 / 9 : ℝ) * Real.exp (-s))) s := by
      have hd := ((hasDerivAt_id' s).neg.exp).const_mul (10 / 9 : ℝ)
      refine hd.congr_deriv ?_
      simp
    exact (h1.add h2).congr_deriv (by dsimp [e'']; ring)
  have hrR_d : ∀ s, HasDerivAt rRef (rRef' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
      have hd := (hasDerivAt_pow 2 s).div_const 2
      refine hd.congr_deriv ?_
      norm_num
    exact h1.smul_const (vec3 0 0 (80 - g))
  have hrR'_d : ∀ s, HasDerivAt rRef' (rRef'' s) s := fun s ↦ by
    simpa [rRef', rRef''] using (hasDerivAt_id' s).smul_const (vec3 0 0 (80 - g))
  have hderiv : ∀ s, HasDerivAt r (v s) s ∧ HasDerivAt v (μ s) s ∧
      HasDerivAt rRef (rRef' s) s ∧ HasDerivAt rRef' (rRef'' s) s := fun s ↦
    ⟨(hrR_d s).add ((he_d s).smul_const xW), (hrR'_d s).add ((he'_d s).smul_const xW),
      hrR_d s, hrR'_d s⟩
  have hode : ∀ s, e'' s + a₁ * e' s + a₂ * e s = 0 := fun s ↦ by
    dsimp [e, e', e'', a₁, a₂]; ring
  have hfeas : ∀ s, μ s ∈ cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' s
      (mkReducedState (r s) (v s)) := fun s ↦ by
    rw [mem_cbfFeasibleSet_iff]
    intro q
    simp only [cbfLow_def, cbfHigh_def, reducedPos_mkReducedState, reducedVel_mkReducedState,
      mem_Icc, r, v, μ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hq_ode := hode s
    fin_cases q <;> constructor <;> dsimp [a₂, δ] <;> nlinarith
  have hqp_sol : ∀ s, μ s = cbfQpSol a₁ a₂ δ (by norm_num) (by norm_num) rRef rRef' rRef''
      (fun t _ ↦ μ t) s (mkReducedState (r s) (v s)) := fun s ↦ by
    refine eq_cbfQpSol_of_isMinOn (by norm_num) (by norm_num) rRef rRef' rRef'' (fun t _ ↦ μ t) s
      (mkReducedState (r s) (v s)) (hfeas s) ?_
    rw [isMinOn_iff]
    intro μ' _
    rw [cbfQpObj_def, cbfQpObj_def, sub_self, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _
  have hinit_r : ∀ q : Fin 3, |r τ₀ q - rRef τ₀ q| ≤ δ := fun q ↦ by
    have he0 : e 0 = 1 := by simp [e]; norm_num
    fin_cases q <;> simp [τ₀, r, he0, δ]
  have hinit_nu : ∀ q : Fin 3,
      |v τ₀ q - rRef' τ₀ q + lam₁ * (r τ₀ q - rRef τ₀ q)| ≤ lam₁ * δ := fun q ↦ by
    have he0 : e 0 = 1 := by simp [e]; norm_num
    have he'0 : e' 0 = -20 := by simp [e']; norm_num
    (fin_cases q <;> simp [τ₀, r, v, he0, he'0, lam₁, δ]); norm_num
  have hT_ref : ∀ t ∈ Set.Ico τ₀ τv, flatThrust g (rRef'' t) ≤ TMax - 4 * √3 * δ * a₂ := by
    intro t _
    have hT : flatThrust g (rRef'' t) = 80 := by
      rw [flatThrust_def]
      simp only [rRef'', vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      norm_num
      rw [show (6400 : ℝ) = 80 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h3 : √3 < 1.74 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
    rw [hT]; dsimp [TMax, δ, a₂] at *; linarith
  have heul_ref : ∀ t ∈ Set.Ico τ₀ τv, ‖coneMatrixAMul ε (rRef'' t)‖ ≤
      rRef'' t 2 + g - 4 * δ * a₂ * (1 + |cos ε / sin ε| * √2) := by
    intro t _
    have hcone0 : ‖coneMatrixAMul ε (rRef'' t)‖ = 0 := by
      have hvec : coneMatrixAMul ε (rRef'' t) = 0 := by
        rw [coneMatrixAMul_apply]
        ext i; fin_cases i <;> simp [rRef'']
      rw [hvec, norm_zero]
    have hcot : |cos ε / sin ε| = 1 / √3 := by
      dsimp [ε]
      rw [cos_pi_div_three, sin_pi_div_three, abs_of_pos (by positivity)]
      field_simp
    have h2 : √2 < 1.5 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
    have h3 : 1.7 < √3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hfrac : 1 / √3 < 0.6 := (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)
    have hmarg : 4 * δ * a₂ * (1 + |cos ε / sin ε| * √2) < 76 := by
      rw [hcot]
      have hmul : 1 / √3 * √2 < 0.6 * 1.5 :=
        mul_lt_mul' hfrac.le h2 (Real.sqrt_nonneg _) (by positivity)
      dsimp [δ, a₂]; linarith
    have hz : rRef'' t 2 + g = 80 := by simp [rRef'']
    rw [hcone0, hz]
    linarith
  have he''0 : e'' 0 = 210 := by simp [e'']; norm_num
  have hcor2_viol : 4 * δ * a₂ < |μ τ₀ 0 - rRef'' τ₀ 0| := by
    simp [τ₀, μ, he''0, δ, a₂]; norm_num
  have hprop3_T : TMax < (invPsi g (μ τ₀) 0) 0 := by
    rw [invPsi_def, mkQuadInput_zero]
    dsimp only
    have hμ0 : μ τ₀ 0 = 210 := by simp [τ₀, μ, rRef'', he''0]
    have hμ1 : μ τ₀ 1 = 0 := by simp [τ₀, μ, rRef'']
    have hμ2 : μ τ₀ 2 + g = 80 := by simp [τ₀, μ, rRef'']
    rw [hμ0, hμ1, hμ2]
    exact (Real.lt_sqrt (by norm_num)).mpr (by dsimp [TMax]; norm_num)
  have hprop3_ang : ε < |(invPsi g (μ τ₀) 0) 2| := by
    have hμ0 : μ τ₀ 0 = 210 := by simp [τ₀, μ, rRef'', he''0]
    have hμ1 : μ τ₀ 1 = 0 := by simp [τ₀, μ, rRef'']
    have hμ2 : μ τ₀ 2 + g = 80 := by simp [τ₀, μ, rRef'']
    have hθ_eq : (invPsi g (μ τ₀) 0) 2 = arctan (21 / 8) := by
      rw [invPsi_def, mkQuadInput_two]
      dsimp only
      rw [hμ0, hμ1, hμ2]
      norm_num
    have htan_lt : √3 < 21 / 8 :=
      (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
    have htan_pi3 : arctan (√3) = π / 3 := by
      rw [show (√3 : ℝ) = tan (π / 3) from tan_pi_div_three.symm]
      exact arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])
    have hpos : 0 < (invPsi g (μ τ₀) 0) 2 := by
      rw [hθ_eq, ← arctan_zero]
      exact Real.arctan_strictMono (by norm_num)
    rw [abs_of_pos hpos, hθ_eq, show ε = arctan (√3) from htan_pi3.symm]
    exact Real.arctan_strictMono htan_lt
  exact ⟨⟨by norm_num [lam₁, lam₂, a₁], by norm_num [lam₁, lam₂, a₂]⟩, hderiv, hqp_sol, hfeas,
    hinit_r, hinit_nu, hT_ref, heul_ref, hcor2_viol, hprop3_T, hprop3_ang⟩

/-! ### 3. Erratum 3: Eq. `(4f)` Yaw-Rate `r` vs Eq. `(1c)` `N(ξ) ξ̇` -/

/-- **Erratum 3**: Paper Eq. `(4f)` (`r = z_B · (ψ̇ z_W)`) omits `-θ̇ sin φ` from Eq. `(1c)`
(`ω = N(ξ) ξ̇`). Along the smooth trajectory `r(t) = (t^3/6 + t^2/2, t^2/2, 0)` with `ψ(t) ≡ 0`,
the flatness-recovered Euler trajectory `ξ(t) = ![flatPhi g (r'' t) 0, flatTheta g (r'' t) 0, 0]`
is differentiable at `t = 0` (`HasDerivAt (fun t ↦ ξ t i) (ξ' i) 0`), satisfies `0 < r''(0) 2 + g`,
has `flatR g (r'' 0) 0 = 0`, yet `(angVelMap (ξ 0)) *ᵥ ξ' 2 = flatRRepaired ≠ 0`. -/
theorem erratum3_flatR_ne_angVelMap :
    let g : ℝ := 9.81
    let r'' : ℝ → Vec3 := fun t ↦ vec3 (t + 1) 1 0
    let ξ : ℝ → Fin 3 → ℝ := fun t ↦ ![flatPhi g (r'' t) 0, flatTheta g (r'' t) 0, 0]
    let φ' : ℝ := 1 / ((2 + g ^ 2) * √(1 + g ^ 2))
    let θ' : ℝ := g / (1 + g ^ 2)
    let ξ' : Fin 3 → ℝ := ![φ', θ', 0]
    0 < r'' 0 2 + g ∧
      (∀ i : Fin 3, HasDerivAt (fun t ↦ ξ t i) (ξ' i) 0) ∧
      flatR g (r'' 0) 0 = 0 ∧
      Matrix.mulVec (angVelMap (ξ 0)) ξ' 2 ≠ flatR g (r'' 0) 0 ∧
      Matrix.mulVec (angVelMap (ξ 0)) ξ' 2 = flatRRepaired (ξ 0 0) (ξ 0 1) (ξ' 1) 0 := by
  intro g r'' ξ φ' θ' ξ'
  have hg : 0 < g := by dsimp [g]; norm_num
  have hz : ∀ t : ℝ, 0 < r'' t 2 + g := fun t ↦ by simp [r'', hg]
  have hxB_eq : ∀ t : ℝ,
      inner ℝ zW (flatBodyX g (r'' t) 0) = -(t + 1) / √(g ^ 2 + (t + 1) ^ 2) := by
    intro t
    have hTpos : 0 < flatThrust g (r'' t) := flatThrust_pos_of_z_pos (hz t)
    have hcr : cross3 (flatYC 0) (flatBodyZ g (r'' t)) =
        (flatThrust g (r'' t))⁻¹ • vec3 g 0 (-(t + 1)) := by
      ext i
      (fin_cases i <;>
        simp [flatYC_def, flatBodyZ_def, flatThrustVec_def, r'', sin_zero, cos_zero]); ring
    have hnorm : ‖cross3 (flatYC 0) (flatBodyZ g (r'' t))‖ =
        (flatThrust g (r'' t))⁻¹ * √(g ^ 2 + (t + 1) ^ 2) := by
      rw [hcr, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTpos.le)]
      congr 1
      rw [PiLp.norm_eq_of_L2]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, vec3_apply_zero, vec3_apply_one,
        vec3_apply_two]
      congr 1; ring
    have hden_pos : 0 < √(g ^ 2 + (t + 1) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [flatBodyX_def, inner_smul_right, hnorm, hcr, inner_smul_right, inner_vec3]
    simp only [zW_zero, zW_one, zW_two, vec3_apply_zero, vec3_apply_one, vec3_apply_two, zero_mul,
      zero_add, one_mul]
    field_simp [hTpos.ne', hden_pos.ne']
  have hθ_eq : ∀ t : ℝ, flatTheta g (r'' t) 0 = -arcsin (-(t + 1) / √(g ^ 2 + (t + 1) ^ 2)) :=
    fun t ↦ by simp only [flatTheta_def, hxB_eq t]
  have hθ_deriv : HasDerivAt (fun t ↦ flatTheta g (r'' t) 0) θ' 0 := by
    let u : ℝ → ℝ := fun t ↦ -(t + 1) / √(g ^ 2 + (t + 1) ^ 2)
    have hden0 : 0 < √(g ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hden0' : 0 < √(g ^ 2 + (0 + 1 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hd_den : HasDerivAt (fun t : ℝ ↦ √(g ^ 2 + (t + 1) ^ 2)) (1 / √(g ^ 2 + 1)) 0 := by
      have hinner : HasDerivAt (fun t : ℝ ↦ g ^ 2 + (t + 1) ^ 2) 2 0 := by
        have h1 := ((hasDerivAt_id' (0 : ℝ)).add_const (1 : ℝ)).pow 2
        refine (h1.const_add (g ^ 2)).congr_deriv ?_
        norm_num
      have hs := hinner.sqrt (by positivity)
      refine hs.congr_deriv ?_
      have h1 : (g ^ 2 + (0 + 1 : ℝ) ^ 2) = g ^ 2 + 1 := by ring
      rw [h1]; ring
    have hd_num : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1 : ℝ) (0 : ℝ) :=
      ((hasDerivAt_id' (0 : ℝ)).add_const (1 : ℝ)).neg
    have hd_u : HasDerivAt u (-g ^ 2 / ((1 + g ^ 2) * √(1 + g ^ 2))) 0 := by
      have hq := hd_num.div hd_den hden0'.ne'
      refine hq.congr_deriv ?_
      have h1g : √(g ^ 2 + 1) = √(1 + g ^ 2) := by rw [add_comm]
      have hsq : √(1 + g ^ 2) ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
      have hden_ne : √(1 + g ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have h01b : g ^ 2 + (0 + 1 : ℝ) ^ 2 = 1 + g ^ 2 := by ring
      rw [h01b, ← h1g]
      rw [h1g] at hden0 ⊢
      field_simp [hden_ne]
      nlinarith [hsq]
    have hu0_ne1 : u 0 ≠ 1 := by
      dsimp [u]
      have h01 : -(0 + 1 : ℝ) / √(g ^ 2 + (0 + 1) ^ 2) = -1 / √(g ^ 2 + 1) := by ring_nf
      have hlt : -1 / √(g ^ 2 + 1) < 1 :=
        (div_lt_one hden0).mpr (lt_trans (by norm_num) hden0)
      linarith [hlt, h01]
    have hu0_neg1 : u 0 ≠ -1 := by
      dsimp [u]
      have h01 : -(0 + 1 : ℝ) / √(g ^ 2 + (0 + 1) ^ 2) = -1 / √(g ^ 2 + 1) := by ring_nf
      have hgt : 1 < √(g ^ 2 + 1) := (Real.lt_sqrt (by positivity)).mpr (by nlinarith [hg])
      have h1 : -1 < -1 / √(g ^ 2 + 1) := by
        rw [neg_div, neg_lt_neg_iff]
        exact (div_lt_one (by linarith)).mpr hgt
      linarith [h1, h01]
    have harc := ((Real.hasDerivAt_arcsin hu0_neg1 hu0_ne1).comp 0 hd_u).neg
    have hfun : (fun t ↦ flatTheta g (r'' t) 0) = fun t ↦ -arcsin (u t) := funext hθ_eq
    rw [hfun]
    refine harc.congr_deriv ?_
    have h1u : 1 - (u 0) ^ 2 = g ^ 2 / (1 + g ^ 2) := by
      dsimp [u]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [(by positivity : g ^ 2 + (0 + 1) ^ 2 ≠ 0)]; ring
    rw [h1u, Real.sqrt_div (sq_nonneg g), Real.sqrt_sq hg.le]
    have hden_ne : √(1 + g ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1g_ne : (1 + g ^ 2 : ℝ) ≠ 0 := by positivity
    dsimp [θ']
    field_simp [hg.ne', hden_ne, h1g_ne]
  have hφ_eq : ∀ t : ℝ, flatPhi g (r'' t) 0 = arcsin (-1 / √(g ^ 2 + (t + 1) ^ 2 + 1)) := by
    intro t
    have hTpos : 0 < flatThrust g (r'' t) := flatThrust_pos_of_z_pos (hz t)
    set zB := flatBodyZ g (r'' t)
    set u := inner ℝ (flatXC 0) zB
    set v := inner ℝ (flatYC 0) zB
    set w := inner ℝ zW zB
    have hr_pos : 0 < ‖cross3 (flatYC 0) zB‖ :=
      norm_pos_iff.mpr (cross3_yC_zB_ne_zero_of_z_pos (hz t) 0)
    have hw_pos : 0 < w := by
      rw [show w = inner ℝ zW (flatBodyZ g (r'' t)) by rfl, inner_vec3, flatBodyZ_def]
      simp only [zW_zero, zW_one, zW_two, zero_mul, zero_add, one_mul, PiLp.smul_apply,
        smul_eq_mul, flatThrustVec_two]
      exact mul_pos (inv_pos.mpr hTpos) (hz t)
    have hx_eq : inner ℝ zW (flatBodyX g (r'' t) 0) = -u / ‖cross3 (flatYC 0) zB‖ := by
      rw [flatBodyX_def, inner_smul_right]
      have hinner : inner ℝ zW (cross3 (flatYC 0) zB) = -u := by
        rw [(cross_flatYC_zB g (r'' t) 0).1, inner_sub_right, inner_smul_right, inner_smul_right]
        have h1 : inner ℝ zW (flatXC 0) = 0 := by rw [inner_vec3]; simp [flatXC_def]
        have h2 : inner ℝ zW zW = 1 := by rw [real_inner_self_eq_norm_sq, norm_zW, one_pow]
        rw [h1, h2]; ring
      rw [show flatBodyZ g (r'' t) = zB from rfl, hinner]
      ring
    have hcos_eq : cos (arcsin (inner ℝ zW (flatBodyX g (r'' t) 0))) =
        w / ‖cross3 (flatYC 0) zB‖ := by
      rw [hx_eq, Real.cos_arcsin]
      have h1sub : 1 - (-u / ‖cross3 (flatYC 0) zB‖) ^ 2 = (w / ‖cross3 (flatYC 0) zB‖) ^ 2 := by
        have hr2 : ‖cross3 (flatYC 0) zB‖ ^ 2 = u ^ 2 + w ^ 2 := (cross_flatYC_zB g (r'' t) 0).2
        field_simp [(sq_pos_of_pos hr_pos).ne']; linarith [hr2]
      rw [h1sub, Real.sqrt_sq (div_nonneg hw_pos.le hr_pos.le)]
    have hy_eq : inner ℝ zW (flatBodyY g (r'' t) 0) = -(v * w) / ‖cross3 (flatYC 0) zB‖ := by
      rw [flatBodyY_decomp 0, inner_smul_right, inner_sub_right, inner_add_right]
      simp only [inner_smul_right, inner_vec3, zW_zero, zW_one, zW_two, flatXC_def, flatYC_def,
        vec3_apply_zero, vec3_apply_one, vec3_apply_two, v, w, zB]
      ring
    have hv_eq : v = 1 / √(g ^ 2 + (t + 1) ^ 2 + 1) := by
      rw [show v = inner ℝ (flatYC 0) (flatBodyZ g (r'' t)) by rfl, inner_vec3, flatBodyZ_def]
      simp only [flatYC_def, vec3_apply_zero, vec3_apply_one, vec3_apply_two, sin_zero, cos_zero,
        neg_zero, zero_mul, one_mul, zero_add, add_zero, PiLp.smul_apply, smul_eq_mul,
        flatThrustVec_one, r'']
      rw [flatThrust_def]
      simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two, zero_add]
      have hsq_eq : (t + 1) ^ 2 + 1 ^ 2 + g ^ 2 = g ^ 2 + (t + 1) ^ 2 + 1 := by ring
      rw [hsq_eq, mul_one, inv_eq_one_div]
    rw [flatPhi_def, hy_eq, hcos_eq]
    have hdiv : -(v * w) / ‖cross3 (flatYC 0) zB‖ / (w / ‖cross3 (flatYC 0) zB‖) = -v := by
      field_simp [hr_pos.ne', hw_pos.ne']
    rw [hdiv, hv_eq, neg_div]
  have hφ_deriv : HasDerivAt (fun t ↦ flatPhi g (r'' t) 0) φ' 0 := by
    let w : ℝ → ℝ := fun t ↦ -1 / √(g ^ 2 + (t + 1) ^ 2 + 1)
    have hden0 : 0 < √(g ^ 2 + (0 + 1 : ℝ) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hd_den : HasDerivAt (fun t : ℝ ↦ √(g ^ 2 + (t + 1) ^ 2 + 1)) (1 / √(2 + g ^ 2)) 0 := by
      have hinner : HasDerivAt (fun t : ℝ ↦ g ^ 2 + (t + 1) ^ 2 + 1) 2 0 := by
        have h1 := ((hasDerivAt_id' (0 : ℝ)).add_const (1 : ℝ)).pow 2
        refine ((h1.const_add (g ^ 2)).add_const 1).congr_deriv ?_
        norm_num
      have hs := hinner.sqrt (by positivity)
      refine hs.congr_deriv ?_
      have h2g : √(g ^ 2 + (0 + 1 : ℝ) ^ 2 + 1) = √(2 + g ^ 2) := by
        congr 1; ring
      rw [h2g]; ring
    have hd_w : HasDerivAt w (1 / ((2 + g ^ 2) * √(2 + g ^ 2))) 0 := by
      have hq := (hasDerivAt_const (0 : ℝ) (-1 : ℝ)).div hd_den hden0.ne'
      refine hq.congr_deriv ?_
      have h2g : √(g ^ 2 + (0 + 1 : ℝ) ^ 2 + 1) = √(2 + g ^ 2) := by
        congr 1; ring
      rw [h2g]
      have hne : √(2 + g ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 + g ^ 2)]
    have hw0_ne1 : w 0 ≠ 1 := by
      dsimp [w]
      have hlt : -1 / √(g ^ 2 + (0 + 1) ^ 2 + 1) < 1 :=
        (div_lt_one hden0).mpr (lt_trans (by norm_num) hden0)
      linarith [hlt]
    have hw0_neg1 : w 0 ≠ -1 := by
      dsimp [w]
      have hgt : 1 < √(g ^ 2 + (0 + 1) ^ 2 + 1) :=
        (Real.lt_sqrt (by positivity)).mpr (by norm_num)
      have h1 : -1 < -1 / √(g ^ 2 + (0 + 1) ^ 2 + 1) := by
        rw [neg_div, neg_lt_neg_iff]
        exact (div_lt_one (by linarith)).mpr hgt
      linarith [h1]
    have harc := (Real.hasDerivAt_arcsin hw0_neg1 hw0_ne1).comp 0 hd_w
    have hfun : (fun t ↦ flatPhi g (r'' t) 0) = fun t ↦ arcsin (w t) := funext hφ_eq
    rw [hfun]
    refine harc.congr_deriv ?_
    have h1w : 1 - (w 0) ^ 2 = (1 + g ^ 2) / (2 + g ^ 2) := by
      dsimp [w]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [(by positivity : g ^ 2 + (0 + 1) ^ 2 + 1 ≠ 0)]; ring
    rw [h1w, Real.sqrt_div (by positivity)]
    have hne1 : √(1 + g ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne2 : √(2 + g ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne3 : (2 + g ^ 2 : ℝ) ≠ 0 := by positivity
    dsimp [φ']
    field_simp [hne1, hne2, hne3]
  have hξ_deriv : ∀ i : Fin 3, HasDerivAt (fun t ↦ ξ t i) (ξ' i) 0 := fun i ↦ by
    fin_cases i
    · simpa [ξ, ξ'] using hφ_deriv
    · simpa [ξ, ξ'] using hθ_deriv
    · simpa [ξ, ξ'] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hr0 : flatR g (r'' 0) 0 = 0 := by simp [flatR_def]
  have hsin_φ0 : sin (ξ 0 0) = -1 / √(2 + g ^ 2) := by
    have hφ0 : ξ 0 0 = arcsin (-1 / √(2 + g ^ 2)) := by
      have harg : g ^ 2 + (0 + 1 : ℝ) ^ 2 + 1 = 2 + g ^ 2 := by ring
      simp only [ξ, Matrix.cons_val_zero, hφ_eq 0, harg]
    have hgt : 1 ≤ √(2 + g ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
    have hge : -1 ≤ -1 / √(2 + g ^ 2) := by
      rw [neg_div, neg_le_neg_iff]
      exact (div_le_one (by positivity)).mpr hgt
    have hle : -1 / √(2 + g ^ 2) ≤ 1 := by
      have hnonpos : -1 / √(2 + g ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
      linarith
    rw [hφ0, Real.sin_arcsin hge hle]
  have hξ'0 : ξ' 0 = φ' := rfl
  have hξ'1 : ξ' 1 = θ' := rfl
  have hξ'2 : ξ' 2 = 0 := rfl
  have hang_val : Matrix.mulVec (angVelMap (ξ 0)) ξ' 2 = g / ((1 + g ^ 2) * √(2 + g ^ 2)) := by
    rw [angVelMap_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hξ'0, hξ'1, hξ'2, hsin_φ0]
    dsimp [θ']
    ring
  have hne : Matrix.mulVec (angVelMap (ξ 0)) ξ' 2 ≠ flatR g (r'' 0) 0 := by
    rw [hang_val, hr0]
    exact (div_pos hg (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity)))).ne'
  have hrep : Matrix.mulVec (angVelMap (ξ 0)) ξ' 2 = flatRRepaired (ξ 0 0) (ξ 0 1) (ξ' 1) 0 := by
    rw [angVelMap_def, flatRRepaired_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hξ'0, hξ'1, hξ'2]
    ring
  exact ⟨hz 0, hξ_deriv, hr0, hne, hrep⟩

end Papers.arxiv_2111_00951
