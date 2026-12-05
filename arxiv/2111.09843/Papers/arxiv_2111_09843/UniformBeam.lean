module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Batygin, Yuri Batygin, "Chaotic
   dynamics driven by particle-core interactions", arXiv:2111.09843 (v1),
   https://arxiv.org/abs/2111.09843, DOI: https://doi.org/10.1063/5.0056306. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09843.CorePulsation
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.SymplecticTransport
public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.ActionAngle
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Particle Dynamics in a Pulsating Uniformly Charged Beam Core

Formalizes Section 2.2.1 ("An Integrable Approximation") of Batygin and Batygin (2021) under
standard Lean axioms: `uniformParticleHamiltonian`, `uniformQuarticHamiltonian`,
`uniformLinearizedHamiltonian`, `particleActionAngle`, `type1GenCot`,
`uniformActionAngleHamiltonian`, `contactTransformEquiv`, `contactGeneratingF2`,
`extendedUniformHamiltonian`, `homologicalGenerator`, and `uniformAveragedHamiltonian`.
-/

public section

namespace Papers.arxiv_2111_09843

open scoped InnerProductSpace Gradient

/-! ## Piecewise Uniform-Beam Particle Hamiltonian -/

/-- Piecewise particle Hamiltonian in a uniformly charged core of radius `r` and parameter `b`. -/
noncomputable def uniformParticleHamiltonian (b r : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / 2 + z.1 ^ 2 / 2 - (b / (1 + b)) * (if |z.1| < r then z.1 ^ 2 / (2 * r ^ 2)
    else 1 / 2 + Real.log (|z.1| * (1 + b)) - Real.log (r * (1 + b)))

/-- Defining equation for `uniformParticleHamiltonian`. -/
theorem uniformParticleHamiltonian_def : uniformParticleHamiltonian = fun b r z ↦
    z.2 ^ 2 / 2 + z.1 ^ 2 / 2 - (b / (1 + b)) * (if |z.1| < r then z.1 ^ 2 / (2 * r ^ 2)
      else 1 / 2 + Real.log (|z.1| * (1 + b)) - Real.log (r * (1 + b))) := by rfl

/-- Evaluation lemma for `uniformParticleHamiltonian`. -/
@[simp] theorem uniformParticleHamiltonian_apply (b r : ℝ) (z : ℝ × ℝ) :
    uniformParticleHamiltonian b r z = z.2 ^ 2 / 2 + z.1 ^ 2 / 2 - (b / (1 + b)) *
      (if |z.1| < r then z.1 ^ 2 / (2 * r ^ 2)
       else 1 / 2 + Real.log (|z.1| * (1 + b)) - Real.log (r * (1 + b))) := by rfl

private theorem uniformParticlePotential_outer_log_eq {b r : ℝ} (hb : -1 < b) (hr : 0 < r)
    {u : ℝ} (hu : r ≤ |u|) :
    Real.log (|u| * (1 + b)) - Real.log (r * (1 + b)) = Real.log (|u| / r) := by
  have h1b : 0 < 1 + b := by linarith
  have hu_pos : 0 < |u| := lt_of_lt_of_le hr hu
  rw [Real.log_mul hu_pos.ne' h1b.ne', Real.log_mul hr.ne' h1b.ne',
    Real.log_div hu_pos.ne' hr.ne']; ring

/-- Simplified outer-region expression for `uniformParticleHamiltonian` when `r ≤ |z.1|`. -/
theorem uniformParticleHamiltonian_outer_eq {b r : ℝ} (hb : -1 < b) (hr : 0 < r)
    {z : ℝ × ℝ} (hz : r ≤ |z.1|) :
    uniformParticleHamiltonian b r z =
      z.2 ^ 2 / 2 + z.1 ^ 2 / 2 - (b / (1 + b)) * (1 / 2 + Real.log (|z.1| / r)) := by
  rw [uniformParticleHamiltonian_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge hz)),
    show 1 / 2 + Real.log (|z.1| * (1 + b)) - Real.log (r * (1 + b)) =
      1 / 2 + (Real.log (|z.1| * (1 + b)) - Real.log (r * (1 + b))) by ring,
    uniformParticlePotential_outer_log_eq hb hr hz]

private noncomputable def uniformRadialPot (b r u : ℝ) : ℝ :=
  if |u| < r then u ^ 2 / (2 * r ^ 2)
  else 1 / 2 + Real.log (|u| * (1 + b)) - Real.log (r * (1 + b))

private noncomputable def uniformRadialDeriv (r u : ℝ) : ℝ := if |u| ≤ r then u / r ^ 2 else 1 / u

private theorem hasDerivAt_uniformRadialPot_inner (r u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * r ^ 2)) (u / r ^ 2) u :=
  ((hasDerivAt_pow 2 u).div_const (2 * r ^ 2)).congr_deriv (by ring)

private theorem hasDerivAt_uniformRadialPot_outer {b r : ℝ} (hb : -1 < b) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 / 2 + Real.log (|x| * (1 + b)) - Real.log (r * (1 + b)))
      (1 / u) u := by
  have h1b : 0 < 1 + b := by linarith
  rw [show (fun x : ℝ ↦ 1 / 2 + Real.log (|x| * (1 + b)) - Real.log (r * (1 + b))) =
      fun x : ℝ ↦ 1 / 2 + Real.log (x * (1 + b)) - Real.log (r * (1 + b)) by
    funext x; rw [show |x| * (1 + b) = |x * (1 + b)| by rw [abs_mul, abs_of_pos h1b], Real.log_abs]]
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x * (1 + b))) (1 / u) u :=
    (((hasDerivAt_id u).mul_const (1 + b)).log (mul_ne_zero hu h1b.ne')).congr_deriv
      (by dsimp; field_simp [hu, h1b.ne'])
  exact ((hlog.const_add (1 / 2)).sub_const (Real.log (r * (1 + b)))).congr_deriv (by ring)

private theorem hasDerivAt_uniformRadialPot {b r : ℝ} (hb : -1 < b) (hr : 0 < r) (u : ℝ) :
    HasDerivAt (uniformRadialPot b r) (uniformRadialDeriv r u) u := by
  rcases lt_trichotomy |u| r with hlt | heq | hgt
  · rw [uniformRadialDeriv, ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h)]
    refine (hasDerivAt_uniformRadialPot_inner r u).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with x hx
    simp [uniformRadialPot, hx]
  · have h_at_r : HasDerivAt (uniformRadialPot b r) (1 / r) r := by
      have hleft : HasDerivWithinAt (uniformRadialPot b r) (1 / r) (Set.Iic r) r := by
        refine ((hasDerivAt_uniformRadialPot_inner r r).hasDerivWithinAt.congr_deriv
          (by field_simp [hr.ne'])).congr_of_eventuallyEq ?_
          (by simp [uniformRadialPot, abs_of_pos hr]; field_simp [hr.ne'])
        filter_upwards [inter_mem_nhdsWithin (Set.Iic r) (isOpen_Ioi.mem_nhds hr)] with x hx
        rcases hx.1.eq_or_lt with rfl | hlt
        · simp [uniformRadialPot, abs_of_pos hr]; field_simp [hr.ne']
        · have hx0 : 0 < x := hx.2; simp [uniformRadialPot, abs_lt.mpr ⟨by linarith, hlt⟩]
      have hright : HasDerivWithinAt (uniformRadialPot b r) (1 / r) (Set.Ici r) r := by
        refine ((hasDerivAt_uniformRadialPot_outer (r := r) hb hr.ne').hasDerivWithinAt
          (s := Set.Ici r)).congr_of_eventuallyEq ?_ (by simp [uniformRadialPot, abs_of_pos hr])
        filter_upwards [self_mem_nhdsWithin] with x (hx : r ≤ x)
        simp [uniformRadialPot, not_lt_of_ge (hx.trans (le_abs_self x))]
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := r)]; exact hleft.union hright
    rcases eq_or_eq_neg_of_abs_eq heq with hur | hur <;> subst u
    · rw [uniformRadialDeriv, ite_eq_left_iff.mpr (fun h ↦ False.elim <| h (abs_of_pos hr).le)]
      exact h_at_r.congr_deriv (by field_simp [hr.ne'])
    · have hcomp := (show HasDerivAt (uniformRadialPot b r) (1 / r) (-(-r)) from
        by rw [neg_neg]; exact h_at_r).comp (-r) (hasDerivAt_neg (-r))
      rw [show uniformRadialPot b r ∘ Neg.neg = uniformRadialPot b r from
        funext fun x ↦ by simp [uniformRadialPot]] at hcomp
      rw [uniformRadialDeriv,
        ite_eq_left_iff.mpr (fun h ↦ False.elim <| h (by rw [abs_neg, abs_of_pos hr]))]
      exact hcomp.congr_deriv (by field_simp [hr.ne', neg_ne_zero.mpr hr.ne'])
  · have hne : u ≠ 0 := fun hu0 ↦ by simp [hu0] at hgt; linarith
    rw [uniformRadialDeriv, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hgt))]
    refine (hasDerivAt_uniformRadialPot_outer (r := r) hb hne).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with x hx
    simp [uniformRadialPot, not_lt_of_gt hx]

/-- At the core boundary `|u| = r > 0`, the interior and exterior radial forces agree. -/
theorem uniformParticleHamiltonian_radial_force_eq_at_boundary {r : ℝ} (hr : 0 < r)
    {u : ℝ} (hu : |u| = r) : u / r ^ 2 = 1 / u := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu; linarith
  rw [← show u ^ 2 = r ^ 2 by rw [← sq_abs, hu]]; field_simp [hu_ne]

/-- Fréchet derivative of `uniformParticleHamiltonian b r` on `ℝ × ℝ` for `b > -1`, `r > 0`. -/
theorem hasFDerivAt_uniformParticleHamiltonian {b r : ℝ} (hb : -1 < b) (hr : 0 < r) (z : ℝ × ℝ) :
    HasFDerivAt (uniformParticleHamiltonian b r)
      ((innerSL ℝ (z.1 - (b / (1 + b)) *
          (if |z.1| ≤ r then z.1 / r ^ 2 else 1 / z.1))).coprod (innerSL ℝ z.2)) z := by
  have hrad : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - (b / (1 + b)) * uniformRadialPot b r x)
      (z.1 - (b / (1 + b)) * uniformRadialDeriv r z.1) z.1 :=
    (((hasDerivAt_pow 2 z.1).div_const 2).congr_deriv (by ring)).sub
      ((hasDerivAt_uniformRadialPot hb hr z.1).const_mul (b / (1 + b)))
  have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) z.2 z.2 :=
    ((hasDerivAt_pow 2 z.2).div_const 2).congr_deriv (by ring)
  have hsum := (hp.hasFDerivAt.comp z hasFDerivAt_snd).add (hrad.hasFDerivAt.comp z hasFDerivAt_fst)
  rw [show ((fun y : ℝ ↦ y ^ 2 / 2) ∘ Prod.snd +
      (fun x : ℝ ↦ x ^ 2 / 2 - (b / (1 + b)) * uniformRadialPot b r x) ∘ Prod.fst) =
      uniformParticleHamiltonian b r by
    funext w; simp [uniformParticleHamiltonian_apply, uniformRadialPot]; ring] at hsum
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun (w : ℝ × ℝ) ↦ ?_)
  by_cases hz : |z.1| ≤ r <;> simp [uniformRadialDeriv, hz, mul_comm] <;> ring

private theorem continuous_uniformRadialDeriv {r : ℝ} (hr : 0 < r) :
    Continuous (uniformRadialDeriv r) := by
  have hf1 : ContinuousOn (uniformRadialDeriv r) {u : ℝ | |u| ≤ r} :=
    (continuous_id.div_const (r ^ 2)).continuousOn.congr fun u (hu : |u| ≤ r) ↦ by
      simp [uniformRadialDeriv, hu]
  have hf2 : ContinuousOn (uniformRadialDeriv r) {u : ℝ | r ≤ |u|} := by
    have hdiv : ContinuousOn (fun u : ℝ ↦ (1 : ℝ) / u) {u : ℝ | r ≤ |u|} :=
      continuousOn_const.div continuousOn_id fun u hu hu0 ↦ by
        have hru : r ≤ |u| := hu; simp [hu0] at hru; linarith
    refine hdiv.congr fun u (hru : r ≤ |u|) ↦ ?_
    rcases hru.eq_or_lt with heq | hlt
    · rw [uniformRadialDeriv, ite_eq_left_iff.mpr (fun h ↦ False.elim <| h heq.symm.le)]
      exact uniformParticleHamiltonian_radial_force_eq_at_boundary hr heq.symm
    · simp [uniformRadialDeriv, not_le_of_gt hlt]
  rw [← continuousOn_univ, ← show {u : ℝ | |u| ≤ r} ∪ {u : ℝ | r ≤ |u|} = Set.univ by
    ext u; simp [le_total |u| r]]
  exact hf1.union_of_isClosed hf2 (isClosed_le continuous_abs continuous_const)
    (isClosed_le continuous_const continuous_abs)

/-- `uniformParticleHamiltonian b r` is continuously differentiable (`C¹`) on `ℝ × ℝ`. -/
theorem contDiff_one_uniformParticleHamiltonian {b r : ℝ} (hb : -1 < b) (hr : 0 < r) :
    ContDiff ℝ 1 (uniformParticleHamiltonian b r) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_uniformParticleHamiltonian hb hr z).differentiableAt, ?_⟩
  rw [show fderiv ℝ (uniformParticleHamiltonian b r) = fun z : ℝ × ℝ ↦
      (z.1 - (b / (1 + b)) * uniformRadialDeriv r z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ by
    funext z; rw [(hasFDerivAt_uniformParticleHamiltonian hb hr z).fderiv]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    by_cases hz : |z.1| ≤ r <;> simp [uniformRadialDeriv, hz, mul_comm] <;> ring]
  exact ((continuous_fst.sub (continuous_const.mul
    ((continuous_uniformRadialDeriv hr).comp continuous_fst))).smul continuous_const).add
      (continuous_snd.smul continuous_const)

/-- Continuity of `uniformParticleHamiltonian b r` on `ℝ × ℝ` for `b > -1` and `r > 0`. -/
theorem continuous_uniformParticleHamiltonian {b r : ℝ} (hb : -1 < b) (hr : 0 < r) :
    Continuous (uniformParticleHamiltonian b r) :=
  (contDiff_one_uniformParticleHamiltonian hb hr).continuous

/-- Hamiltonian vector field of `uniformParticleHamiltonian b r`. -/
theorem hamiltonianVectorField_uniformParticleHamiltonian {b r : ℝ} (hb : -1 < b) (hr : 0 < r)
    (z : ℝ × ℝ) : (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (uniformParticleHamiltonian b r) z =
      (z.2, -z.1 + (b / (1 + b)) * (if |z.1| ≤ r then z.1 / r ^ 2 else 1 / z.1)) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_uniformParticleHamiltonian hb hr z)]
  refine Prod.ext rfl ?_; dsimp; ring

/-- Interior-region Hamiltonian vector field of `uniformParticleHamiltonian b r` (`|z.1| ≤ r`). -/
theorem hamiltonianVectorField_uniformParticleHamiltonian_inner {b r : ℝ} (hb : -1 < b)
    (hr : 0 < r) {z : ℝ × ℝ} (hz : |z.1| ≤ r) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField (uniformParticleHamiltonian b r) z =
      (z.2, -z.1 + (b / (1 + b)) * (z.1 / r ^ 2)) := by
  rw [hamiltonianVectorField_uniformParticleHamiltonian hb hr z,
    ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]

/-- Exterior-region Hamiltonian vector field of `uniformParticleHamiltonian b r` (`r ≤ |z.1|`). -/
theorem hamiltonianVectorField_uniformParticleHamiltonian_outer {b r : ℝ} (hb : -1 < b)
    (hr : 0 < r) {z : ℝ × ℝ} (hz : r ≤ |z.1|) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField (uniformParticleHamiltonian b r) z =
      (z.2, -z.1 + (b / (1 + b)) / z.1) := by
  rw [hamiltonianVectorField_uniformParticleHamiltonian hb hr z]
  rcases hz.eq_or_lt with heq | hlt
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim <| h heq.symm.le),
      uniformParticleHamiltonian_radial_force_eq_at_boundary hr heq.symm]
    refine Prod.ext rfl ?_; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hlt))]
    refine Prod.ext rfl ?_; ring

/-- Harmonic-oscillator reduction at `r = 1` inside the core (`|z.1| < 1`). -/
theorem uniformParticleHamiltonian_inner_one {b : ℝ} (hb : -1 < b) {z : ℝ × ℝ} (hz : |z.1| < 1) :
    uniformParticleHamiltonian b 1 z = z.2 ^ 2 / 2 + (1 / (1 + b)) * z.1 ^ 2 / 2 := by
  have h1b : 1 + b ≠ 0 := by linarith
  rw [uniformParticleHamiltonian_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
  field_simp [h1b]; ring

/-- Second Fréchet derivative of `uniformParticleHamiltonian b 1` at `(0, 0)`. -/
theorem fderiv_fderiv_uniformParticleHamiltonian_zero_apply {b : ℝ} (hb : -1 < b) (u v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (uniformParticleHamiltonian b 1)) (0, 0) u v =
      (1 / (1 + b)) * u.1 * v.1 + u.2 * v.2 := by
  have h1b : 1 + b ≠ 0 := by linarith
  let grad : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun z ↦
    ((1 / (1 + b)) * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have h_ev : fderiv ℝ (uniformParticleHamiltonian b 1) =ᶠ[nhds (0, 0)] grad := by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds
      (show |(0 : ℝ × ℝ).1| < 1 by norm_num)] with z hz
    have hz' : |z.1| < 1 := hz
    rw [(hasFDerivAt_uniformParticleHamiltonian hb one_pos z).fderiv,
      ite_eq_left_iff.mpr (fun h ↦ absurd hz'.le h)]
    refine ContinuousLinearMap.ext fun w ↦ ?_; simp [grad]; field_simp [h1b]; ring
  have hgrad := (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).const_mul
      (1 / (1 + b))).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).fun_add
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).smul_const
      (ContinuousLinearMap.snd ℝ ℝ ℝ))
  rw [(hgrad.congr_of_eventuallyEq h_ev).fderiv]; simp [smul_eq_mul, mul_comm, mul_left_comm]

/-- At `(0, 0)` with `r = 1`, the Hessian matrix of `uniformParticleHamiltonian b 1` is diagonal
with entries `1 / (1 + b)` and `1` and strictly positive determinant `1 / (1 + b)` for `b > -1`. -/
theorem hessian_det_uniformParticleHamiltonian_zero {b : ℝ} (hb : -1 < b) :
    let e : Fin 2 → ℝ × ℝ := fun i ↦ if i = 0 then (1, 0) else (0, 1)
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (uniformParticleHamiltonian b 1)) (0, 0) (e i) (e j)
    H 0 0 = 1 / (1 + b) ∧ H 1 1 = 1 ∧ H.det = 1 / (1 + b) ∧ 0 < H.det := by
  intro e H
  have h1b : 0 < 1 + b := by linarith
  have h00 : H 0 0 = 1 / (1 + b) := by
    simp [H, e, fderiv_fderiv_uniformParticleHamiltonian_zero_apply hb]
  have h11 : H 1 1 = 1 := by simp [H, e, fderiv_fderiv_uniformParticleHamiltonian_zero_apply hb]
  have hdet : H.det = 1 / (1 + b) := by
    have h01 : H 0 1 = 0 := by simp [H, e, fderiv_fderiv_uniformParticleHamiltonian_zero_apply hb]
    have h10 : H 1 0 = 0 := by simp [H, e, fderiv_fderiv_uniformParticleHamiltonian_zero_apply hb]
    rw [Matrix.det_fin_two, h00, h11, h01, h10]; ring
  exact ⟨h00, h11, hdet, hdet ▸ one_div_pos.mpr h1b⟩

/-! ## Quartic Approximation, Linearized Time-Dependent Form, and Action-Angle Variables -/

/-- Smooth quartic polynomial approximation to the uniform-beam particle Hamiltonian. -/
noncomputable def uniformQuarticHamiltonian (b r : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / 2 + z.1 ^ 2 / 2 - (b / (1 + b)) * (z.1 ^ 2 / (2 * r ^ 2) - z.1 ^ 4 / 16)

/-- Defining equation for `uniformQuarticHamiltonian`. -/
theorem uniformQuarticHamiltonian_def : uniformQuarticHamiltonian = fun b r z ↦
    z.2 ^ 2 / 2 + z.1 ^ 2 / 2 - (b / (1 + b)) * (z.1 ^ 2 / (2 * r ^ 2) - z.1 ^ 4 / 16) := by rfl

/-- Evaluation lemma for `uniformQuarticHamiltonian`. -/
@[simp] theorem uniformQuarticHamiltonian_apply (b r : ℝ) (z : ℝ × ℝ) :
    uniformQuarticHamiltonian b r z = z.2 ^ 2 / 2 + z.1 ^ 2 / 2 -
      (b / (1 + b)) * (z.1 ^ 2 / (2 * r ^ 2) - z.1 ^ 4 / 16) := by rfl

/-- Linearized time-dependent particle Hamiltonian obtained by expanding `r⁻²` to first order. -/
noncomputable def uniformLinearizedHamiltonian (b Δ t : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / 2 + (1 / (1 + b)) * z.1 ^ 2 / 2 + (b / (1 + b)) * z.1 ^ 4 / 16 -
    (b * Δ / (1 + b)) * z.1 ^ 2 * Real.cos (coreOmega b * t)

/-- Defining equation for `uniformLinearizedHamiltonian`. -/
theorem uniformLinearizedHamiltonian_def : uniformLinearizedHamiltonian = fun b Δ t z ↦
    z.2 ^ 2 / 2 + (1 / (1 + b)) * z.1 ^ 2 / 2 + (b / (1 + b)) * z.1 ^ 4 / 16 -
      (b * Δ / (1 + b)) * z.1 ^ 2 * Real.cos (coreOmega b * t) := by rfl

/-- Evaluation lemma for `uniformLinearizedHamiltonian`. -/
@[simp] theorem uniformLinearizedHamiltonian_apply (b Δ t : ℝ) (z : ℝ × ℝ) :
    uniformLinearizedHamiltonian b Δ t z = z.2 ^ 2 / 2 + (1 / (1 + b)) * z.1 ^ 2 / 2 +
      (b / (1 + b)) * z.1 ^ 4 / 16 - (b * Δ / (1 + b)) * z.1 ^ 2 * Real.cos (coreOmega b * t) := by
  rfl

/-- Second-order error bound for `(1 + ρ)⁻² ≈ 1 - 2ρ` on `|ρ| ≤ 1 / 2`. -/
theorem inv_sq_linear_approx_bound {ρ : ℝ} (hρ : |ρ| ≤ 1 / 2) :
    |(1 + ρ) ^ (-2 : ℤ) - (1 - 2 * ρ)| ≤ 16 * ρ ^ 2 := by
  have h1ρ_ge : (1 : ℝ) / 2 ≤ 1 + ρ := by linarith [abs_le.mp hρ]
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  rw [show (1 + ρ) ^ (-2 : ℤ) - (1 - 2 * ρ) = ρ ^ 2 * (3 + 2 * ρ) / (1 + ρ) ^ 2 by
    rw [zpow_neg, zpow_two]; field_simp [h1ρ_pos.ne']; ring,
    abs_div, abs_mul, abs_pow, sq_abs, abs_of_pos (sq_pos_of_pos h1ρ_pos)]
  have h32 : |3 + 2 * ρ| ≤ 4 := (abs_add_le 3 (2 * ρ)).trans (by norm_num [abs_mul]; linarith)
  have hden : (1 : ℝ) / 4 ≤ (1 + ρ) ^ 2 := by nlinarith
  calc ρ ^ 2 * |3 + 2 * ρ| / (1 + ρ) ^ 2 ≤ (ρ ^ 2 * 4) / (1 / 4) :=
      div_le_div₀ (by positivity) (by gcongr) (by norm_num) hden
    _ = 16 * ρ ^ 2 := by ring

/-- Replacing `r⁻²` with `1 + 2 Δ cos(ω t)` in `uniformQuarticHamiltonian` yields
`uniformLinearizedHamiltonian`. -/
theorem uniformQuarticHamiltonian_linearized_eq {b : ℝ} (hb : b ≠ -1) (Δ t : ℝ) (z : ℝ × ℝ) :
    z.2 ^ 2 / 2 + z.1 ^ 2 / 2 -
        (b / (1 + b)) * (z.1 ^ 2 / 2 * (1 + 2 * Δ * Real.cos (coreOmega b * t)) - z.1 ^ 4 / 16) =
      uniformLinearizedHamiltonian b Δ t z := by
  have h1b : 1 + b ≠ 0 := fun h ↦ hb (by linarith)
  rw [uniformLinearizedHamiltonian_apply]; field_simp [h1b]; ring

/-- Canonical polar action-angle parametrization via `TauCeti.oscillatorActionAngle 1 1`. -/
noncomputable def particleActionAngle (y : ℝ × ℝ) : ℝ × ℝ := TauCeti.oscillatorActionAngle 1 1 y
/-- Defining equation for `particleActionAngle`. -/
theorem particleActionAngle_def : particleActionAngle = TauCeti.oscillatorActionAngle 1 1 := by rfl
/-- Evaluation lemma for `particleActionAngle`. -/
@[simp] theorem particleActionAngle_apply (y : ℝ × ℝ) : particleActionAngle y =
    (Real.sqrt (2 * y.2) * Real.sin y.1, Real.sqrt (2 * y.2) * Real.cos y.1) := by
  simp [particleActionAngle, TauCeti.oscillatorActionAngle_apply]

/-- `particleActionAngle` is symplectic on the positive-action half-plane `0 < y.2`. -/
theorem stdSymplecticForm_fderiv_particleActionAngle {y : ℝ × ℝ} (hy : 0 < y.2) (u v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm (fderiv ℝ particleActionAngle y u)
        (fderiv ℝ particleActionAngle y v) = TauCeti.stdSymplecticForm u v :=
  TauCeti.stdSymplecticForm_fderiv_oscillatorActionAngle one_pos one_pos hy u v

/-- Type-1 generating function `F₁(u, ψ) = (1 / 2) u² cos ψ / sin ψ` for `(ψ, Ψ) ↦ (u, p_u)`. -/
noncomputable def type1GenCot (u ψ : ℝ) : ℝ := (1 / 2 : ℝ) * u ^ 2 * (Real.cos ψ / Real.sin ψ)
/-- Defining equation for `type1GenCot`. -/
theorem type1GenCot_def :
    type1GenCot = fun u ψ ↦ (1 / 2 : ℝ) * u ^ 2 * (Real.cos ψ / Real.sin ψ) := by rfl
/-- Evaluation lemma for `type1GenCot`. -/
@[simp] theorem type1GenCot_apply (u ψ : ℝ) :
    type1GenCot u ψ = (1 / 2 : ℝ) * u ^ 2 * (Real.cos ψ / Real.sin ψ) := by rfl

/-- Literal generating function `F₁(u, ψ) = -(1 / 2) u² arctan ψ` written in the source paper. -/
noncomputable def type1GenArctanLiteral (u ψ : ℝ) : ℝ := -(1 / 2 : ℝ) * u ^ 2 * Real.arctan ψ
/-- Defining equation for `type1GenArctanLiteral`. -/
theorem type1GenArctanLiteral_def :
    type1GenArctanLiteral = fun u ψ ↦ -(1 / 2 : ℝ) * u ^ 2 * Real.arctan ψ := by rfl
/-- Evaluation lemma for `type1GenArctanLiteral`. -/
@[simp] theorem type1GenArctanLiteral_apply (u ψ : ℝ) :
    type1GenArctanLiteral u ψ = -(1 / 2 : ℝ) * u ^ 2 * Real.arctan ψ := by rfl

/-- Partial derivative of `type1GenCot` with respect to `u` along `particleActionAngle (ψ, Ψ)`
wherever `sin ψ ≠ 0`, yielding the momentum `p_u`. -/
theorem hasDerivAt_type1GenCot_fst {ψ : ℝ} (hsin : Real.sin ψ ≠ 0) (Ψ : ℝ) :
    let p := particleActionAngle (ψ, Ψ)
    HasDerivAt (fun x ↦ type1GenCot x ψ) p.2 p.1 := by
  intro p
  have hder : HasDerivAt (fun x ↦ type1GenCot x ψ) (p.1 * (Real.cos ψ / Real.sin ψ)) p.1 := by
    rw [show (fun x ↦ type1GenCot x ψ) =
        fun x ↦ x ^ 2 * ((1 / 2 : ℝ) * (Real.cos ψ / Real.sin ψ)) by
      funext x; simp [type1GenCot_apply]; ring]
    exact ((hasDerivAt_pow 2 p.1).mul_const _).congr_deriv (by ring)
  refine hder.congr_deriv ?_
  simp only [p, particleActionAngle_apply]
  field_simp [hsin]

/-- Partial derivative of `type1GenCot` with respect to `ψ` wherever `sin ψ ≠ 0`. -/
theorem hasDerivAt_type1GenCot_snd {ψ : ℝ} (hsin : Real.sin ψ ≠ 0) (u : ℝ) :
    HasDerivAt (fun θ ↦ type1GenCot u θ) (-(1 / 2 : ℝ) * u ^ 2 / Real.sin ψ ^ 2) ψ := by
  have h := (Real.hasDerivAt_cos ψ).div (Real.hasDerivAt_sin ψ) hsin
  rw [show -Real.sin ψ * Real.sin ψ - Real.cos ψ * Real.cos ψ = -1 by
    linarith [Real.sin_sq_add_cos_sq ψ]] at h
  exact (h.const_mul ((1 / 2 : ℝ) * u ^ 2)).congr_deriv (by ring)

/-- Type-1 canonical generating relations `∂_u F₁ = p_u` and `-∂_ψ F₁ = Ψ` for `type1GenCot`. -/
theorem type1GenCot_canonical_relations {ψ Ψ : ℝ} (hΨ : 0 < Ψ) (hsin : Real.sin ψ ≠ 0) :
    let p := particleActionAngle (ψ, Ψ)
    deriv (fun x ↦ type1GenCot x ψ) p.1 = p.2 ∧ -deriv (fun θ ↦ type1GenCot p.1 θ) ψ = Ψ := by
  intro p
  refine ⟨(hasDerivAt_type1GenCot_fst hsin Ψ).deriv, ?_⟩
  have hp1 : p.1 = Real.sqrt (2 * Ψ) * Real.sin ψ := by simp [p]
  rw [(hasDerivAt_type1GenCot_snd hsin p.1).deriv, hp1, mul_pow, Real.sq_sqrt (by linarith)]
  field_simp [hsin]

/-- Partial derivative of `type1GenArctanLiteral` with respect to `u`. -/
theorem hasDerivAt_type1GenArctanLiteral_fst (u ψ : ℝ) :
    HasDerivAt (fun x ↦ type1GenArctanLiteral x ψ) (-u * Real.arctan ψ) u := by
  rw [show (fun x ↦ type1GenArctanLiteral x ψ) = fun x ↦ x ^ 2 * (-(1 / 2 : ℝ) * Real.arctan ψ)
    by funext x; simp [type1GenArctanLiteral_apply]; ring]
  exact ((hasDerivAt_pow 2 u).mul_const _).congr_deriv (by ring)

/-- Counterexample showing `type1GenArctanLiteral` fails `∂_u F₁ = p_u` at `(π / 4, 1 / 2)`. -/
theorem type1GenArctanLiteral_ne_momentum :
    let p := particleActionAngle (Real.pi / 4, 1 / 2)
    deriv (fun x ↦ type1GenArctanLiteral x (Real.pi / 4)) p.1 ≠ p.2 := by
  intro p
  rw [(hasDerivAt_type1GenArctanLiteral_fst p.1 (Real.pi / 4)).deriv,
    show p.1 = Real.sin (Real.pi / 4) by simp [p],
    show p.2 = Real.cos (Real.pi / 4) by simp [p], Real.sin_pi_div_four, Real.cos_pi_div_four]
  have harc : 0 < Real.arctan (Real.pi / 4) := Real.arctan_pos.mpr (by positivity)
  have hsqrt : 0 < Real.sqrt 2 / 2 := by positivity
  nlinarith

/-- Linearized particle Hamiltonian expressed in action-angle variables `(ψ, Ψ)`. -/
noncomputable def uniformActionAngleHamiltonian (b Δ t ψ Ψ : ℝ) : ℝ :=
  Ψ - (b / (1 + b)) * Ψ * Real.sin ψ ^ 2 + (b / (4 * (1 + b))) * Ψ ^ 2 * Real.sin ψ ^ 4 -
    (b * Δ / (1 + b)) * (Ψ * Real.cos (coreOmega b * t) -
      (1 / 2 : ℝ) * Ψ * Real.cos (2 * ψ - coreOmega b * t) -
      (1 / 2 : ℝ) * Ψ * Real.cos (2 * ψ + coreOmega b * t))

/-- Defining equation for `uniformActionAngleHamiltonian`. -/
theorem uniformActionAngleHamiltonian_def : uniformActionAngleHamiltonian = fun b Δ t ψ Ψ ↦
    Ψ - (b / (1 + b)) * Ψ * Real.sin ψ ^ 2 + (b / (4 * (1 + b))) * Ψ ^ 2 * Real.sin ψ ^ 4 -
      (b * Δ / (1 + b)) * (Ψ * Real.cos (coreOmega b * t) -
        (1 / 2 : ℝ) * Ψ * Real.cos (2 * ψ - coreOmega b * t) -
        (1 / 2 : ℝ) * Ψ * Real.cos (2 * ψ + coreOmega b * t)) := by rfl

/-- Evaluation lemma for `uniformActionAngleHamiltonian`. -/
@[simp] theorem uniformActionAngleHamiltonian_apply (b Δ t ψ Ψ : ℝ) :
    uniformActionAngleHamiltonian b Δ t ψ Ψ =
      Ψ - (b / (1 + b)) * Ψ * Real.sin ψ ^ 2 + (b / (4 * (1 + b))) * Ψ ^ 2 * Real.sin ψ ^ 4 -
        (b * Δ / (1 + b)) * (Ψ * Real.cos (coreOmega b * t) -
          (1 / 2 : ℝ) * Ψ * Real.cos (2 * ψ - coreOmega b * t) -
          (1 / 2 : ℝ) * Ψ * Real.cos (2 * ψ + coreOmega b * t)) := by rfl

/-- Polar pullback of `uniformLinearizedHamiltonian` equals `uniformActionAngleHamiltonian`. -/
theorem uniformLinearizedHamiltonian_polar {b : ℝ} (hb : b ≠ -1) (Δ t ψ : ℝ)
    {Ψ : ℝ} (hΨ : 0 ≤ Ψ) :
    uniformLinearizedHamiltonian b Δ t (particleActionAngle (ψ, Ψ)) =
      uniformActionAngleHamiltonian b Δ t ψ Ψ := by
  have h1b : 1 + b ≠ 0 := fun h ↦ hb (by linarith)
  have hsq : Real.sqrt (2 * Ψ) ^ 2 = 2 * Ψ := Real.sq_sqrt (by linarith)
  have h4 : Real.sqrt (2 * Ψ) ^ 4 = 4 * Ψ ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; ring
  rw [uniformLinearizedHamiltonian_apply, particleActionAngle_apply,
    uniformActionAngleHamiltonian_apply]
  dsimp only; simp only [mul_pow]
  rw [hsq, h4, Real.cos_sq' ψ, show Ψ * Real.cos (coreOmega b * t) -
      1 / 2 * Ψ * Real.cos (2 * ψ - coreOmega b * t) -
      1 / 2 * Ψ * Real.cos (2 * ψ + coreOmega b * t) =
      2 * Ψ * Real.sin ψ ^ 2 * Real.cos (coreOmega b * t) by
    rw [Real.cos_sub, Real.cos_add, Real.cos_two_mul', Real.cos_sq' ψ]; ring]
  field_simp [h1b]; ring

/-! ## Extended Phase Space and Contact Canonical Transformation -/

/-- Extended phase-space point `(φ, ξ, Φ, Ξ)` in `EuclideanSpace ℝ (Fin 2) × ...`. -/
def phasePoint (φ ξ Φ Ξ : ℝ) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then φ else ξ),
   WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then Φ else Ξ))

/-- Defining equation for `phasePoint`. -/
theorem phasePoint_def : phasePoint = fun φ ξ Φ Ξ ↦
    (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then φ else ξ),
     WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then Φ else Ξ)) := by rfl

/-- First coordinate `φ` of `phasePoint`. -/
@[simp] theorem phasePoint_fst_zero (φ ξ Φ Ξ : ℝ) : (phasePoint φ ξ Φ Ξ).1.ofLp 0 = φ := by rfl
/-- Second coordinate `ξ` of `phasePoint`. -/
@[simp] theorem phasePoint_fst_one (φ ξ Φ Ξ : ℝ) : (phasePoint φ ξ Φ Ξ).1.ofLp 1 = ξ := by rfl
/-- First momentum `Φ` of `phasePoint`. -/
@[simp] theorem phasePoint_snd_zero (φ ξ Φ Ξ : ℝ) : (phasePoint φ ξ Φ Ξ).2.ofLp 0 = Φ := by rfl
/-- Second momentum `Ξ` of `phasePoint`. -/
@[simp] theorem phasePoint_snd_one (φ ξ Φ Ξ : ℝ) : (phasePoint φ ξ Φ Ξ).2.ofLp 1 = Ξ := by rfl

private theorem euclid2_inner_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]

/-- Linear canonical contact transformation `(φ, ξ, Φ, Ξ) ↦ (φ + ω ξ / 2, ξ, Φ, Ξ - ω Φ / 2)`. -/
noncomputable def contactTransformEquiv (ω : ℝ) :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) where
  toFun z := phasePoint (z.1.ofLp 0 + ω * z.1.ofLp 1 / 2) (z.1.ofLp 1)
    (z.2.ofLp 0) (z.2.ofLp 1 - ω * z.2.ofLp 0 / 2)
  invFun z := phasePoint (z.1.ofLp 0 - ω * z.1.ofLp 1 / 2) (z.1.ofLp 1)
    (z.2.ofLp 0) (z.2.ofLp 1 + ω * z.2.ofLp 0 / 2)
  map_add' x y := by ext i <;> fin_cases i <;> simp [phasePoint] <;> ring
  map_smul' c x := by ext i <;> fin_cases i <;> simp [phasePoint] <;> ring
  left_inv z := by ext i <;> fin_cases i <;> simp [phasePoint]
  right_inv z := by ext i <;> fin_cases i <;> simp [phasePoint]

/-- First coordinate component of `contactTransformEquiv ω z`. -/
@[simp] theorem contactTransformEquiv_fst_zero (ω : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (contactTransformEquiv ω z).1.ofLp 0 = z.1.ofLp 0 + ω * z.1.ofLp 1 / 2 := by rfl
/-- Second coordinate component of `contactTransformEquiv ω z`. -/
@[simp] theorem contactTransformEquiv_fst_one (ω : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (contactTransformEquiv ω z).1.ofLp 1 = z.1.ofLp 1 := by rfl
/-- First momentum component of `contactTransformEquiv ω z`. -/
@[simp] theorem contactTransformEquiv_snd_zero (ω : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (contactTransformEquiv ω z).2.ofLp 0 = z.2.ofLp 0 := by rfl
/-- Second momentum component of `contactTransformEquiv ω z`. -/
@[simp] theorem contactTransformEquiv_snd_one (ω : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (contactTransformEquiv ω z).2.ofLp 1 = z.2.ofLp 1 - ω * z.2.ofLp 0 / 2 := by rfl
/-- First coordinate component of `(contactTransformEquiv ω).symm z`. -/
@[simp] theorem contactTransformEquiv_symm_fst_zero (ω : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ((contactTransformEquiv ω).symm z).1.ofLp 0 = z.1.ofLp 0 - ω * z.1.ofLp 1 / 2 := by rfl
/-- Second coordinate component of `(contactTransformEquiv ω).symm z`. -/
@[simp] theorem contactTransformEquiv_symm_fst_one (ω : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ((contactTransformEquiv ω).symm z).1.ofLp 1 = z.1.ofLp 1 := by rfl
/-- First momentum component of `(contactTransformEquiv ω).symm z`. -/
@[simp] theorem contactTransformEquiv_symm_snd_zero (ω : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ((contactTransformEquiv ω).symm z).2.ofLp 0 = z.2.ofLp 0 := by rfl
/-- Second momentum component of `(contactTransformEquiv ω).symm z`. -/
@[simp] theorem contactTransformEquiv_symm_snd_one (ω : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ((contactTransformEquiv ω).symm z).2.ofLp 1 = z.2.ofLp 1 + ω * z.2.ofLp 0 / 2 := by rfl

/-- `contactTransformEquiv ω` is a linear symplectomorphism for `TauCeti.stdSymplecticForm`. -/
theorem isSymplectomorphism_contactTransformEquiv (ω : ℝ) :
    TauCeti.SymplecticForm.IsSymplectomorphism
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2)))
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))) (contactTransformEquiv ω) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]; intro u v
  simp only [TauCeti.stdSymplecticForm_apply, euclid2_inner_apply,
    contactTransformEquiv_fst_zero, contactTransformEquiv_fst_one,
    contactTransformEquiv_snd_zero, contactTransformEquiv_snd_one]; ring

/-- Type-2 generating function `F₂(ψ, t, Φ, Ξ) = (ψ - ω t / 2) Φ + t Ξ`. -/
noncomputable def contactGeneratingF2 (ω ψ t Φ Ξ : ℝ) : ℝ := (ψ - ω * t / 2) * Φ + t * Ξ
/-- Defining equation for `contactGeneratingF2`. -/
theorem contactGeneratingF2_def :
    contactGeneratingF2 = fun ω ψ t Φ Ξ ↦ (ψ - ω * t / 2) * Φ + t * Ξ := by rfl
/-- Evaluation lemma for `contactGeneratingF2`. -/
@[simp] theorem contactGeneratingF2_apply (ω ψ t Φ Ξ : ℝ) :
    contactGeneratingF2 ω ψ t Φ Ξ = (ψ - ω * t / 2) * Φ + t * Ξ := by rfl

/-- The four partial derivative relations generated by `contactGeneratingF2`. -/
theorem contactGeneratingF2_hasDerivAt_relations (ω ψ t Φ Ξ : ℝ) :
    HasDerivAt (fun Φ' ↦ contactGeneratingF2 ω ψ t Φ' Ξ) (ψ - ω * t / 2) Φ ∧
    HasDerivAt (fun ψ' ↦ contactGeneratingF2 ω ψ' t Φ Ξ) Φ ψ ∧
    HasDerivAt (fun Ξ' ↦ contactGeneratingF2 ω ψ t Φ Ξ') t Ξ ∧
    HasDerivAt (fun t' ↦ contactGeneratingF2 ω ψ t' Φ Ξ) (Ξ - ω * Φ / 2) t := by
  refine ⟨(((hasDerivAt_id' Φ).const_mul (ψ - ω * t / 2)).add_const (t * Ξ)).congr_deriv (by ring),
    ((((hasDerivAt_id' ψ).sub_const (ω * t / 2)).mul_const Φ).add_const (t * Ξ)).congr_deriv
      (by ring),
    (((hasDerivAt_id' Ξ).const_mul t).const_add ((ψ - ω * t / 2) * Φ)).congr_deriv (by ring), ?_⟩
  rw [show (fun t' ↦ contactGeneratingF2 ω ψ t' Φ Ξ) = fun t' ↦ (ψ - ω * t' / 2) * Φ + t' * Ξ
    by funext t'; simp [contactGeneratingF2_apply]]
  exact ((((((hasDerivAt_id' t).const_mul ω).div_const 2).const_sub ψ).mul_const Φ).add
    ((hasDerivAt_id' t).mul_const Ξ)).congr_deriv (by ring)

/-- Extended autonomous particle Hamiltonian `H̃_p` in `(φ, ξ, Φ, Ξ)` coordinates. -/
noncomputable def extendedUniformHamiltonian (b Δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  uniformActionAngleHamiltonian b Δ (z.1.ofLp 1)
    (z.1.ofLp 0 + coreOmega b * z.1.ofLp 1 / 2) (z.2.ofLp 0) +
    (z.2.ofLp 1 - coreOmega b * z.2.ofLp 0 / 2)

/-- Defining equation for `extendedUniformHamiltonian`. -/
theorem extendedUniformHamiltonian_def :
    extendedUniformHamiltonian = fun b Δ z ↦ uniformActionAngleHamiltonian b Δ (z.1.ofLp 1)
      (z.1.ofLp 0 + coreOmega b * z.1.ofLp 1 / 2) (z.2.ofLp 0) +
      (z.2.ofLp 1 - coreOmega b * z.2.ofLp 0 / 2) := by rfl

/-- Evaluation lemma for `extendedUniformHamiltonian`. -/
@[simp] theorem extendedUniformHamiltonian_apply (b Δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    extendedUniformHamiltonian b Δ z = uniformActionAngleHamiltonian b Δ (z.1.ofLp 1)
      (z.1.ofLp 0 + coreOmega b * z.1.ofLp 1 / 2) (z.2.ofLp 0) +
      (z.2.ofLp 1 - coreOmega b * z.2.ofLp 0 / 2) := by rfl

/-- Pullback representation of `extendedUniformHamiltonian` via `contactTransformEquiv`. -/
theorem extendedUniformHamiltonian_eq_comp_contactTransformEquiv (b Δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    extendedUniformHamiltonian b Δ z = let z' := contactTransformEquiv (coreOmega b) z
      uniformActionAngleHamiltonian b Δ (z'.1.ofLp 1) (z'.1.ofLp 0) (z'.2.ofLp 0) +
        z'.2.ofLp 1 := by rfl

/-- Integrable kernel `Ȟ_p` of the extended particle Hamiltonian. -/
noncomputable def uniformKernelHamiltonian (b : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((2 + b) / (2 * (1 + b)) - coreOmega b / 2) * z.2.ofLp 0 +
    3 * b / (32 * (1 + b)) * z.2.ofLp 0 ^ 2 + z.2.ofLp 1

/-- Defining equation for `uniformKernelHamiltonian`. -/
theorem uniformKernelHamiltonian_def : uniformKernelHamiltonian = fun b z ↦
    ((2 + b) / (2 * (1 + b)) - coreOmega b / 2) * z.2.ofLp 0 +
      3 * b / (32 * (1 + b)) * z.2.ofLp 0 ^ 2 + z.2.ofLp 1 := by rfl

/-- Evaluation lemma for `uniformKernelHamiltonian`. -/
@[simp] theorem uniformKernelHamiltonian_apply (b : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    uniformKernelHamiltonian b z = ((2 + b) / (2 * (1 + b)) - coreOmega b / 2) * z.2.ofLp 0 +
      3 * b / (32 * (1 + b)) * z.2.ofLp 0 ^ 2 + z.2.ofLp 1 := by rfl

/-- Harmonic perturbation `Ĥ_p` of the extended particle Hamiltonian. -/
noncomputable def uniformPerturbation (b Δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  b * z.2.ofLp 0 * (4 * (4 - z.2.ofLp 0) * Real.cos (2 * z.1.ofLp 0 + coreOmega b * z.1.ofLp 1) +
    z.2.ofLp 0 * Real.cos (4 * z.1.ofLp 0 + 2 * coreOmega b * z.1.ofLp 1) +
    16 * Δ * (Real.cos (2 * (z.1.ofLp 0 + coreOmega b * z.1.ofLp 1)) -
      2 * Real.cos (coreOmega b * z.1.ofLp 1) + Real.cos (2 * z.1.ofLp 0))) / (32 * (1 + b))

/-- Defining equation for `uniformPerturbation`. -/
theorem uniformPerturbation_def : uniformPerturbation = fun b Δ z ↦ b * z.2.ofLp 0 *
    (4 * (4 - z.2.ofLp 0) * Real.cos (2 * z.1.ofLp 0 + coreOmega b * z.1.ofLp 1) +
      z.2.ofLp 0 * Real.cos (4 * z.1.ofLp 0 + 2 * coreOmega b * z.1.ofLp 1) +
      16 * Δ * (Real.cos (2 * (z.1.ofLp 0 + coreOmega b * z.1.ofLp 1)) -
        2 * Real.cos (coreOmega b * z.1.ofLp 1) + Real.cos (2 * z.1.ofLp 0))) /
    (32 * (1 + b)) := by rfl

/-- Evaluation lemma for `uniformPerturbation`. -/
@[simp] theorem uniformPerturbation_apply (b Δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    uniformPerturbation b Δ z = b * z.2.ofLp 0 *
      (4 * (4 - z.2.ofLp 0) * Real.cos (2 * z.1.ofLp 0 + coreOmega b * z.1.ofLp 1) +
        z.2.ofLp 0 * Real.cos (4 * z.1.ofLp 0 + 2 * coreOmega b * z.1.ofLp 1) +
        16 * Δ * (Real.cos (2 * (z.1.ofLp 0 + coreOmega b * z.1.ofLp 1)) -
          2 * Real.cos (coreOmega b * z.1.ofLp 1) + Real.cos (2 * z.1.ofLp 0))) /
      (32 * (1 + b)) := by rfl

private theorem sin_sq_four_eq (x : ℝ) :
    Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 ∧
      Real.sin x ^ 4 = 3 / 8 - Real.cos (2 * x) / 2 + Real.cos (4 * x) / 8 := by
  have hs2 : Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 := by
    linarith [Real.cos_two_mul' x, Real.sin_sq_add_cos_sq x]
  have hc2 : Real.cos (2 * x) ^ 2 = (1 + Real.cos (4 * x)) / 2 := by
    have := Real.cos_two_mul (2 * x); rw [show 2 * (2 * x) = 4 * x by ring] at this; linarith
  exact ⟨hs2, by calc Real.sin x ^ 4 = ((1 - Real.cos (2 * x)) / 2) ^ 2 := by rw [← hs2]; ring
    _ = (1 - 2 * Real.cos (2 * x) + (1 + Real.cos (4 * x)) / 2) / 4 := by rw [← hc2]; ring
    _ = 3 / 8 - Real.cos (2 * x) / 2 + Real.cos (4 * x) / 8 := by ring⟩

/-- Exact decomposition `H̃_p = Ȟ_p + Ĥ_p` for `b ≠ -1`. -/
theorem extendedUniformHamiltonian_eq_add {b : ℝ} (hb : b ≠ -1) (Δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    extendedUniformHamiltonian b Δ z =
      uniformKernelHamiltonian b z + uniformPerturbation b Δ z := by
  have h1b : 1 + b ≠ 0 := fun h ↦ hb (by linarith)
  rw [extendedUniformHamiltonian_apply, uniformActionAngleHamiltonian_apply,
    uniformKernelHamiltonian_apply, uniformPerturbation_apply]
  dsimp only; set φ := z.1.ofLp 0; set ξ := z.1.ofLp 1; set Φ := z.2.ofLp 0; set ω := coreOmega b
  have htrig := sin_sq_four_eq (φ + ω * ξ / 2)
  rw [show 2 * (φ + ω * ξ / 2) - ω * ξ = 2 * φ by ring,
    show 2 * (φ + ω * ξ / 2) + ω * ξ = 2 * (φ + ω * ξ) by ring, htrig.1, htrig.2,
    show 2 * (φ + ω * ξ / 2) = 2 * φ + ω * ξ by ring,
    show 4 * (φ + ω * ξ / 2) = 4 * φ + 2 * ω * ξ by ring]
  field_simp [h1b]; ring

/-! ## Lie-Series Homological Equation and Absence of Small Divisors -/

/-- Lie-series generating Hamiltonian `χ` eliminating all `ξ`-dependent harmonics at 1st order. -/
noncomputable def homologicalGenerator (b Δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let ω := coreOmega b; let φ := z.1.ofLp 0; let ξ := z.1.ofLp 1; let Φ := z.2.ofLp 0
  (-b) * (Φ - 4) * Φ / (16 + b * (3 * Φ + 8)) * Real.sin (2 * φ + ω * ξ) +
    b * Φ ^ 2 / (8 * (16 + b * (3 * Φ + 8))) * Real.sin (4 * φ + 2 * ω * ξ) +
    4 * b * Δ * Φ / (b * (3 * Φ + 8 * ω + 8) + 8 * (ω + 2)) * Real.sin (2 * (φ + ω * ξ)) -
    b * Δ * Φ / ((b + 1) * ω) * Real.sin (ω * ξ)

/-- Defining equation for `homologicalGenerator`. -/
theorem homologicalGenerator_def : homologicalGenerator = fun b Δ z ↦
    let ω := coreOmega b; let φ := z.1.ofLp 0; let ξ := z.1.ofLp 1; let Φ := z.2.ofLp 0
    (-b) * (Φ - 4) * Φ / (16 + b * (3 * Φ + 8)) * Real.sin (2 * φ + ω * ξ) +
      b * Φ ^ 2 / (8 * (16 + b * (3 * Φ + 8))) * Real.sin (4 * φ + 2 * ω * ξ) +
      4 * b * Δ * Φ / (b * (3 * Φ + 8 * ω + 8) + 8 * (ω + 2)) * Real.sin (2 * (φ + ω * ξ)) -
      b * Δ * Φ / ((b + 1) * ω) * Real.sin (ω * ξ) := by rfl

/-- Evaluation lemma for `homologicalGenerator`. -/
@[simp] theorem homologicalGenerator_apply (b Δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    homologicalGenerator b Δ z =
      let ω := coreOmega b; let φ := z.1.ofLp 0; let ξ := z.1.ofLp 1; let Φ := z.2.ofLp 0
      (-b) * (Φ - 4) * Φ / (16 + b * (3 * Φ + 8)) * Real.sin (2 * φ + ω * ξ) +
        b * Φ ^ 2 / (8 * (16 + b * (3 * Φ + 8))) * Real.sin (4 * φ + 2 * ω * ξ) +
        4 * b * Δ * Φ / (b * (3 * Φ + 8 * ω + 8) + 8 * (ω + 2)) * Real.sin (2 * (φ + ω * ξ)) -
        b * Δ * Φ / ((b + 1) * ω) * Real.sin (ω * ξ) := by rfl

/-- Absence of small divisors: all three denominators in `homologicalGenerator` are positive. -/
theorem homologicalGenerator_denominators_pos {b : ℝ} (hb : 0 ≤ b) {Φ : ℝ} (hΦ : 0 ≤ Φ) :
    0 < 16 + b * (3 * Φ + 8) ∧
      0 < b * (3 * Φ + 8 * coreOmega b + 8) + 8 * (coreOmega b + 2) ∧
      0 < (b + 1) * coreOmega b := by
  have hω : 0 < coreOmega b := coreOmega_pos (by linarith)
  exact ⟨by nlinarith, by nlinarith, by positivity⟩

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

private theorem innerSL_vec2_apply (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    innerSL ℝ (vec2 a b) v = a * v.ofLp 0 + b * v.ofLp 1 := by
  change ⟪vec2 a b, v⟫_ℝ = _; rw [euclid2_inner_apply]; dsimp [vec2]

private theorem innerSL_smul_vec2 (c a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    innerSL ℝ (c • vec2 a b) v = c * (a * v.ofLp 0 + b * v.ofLp 1) := by
  rw [innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, ← innerSL_apply_apply,
    innerSL_vec2_apply]

private theorem hasFDerivAt_proj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private theorem hasFDerivAt_sin_lin (a₁ a₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (a₁ * x.ofLp 0 + a₂ * x.ofLp 1))
      (innerSL ℝ (vec2 (a₁ * Real.cos (a₁ * q.ofLp 0 + a₂ * q.ofLp 1))
        (a₂ * Real.cos (a₁ * q.ofLp 0 + a₂ * q.ofLp 1)))) q := by
  refine ((Real.hasDerivAt_sin _).comp_hasFDerivAt q (((hasFDerivAt_proj 0 q).const_mul a₁).add
    ((hasFDerivAt_proj 1 q).const_mul a₂))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [innerSL_vec2_apply]; simp [smul_eq_mul]; ring

private theorem hasFDerivAt_uniformKernelHamiltonian (b : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (uniformKernelHamiltonian b)
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin 2))).coprod (innerSL ℝ (vec2
        ((2 + b) / (2 * (1 + b)) - coreOmega b / 2 + 3 * b / (16 * (1 + b)) * z.2.ofLp 0)
        1))) z := by
  have hp0 := hasFDerivAt_proj 0 z.2
  have hK := (((hp0.const_mul ((2 + b) / (2 * (1 + b)) - coreOmega b / 2)).add
    ((hp0.pow 2).const_mul (3 * b / (32 * (1 + b))))).add (hasFDerivAt_proj 1 z.2)).comp z
      hasFDerivAt_snd
  rw [show (((fun y : EuclideanSpace ℝ (Fin 2) ↦
      ((2 + b) / (2 * (1 + b)) - coreOmega b / 2) * y.ofLp 0) +
      fun y ↦ 3 * b / (32 * (1 + b)) * y.ofLp 0 ^ 2) + fun p ↦ p.ofLp 1) ∘ Prod.snd =
      uniformKernelHamiltonian b by funext w; simp [uniformKernelHamiltonian_apply]] at hK
  refine hK.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [ContinuousLinearMap.coprod_apply, innerSL_vec2_apply, innerSL_apply_apply,
    inner_zero_left, zero_add]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
    add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, Nat.add_one_sub_one, pow_one]
  by_cases h1b : 1 + b = 0
  · simp [h1b]
  · change _ = ((2 + b) / (2 * (1 + b)) - coreOmega b / 2 +
        3 * b / (16 * (1 + b)) * z.2.ofLp 0) * v.2.ofLp 0 + 1 * v.2.ofLp 1
    field_simp [h1b]; ring

private theorem hasFDerivAt_mul_prod {A B : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {c d : EuclideanSpace ℝ (Fin 2)}
    (hA : DifferentiableAt ℝ A z.2) (hB : HasFDerivAt B (innerSL ℝ c) z.1)
    (hc : d = B z.1 • ∇ A z.2) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ A w.2 * B w.1)
      ((innerSL ℝ (A z.2 • c)).coprod (innerSL ℝ d)) z := by
  subst hc
  have hA' : HasFDerivAt A (innerSL ℝ (∇ A z.2)) z.2 :=
    hA.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [inner_gradient_left])
  refine ((hA'.comp z hasFDerivAt_snd).mul (hB.comp z hasFDerivAt_fst)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp)

private theorem hasFDerivAt_homologicalGenerator {b : ℝ} (hb : 0 ≤ b) (Δ : ℝ)
    {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hΦ : 0 ≤ z.2.ofLp 0) :
    let ω := coreOmega b; let φ := z.1.ofLp 0; let ξ := z.1.ofLp 1; let Φ := z.2.ofLp 0
    let c₁ := (-b) * (Φ - 4) * Φ / (16 + b * (3 * Φ + 8))
    let c₂ := b * Φ ^ 2 / (8 * (16 + b * (3 * Φ + 8)))
    let c₃ := 4 * b * Δ * Φ / (b * (3 * Φ + 8 * ω + 8) + 8 * (ω + 2))
    let c₄ := -b * Δ * Φ / ((b + 1) * ω)
    ∃ d : EuclideanSpace ℝ (Fin 2), HasFDerivAt (homologicalGenerator b Δ)
      ((innerSL ℝ (vec2
        (2 * c₁ * Real.cos (2 * φ + ω * ξ) + 4 * c₂ * Real.cos (4 * φ + 2 * ω * ξ) +
          2 * c₃ * Real.cos (2 * (φ + ω * ξ)))
        (ω * c₁ * Real.cos (2 * φ + ω * ξ) + 2 * ω * c₂ * Real.cos (4 * φ + 2 * ω * ξ) +
          2 * ω * c₃ * Real.cos (2 * (φ + ω * ξ)) + ω * c₄ * Real.cos (ω * ξ)))).coprod
        (innerSL ℝ d)) z := by
  intro ω φ ξ Φ c₁ c₂ c₃ c₄
  have hden := homologicalGenerator_denominators_pos hb hΦ
  have hd1 : 16 + b * (3 * Φ + 8) ≠ 0 := hden.1.ne'
  have hd2 : b * (3 * Φ + 8 * ω + 8) + 8 * (ω + 2) ≠ 0 := hden.2.1.ne'
  let f₁ : ℝ → ℝ := fun t ↦ (-b) * (t - 4) * t / (16 + b * (3 * t + 8))
  let f₂ : ℝ → ℝ := fun t ↦ b * t ^ 2 / (8 * (16 + b * (3 * t + 8)))
  let f₃ : ℝ → ℝ := fun t ↦ 4 * b * Δ * t / (b * (3 * t + 8 * ω + 8) + 8 * (ω + 2))
  let f₄ : ℝ → ℝ := fun t ↦ -b * Δ * t / ((b + 1) * ω)
  let p₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p.ofLp 0
  have hp0 : DifferentiableAt ℝ p₀ z.2 := (hasFDerivAt_proj 0 z.2).differentiableAt
  have hf₁ : DifferentiableAt ℝ f₁ Φ := by dsimp [f₁]; fun_prop (disch := assumption)
  have hf₂ : DifferentiableAt ℝ f₂ Φ := by
    have hd : 8 * (16 + b * (3 * Φ + 8)) ≠ 0 := mul_ne_zero (by norm_num) hd1
    dsimp [f₂]; fun_prop (disch := assumption)
  have hf₃ : DifferentiableAt ℝ f₃ Φ := by dsimp [f₃]; fun_prop (disch := assumption)
  have hf₄ : DifferentiableAt ℝ f₄ Φ := by dsimp [f₄]; fun_prop
  have hT₁ := hasFDerivAt_mul_prod (hf₁.comp z.2 hp0) (hasFDerivAt_sin_lin 2 ω z.1) rfl
  have hT₂ := hasFDerivAt_mul_prod (hf₂.comp z.2 hp0) (hasFDerivAt_sin_lin 4 (2 * ω) z.1) rfl
  have hT₃ := hasFDerivAt_mul_prod (hf₃.comp z.2 hp0)
    ((hasFDerivAt_sin_lin 2 (2 * ω) z.1).congr_of_eventuallyEq (.of_forall fun q ↦ by congr 1)) rfl
  have hT₄ := hasFDerivAt_mul_prod (hf₄.comp z.2 hp0) (hasFDerivAt_sin_lin 0 ω z.1) rfl
  have hsin3 (q : EuclideanSpace ℝ (Fin 2)) :
      Real.sin (2 * q.ofLp 0 + 2 * ω * q.ofLp 1) = Real.sin (2 * (q.ofLp 0 + ω * q.ofLp 1)) := by
    congr 1; ring
  have hS' : HasFDerivAt (homologicalGenerator b Δ) _ z :=
    (((hT₁.add hT₂).add hT₃).add hT₄).congr_of_eventuallyEq (.of_forall fun w ↦ by
      simp only [Pi.add_apply, homologicalGenerator_apply, Function.comp_apply, p₀,
        f₁, f₂, f₃, f₄, hsin3, zero_mul, zero_add]; dsimp only [ω]; ring)
  refine ⟨Real.sin (2 * z.1.ofLp 0 + ω * z.1.ofLp 1) • ∇ (f₁ ∘ p₀) z.2 +
      Real.sin (4 * z.1.ofLp 0 + 2 * ω * z.1.ofLp 1) • ∇ (f₂ ∘ p₀) z.2 +
      Real.sin (2 * z.1.ofLp 0 + 2 * ω * z.1.ofLp 1) • ∇ (f₃ ∘ p₀) z.2 +
      Real.sin (0 * z.1.ofLp 0 + ω * z.1.ofLp 1) • ∇ (f₄ ∘ p₀) z.2,
    hS'.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)⟩
  simp only [add_apply, ContinuousLinearMap.coprod_apply, map_add,
    innerSL_smul_vec2, innerSL_vec2_apply]
  have hc₁ : (f₁ ∘ p₀) z.2 = c₁ := rfl; have hc₂ : (f₂ ∘ p₀) z.2 = c₂ := rfl
  have hc₃ : (f₃ ∘ p₀) z.2 = c₃ := rfl; have hc₄ : (f₄ ∘ p₀) z.2 = c₄ := rfl
  rw [hc₁, hc₂, hc₃, hc₄,
    show Real.cos (2 * z.1.ofLp 0 + 2 * ω * z.1.ofLp 1) =
      Real.cos (2 * (z.1.ofLp 0 + ω * z.1.ofLp 1)) by congr 1; ring,
    show Real.cos (0 * z.1.ofLp 0 + ω * z.1.ofLp 1) = Real.cos (ω * z.1.ofLp 1) by congr 1; ring]
  dsimp only [φ, ξ]; ring

/-- Exact first-order Lie-series homological equation:
`Ĥ_p + {Ȟ_p, χ} = (b Δ / (2(1 + b))) Φ cos(2φ)` for `b ≥ 0` and `Φ ≥ 0`. -/
theorem homological_equation {b : ℝ} (hb : 0 ≤ b) (Δ : ℝ)
    {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hΦ : 0 ≤ z.2.ofLp 0) :
    uniformPerturbation b Δ z +
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (uniformKernelHamiltonian b) (homologicalGenerator b Δ) z =
      b * Δ / (2 * (1 + b)) * z.2.ofLp 0 * Real.cos (2 * z.1.ofLp 0) := by
  have h1b : 1 + b ≠ 0 := by linarith
  have hden := homologicalGenerator_denominators_pos hb hΦ
  have hd1 : 16 + b * (3 * z.2.ofLp 0 + 8) ≠ 0 := hden.1.ne'
  have hd2 : b * (3 * z.2.ofLp 0 + 8 * coreOmega b + 8) + 8 * (coreOmega b + 2) ≠ 0 := hden.2.1.ne'
  have hω : coreOmega b ≠ 0 := (coreOmega_pos (by linarith)).ne'
  have hd2' : b * (z.2.ofLp 0 * 3 + coreOmega b * 8 + 8) + 8 * (coreOmega b + 2) ≠ 0 := by
    nlinarith
  obtain ⟨d, hG⟩ := hasFDerivAt_homologicalGenerator hb Δ hΦ
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_uniformKernelHamiltonian b z) hG]
  simp only [inner_zero_left, zero_sub, euclid2_inner_apply]
  change uniformPerturbation b Δ z + _ = _
  rw [uniformPerturbation_apply]
  dsimp only [vec2, WithLp.ofLp_toLp]
  simp only [ite_true, one_ne_zero, ite_false]
  field_simp [h1b, hd1, hd2, hd2', hω]; ring

/-- First-order averaged uniform-beam particle Hamiltonian `H̄_p` (`eqn:Hpfinal`). -/
noncomputable def uniformAveragedHamiltonian (b Δ φ Φ : ℝ) : ℝ :=
  ((2 + b) / (2 * (1 + b)) - coreOmega b / 2) * Φ + 3 * b / (32 * (1 + b)) * Φ ^ 2 +
    b * Δ / (2 * (1 + b)) * Φ * Real.cos (2 * φ)

/-- Defining equation for `uniformAveragedHamiltonian`. -/
theorem uniformAveragedHamiltonian_def : uniformAveragedHamiltonian = fun b Δ φ Φ ↦
    ((2 + b) / (2 * (1 + b)) - coreOmega b / 2) * Φ + 3 * b / (32 * (1 + b)) * Φ ^ 2 +
      b * Δ / (2 * (1 + b)) * Φ * Real.cos (2 * φ) := by rfl

/-- Evaluation lemma for `uniformAveragedHamiltonian`. -/
@[simp] theorem uniformAveragedHamiltonian_apply (b Δ φ Φ : ℝ) :
    uniformAveragedHamiltonian b Δ φ Φ =
      ((2 + b) / (2 * (1 + b)) - coreOmega b / 2) * Φ + 3 * b / (32 * (1 + b)) * Φ ^ 2 +
        b * Δ / (2 * (1 + b)) * Φ * Real.cos (2 * φ) := by rfl

/-- First-order averaging reduces `H̃_p + {Ȟ_p, χ}` to `H̄_p(φ, Φ) + Ξ`. -/
theorem extendedUniformHamiltonian_add_poissonBracket_eq {b : ℝ} (hb : 0 ≤ b) (Δ : ℝ)
    {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hΦ : 0 ≤ z.2.ofLp 0) :
    extendedUniformHamiltonian b Δ z +
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (uniformKernelHamiltonian b) (homologicalGenerator b Δ) z =
      uniformAveragedHamiltonian b Δ (z.1.ofLp 0) (z.2.ofLp 0) + z.2.ofLp 1 := by
  rw [extendedUniformHamiltonian_eq_add (by linarith), add_assoc, homological_equation hb Δ hΦ,
    uniformKernelHamiltonian_apply, uniformAveragedHamiltonian_apply]; ring

end Papers.arxiv_2111_09843
