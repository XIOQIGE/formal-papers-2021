module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2111_05821.QuadcopterDynamics

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Differential Flatness Inversion for 14D Quadcopter Dynamics

Explicit smooth flatness map `(r, r', r'', r''', r'''') ↦ (x₁₄, u₄)` at zero yaw (`ψ ≡ 0`)
inverting the 14D dynamically extended quadcopter equations of motion
(`extQuadDrift`, `extQuadControlCol` in `QuadcopterDynamics.lean`) on
`{a : Fin 3 → ℝ | 0 < a 2 + g}`, together with hover-equilibrium values and continuity at
`(0, 0, 0)` for closed-loop rotor-speed safety coupling in `WaypointSafety.lean`.

## Main declarations

- `Papers.arxiv_2111_05821.flatThrust`, `Papers.arxiv_2111_05821.flatPhi`,
  `Papers.arxiv_2111_05821.flatTheta`, `Papers.arxiv_2111_05821.flatOmega`,
  `Papers.arxiv_2111_05821.flatTau`, `Papers.arxiv_2111_05821.flatState14`,
  `Papers.arxiv_2111_05821.flatControl4`
- `Papers.arxiv_2111_05821.hasDerivAt_flatState14`
- `Papers.arxiv_2111_05821.exists_flat_near_hover`
-/

public section

open scoped Matrix

namespace Papers.arxiv_2111_05821

section FlatnessDefinitions

/-- Squared norm `(a₀² + (a₂ + g)²)` in the vertical pitch plane. -/
def flatHorizSq (g : ℝ) (a : Fin 3 → ℝ) : ℝ := a 0 ^ 2 + (a 2 + g) ^ 2

/-- Squared norm `‖a + [0, 0, g]ᵀ‖²`. -/
def flatNormSq (g : ℝ) (a : Fin 3 → ℝ) : ℝ := a 0 ^ 2 + a 1 ^ 2 + (a 2 + g) ^ 2

/-- Norm `√(a₀² + (a₂ + g)²)`. -/
noncomputable def flatHoriz (g : ℝ) (a : Fin 3 → ℝ) : ℝ := Real.sqrt (flatHorizSq g a)

/-- Norm `‖a + [0, 0, g]ᵀ‖ = √(a₀² + a₁² + (a₂ + g)²)`. -/
noncomputable def flatNorm (g : ℝ) (a : Fin 3 → ℝ) : ℝ := Real.sqrt (flatNormSq g a)

/-- Total thrust `p_t = m ‖a + [0, 0, g]ᵀ‖`. -/
noncomputable def flatThrust (p : RigidQuadcopter) (a : Fin 3 → ℝ) : ℝ :=
  p.m * flatNorm p.g a

/-- Roll angle `φ = arcsin (-a₁ / ‖a + [0, 0, g]ᵀ‖)` at zero yaw. -/
noncomputable def flatPhi (p : RigidQuadcopter) (a : Fin 3 → ℝ) : ℝ :=
  Real.arcsin (-a 1 / flatNorm p.g a)

/-- Pitch angle `θ = arctan (a₀ / (a₂ + g))` at zero yaw. -/
noncomputable def flatTheta (p : RigidQuadcopter) (a : Fin 3 → ℝ) : ℝ :=
  Real.arctan (a 0 / (a 2 + p.g))

/-- First time derivative of `flatNorm`. -/
noncomputable def flatNormDot (g : ℝ) (a j : Fin 3 → ℝ) : ℝ :=
  (a 0 * j 0 + a 1 * j 1 + (a 2 + g) * j 2) / flatNorm g a

/-- Second time derivative of `flatNorm`. -/
noncomputable def flatNormDDot (g : ℝ) (a j s : Fin 3 → ℝ) : ℝ :=
  ((j 0 ^ 2 + j 1 ^ 2 + j 2 ^ 2 + a 0 * s 0 + a 1 * s 1 + (a 2 + g) * s 2) *
      flatNorm g a -
    (a 0 * j 0 + a 1 * j 1 + (a 2 + g) * j 2) * flatNormDot g a j) / flatNormSq g a

/-- First time derivative of `flatThrust`. -/
noncomputable def flatThrustDot (p : RigidQuadcopter) (a j : Fin 3 → ℝ) : ℝ :=
  p.m * flatNormDot p.g a j

/-- Second time derivative of `flatThrust`. -/
noncomputable def flatThrustDDot (p : RigidQuadcopter) (a j s : Fin 3 → ℝ) : ℝ :=
  p.m * flatNormDDot p.g a j s

private def flatPhiNum (g : ℝ) (a j : Fin 3 → ℝ) : ℝ :=
  -j 1 * flatHorizSq g a + a 1 * (a 0 * j 0 + (a 2 + g) * j 2)

private noncomputable def flatPhiDen (g : ℝ) (a : Fin 3 → ℝ) : ℝ :=
  flatNormSq g a * flatHoriz g a

private def flatPhiNumDot (g : ℝ) (a j s : Fin 3 → ℝ) : ℝ :=
  -s 1 * flatHorizSq g a - j 1 * (2 * (a 0 * j 0 + (a 2 + g) * j 2)) +
    j 1 * (a 0 * j 0 + (a 2 + g) * j 2) +
    a 1 * (j 0 ^ 2 + j 2 ^ 2 + a 0 * s 0 + (a 2 + g) * s 2)

private noncomputable def flatPhiDenDot (g : ℝ) (a j : Fin 3 → ℝ) : ℝ :=
  2 * (a 0 * j 0 + a 1 * j 1 + (a 2 + g) * j 2) * flatHoriz g a +
    flatNormSq g a * ((a 0 * j 0 + (a 2 + g) * j 2) / flatHoriz g a)

/-- First time derivative of `flatPhi`. -/
noncomputable def flatPhiDot (p : RigidQuadcopter) (a j : Fin 3 → ℝ) : ℝ :=
  flatPhiNum p.g a j / flatPhiDen p.g a

/-- Second time derivative of `flatPhi`. -/
noncomputable def flatPhiDDot (p : RigidQuadcopter) (a j s : Fin 3 → ℝ) : ℝ :=
  (flatPhiNumDot p.g a j s * flatPhiDen p.g a -
    flatPhiNum p.g a j * flatPhiDenDot p.g a j) / flatPhiDen p.g a ^ 2

private def flatThetaNum (g : ℝ) (a j : Fin 3 → ℝ) : ℝ :=
  j 0 * (a 2 + g) - a 0 * j 2

private def flatThetaNumDot (g : ℝ) (a s : Fin 3 → ℝ) : ℝ :=
  s 0 * (a 2 + g) - a 0 * s 2

/-- First time derivative of `flatTheta`. -/
noncomputable def flatThetaDot (p : RigidQuadcopter) (a j : Fin 3 → ℝ) : ℝ :=
  flatThetaNum p.g a j / flatHorizSq p.g a

/-- Second time derivative of `flatTheta`. -/
noncomputable def flatThetaDDot (p : RigidQuadcopter) (a j s : Fin 3 → ℝ) : ℝ :=
  (flatThetaNumDot p.g a s * flatHorizSq p.g a -
    flatThetaNum p.g a j * (2 * (a 0 * j 0 + (a 2 + p.g) * j 2))) /
    flatHorizSq p.g a ^ 2

/-- Body angular velocity `ω = Γ(φ, θ) [φ', θ', 0]ᵀ` along the flat zero-yaw trajectory. -/
noncomputable def flatOmega (p : RigidQuadcopter) (a j : Fin 3 → ℝ) : Fin 3 → ℝ :=
  eulerRateMatrix (flatPhi p a) (flatTheta p a) *ᵥ
    ![flatPhiDot p a j, flatThetaDot p a j, 0]

/-- Required body control torques `[τ_φ, τ_θ, τ_ψ]ᵀ` along the flat zero-yaw trajectory. -/
noncomputable def flatTau (p : RigidQuadcopter) (a j s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let φ := flatPhi p a
  let θ := flatTheta p a
  let φ' := flatPhiDot p a j
  let θ' := flatThetaDot p a j
  let φ'' := flatPhiDDot p a j s
  let θ'' := flatThetaDDot p a j s
  let ω := flatOmega p a j
  p.inertiaMatrix *ᵥ (eulerRateMatrix φ θ *ᵥ ![φ'', θ'', 0] + tildeB2 φ θ φ' θ' 0) +
    ω ⨯₃ (p.inertiaMatrix *ᵥ ω)

/-- 14D extended quadcopter state `x̃(r, v, a, j)` at zero yaw. -/
noncomputable def flatState14 (p : RigidQuadcopter) (r v a j : Fin 3 → ℝ) : Fin 14 → ℝ :=
  mkState14 r v ![flatPhi p a, flatTheta p a, 0] (flatOmega p a j)
    (flatThrust p a) (flatThrustDot p a j)

/-- Position coordinates `0..2` of `flatState14 p r v a j`. -/
theorem flatState14_pos (p : RigidQuadcopter) (r v a j : Fin 3 → ℝ) (q : Fin 3) :
    flatState14 p r v a j ⟨q.1, by omega⟩ = r q := by
  dsimp [flatState14]; exact mkState14_pos ..

/-- Thrust coordinate `12` of `flatState14 p r v a j`. -/
theorem flatState14_twelve (p : RigidQuadcopter) (r v a j : Fin 3 → ℝ) :
    flatState14 p r v a j 12 = flatThrust p a := by
  dsimp [flatState14]; exact mkState14_twelve ..

/-- 4D extended control input `ũ = [p'', τ_φ, τ_θ, τ_ψ]ᵀ` at zero yaw. -/
noncomputable def flatControl4 (p : RigidQuadcopter) (a j s : Fin 3 → ℝ) : Fin 4 → ℝ :=
  let τ := flatTau p a j s
  ![flatThrustDDot p a j s, τ 0, τ 1, τ 2]

/-- Torque coordinates `1..3` of `flatControl4 p a j s`. -/
theorem flatControl4_tail (p : RigidQuadcopter) (a j s : Fin 3 → ℝ) (k : Fin 3) :
    flatControl4 p a j s k.succ = flatTau p a j s k := by
  dsimp [flatControl4]; fin_cases k <;> rfl

/-- Position coordinates `0..2` of `extQuadControlCol` vanish identically. -/
theorem extQuadControlCol_pos (p : RigidQuadcopter) (k : Fin 4) (x : Fin 14 → ℝ) (q : Fin 3) :
    extQuadControlCol p k x ⟨q.1, by omega⟩ = 0 := by
  fin_cases k <;> simp [extQuadControlCol_def, mkState14_pos]

/-- Position coordinates `0..2` of `extQuadDrift` equal the velocity state coordinates `3..5`. -/
theorem extQuadDrift_pos (p : RigidQuadcopter) (x : Fin 14 → ℝ) (q : Fin 3) :
    extQuadDrift p x ⟨q.1, by omega⟩ = x ⟨3 + q.1, by omega⟩ := by
  rw [extQuadDrift_def, mkState14_pos]; fin_cases q <;> rfl

end FlatnessDefinitions

section FlatnessAlgebraAndDerivatives

private lemma flatHorizSq_pos {g : ℝ} {a : Fin 3 → ℝ} (hv : 0 < a 2 + g) :
    0 < flatHorizSq g a := by
  dsimp [flatHorizSq]; positivity

private lemma flatNormSq_pos {g : ℝ} {a : Fin 3 → ℝ} (hv : 0 < a 2 + g) :
    0 < flatNormSq g a := by
  dsimp [flatNormSq]; positivity

private lemma flatHoriz_pos {g : ℝ} {a : Fin 3 → ℝ} (hv : 0 < a 2 + g) :
    0 < flatHoriz g a :=
  Real.sqrt_pos.mpr (flatHorizSq_pos hv)

private lemma flatNorm_pos {g : ℝ} {a : Fin 3 → ℝ} (hv : 0 < a 2 + g) :
    0 < flatNorm g a :=
  Real.sqrt_pos.mpr (flatNormSq_pos hv)

private lemma flatHoriz_sq {g : ℝ} {a : Fin 3 → ℝ} (hv : 0 < a 2 + g) :
    flatHoriz g a ^ 2 = flatHorizSq g a :=
  Real.sq_sqrt (flatHorizSq_pos hv).le

private lemma flatNorm_sq {g : ℝ} {a : Fin 3 → ℝ} (hv : 0 < a 2 + g) :
    flatNorm g a ^ 2 = flatNormSq g a :=
  Real.sq_sqrt (flatNormSq_pos hv).le

private lemma flatNormSq_eq_add_flatHorizSq (g : ℝ) (a : Fin 3 → ℝ) :
    flatNormSq g a = a 1 ^ 2 + flatHorizSq g a := by
  dsimp [flatNormSq, flatHorizSq]; ring

private lemma abs_neg_div_flatNorm_lt_one {g : ℝ} {a : Fin 3 → ℝ} (hv : 0 < a 2 + g) :
    |-a 1 / flatNorm g a| < 1 := by
  have hN : 0 < flatNorm g a := flatNorm_pos hv
  have hH : 0 < flatHorizSq g a := flatHorizSq_pos hv
  rw [abs_div, abs_neg, abs_of_pos hN, div_lt_one hN]
  have hsq : |a 1| ^ 2 < flatNorm g a ^ 2 := by
    rw [sq_abs, flatNorm_sq hv, flatNormSq_eq_add_flatHorizSq]
    linarith
  exact (sq_lt_sq.mp hsq).trans_le (abs_of_pos hN).le |> fun h ↦ by
    simpa [abs_of_pos hN] using h

private lemma sin_flatPhi {p : RigidQuadcopter} {a : Fin 3 → ℝ} (hv : 0 < a 2 + p.g) :
    Real.sin (flatPhi p a) = -a 1 / flatNorm p.g a :=
  Real.sin_arcsin (by linarith [(abs_le.mp (abs_neg_div_flatNorm_lt_one hv).le).1])
    (by linarith [(abs_le.mp (abs_neg_div_flatNorm_lt_one hv).le).2])

private lemma cos_flatPhi {p : RigidQuadcopter} {a : Fin 3 → ℝ} (hv : 0 < a 2 + p.g) :
    Real.cos (flatPhi p a) = flatHoriz p.g a / flatNorm p.g a := by
  have hN : 0 < flatNorm p.g a := flatNorm_pos hv
  have hH : 0 < flatHoriz p.g a := flatHoriz_pos hv
  rw [flatPhi, Real.cos_arcsin]
  have hid : 1 - (-a 1 / flatNorm p.g a) ^ 2 = (flatHoriz p.g a / flatNorm p.g a) ^ 2 := by
    have h1 : flatNorm p.g a ^ 2 = a 1 ^ 2 + flatHoriz p.g a ^ 2 := by
      rw [flatNorm_sq hv, flatHoriz_sq hv, flatNormSq_eq_add_flatHorizSq]
    field_simp [hN.ne']
    linarith
  rw [hid, Real.sqrt_sq (div_nonneg hH.le hN.le)]

private lemma sqrt_one_add_tanArg_sq {g : ℝ} {a : Fin 3 → ℝ} (hv : 0 < a 2 + g) :
    Real.sqrt (1 + (a 0 / (a 2 + g)) ^ 2) = flatHoriz g a / (a 2 + g) := by
  have hH : 0 < flatHoriz g a := flatHoriz_pos hv
  have hid : 1 + (a 0 / (a 2 + g)) ^ 2 = (flatHoriz g a / (a 2 + g)) ^ 2 := by
    have h1 : flatHoriz g a ^ 2 = a 0 ^ 2 + (a 2 + g) ^ 2 := flatHoriz_sq hv
    field_simp [hv.ne']
    linarith
  rw [hid, Real.sqrt_sq (div_nonneg hH.le hv.le)]

private lemma sin_flatTheta {p : RigidQuadcopter} {a : Fin 3 → ℝ} (hv : 0 < a 2 + p.g) :
    Real.sin (flatTheta p a) = a 0 / flatHoriz p.g a := by
  rw [flatTheta, Real.sin_arctan, sqrt_one_add_tanArg_sq hv]
  field_simp [hv.ne']

private lemma cos_flatTheta {p : RigidQuadcopter} {a : Fin 3 → ℝ} (hv : 0 < a 2 + p.g) :
    Real.cos (flatTheta p a) = (a 2 + p.g) / flatHoriz p.g a := by
  rw [flatTheta, Real.cos_arctan, sqrt_one_add_tanArg_sq hv]
  field_simp [hv.ne']

/-- Away from `a 2 + p.g ≤ 0`, `cos (flatTheta p a)` is strictly positive (hence nonzero). -/
theorem cos_flatTheta_ne_zero {p : RigidQuadcopter} {a : Fin 3 → ℝ} (hv : 0 < a 2 + p.g) :
    Real.cos (flatTheta p a) ≠ 0 := by
  rw [cos_flatTheta hv]
  exact div_ne_zero hv.ne' (flatHoriz_pos hv).ne'

/-- Exact inversion of the translational Newton–Euler equation (Eq. 70):
`(p_t / m) • (R(φ, θ, 0) *ᵥ [0, 0, 1]ᵀ) - [0, 0, g]ᵀ = a`. -/
theorem flatAccel_eq {p : RigidQuadcopter} (hm : p.m ≠ 0) {a : Fin 3 → ℝ}
    (hv : 0 < a 2 + p.g) :
    (flatThrust p a / p.m) • (eulerRotMatrix (flatPhi p a) (flatTheta p a) 0 *ᵥ ![0, 0, 1]) -
        ![0, 0, p.g] =
      a := by
  have hN : flatNorm p.g a ≠ 0 := (flatNorm_pos hv).ne'
  have hH : flatHoriz p.g a ≠ 0 := (flatHoriz_pos hv).ne'
  ext q
  fin_cases q
  all_goals simp [flatThrust, eulerRotMatrix_def, sin_flatPhi hv, cos_flatPhi hv,
    sin_flatTheta hv, cos_flatTheta hv]
  all_goals field_simp [hm, hN, hH]
  ring

/-- Coordinate projection of `HasDerivAt` for `Fin n → ℝ`-valued functions. -/
theorem hasDerivAt_coord_pi {n : ℕ} {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin n) : HasDerivAt (fun s ↦ f s i) (f' i) t :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp t
    hf.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

private lemma hasDerivAt_pi_of {n : ℕ} {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {t : ℝ}
    (hf : ∀ i : Fin n, HasDerivAt (fun s ↦ f s i) (f' i) t) : HasDerivAt f f' t := by
  refine (hasFDerivAt_pi.mpr fun i ↦ (hf i).hasFDerivAt).congr_fderiv ?_
  ext1; simp

private lemma hasDerivAt_flatHorizSq {g t : ℝ} {a j : ℝ → Fin 3 → ℝ}
    (ha : HasDerivAt a (j t) t) :
    HasDerivAt (fun s ↦ flatHorizSq g (a s))
      (2 * (a t 0 * j t 0 + (a t 2 + g) * j t 2)) t := by
  have h0 := hasDerivAt_coord_pi ha 0
  have h2 := (hasDerivAt_coord_pi ha 2).add_const g
  refine ((h0.pow 2).add (h2.pow 2)).congr_deriv ?_
  ring

private lemma hasDerivAt_flatNormSq {g t : ℝ} {a j : ℝ → Fin 3 → ℝ}
    (ha : HasDerivAt a (j t) t) :
    HasDerivAt (fun s ↦ flatNormSq g (a s))
      (2 * (a t 0 * j t 0 + a t 1 * j t 1 + (a t 2 + g) * j t 2)) t := by
  have h0 := hasDerivAt_coord_pi ha 0
  have h1 := hasDerivAt_coord_pi ha 1
  have h2 := (hasDerivAt_coord_pi ha 2).add_const g
  refine (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)).congr_deriv ?_
  ring

private lemma hasDerivAt_flatHoriz {g t : ℝ} {a j : ℝ → Fin 3 → ℝ}
    (ha : HasDerivAt a (j t) t) (hv : 0 < a t 2 + g) :
    HasDerivAt (fun s ↦ flatHoriz g (a s))
      ((a t 0 * j t 0 + (a t 2 + g) * j t 2) / flatHoriz g (a t)) t := by
  have hsq := (hasDerivAt_flatHorizSq (g := g) ha).sqrt (flatHorizSq_pos hv).ne'
  refine hsq.congr_deriv ?_
  dsimp [flatHoriz]
  field_simp [(flatHorizSq_pos hv).ne']

private lemma hasDerivAt_flatNorm {g t : ℝ} {a j : ℝ → Fin 3 → ℝ}
    (ha : HasDerivAt a (j t) t) (hv : 0 < a t 2 + g) :
    HasDerivAt (fun s ↦ flatNorm g (a s)) (flatNormDot g (a t) (j t)) t := by
  have hsq := (hasDerivAt_flatNormSq (g := g) ha).sqrt (flatNormSq_pos hv).ne'
  refine hsq.congr_deriv ?_
  dsimp [flatNormDot, flatNorm]
  field_simp [(flatNormSq_pos hv).ne']

private lemma hasDerivAt_flatNormDot {g t : ℝ} {a j s : ℝ → Fin 3 → ℝ}
    (ha : HasDerivAt a (j t) t) (hj : HasDerivAt j (s t) t) (hv : 0 < a t 2 + g) :
    HasDerivAt (fun τ ↦ flatNormDot g (a τ) (j τ)) (flatNormDDot g (a t) (j t) (s t)) t := by
  have h0 := hasDerivAt_coord_pi ha 0
  have h1 := hasDerivAt_coord_pi ha 1
  have h2 := (hasDerivAt_coord_pi ha 2).add_const g
  have hj0 := hasDerivAt_coord_pi hj 0
  have hj1 := hasDerivAt_coord_pi hj 1
  have hj2 := hasDerivAt_coord_pi hj 2
  have hnum : HasDerivAt (fun τ ↦ a τ 0 * j τ 0 + a τ 1 * j τ 1 + (a τ 2 + g) * j τ 2)
      (j t 0 ^ 2 + j t 1 ^ 2 + j t 2 ^ 2 + a t 0 * s t 0 + a t 1 * s t 1 +
        (a t 2 + g) * s t 2) t := by
    refine (((h0.mul hj0).add (h1.mul hj1)).add (h2.mul hj2)).congr_deriv ?_
    ring
  have hN := hasDerivAt_flatNorm (g := g) ha hv
  refine (hnum.div hN (flatNorm_pos hv).ne').congr_deriv ?_
  dsimp [flatNormDDot]
  rw [← flatNorm_sq hv]

private lemma hasDerivAt_flatPhi {p : RigidQuadcopter} {t : ℝ} {a j : ℝ → Fin 3 → ℝ}
    (ha : HasDerivAt a (j t) t) (hv : 0 < a t 2 + p.g) :
    HasDerivAt (fun τ ↦ flatPhi p (a τ)) (flatPhiDot p (a t) (j t)) t := by
  have h1 := (hasDerivAt_coord_pi ha 1).neg
  have hN := hasDerivAt_flatNorm (g := p.g) ha hv
  have hdiv := h1.div hN (flatNorm_pos hv).ne'
  have hlt := abs_neg_div_flatNorm_lt_one (g := p.g) hv
  have harc := Real.hasDerivAt_arcsin (x := -a t 1 / flatNorm p.g (a t))
    (ne_of_gt (abs_lt.mp hlt).1) (ne_of_lt (abs_lt.mp hlt).2)
  refine (harc.comp t hdiv).congr_deriv ?_
  have hsqrt : Real.sqrt (1 - (-a t 1 / flatNorm p.g (a t)) ^ 2) =
      flatHoriz p.g (a t) / flatNorm p.g (a t) := by
    have h1' : flatNorm p.g (a t) ^ 2 = a t 1 ^ 2 + flatHoriz p.g (a t) ^ 2 := by
      rw [flatNorm_sq hv, flatHoriz_sq hv, flatNormSq_eq_add_flatHorizSq]
    have hN0 : flatNorm p.g (a t) ≠ 0 := (flatNorm_pos hv).ne'
    rw [show 1 - (-a t 1 / flatNorm p.g (a t)) ^ 2 =
        (flatHoriz p.g (a t) / flatNorm p.g (a t)) ^ 2 by
      field_simp [hN0]; linarith]
    exact Real.sqrt_sq (div_nonneg (flatHoriz_pos hv).le (flatNorm_pos hv).le)
  have hN0 : flatNorm p.g (a t) ≠ 0 := (flatNorm_pos hv).ne'
  have hH0 : flatHoriz p.g (a t) ≠ 0 := (flatHoriz_pos hv).ne'
  have hsum_ne : a t 1 ^ 2 + flatHorizSq p.g (a t) ≠ 0 := by
    rw [← flatNormSq_eq_add_flatHorizSq]; exact (flatNormSq_pos hv).ne'
  have hNsq' : flatNorm p.g (a t) ^ 2 = a t 1 ^ 2 + flatHorizSq p.g (a t) := by
    rw [flatNorm_sq hv, flatNormSq_eq_add_flatHorizSq]
  dsimp [flatPhiDot, flatPhiNum, flatPhiDen, flatNormDot]
  rw [hsqrt, flatNormSq_eq_add_flatHorizSq]
  field_simp [hN0, hH0, hsum_ne]
  rw [hNsq']
  ring

private lemma hasDerivAt_flatPhiDot {p : RigidQuadcopter} {t : ℝ} {a j s : ℝ → Fin 3 → ℝ}
    (ha : HasDerivAt a (j t) t) (hj : HasDerivAt j (s t) t) (hv : 0 < a t 2 + p.g) :
    HasDerivAt (fun τ ↦ flatPhiDot p (a τ) (j τ)) (flatPhiDDot p (a t) (j t) (s t)) t := by
  have h0 := hasDerivAt_coord_pi ha 0
  have h1 := hasDerivAt_coord_pi ha 1
  have h2 := (hasDerivAt_coord_pi ha 2).add_const p.g
  have hj0 := hasDerivAt_coord_pi hj 0
  have hj1 := hasDerivAt_coord_pi hj 1
  have hj2 := hasDerivAt_coord_pi hj 2
  have hHsq := hasDerivAt_flatHorizSq (g := p.g) ha
  have hNsq := hasDerivAt_flatNormSq (g := p.g) ha
  have hH := hasDerivAt_flatHoriz (g := p.g) ha hv
  have hdot : HasDerivAt (fun τ ↦ a τ 0 * j τ 0 + (a τ 2 + p.g) * j τ 2)
      (j t 0 ^ 2 + j t 2 ^ 2 + a t 0 * s t 0 + (a t 2 + p.g) * s t 2) t := by
    refine ((h0.mul hj0).add (h2.mul hj2)).congr_deriv ?_
    ring
  have hnum : HasDerivAt (fun τ ↦ flatPhiNum p.g (a τ) (j τ))
      (flatPhiNumDot p.g (a t) (j t) (s t)) t := by
    refine ((hj1.neg.mul hHsq).add (h1.mul hdot)).congr_deriv ?_
    dsimp [flatPhiNumDot]; ring
  have hden : HasDerivAt (fun τ ↦ flatPhiDen p.g (a τ)) (flatPhiDenDot p.g (a t) (j t)) t :=
    hNsq.mul hH
  have hden_ne : flatPhiDen p.g (a t) ≠ 0 :=
    mul_ne_zero (flatNormSq_pos hv).ne' (flatHoriz_pos hv).ne'
  exact hnum.div hden hden_ne

private lemma hasDerivAt_flatTheta {p : RigidQuadcopter} {t : ℝ} {a j : ℝ → Fin 3 → ℝ}
    (ha : HasDerivAt a (j t) t) (hv : 0 < a t 2 + p.g) :
    HasDerivAt (fun τ ↦ flatTheta p (a τ)) (flatThetaDot p (a t) (j t)) t := by
  have h0 := hasDerivAt_coord_pi ha 0
  have h2 := (hasDerivAt_coord_pi ha 2).add_const p.g
  have hdiv := h0.div h2 hv.ne'
  refine (hdiv.arctan).congr_deriv ?_
  dsimp [flatThetaDot, flatThetaNum, flatHorizSq]
  field_simp [hv.ne', (flatHorizSq_pos hv).ne']
  ring

private lemma hasDerivAt_flatThetaDot {p : RigidQuadcopter} {t : ℝ} {a j s : ℝ → Fin 3 → ℝ}
    (ha : HasDerivAt a (j t) t) (hj : HasDerivAt j (s t) t) (hv : 0 < a t 2 + p.g) :
    HasDerivAt (fun τ ↦ flatThetaDot p (a τ) (j τ)) (flatThetaDDot p (a t) (j t) (s t)) t := by
  have h0 := hasDerivAt_coord_pi ha 0
  have h2 := (hasDerivAt_coord_pi ha 2).add_const p.g
  have hj0 := hasDerivAt_coord_pi hj 0
  have hj2 := hasDerivAt_coord_pi hj 2
  have hnum : HasDerivAt (fun τ ↦ flatThetaNum p.g (a τ) (j τ))
      (flatThetaNumDot p.g (a t) (s t)) t := by
    refine ((hj0.mul h2).sub (h0.mul hj2)).congr_deriv ?_
    dsimp [flatThetaNumDot]; ring
  have hden := hasDerivAt_flatHorizSq (g := p.g) ha
  exact hnum.div hden (flatHorizSq_pos hv).ne'

private lemma hasDerivAt_eulerRateMatrix_mulVec_of_hasDerivAt
    {φ θ φ' θ' : ℝ → ℝ} {φ'' θ'' t : ℝ}
    (hφ : HasDerivAt φ (φ' t) t)
    (hφ' : HasDerivAt φ' φ'' t) (hθ' : HasDerivAt θ' θ'' t) :
    HasDerivAt (fun s ↦ eulerRateMatrix (φ s) (θ s) *ᵥ ![φ' s, θ' s, 0])
      (eulerRateMatrix (φ t) (θ t) *ᵥ ![φ'', θ'', 0] +
        tildeB2 (φ t) (θ t) (φ' t) (θ' t) 0) t := by
  have hsin : Real.sin (φ t) ^ 2 = 1 - Real.cos (φ t) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (φ t)]
  apply hasDerivAt_pi_of
  intro i
  fin_cases i
  · change HasDerivAt (fun s ↦ (eulerRateMatrix (φ s) (θ s) *ᵥ ![φ' s, θ' s, 0]) 0) _ t
    rw [show (fun s ↦ (eulerRateMatrix (φ s) (θ s) *ᵥ ![φ' s, θ' s, 0]) 0) = φ' by
      ext s; simp [eulerRateMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    refine hφ'.congr_deriv ?_
    simp [tildeB2_def, cross_apply, eulerRateMatrix_def]
  · change HasDerivAt (fun s ↦ (eulerRateMatrix (φ s) (θ s) *ᵥ ![φ' s, θ' s, 0]) 1) _ t
    rw [show (fun s ↦ (eulerRateMatrix (φ s) (θ s) *ᵥ ![φ' s, θ' s, 0]) 1) =
        fun s ↦ Real.cos (φ s) * θ' s by
      ext s; simp [eulerRateMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    refine (hφ.cos.mul hθ').congr_deriv ?_
    simp [tildeB2_def, cross_apply, eulerRateMatrix_def]
    ring
  · change HasDerivAt (fun s ↦ (eulerRateMatrix (φ s) (θ s) *ᵥ ![φ' s, θ' s, 0]) 2) _ t
    rw [show (fun s ↦ (eulerRateMatrix (φ s) (θ s) *ᵥ ![φ' s, θ' s, 0]) 2) =
        fun s ↦ -Real.sin (φ s) * θ' s by
      ext s; simp [eulerRateMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    refine (hφ.sin.neg.mul hθ').congr_deriv ?_
    simp [tildeB2_def, cross_apply, eulerRateMatrix_def]
    ring

private lemma vec3_eta (v : Fin 3 → ℝ) : ![v 0, v 1, v 2] = v := by
  ext i; fin_cases i <;> rfl

private lemma extQuadControlCol_vel (p : RigidQuadcopter) (k : Fin 4) (x : Fin 14 → ℝ)
    (q : Fin 3) : extQuadControlCol p k x ⟨3 + q.1, by omega⟩ = 0 := by
  fin_cases k <;> simp [extQuadControlCol_def, mkState14_vel]

private lemma extQuadControlCol_euler (p : RigidQuadcopter) (k : Fin 4) (x : Fin 14 → ℝ)
    (q : Fin 3) : extQuadControlCol p k x ⟨6 + q.1, by omega⟩ = 0 := by
  fin_cases k <;> simp [extQuadControlCol_def, mkState14_euler]

private lemma extQuadControlCol_omega (p : RigidQuadcopter) (k : Fin 4) (x : Fin 14 → ℝ)
    (q : Fin 3) :
    extQuadControlCol p k x ⟨9 + q.1, by omega⟩ =
      if k = 0 then 0 else p.inertiaMatrix⁻¹ q ⟨k.1 - 1, by omega⟩ := by
  fin_cases k <;> simp [extQuadControlCol_def, mkState14_omega]

private lemma extQuadControlCol_twelve (p : RigidQuadcopter) (k : Fin 4) (x : Fin 14 → ℝ) :
    extQuadControlCol p k x 12 = 0 := by
  fin_cases k <;> simp [extQuadControlCol_def]

private lemma extQuadControlCol_thirteen (p : RigidQuadcopter) (k : Fin 4) (x : Fin 14 → ℝ) :
    extQuadControlCol p k x 13 = if k = 0 then 1 else 0 := by
  fin_cases k <;> simp [extQuadControlCol_def]

private lemma extQuadDrift_vel (p : RigidQuadcopter) (x : Fin 14 → ℝ) (q : Fin 3) :
    extQuadDrift p x ⟨3 + q.1, by omega⟩ =
      ((x 12 / p.m) • (eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ ![0, 0, 1]) - ![0, 0, p.g]) q := by
  rw [extQuadDrift_def, mkState14_vel]

private lemma extQuadDrift_euler (p : RigidQuadcopter) (x : Fin 14 → ℝ) (q : Fin 3) :
    extQuadDrift p x ⟨6 + q.1, by omega⟩ =
      (eulerRateMatrixInv (x 6) (x 7) *ᵥ ![x 9, x 10, x 11]) q := by
  rw [extQuadDrift_def, mkState14_euler]

private lemma extQuadDrift_omega (p : RigidQuadcopter) (x : Fin 14 → ℝ) (q : Fin 3) :
    extQuadDrift p x ⟨9 + q.1, by omega⟩ =
      (-(p.inertiaMatrix⁻¹ *ᵥ (![x 9, x 10, x 11] ⨯₃
        (p.inertiaMatrix *ᵥ ![x 9, x 10, x 11])))) q := by
  rw [extQuadDrift_def, mkState14_omega]

private lemma extQuadDrift_twelve (p : RigidQuadcopter) (x : Fin 14 → ℝ) :
    extQuadDrift p x 12 = x 13 := by
  rw [extQuadDrift_def, mkState14_twelve]

private lemma extQuadDrift_thirteen (p : RigidQuadcopter) (x : Fin 14 → ℝ) :
    extQuadDrift p x 13 = 0 := by
  rw [extQuadDrift_def, mkState14_thirteen]

private lemma hasDerivAt_mkState14 {r v η ω : ℝ → Fin 3 → ℝ}
    {r0' v0' η0' ω0' : Fin 3 → ℝ} {td tdDot : ℝ → ℝ} {td' tdDot' : ℝ} {t : ℝ}
    (hr : HasDerivAt r r0' t) (hv : HasDerivAt v v0' t)
    (hη : HasDerivAt η η0' t) (hω : HasDerivAt ω ω0' t)
    (htd : HasDerivAt td td' t) (htdd : HasDerivAt tdDot tdDot' t) :
    HasDerivAt (fun s ↦ mkState14 (r s) (v s) (η s) (ω s) (td s) (tdDot s))
      (mkState14 r0' v0' η0' ω0' td' tdDot') t := by
  apply hasDerivAt_pi_of
  intro i
  by_cases h0 : i.1 < 3
  · set q : Fin 3 := ⟨i.1, h0⟩
    have hi : i = ⟨q.1, by omega⟩ := rfl
    rw [hi]; simpa only [mkState14_pos] using hasDerivAt_coord_pi hr q
  · by_cases h1 : i.1 < 6
    · set q : Fin 3 := ⟨i.1 - 3, by omega⟩
      have hi : i = ⟨3 + q.1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
      rw [hi]; simpa only [mkState14_vel] using hasDerivAt_coord_pi hv q
    · by_cases h2 : i.1 < 9
      · set q : Fin 3 := ⟨i.1 - 6, by omega⟩
        have hi : i = ⟨6 + q.1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
        rw [hi]; simpa only [mkState14_euler] using hasDerivAt_coord_pi hη q
      · by_cases h3 : i.1 < 12
        · set q : Fin 3 := ⟨i.1 - 9, by omega⟩
          have hi : i = ⟨9 + q.1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
          rw [hi]; simpa only [mkState14_omega] using hasDerivAt_coord_pi hω q
        · by_cases h4 : i.1 = 12
          · have hi : i = 12 := Fin.ext h4
            rw [hi]; simpa only [mkState14_twelve] using htd
          · have hi : i = 13 := Fin.ext (by omega)
            rw [hi]; simpa only [mkState14_thirteen] using htdd

/-- Along any `C⁴` position curve `(r, v, a, j, s)` staying in `{0 < a 2 + p.g}`,
`(flatState14, flatControl4)` is an exact solution of the 14D extended quadcopter dynamics
(`extQuadDrift`, `extQuadControlCol`). -/
theorem hasDerivAt_flatState14 {p : RigidQuadcopter} (hp : p.IsPhysical)
    {r v a j s : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hr : HasDerivAt r (v t) t) (hv : HasDerivAt v (a t) t)
    (ha : HasDerivAt a (j t) t) (hj : HasDerivAt j (s t) t)
    (hvert : 0 < a t 2 + p.g) :
    let x := fun τ ↦ flatState14 p (r τ) (v τ) (a τ) (j τ)
    let u := flatControl4 p (a t) (j t) (s t)
    HasDerivAt x (extQuadDrift p (x t) + ∑ k : Fin 4, u k • extQuadControlCol p k (x t)) t := by
  intro x u
  have hφ := hasDerivAt_flatPhi (p := p) ha hvert
  have hθ := hasDerivAt_flatTheta (p := p) ha hvert
  have hφ' := hasDerivAt_flatPhiDot (p := p) ha hj hvert
  have hθ' := hasDerivAt_flatThetaDot (p := p) ha hj hvert
  have hp_t : HasDerivAt (fun τ ↦ flatThrust p (a τ)) (flatThrustDot p (a t) (j t)) t :=
    (hasDerivAt_flatNorm (g := p.g) ha hvert).const_mul p.m
  have hp_tdot : HasDerivAt (fun τ ↦ flatThrustDot p (a τ) (j τ))
      (flatThrustDDot p (a t) (j t) (s t)) t :=
    (hasDerivAt_flatNormDot (g := p.g) ha hj hvert).const_mul p.m
  have hη : HasDerivAt (fun τ ↦ ![flatPhi p (a τ), flatTheta p (a τ), (0 : ℝ)])
      ![flatPhiDot p (a t) (j t), flatThetaDot p (a t) (j t), 0] t := by
    apply hasDerivAt_pi_of
    intro q
    fin_cases q <;> dsimp only
    · exact hφ
    · exact hθ
    · exact hasDerivAt_const t (0 : ℝ)
  have hω : HasDerivAt (fun τ ↦ flatOmega p (a τ) (j τ))
      (eulerRateMatrix (flatPhi p (a t)) (flatTheta p (a t)) *ᵥ
          ![flatPhiDDot p (a t) (j t) (s t), flatThetaDDot p (a t) (j t) (s t), 0] +
        tildeB2 (flatPhi p (a t)) (flatTheta p (a t))
          (flatPhiDot p (a t) (j t)) (flatThetaDot p (a t) (j t)) 0) t :=
    hasDerivAt_eulerRateMatrix_mulVec_of_hasDerivAt hφ hφ' hθ'
  have hacc := flatAccel_eq (p := p) hp.m_ne_zero hvert
  have hgam : eulerRateMatrixInv (flatPhi p (a t)) (flatTheta p (a t)) *ᵥ
      flatOmega p (a t) (j t) =
      ![flatPhiDot p (a t) (j t), flatThetaDot p (a t) (j t), 0] := by
    dsimp [flatOmega]
    rw [Matrix.mulVec_mulVec, eulerRateMatrix_inv_mul (cos_flatTheta_ne_zero hvert),
      Matrix.one_mulVec]
  have htorq :
      eulerRateMatrix (flatPhi p (a t)) (flatTheta p (a t)) *ᵥ
          ![flatPhiDDot p (a t) (j t) (s t), flatThetaDDot p (a t) (j t) (s t), 0] +
        tildeB2 (flatPhi p (a t)) (flatTheta p (a t))
          (flatPhiDot p (a t) (j t)) (flatThetaDot p (a t) (j t)) 0 =
      p.inertiaMatrix⁻¹ *ᵥ (-(flatOmega p (a t) (j t) ⨯₃
          (p.inertiaMatrix *ᵥ flatOmega p (a t) (j t))) +
        ![flatTau p (a t) (j t) (s t) 0, flatTau p (a t) (j t) (s t) 1,
          flatTau p (a t) (j t) (s t) 2]) :=
    (torque_eq_eulerAccel_add_coriolis hp
      (flatPhi p (a t)) (flatTheta p (a t))
      (flatPhiDot p (a t) (j t)) (flatThetaDot p (a t) (j t)) 0
      (flatPhiDDot p (a t) (j t) (s t)) (flatThetaDDot p (a t) (j t) (s t)) 0
      (flatTau p (a t) (j t) (s t) 0) (flatTau p (a t) (j t) (s t) 1)
      (flatTau p (a t) (j t) (s t) 2)).mp (by
        ext q; fin_cases q <;> simp [flatTau, flatOmega, Matrix.mulVec_add])
  refine (hasDerivAt_mkState14 hr hv hη hω hp_t hp_tdot).congr_deriv ?_
  have hctrl_sum : ∀ i : Fin 14,
      (∑ k : Fin 4, u k • extQuadControlCol p k (x t)) i =
      (mkState14 0 0 0 (p.inertiaMatrix⁻¹ *ᵥ
          ![flatTau p (a t) (j t) (s t) 0, flatTau p (a t) (j t) (s t) 1,
            flatTau p (a t) (j t) (s t) 2])
        0 (flatThrustDDot p (a t) (j t) (s t))) i := by
    intro i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    by_cases h0 : i.1 < 3
    · set q : Fin 3 := ⟨i.1, h0⟩
      have hi : i = ⟨q.1, by omega⟩ := rfl
      rw [hi, extQuadControlCol_pos p 0, extQuadControlCol_pos p 1,
        extQuadControlCol_pos p 2, extQuadControlCol_pos p 3, mkState14_pos]
      simp
    · by_cases h1 : i.1 < 6
      · set q : Fin 3 := ⟨i.1 - 3, by omega⟩
        have hi : i = ⟨3 + q.1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
        rw [hi, extQuadControlCol_vel p 0, extQuadControlCol_vel p 1,
          extQuadControlCol_vel p 2, extQuadControlCol_vel p 3, mkState14_vel]
        simp
      · by_cases h2 : i.1 < 9
        · set q : Fin 3 := ⟨i.1 - 6, by omega⟩
          have hi : i = ⟨6 + q.1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
          rw [hi, extQuadControlCol_euler p 0, extQuadControlCol_euler p 1,
            extQuadControlCol_euler p 2, extQuadControlCol_euler p 3, mkState14_euler]
          simp
        · by_cases h3 : i.1 < 12
          · set q : Fin 3 := ⟨i.1 - 9, by omega⟩
            have hi : i = ⟨9 + q.1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
            rw [hi, extQuadControlCol_omega p 0, extQuadControlCol_omega p 1,
              extQuadControlCol_omega p 2, extQuadControlCol_omega p 3, mkState14_omega]
            simp [u, flatControl4, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            ring
          · by_cases h12eq : i.1 = 12
            · have hi12 : i = 12 := Fin.ext h12eq
              rw [hi12, extQuadControlCol_twelve p 0, extQuadControlCol_twelve p 1,
                extQuadControlCol_twelve p 2, extQuadControlCol_twelve p 3, mkState14_twelve]
              simp
            · have hi13 : i = 13 := Fin.ext (by omega)
              rw [hi13, extQuadControlCol_thirteen p 0, extQuadControlCol_thirteen p 1,
                extQuadControlCol_thirteen p 2, extQuadControlCol_thirteen p 3, mkState14_thirteen]
              simp [u, flatControl4]
  ext i
  have hx_state : x t = flatState14 p (r t) (v t) (a t) (j t) := rfl
  rw [Pi.add_apply, hctrl_sum i]
  have hx6 : x t 6 = flatPhi p (a t) := by
    rw [hx_state, flatState14]; exact mkState14_euler _ _ _ _ _ _ 0
  have hx7 : x t 7 = flatTheta p (a t) := by
    rw [hx_state, flatState14]; exact mkState14_euler _ _ _ _ _ _ 1
  have hx8 : x t 8 = 0 := by
    rw [hx_state, flatState14]; exact mkState14_euler _ _ _ _ _ _ 2
  have hx9 : x t 9 = flatOmega p (a t) (j t) 0 := by
    rw [hx_state, flatState14]; exact mkState14_omega _ _ _ _ _ _ 0
  have hx10 : x t 10 = flatOmega p (a t) (j t) 1 := by
    rw [hx_state, flatState14]; exact mkState14_omega _ _ _ _ _ _ 1
  have hx11 : x t 11 = flatOmega p (a t) (j t) 2 := by
    rw [hx_state, flatState14]; exact mkState14_omega _ _ _ _ _ _ 2
  have hx12 : x t 12 = flatThrust p (a t) := flatState14_twelve p (r t) (v t) (a t) (j t)
  have hx13 : x t 13 = flatThrustDot p (a t) (j t) := by
    rw [hx_state, flatState14]; exact mkState14_thirteen ..
  by_cases h0 : i.1 < 3
  · set q : Fin 3 := ⟨i.1, h0⟩
    have hi : i = ⟨q.1, by omega⟩ := rfl
    have hxq : x t ⟨3 + q.1, by omega⟩ = v t q := by
      rw [hx_state, flatState14]; exact mkState14_vel _ _ _ _ _ _ q
    rw [hi, extQuadDrift_pos, mkState14_pos, mkState14_pos, hxq]
    simp
  · by_cases h1 : i.1 < 6
    · set q : Fin 3 := ⟨i.1 - 3, by omega⟩
      have hi : i = ⟨3 + q.1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
      rw [hi, extQuadDrift_vel, mkState14_vel, mkState14_vel, hx6, hx7, hx8, hx12]
      simp only [Pi.zero_apply, add_zero]
      exact (congrFun hacc q).symm
    · by_cases h2 : i.1 < 9
      · set q : Fin 3 := ⟨i.1 - 6, by omega⟩
        have hi : i = ⟨6 + q.1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
        rw [hi, extQuadDrift_euler, mkState14_euler, mkState14_euler,
          hx6, hx7, hx9, hx10, hx11, vec3_eta]
        simp only [Pi.zero_apply, add_zero]
        exact (congrFun hgam q).symm
      · by_cases h3 : i.1 < 12
        · set q : Fin 3 := ⟨i.1 - 9, by omega⟩
          have hi : i = ⟨9 + q.1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
          rw [hi, extQuadDrift_omega, mkState14_omega, mkState14_omega,
            hx9, hx10, hx11, vec3_eta, htorq, Matrix.mulVec_add, Matrix.mulVec_neg]
          simp
        · by_cases h4 : i.1 = 12
          · have hi : i = 12 := Fin.ext h4
            rw [hi, extQuadDrift_twelve, mkState14_twelve, mkState14_twelve]
            simp [hx13]
          · have hi : i = 13 := Fin.ext (by omega)
            rw [hi, extQuadDrift_thirteen, mkState14_thirteen, mkState14_thirteen]
            ring

end FlatnessAlgebraAndDerivatives

section HoverContinuity

private lemma flatHoriz_zero {g : ℝ} (hg : 0 < g) : flatHoriz g 0 = g := by
  simp [flatHoriz, flatHorizSq, Real.sqrt_sq hg.le]

private lemma flatNorm_zero {g : ℝ} (hg : 0 < g) : flatNorm g 0 = g := by
  simp [flatNorm, flatNormSq, Real.sqrt_sq hg.le]

/-- At zero acceleration `(a = 0)`, `flatThrust p 0 = p.m * p.g`. -/
theorem flatThrust_zero {p : RigidQuadcopter} (hp : p.IsPhysical) :
    flatThrust p 0 = p.m * p.g := by
  simp [flatThrust, flatNorm_zero hp.g_pos]

/-- At zero acceleration, jerk, and snap, `flatTau p 0 0 0 = 0`. -/
theorem flatTau_zero {p : RigidQuadcopter} (hp : p.IsPhysical) :
    flatTau p 0 0 0 = 0 := by
  have hN : flatNorm p.g 0 = p.g := flatNorm_zero hp.g_pos
  have hH : flatHoriz p.g 0 = p.g := flatHoriz_zero hp.g_pos
  have hφ' : flatPhiDot p 0 0 = 0 := by simp [flatPhiDot, flatPhiNum]
  have hθ' : flatThetaDot p 0 0 = 0 := by simp [flatThetaDot, flatThetaNum]
  have hφ'' : flatPhiDDot p 0 0 0 = 0 := by simp [flatPhiDDot, flatPhiNum, flatPhiNumDot]
  have hθ'' : flatThetaDDot p 0 0 0 = 0 := by simp [flatThetaDDot, flatThetaNum, flatThetaNumDot]
  have h0vec : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  have hω : flatOmega p 0 0 = 0 := by simp [flatOmega, hφ', hθ', h0vec]
  have hB : tildeB2 (flatPhi p 0) (flatTheta p 0)
      (flatPhiDot p 0 0) (flatThetaDot p 0 0) 0 = 0 := by
    simp [tildeB2_def, hφ', hθ']
  dsimp [flatTau]
  rw [hφ'', hθ'', h0vec, hω, hB]
  simp

private lemma continuousAt_flatHoriz_zero (g : ℝ) :
    ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ flatHoriz g q.1)
      (0, 0, 0) := by
  unfold flatHoriz flatHorizSq
  fun_prop

private lemma continuousAt_flatNorm_zero (g : ℝ) :
    ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ flatNorm g q.1)
      (0, 0, 0) := by
  unfold flatNorm flatNormSq
  fun_prop

/-- `flatThrust` is continuous at `0`. -/
theorem continuousAt_flatThrust_zero (p : RigidQuadcopter) :
    ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ flatThrust p q.1)
      (0, 0, 0) :=
  (continuousAt_flatNorm_zero p.g).const_smul p.m

/-- `flatTau` is continuous at `(0, 0, 0)` when `0 < p.g`. -/
theorem continuousAt_flatTau_zero (p : RigidQuadcopter) (hg : 0 < p.g) :
    ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ flatTau p q.1 q.2.1 q.2.2)
      (0, 0, 0) := by
  have hg0 : (0 : ℝ) < (0 : Fin 3 → ℝ) 2 + p.g := by simpa using hg
  have hH_ne : flatHoriz p.g 0 ≠ 0 := (flatHoriz_pos hg0).ne'
  have hN_ne : flatNorm p.g 0 ≠ 0 := (flatNorm_pos hg0).ne'
  have hHsq_ne : flatHorizSq p.g 0 ≠ 0 := (flatHorizSq_pos hg0).ne'
  have hNsq_ne : flatNormSq p.g 0 ≠ 0 := (flatNormSq_pos hg0).ne'
  have hden_ne : flatPhiDen p.g 0 ≠ 0 := mul_ne_zero hNsq_ne hH_ne
  have hφ : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ flatPhi p q.1)
      (0, 0, 0) := by
    unfold flatPhi
    exact Real.continuous_arcsin.continuousAt.comp
      (((continuous_apply 1).comp continuous_fst).continuousAt.neg.div
        (continuousAt_flatNorm_zero p.g) hN_ne)
  have hθ : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ flatTheta p q.1)
      (0, 0, 0) := by
    unfold flatTheta
    exact Real.continuous_arctan.continuousAt.comp
      (((continuous_apply 0).comp continuous_fst).continuousAt.div
        (((continuous_apply 2).comp continuous_fst).continuousAt.add continuousAt_const)
        (by simpa using hg.ne'))
  have hH := continuousAt_flatHoriz_zero p.g
  have hHsq : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ flatHorizSq p.g q.1)
      (0, 0, 0) := by
    unfold flatHorizSq; fun_prop
  have hNsq : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ flatNormSq p.g q.1)
      (0, 0, 0) := by
    unfold flatNormSq; fun_prop
  have hφ' : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      flatPhiDot p q.1 q.2.1) (0, 0, 0) := by
    unfold flatPhiDot flatPhiNum flatPhiDen
    exact (by fun_prop : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        -q.2.1 1 * flatHorizSq p.g q.1 + q.1 1 * (q.1 0 * q.2.1 0 + (q.1 2 + p.g) * q.2.1 2))
        (0, 0, 0)).div (hNsq.mul hH) hden_ne
  have hθ' : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      flatThetaDot p q.1 q.2.1) (0, 0, 0) := by
    unfold flatThetaDot flatThetaNum
    exact (by fun_prop : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        q.2.1 0 * (q.1 2 + p.g) - q.1 0 * q.2.1 2) (0, 0, 0)).div hHsq hHsq_ne
  have hφ'' : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      flatPhiDDot p q.1 q.2.1 q.2.2) (0, 0, 0) := by
    unfold flatPhiDDot flatPhiNumDot flatPhiDenDot flatPhiNum flatPhiDen
    have hnumDot : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        -q.2.2 1 * flatHorizSq p.g q.1 -
            q.2.1 1 * (2 * (q.1 0 * q.2.1 0 + (q.1 2 + p.g) * q.2.1 2)) +
          q.2.1 1 * (q.1 0 * q.2.1 0 + (q.1 2 + p.g) * q.2.1 2) +
          q.1 1 * (q.2.1 0 ^ 2 + q.2.1 2 ^ 2 + q.1 0 * q.2.2 0 + (q.1 2 + p.g) * q.2.2 2))
        (0, 0, 0) := by
      unfold flatHorizSq; fun_prop
    have hphiN : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        -q.2.1 1 * flatHorizSq p.g q.1 + q.1 1 * (q.1 0 * q.2.1 0 + (q.1 2 + p.g) * q.2.1 2))
        (0, 0, 0) := by
      unfold flatHorizSq; fun_prop
    have hdotA : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        2 * (q.1 0 * q.2.1 0 + q.1 1 * q.2.1 1 + (q.1 2 + p.g) * q.2.1 2)) (0, 0, 0) := by
      fun_prop
    have hdotB : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        q.1 0 * q.2.1 0 + (q.1 2 + p.g) * q.2.1 2) (0, 0, 0) := by
      fun_prop
    have hdenDot : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        2 * (q.1 0 * q.2.1 0 + q.1 1 * q.2.1 1 + (q.1 2 + p.g) * q.2.1 2) * flatHoriz p.g q.1 +
          flatNormSq p.g q.1 * ((q.1 0 * q.2.1 0 + (q.1 2 + p.g) * q.2.1 2) / flatHoriz p.g q.1))
        (0, 0, 0) :=
      (hdotA.mul hH).add (hNsq.mul (hdotB.div hH hH_ne))
    have hden_sq : (flatNormSq p.g 0 * flatHoriz p.g 0) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
    exact ((hnumDot.mul (hNsq.mul hH)).sub (hphiN.mul hdenDot)).div ((hNsq.mul hH).pow 2) hden_sq
  have hθ'' : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      flatThetaDDot p q.1 q.2.1 q.2.2) (0, 0, 0) := by
    unfold flatThetaDDot flatThetaNumDot flatThetaNum flatHorizSq
    have hnum : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (q.2.2 0 * (q.1 2 + p.g) - q.1 0 * q.2.2 2) * (q.1 0 ^ 2 + (q.1 2 + p.g) ^ 2) -
          (q.2.1 0 * (q.1 2 + p.g) - q.1 0 * q.2.1 2) *
            (2 * (q.1 0 * q.2.1 0 + (q.1 2 + p.g) * q.2.1 2))) (0, 0, 0) := by
      fun_prop
    have hden_sq : flatHorizSq p.g 0 ^ 2 ≠ 0 := pow_ne_zero 2 hHsq_ne
    exact hnum.div (hHsq.pow 2) hden_sq
  have hcoord : ∀ f : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ,
      (∀ i : Fin 3, ContinuousAt (fun q ↦ f q i) (0, 0, 0)) →
      ContinuousAt f (0, 0, 0) := fun f hf ↦
    continuousAt_pi.mpr hf
  have hcosφ : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      Real.cos (flatPhi p q.1)) (0, 0, 0) := Real.continuous_cos.continuousAt.comp hφ
  have hsinφ : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      Real.sin (flatPhi p q.1)) (0, 0, 0) := Real.continuous_sin.continuousAt.comp hφ
  have hcosθ : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      Real.cos (flatTheta p q.1)) (0, 0, 0) := Real.continuous_cos.continuousAt.comp hθ
  have hsinθ : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      Real.sin (flatTheta p q.1)) (0, 0, 0) := Real.continuous_sin.continuousAt.comp hθ
  have hΓ : ∀ (c : Fin 3) (i : Fin 3),
      ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        eulerRateMatrix (flatPhi p q.1) (flatTheta p q.1) i c) (0, 0, 0) := fun c i ↦ by
    simp only [eulerRateMatrix_def]
    fin_cases c <;> fin_cases i <;>
      dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.empty_val',
        Matrix.vecCons] <;>
      first
      | exact continuousAt_const
      | exact hcosφ
      | exact hsinφ.neg
      | exact hsinθ.neg
      | exact hcosθ.mul hsinφ
      | exact hcosφ.mul hcosθ
  have hmulVec : ∀ (v : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ),
      (∀ c : Fin 3, ContinuousAt (fun q ↦ v q c) (0, 0, 0)) →
      ContinuousAt (fun q ↦ eulerRateMatrix (flatPhi p q.1) (flatTheta p q.1) *ᵥ v q)
        (0, 0, 0) := fun v hv ↦ hcoord _ fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact (((hΓ 0 i).mul (hv 0)).add ((hΓ 1 i).mul (hv 1))).add ((hΓ 2 i).mul (hv 2))
  have hcross : ∀ u v : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ,
      ContinuousAt u (0, 0, 0) → ContinuousAt v (0, 0, 0) →
      ContinuousAt (fun q ↦ u q ⨯₃ v q) (0, 0, 0) := fun u v hu hv ↦ hcoord _ fun i ↦ by
    have hu_i := fun k ↦ (continuousAt_pi.mp hu) k
    have hv_i := fun k ↦ (continuousAt_pi.mp hv) k
    fin_cases i <;> dsimp only [cross_apply] <;>
      exact ((hu_i _).mul (hv_i _)).sub ((hu_i _).mul (hv_i _))
  have hJmul : ∀ v : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ,
      ContinuousAt v (0, 0, 0) →
      ContinuousAt (fun q ↦ p.inertiaMatrix *ᵥ v q) (0, 0, 0) := fun v hv ↦ hcoord _ fun i ↦ by
    have hv_i := fun k ↦ (continuousAt_pi.mp hv) k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact ((continuousAt_const.mul (hv_i 0)).add (continuousAt_const.mul (hv_i 1))).add
      (continuousAt_const.mul (hv_i 2))
  have hω : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      flatOmega p q.1 q.2.1) (0, 0, 0) :=
    hmulVec (fun q ↦ ![flatPhiDot p q.1 q.2.1, flatThetaDot p q.1 q.2.1, 0]) fun c ↦ by
      fin_cases c <;> simp [hφ', hθ', continuousAt_const]
  have hα : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      eulerRateMatrix (flatPhi p q.1) (flatTheta p q.1) *ᵥ
        ![flatPhiDDot p q.1 q.2.1 q.2.2, flatThetaDDot p q.1 q.2.1 q.2.2, 0]) (0, 0, 0) :=
    hmulVec _ fun c ↦ by fin_cases c <;> simp [hφ'', hθ'', continuousAt_const]
  have hB : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      tildeB2 (flatPhi p q.1) (flatTheta p q.1)
        (flatPhiDot p q.1 q.2.1) (flatThetaDot p q.1 q.2.1) 0) (0, 0, 0) := by
    simp_rw [tildeB2_def]
    have hc0 := hcoord _ (hΓ 0)
    have hc1 := hcoord _ (hΓ 1)
    have hc2 := hcoord _ (hΓ 2)
    have h1 := (hθ'.mul (continuousAt_const (y := (0 : ℝ)))).smul (hcross _ _ hc2 hc1)
    have h2 := hcross _ _ (hφ'.smul (((continuousAt_const (y := (0 : ℝ))).smul hc2).add
      (hθ'.smul hc1))) hc0
    exact h1.add h2
  exact (hJmul _ (hα.add hB)).add (hcross _ _ hω (hJmul _ hω))

/-- Hover-neighborhood flatness guarantee: for any physical quadcopter `p` and tolerance `ε > 0`,
there exists `η > 0` (with `η ≤ p.g / 2`) such that whenever
`‖toLp 2 a‖, ‖toLp 2 j‖, ‖toLp 2 s‖ < η`,
vertical positivity `0 < a 2 + p.g` holds, `|flatThrust p a - p.m * p.g| < ε`, and
`∀ k, |flatTau p a j s k| < ε`. -/
theorem exists_flat_near_hover {p : RigidQuadcopter} (hp : p.IsPhysical) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ p.g / 2 ∧
      ∀ a j s : Fin 3 → ℝ,
        ‖WithLp.toLp 2 a‖ < η → ‖WithLp.toLp 2 j‖ < η → ‖WithLp.toLp 2 s‖ < η →
        0 < a 2 + p.g ∧ |flatThrust p a - p.m * p.g| < ε ∧
          ∀ k : Fin 3, |flatTau p a j s k| < ε := by
  have hct_p : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      flatThrust p q.1) (0, 0, 0) := continuousAt_flatThrust_zero p
  have hct_τ : ContinuousAt (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      flatTau p q.1 q.2.1 q.2.2) (0, 0, 0) := continuousAt_flatTau_zero p hp.g_pos
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hct_p ε hε
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hct_τ ε hε
  let η : ℝ := min (p.g / 2) (min δ₁ δ₂)
  have hη : 0 < η := lt_min (half_pos hp.g_pos) (lt_min hδ₁ hδ₂)
  refine ⟨η, hη, min_le_left _ _, fun a j s ha hj hs ↦ ?_⟩
  have ha_le : ∀ k : Fin 3, |a k| ≤ ‖WithLp.toLp 2 a‖ := fun k ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 a) k
  have hj_le : ∀ k : Fin 3, |j k| ≤ ‖WithLp.toLp 2 j‖ := fun k ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 j) k
  have hs_le : ∀ k : Fin 3, |s k| ≤ ‖WithLp.toLp 2 s‖ := fun k ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 s) k
  have hη_g : η ≤ p.g / 2 := min_le_left _ _
  have hη_δ₁ : η ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hη_δ₂ : η ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hvert : 0 < a 2 + p.g := by
    have h2 : |a 2| < p.g / 2 := (ha_le 2).trans_lt (ha.trans_le hη_g)
    linarith [(abs_lt.mp h2).1, hp.g_pos]
  have hdist : ∀ δ : ℝ, η ≤ δ → dist (a, j, s) ((0, 0, 0) :
      (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) < δ := fun δ hηδ ↦ by
    have hda : dist a 0 < η := by
      rw [dist_pi_lt_iff hη]; intro k; simpa using (ha_le k).trans_lt ha
    have hdj : dist j 0 < η := by
      rw [dist_pi_lt_iff hη]; intro k; simpa using (hj_le k).trans_lt hj
    have hds : dist s 0 < η := by
      rw [dist_pi_lt_iff hη]; intro k; simpa using (hs_le k).trans_lt hs
    exact (lt_of_le_of_lt (le_of_eq (Prod.dist_eq)) (max_lt hda (lt_of_le_of_lt
      (le_of_eq (Prod.dist_eq)) (max_lt hdj hds)))).trans_le hηδ
  have hp_lt : |flatThrust p a - p.m * p.g| < ε := by
    have hd := hball₁ (hdist δ₁ hη_δ₁)
    simpa [Real.dist_eq, flatThrust_zero hp] using hd
  have hτ_lt : ∀ k : Fin 3, |flatTau p a j s k| < ε := fun k ↦ by
    have hd := hball₂ (hdist δ₂ hη_δ₂)
    have hk := (dist_pi_lt_iff hε).mp hd k
    simpa [Real.dist_eq, flatTau_zero hp] using hk
  exact ⟨hvert, hp_lt, hτ_lt⟩

end HoverContinuity

section ThrustAndMixingBounds

/-- On any set `S : Set ℝ`, `(flatState14, flatControl4)` solves the extended quadcopter dynamics
within `S`. -/
theorem hasDerivWithinAt_flatState14 {p : RigidQuadcopter} (hp : p.IsPhysical)
    {r v a j s : ℝ → Fin 3 → ℝ} {S : Set ℝ} {t : ℝ}
    (hr : HasDerivAt r (v t) t) (hv : HasDerivAt v (a t) t)
    (ha : HasDerivAt a (j t) t) (hj : HasDerivAt j (s t) t)
    (hvert : 0 < a t 2 + p.g) :
    let x := fun τ ↦ flatState14 p (r τ) (v τ) (a τ) (j τ)
    let u := flatControl4 p (a t) (j t) (s t)
    HasDerivWithinAt x (extQuadDrift p (x t) + ∑ k : Fin 4, u k • extQuadControlCol p k (x t))
      S t :=
  (hasDerivAt_flatState14 hp hr hv ha hj hvert).hasDerivWithinAt

/-- Every unit thrust direction `eulerRotMatrix φ θ ψ *ᵥ ![0, 0, 1]` has Euclidean norm `1`. -/
theorem norm_eulerRotMatrix_mulVec_e3 (φ θ ψ : ℝ) :
    ‖WithLp.toLp 2 (eulerRotMatrix φ θ ψ *ᵥ ![0, 0, 1])‖ = 1 := by
  have hso : (eulerRotMatrix φ θ ψ)ᵀ * eulerRotMatrix φ θ ψ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp (eulerRotMatrix_mem_specialOrthogonalGroup φ θ ψ).1)
  have hsq : ∑ q : Fin 3, (eulerRotMatrix φ θ ψ *ᵥ ![0, 0, 1]) q ^ 2 = 1 := by
    let R := eulerRotMatrix φ θ ψ
    let e3 : Fin 3 → ℝ := ![0, 0, 1]
    have hdot : (R *ᵥ e3) ⬝ᵥ (R *ᵥ e3) = e3 ⬝ᵥ e3 := by
      calc (R *ᵥ e3) ⬝ᵥ (R *ᵥ e3) = ((R *ᵥ e3) ᵥ* R) ⬝ᵥ e3 := Matrix.dotProduct_mulVec _ _ _
        _ = (e3 ᵥ* (Rᵀ * R)) ⬝ᵥ e3 := by
          rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul]
        _ = (e3 ᵥ* (1 : Matrix (Fin 3) (Fin 3) ℝ)) ⬝ᵥ e3 := by rw [hso]
        _ = e3 ⬝ᵥ e3 := by rw [Matrix.vecMul_one]
    have he3 : e3 ⬝ᵥ e3 = 1 := by simp [e3, dotProduct, Fin.sum_univ_three]
    simpa only [dotProduct, ← sq] using hdot.trans he3
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, hsq, Real.sqrt_one]

/-- First row of `rotorMixingMatrix b l k *ᵥ v` equals `b * ∑ j, v j`. -/
theorem rotorMixing_row0_eq (b l k : ℝ) (v : Fin 4 → ℝ) :
    (rotorMixingMatrix b l k *ᵥ v) 0 = b * ∑ j : Fin 4, v j := by
  simp only [rotorMixingMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four]
  simp
  ring

/-- Along any 14D extended quadcopter solution satisfying rotor speed limits `0 ≤ ω j ≤ ωMax` and
thrust mixing `(rotorMixingMatrix p.b p.l p.k *ᵥ (fun j ↦ ω j ^ 2)) 0 = x t 12`, the translational
acceleration norm is bounded by `4 * p.b * ωMax ^ 2 / p.m + p.g`. -/
theorem norm_accel_add_grav_le_of_extQuad_rotor {p : RigidQuadcopter} (hp : p.IsPhysical)
    {x : ℝ → Fin 14 → ℝ} {u : Fin 4 → ℝ} {ω : Fin 4 → ℝ} {ωMax t : ℝ} {a : Fin 3 → ℝ}
    (hω : ∀ j : Fin 4, 0 ≤ ω j ∧ ω j ≤ ωMax)
    (hx : HasDerivAt x (extQuadDrift p (x t) + ∑ k : Fin 4, u k • extQuadControlCol p k (x t)) t)
    (ha : ∀ q : Fin 3, HasDerivAt (fun s ↦ x s ⟨3 + q.1, by omega⟩) (a q) t)
    (hmix : (rotorMixingMatrix p.b p.l p.k *ᵥ (fun j ↦ ω j ^ 2)) 0 = x t 12) :
    ‖WithLp.toLp 2 a‖ ≤ 4 * p.b * ωMax ^ 2 / p.m + p.g := by
  have hωMax_nn : 0 ≤ ωMax := (hω 0).1.trans (hω 0).2
  have hx_vel : ∀ q : Fin 3,
      a q = (x t 12 / p.m) * (eulerRotMatrix (x t 6) (x t 7) (x t 8) *ᵥ ![0, 0, 1]) q -
        (if q = 2 then p.g else 0) := fun q ↦ by
    have hcoord := hasDerivAt_coord_pi hx ⟨3 + q.1, by omega⟩
    have hrhs : (extQuadDrift p (x t) + ∑ k : Fin 4, u k • extQuadControlCol p k (x t))
          ⟨3 + q.1, by omega⟩ =
        (x t 12 / p.m) * (eulerRotMatrix (x t 6) (x t 7) (x t 8) *ᵥ ![0, 0, 1]) q -
          (if q = 2 then p.g else 0) := by
      have hctrl : (∑ k : Fin 4, u k • extQuadControlCol p k (x t)) ⟨3 + q.1, by omega⟩ = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
        rw [extQuadControlCol_vel p 0, extQuadControlCol_vel p 1,
          extQuadControlCol_vel p 2, extQuadControlCol_vel p 3]
        simp
      rw [Pi.add_apply, hctrl, add_zero, extQuadDrift_vel]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases q <;> rfl
    exact (ha q).unique (hrhs ▸ hcoord)
  have hsum_ω : ∑ j : Fin 4, ω j ^ 2 ≤ 4 * ωMax ^ 2 := by
    have hle : ∀ j : Fin 4, ω j ^ 2 ≤ ωMax ^ 2 := fun j ↦
      pow_le_pow_left₀ (hω j).1 (hω j).2 2
    calc ∑ j : Fin 4, ω j ^ 2 ≤ ∑ _j : Fin 4, ωMax ^ 2 := Finset.sum_le_sum fun j _ ↦ hle j
      _ = 4 * ωMax ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hx12_nn : 0 ≤ x t 12 := by
    rw [← hmix, rotorMixing_row0_eq]
    exact mul_nonneg hp.b_pos.le (Finset.sum_nonneg fun j _ ↦ sq_nonneg (ω j))
  have hx12_le : x t 12 ≤ 4 * p.b * ωMax ^ 2 := by
    rw [← hmix, rotorMixing_row0_eq]
    calc p.b * ∑ j : Fin 4, ω j ^ 2 ≤ p.b * (4 * ωMax ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_ω hp.b_pos.le
      _ = 4 * p.b * ωMax ^ 2 := by ring
  let ag : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (a + ![0, 0, p.g])
  have hag_eq : ag = (x t 12 / p.m) •
      WithLp.toLp 2 (eulerRotMatrix (x t 6) (x t 7) (x t 8) *ᵥ ![0, 0, 1]) := by
    ext q
    simp only [ag, Pi.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hx_vel q]
    fin_cases q <;> simp
  have hag_norm : ‖ag‖ ≤ 4 * p.b * ωMax ^ 2 / p.m := by
    rw [hag_eq, norm_smul, norm_eulerRotMatrix_mulVec_e3, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hx12_nn hp.m_pos.le)]
    exact div_le_div_of_nonneg_right hx12_le hp.m_pos.le
  have hg_norm : ‖WithLp.toLp 2 (![0, 0, p.g] : Fin 3 → ℝ)‖ = p.g := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.norm_eq_abs, sq_abs, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero]
    exact Real.sqrt_sq hp.g_pos.le
  have ha_eq : WithLp.toLp 2 a = ag - WithLp.toLp 2 (![0, 0, p.g] : Fin 3 → ℝ) := by
    ext q; simp [ag]
  rw [ha_eq]
  calc ‖ag - WithLp.toLp 2 (![0, 0, p.g] : Fin 3 → ℝ)‖
      ≤ ‖ag‖ + ‖WithLp.toLp 2 (![0, 0, p.g] : Fin 3 → ℝ)‖ := norm_sub_le _ _
    _ ≤ 4 * p.b * ωMax ^ 2 / p.m + p.g := add_le_add hag_norm hg_norm.le

end ThrustAndMixingBounds

attribute [nolint defsWithUnderscore] flatHorizSq flatNormSq flatHoriz flatNorm flatThrust flatPhi
  flatTheta flatNormDot flatNormDDot flatThrustDot flatThrustDDot flatPhiDot flatPhiDDot
  flatThetaDot flatThetaDDot flatOmega flatTau flatState14 flatControl4

end Papers.arxiv_2111_05821

end
