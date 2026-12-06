module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Majic, Walter R. C. Somerville, Eric
   C. Le Ru, "Mean path length inside non-scattering refractive objects", arXiv:2107.05308 (v1),
   https://arxiv.org/abs/2107.05308, DOI: https://doi.org/10.1103/PhysRevA.103.L031502. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05308.Foundations

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Zero-Scattering Mean Path Length in a Cube, Cuboid, and Infinite Square Rod

Exact geometric-optics derivations of the trapping probability $P_T$ and zero-scattering mean
path length $\langle L^0 \rangle$ for a 3D cube of side $a$, a 3D rectangular cuboid of edges
$a, b, c$, and an infinite 3D square rod of cross-section $a \times a$. All theorems are proved
under standard Lean axioms.

## Main declarations
- `cubeDirectionCosines`, `isTrappedCubeDir`: spherical direction cosines and total internal
  reflection (TIR) trapping condition across all three pairs of opposite cube faces.
- `no_trapped_cube_of_le_sqrt_three_halves`, `opposite_face_exit_of_sqrt_two_le`: absence of
  interior trapped directions for $1 \le s \le \sqrt{3/2}$ and guaranteed opposite-face exit
  for $s \ge \sqrt{2}$.
- `trappingProbCube`, `trappingProbCube_intermediate`: solid-angle trapping probability $P_T(s)$
  in the cube across all three refractive-index regimes, evaluated via the fundamental theorem
  of calculus.
- `cubeZeroScatteringMeanPath`: exact $\langle L_{\mathrm{cube}}^0(a, s) \rangle$ across
  $1 \le s \le \sqrt{3/2}$, $\sqrt{3/2} < s < \sqrt{2}$, and $s \ge \sqrt{2}$, with continuity
  at both regime boundaries and `cube_eq27_prefactor_counterexample`.
- `cuboidEffectiveSide`, `cuboidZeroScatteringMeanPath`: cuboid rescaling
  $a \mapsto 3abc / (ab + bc + ca)$.
- `isTrappedSquareRodDir`, `trappingProbSquareRod`, `squareRodZeroScatteringMeanPath`:
  transverse trapping condition and solid-angle trapping probability $P_T(s)$, and exact
  $\langle L_{\mathrm{square\,rod}}^0(a, s) \rangle$ across $1 \le s < \sqrt{2}$ and
  $s \ge \sqrt{2}$, with continuity at $s = \sqrt{2}$ and counterexamples for Eqs. (31)–(32).

## Source correspondence
- `arXiv:2107.05308v1` (Phys. Rev. A 103, L031502, 2021), Main text Eqs. (8)–(11) (lines
  239–264), Sec. S.V (`AppCubeSimple`, Eqs. (27)–(28)), and Sec. S.VII (`AppRod`, Eqs. (31)–(32)).

## Formalization Notes
- Sec. S.IV (`AppCube`, Eqs. (17)–(26)) writes an unevaluated 50-piece 4D integral decomposition
  and defers the derivation to the equivalent solid-angle trapping-probability method of Sec. S.V
  (`AppCubeSimple`, Eqs. (27)–(28)), which is formalized here.
- In Sec. S.V, Eq. (27) writes $P_T = \frac{2}{\pi} \int_{\cos^{-1}\cot\theta_c}^{\pi/4}
  \mathrm{d}\phi \int_{\theta_c}^{\sin^{-1}(\cos\theta_c/\cos\phi)} \sin\theta\,\mathrm{d}\theta$,
  missing a factor of $2$ because there are $16$ congruent half-octant regions on the unit
  sphere ($16 / (4\pi) = 4/\pi$). Eq. (28) uses the right $4/\pi$ normalization. See
  `cube_eq27_prefactor_counterexample`.
- In Sec. S.VII, Eqs. (31)–(32) omit a factor of $2$ in $\langle L_{\mathrm{square\,rod}}^0
  \rangle$ across both regimes $1 \le s < \sqrt{2}$ and $s \ge \sqrt{2}$. See
  `squareRod_eq31_counterexample` and `squareRod_eq32_counterexample`.
-/

namespace Papers.arxiv_2107_05308

open Real Set Filter MeasureTheory intervalIntegral

public section

/-! ### 1. Cube Direction Cosines and Regime Boundaries -/

/-- Unit direction vector $(\cos\theta, \sin\theta\cos\phi, \sin\theta\sin\phi)$ in spherical
coordinates relative to a cube face normal. -/
noncomputable def cubeDirectionCosines (θ φ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos θ, Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ)

theorem cubeDirectionCosines_def :
    cubeDirectionCosines =
      fun θ φ ↦ (Real.cos θ, Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ) := by
  ext θ φ <;> rfl

@[simp]
theorem cubeDirectionCosines_apply (θ φ : ℝ) :
    cubeDirectionCosines θ φ =
      (Real.cos θ, Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ) := by
  unfold cubeDirectionCosines; rfl

private lemma cubeDirectionCosines_norm_sq (θ φ : ℝ) :
    (Real.cos θ) ^ 2 + (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 = 1 := by
  calc
    (Real.cos θ) ^ 2 + (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2
      = (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by ring
    _ = 1 := by simp [Real.cos_sq_add_sin_sq]

/-- Condition that a ray direction $(\theta, \phi)$ ($0 \le \theta \le \pi$) undergoes total
internal reflection off all three pairs of opposite faces of a cube of relative refractive
index $s$. -/
def isTrappedCubeDir (s θ φ : ℝ) : Prop :=
  |Real.cos θ| ≤ Real.cos (criticalAngle s) ∧
  Real.sin θ * |Real.cos φ| ≤ Real.cos (criticalAngle s) ∧
  Real.sin θ * |Real.sin φ| ≤ Real.cos (criticalAngle s)

theorem isTrappedCubeDir_iff (s θ φ : ℝ) :
    isTrappedCubeDir s θ φ ↔
      |Real.cos θ| ≤ Real.cos (criticalAngle s) ∧
      Real.sin θ * |Real.cos φ| ≤ Real.cos (criticalAngle s) ∧
      Real.sin θ * |Real.sin φ| ≤ Real.cos (criticalAngle s) := by
  unfold isTrappedCubeDir; rfl

theorem isTrappedCubeDir_def :
    isTrappedCubeDir = fun s θ φ ↦
      |Real.cos θ| ≤ Real.cos (criticalAngle s) ∧
      Real.sin θ * |Real.cos φ| ≤ Real.cos (criticalAngle s) ∧
      Real.sin θ * |Real.sin φ| ≤ Real.cos (criticalAngle s) := by
  ext s θ φ; exact isTrappedCubeDir_iff s θ φ

private lemma sq_le_of_mul_abs_le {x y c : ℝ} (hx : 0 ≤ x) (h : x * |y| ≤ c) :
    (x * y) ^ 2 ≤ c ^ 2 := by
  have ha : 0 ≤ x * |y| := mul_nonneg hx (abs_nonneg y)
  have hle : (x * |y|) ^ 2 ≤ c ^ 2 := by nlinarith
  rwa [mul_pow, sq_abs, ← mul_pow] at hle

private lemma sq_lt_of_mul_abs_lt {x y c : ℝ} (hx : 0 ≤ x) (h : x * |y| < c) :
    (x * y) ^ 2 < c ^ 2 := by
  have ha : 0 ≤ x * |y| := mul_nonneg hx (abs_nonneg y)
  have hlt : (x * |y|) ^ 2 < c ^ 2 := by nlinarith
  rwa [mul_pow, sq_abs, ← mul_pow] at hlt

/-- For $1 \le s \le \sqrt{3/2}$, no direction $(\theta, \phi)$ ($0 \le \theta \le \pi$) lies in
the interior of the trapped region (strict TIR simultaneously on all three face pairs). -/
theorem no_trapped_cube_of_le_sqrt_three_halves {s θ φ : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ Real.sqrt (3 / 2)) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    ¬ (|Real.cos θ| < Real.cos (criticalAngle s) ∧
       Real.sin θ * |Real.cos φ| < Real.cos (criticalAngle s) ∧
       Real.sin θ * |Real.sin φ| < Real.cos (criticalAngle s)) := by
  rintro ⟨h1, h2, h3⟩
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have h1sq : (Real.cos θ) ^ 2 < (Real.cos (criticalAngle s)) ^ 2 := by
    have hlt : |Real.cos θ| ^ 2 < (Real.cos (criticalAngle s)) ^ 2 := by
      nlinarith [abs_nonneg (Real.cos θ)]
    rwa [sq_abs] at hlt
  have h2sq := sq_lt_of_mul_abs_lt hsin h2
  have h3sq := sq_lt_of_mul_abs_lt hsin h3
  have hsum : 1 < 3 * (Real.cos (criticalAngle s)) ^ 2 := by
    linarith [cubeDirectionCosines_norm_sq θ φ]
  have hs_sq_le : s ^ 2 ≤ 3 / 2 := by
    have hsq : s ^ 2 ≤ (Real.sqrt (3 / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hs2 2
    rwa [Real.sq_sqrt (by norm_num)] at hsq
  have hnonneg : 0 ≤ 1 - 1 / s ^ 2 := by
    have : 1 / s ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hs1)
    linarith
  rw [cos_criticalAngle hs1, Real.sq_sqrt hnonneg] at hsum
  have hinv : 2 / 3 ≤ 1 / s ^ 2 := (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
  linarith

/-- For $1 \le s < \sqrt{3/2}$, no trapped direction exists even on the boundary. -/
theorem no_trapped_cube_of_lt_sqrt_three_halves {s θ φ : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s < Real.sqrt (3 / 2)) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    ¬ isTrappedCubeDir s θ φ := by
  rintro ⟨h1, h2, h3⟩
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have h1sq : (Real.cos θ) ^ 2 ≤ (Real.cos (criticalAngle s)) ^ 2 := by
    have hle : |Real.cos θ| ^ 2 ≤ (Real.cos (criticalAngle s)) ^ 2 := by
      nlinarith [abs_nonneg (Real.cos θ)]
    rwa [sq_abs] at hle
  have h2sq := sq_le_of_mul_abs_le hsin h2
  have h3sq := sq_le_of_mul_abs_le hsin h3
  have hsum : 1 ≤ 3 * (Real.cos (criticalAngle s)) ^ 2 := by
    linarith [cubeDirectionCosines_norm_sq θ φ]
  have hs_sq_lt : s ^ 2 < 3 / 2 := by
    have hlt : s ^ 2 < (Real.sqrt (3 / 2)) ^ 2 :=
      pow_lt_pow_left₀ hs2 (by positivity) (by norm_num)
    rwa [Real.sq_sqrt (by norm_num)] at hlt
  have hnonneg : 0 ≤ 1 - 1 / s ^ 2 := by
    have : 1 / s ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hs1)
    linarith
  rw [cos_criticalAngle hs1, Real.sq_sqrt hnonneg] at hsum
  have hinv : 2 / 3 < 1 / s ^ 2 := (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
  linarith

/-- For $s \ge \sqrt{2}$, every ray entering a cube face at internal polar angle
$0 \le \theta_2 < \theta_c(s)$ undergoes total internal reflection off all four lateral faces
and therefore exits out the opposite face with path length $a / \cos\theta_2$. -/
theorem opposite_face_exit_of_sqrt_two_le {s θ₂ φ : ℝ}
    (hs : Real.sqrt 2 ≤ s) (hθ0 : 0 ≤ θ₂) (hθlt : θ₂ < criticalAngle s) :
    Real.sin θ₂ * |Real.cos φ| < Real.cos (criticalAngle s) ∧
    Real.sin θ₂ * |Real.sin φ| < Real.cos (criticalAngle s) := by
  have h1_sqrt2 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs1 : 1 ≤ s := h1_sqrt2.trans hs
  have hθc0 : 0 ≤ criticalAngle s := criticalAngle_nonneg hs1
  have hθc_le : criticalAngle s ≤ Real.pi / 4 := criticalAngle_le_pi_div_four hs
  have hpi4_le : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hsin_lt : Real.sin θ₂ < Real.sin (criticalAngle s) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (hθc_le.trans hpi4_le) hθlt
  have hsin_le_cos : Real.sin (criticalAngle s) ≤ Real.cos (criticalAngle s) := by
    calc
      Real.sin (criticalAngle s) ≤ Real.sin (Real.pi / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθc0, Real.pi_pos]) hpi4_le hθc_le
      _ = Real.cos (Real.pi / 4) := by rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
      _ ≤ Real.cos (criticalAngle s) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθc0 (by linarith [Real.pi_pos]) hθc_le
  have hsin0 : 0 ≤ Real.sin θ₂ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [hθlt, hθc_le, Real.pi_pos])
  have hbound : Real.sin θ₂ < Real.cos (criticalAngle s) := hsin_lt.trans_le hsin_le_cos
  exact ⟨(mul_le_of_le_one_right hsin0 (Real.abs_cos_le_one φ)).trans_lt hbound,
    (mul_le_of_le_one_right hsin0 (Real.abs_sin_le_one φ)).trans_lt hbound⟩

/-! ### 2. FTC Evaluation of the Cube Solid-Angle Trapping Integral -/

private lemma integral_sin_eq_sub (a b : ℝ) :
    (∫ x in a..b, Real.sin x) = Real.cos a - Real.cos b := by
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun t ↦ -Real.cos t) (Real.sin x) x := fun x _ ↦ by
    convert (Real.hasDerivAt_cos x).neg using 1; ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

private noncomputable def cubeAntideriv (r u : ℝ) : ℝ :=
  Real.arcsin (u / r) -
    Real.sqrt (1 - r ^ 2) * Real.arctan (Real.sqrt (1 - r ^ 2) * u / Real.sqrt (r ^ 2 - u ^ 2))

private lemma hasDerivAt_cubeAntideriv {r u : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hu_lt : |u| < r) :
    HasDerivAt (cubeAntideriv r) (Real.sqrt (r ^ 2 - u ^ 2) / (1 - u ^ 2)) u := by
  have hu_bounds : -r < u ∧ u < r := abs_lt.mp hu_lt
  have hu_sq_lt : u ^ 2 < r ^ 2 := by
    have : |u| ^ 2 < r ^ 2 := by nlinarith [abs_nonneg u]
    rwa [sq_abs] at this
  have hru_pos : 0 < r ^ 2 - u ^ 2 := sub_pos.mpr hu_sq_lt
  have hsqrt_ne : Real.sqrt (r ^ 2 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hru_pos).ne'
  have h1u_ne : 1 - u ^ 2 ≠ 0 := by nlinarith
  set c := Real.sqrt (1 - r ^ 2)
  have hc_sq : c ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hur_lt1 : u / r < 1 := (div_lt_one hr0).mpr hu_bounds.2
  have hur_gt1 : -1 < u / r := by rw [lt_div_iff₀ hr0]; linarith
  have h_arcsin :
      HasDerivAt (fun t ↦ Real.arcsin (t / r)) (1 / Real.sqrt (r ^ 2 - u ^ 2)) u := by
    have h1a : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (u / r) ^ 2)) (u / r) :=
      Real.hasDerivAt_arcsin hur_gt1.ne' hur_lt1.ne
    have h1b : HasDerivAt (fun t ↦ t / r) (1 / r) u := (hasDerivAt_id u).div_const r
    convert HasDerivAt.comp u h1a h1b using 1
    · rfl
    · have hsub : 1 - (u / r) ^ 2 = (r ^ 2 - u ^ 2) / r ^ 2 := by field_simp
      rw [hsub, Real.sqrt_div hru_pos.le, Real.sqrt_sq hr0.le]
      field_simp [hr0.ne', hsqrt_ne]
  have h_sqrt :
      HasDerivAt (fun t ↦ Real.sqrt (r ^ 2 - t ^ 2))
        (-(2 * u) / (2 * Real.sqrt (r ^ 2 - u ^ 2))) u := by
    have hsub : HasDerivAt (fun t ↦ r ^ 2 - t ^ 2) (0 - (2 : ℕ) * u ^ (2 - 1)) u :=
      (hasDerivAt_const u (r ^ 2)).sub (hasDerivAt_pow 2 u)
    have h1 : HasDerivAt (fun t ↦ Real.sqrt (r ^ 2 - t ^ 2))
        ((1 / (2 * Real.sqrt (r ^ 2 - u ^ 2))) * (0 - (2 : ℕ) * u ^ (2 - 1))) u :=
      (Real.hasDerivAt_sqrt hru_pos.ne').comp u hsub
    convert h1 using 1
    push_cast; ring
  have h_quot :
      HasDerivAt (fun t ↦ c * t / Real.sqrt (r ^ 2 - t ^ 2))
        (c * r ^ 2 / ((r ^ 2 - u ^ 2) * Real.sqrt (r ^ 2 - u ^ 2))) u := by
    have hnum : HasDerivAt (fun t ↦ c * t) (c * 1) u := (hasDerivAt_id u).const_mul c
    have h1 : HasDerivAt (fun t ↦ c * t / Real.sqrt (r ^ 2 - t ^ 2))
        ((c * 1 * Real.sqrt (r ^ 2 - u ^ 2) -
            c * u * (-(2 * u) / (2 * Real.sqrt (r ^ 2 - u ^ 2)))) /
          (Real.sqrt (r ^ 2 - u ^ 2)) ^ 2) u := hnum.div h_sqrt hsqrt_ne
    convert h1 using 1
    have hsq : (Real.sqrt (r ^ 2 - u ^ 2)) ^ 2 = r ^ 2 - u ^ 2 := Real.sq_sqrt hru_pos.le
    rw [hsq]; field_simp [hru_pos.ne', hsqrt_ne]; rw [hsq]; ring
  have h_atan :
      HasDerivAt (fun t ↦ c * Real.arctan (c * t / Real.sqrt (r ^ 2 - t ^ 2)))
        ((1 - r ^ 2) / ((1 - u ^ 2) * Real.sqrt (r ^ 2 - u ^ 2))) u := by
    have h1 : HasDerivAt (fun t ↦ c * Real.arctan (c * t / Real.sqrt (r ^ 2 - t ^ 2)))
        (c * (1 / (1 + (c * u / Real.sqrt (r ^ 2 - u ^ 2)) ^ 2) *
          (c * r ^ 2 / ((r ^ 2 - u ^ 2) * Real.sqrt (r ^ 2 - u ^ 2))))) u :=
      ((Real.hasDerivAt_arctan _).comp u h_quot).const_mul c
    convert h1 using 1
    have hden : 1 + (c * u / Real.sqrt (r ^ 2 - u ^ 2)) ^ 2 =
        r ^ 2 * (1 - u ^ 2) / (r ^ 2 - u ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hru_pos.le, hc_sq]; field_simp [hru_pos.ne']; ring
    rw [hden]; field_simp [hr0.ne', h1u_ne, hru_pos.ne', hsqrt_ne]; linarith [hc_sq]
  have h_diff : HasDerivAt (cubeAntideriv r)
      (1 / Real.sqrt (r ^ 2 - u ^ 2) -
        (1 - r ^ 2) / ((1 - u ^ 2) * Real.sqrt (r ^ 2 - u ^ 2))) u := h_arcsin.sub h_atan
  convert h_diff using 1
  have hsq : (Real.sqrt (r ^ 2 - u ^ 2)) ^ 2 = r ^ 2 - u ^ 2 := Real.sq_sqrt hru_pos.le
  field_simp [h1u_ne, hsqrt_ne]; rw [hsq]; ring

private lemma arcsin_half_angle_of_sin_sq {α x : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ Real.pi / 2) (hsin_sq : (Real.sin α) ^ 2 = x) :
    α = Real.pi / 4 + (1 / 2) * Real.arcsin (2 * x - 1) := by
  have h2α : 2 * α = Real.arccos (1 - 2 * x) := by
    have hcos : Real.cos (2 * α) = 1 - 2 * x := by
      rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq α, hsin_sq]
    rw [← hcos, Real.arccos_cos (by linarith) (by linarith)]
  rw [Real.arccos_eq_pi_div_two_sub_arcsin] at h2α
  have hneg : Real.arcsin (1 - 2 * x) = -Real.arcsin (2 * x - 1) := by
    have : 1 - 2 * x = -(2 * x - 1) := by ring
    rw [this, Real.arcsin_neg]
  linarith

private lemma inner_cube_integral {s φ : ℝ}
    (hs1 : 1 ≤ s) (hφ_pos : 0 < Real.cos φ)
    (hle : Real.cos (criticalAngle s) / Real.cos φ ≤ 1) :
    (∫ θ in (criticalAngle s)..(Real.arcsin (Real.cos (criticalAngle s) / Real.cos φ)),
      Real.sin θ) =
      Real.cos (criticalAngle s) -
        Real.sqrt ((Real.cos φ) ^ 2 - (Real.cos (criticalAngle s)) ^ 2) / Real.cos φ := by
  rw [integral_sin_eq_sub, Real.cos_arcsin]
  set c := Real.cos (criticalAngle s)
  have hc0 : 0 ≤ c := by dsimp only [c]; rw [cos_criticalAngle hs1]; exact Real.sqrt_nonneg _
  have hc_le : c ≤ Real.cos φ := (div_le_one hφ_pos).mp hle
  have hsub : 1 - (c / Real.cos φ) ^ 2 = ((Real.cos φ) ^ 2 - c ^ 2) / (Real.cos φ) ^ 2 := by
    field_simp [hφ_pos.ne']
  rw [hsub, Real.sqrt_div (by nlinarith), Real.sqrt_sq hφ_pos.le]

private lemma outer_trig_to_alg {c r φ₀ : ℝ}
    (hr0 : 0 < r) (hc_sq : c ^ 2 + r ^ 2 = 1)
    (hφ₀0 : 0 ≤ φ₀) (hφ₀_le : φ₀ ≤ Real.pi / 4) (hφ₀_cos : Real.cos φ₀ = c / r) :
    (∫ φ in φ₀..(Real.pi / 4), Real.sqrt ((Real.cos φ) ^ 2 - c ^ 2) / Real.cos φ) =
      ∫ u in (Real.sqrt (r ^ 2 - c ^ 2) / r)..(1 / Real.sqrt 2),
        Real.sqrt (r ^ 2 - u ^ 2) / (1 - u ^ 2) := by
  let g : ℝ → ℝ := fun u ↦ Real.sqrt (r ^ 2 - u ^ 2) / (1 - u ^ 2)
  have hsin_deriv : ∀ x ∈ Ioo (min φ₀ (Real.pi / 4)) (max φ₀ (Real.pi / 4)),
      HasDerivWithinAt Real.sin (Real.cos x) (Ioi x) x := fun x _ ↦
    (Real.hasDerivAt_sin x).hasDerivWithinAt
  have hcont_g : ContinuousOn g (Real.sin '' uIcc φ₀ (Real.pi / 4)) := by
    rintro _ ⟨φ, hφ, rfl⟩
    rw [uIcc_of_le hφ₀_le] at hφ
    have hsin0 : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (hφ₀0.trans hφ.1) (by linarith [hφ.2, Real.pi_pos])
    have hsin_le : Real.sin φ ≤ 1 / Real.sqrt 2 := by
      calc
        Real.sin φ ≤ Real.sin (Real.pi / 4) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hφ₀0, hφ.1, Real.pi_pos])
            (by linarith [Real.pi_pos]) hφ.2
        _ = 1 / Real.sqrt 2 := by rw [Real.sin_pi_div_four, Real.sqrt_div_self, one_div]
    have hden_ne : 1 - (Real.sin φ) ^ 2 ≠ 0 := by
      have h1 : (Real.sin φ) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hsin0 hsin_le 2
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
      linarith
    exact (Continuous.continuousAt (by fun_prop)).continuousWithinAt.div
      (Continuous.continuousAt (by fun_prop)).continuousWithinAt hden_ne
  have hchg := integral_comp_mul_deriv'' Real.continuous_sin.continuousOn hsin_deriv
    Real.continuous_cos.continuousOn hcont_g
  have heq_on : EqOn (fun φ ↦ Real.sqrt ((Real.cos φ) ^ 2 - c ^ 2) / Real.cos φ)
      (fun φ ↦ (g ∘ Real.sin) φ * Real.cos φ) (uIcc φ₀ (Real.pi / 4)) := by
    intro φ hφ
    rw [uIcc_of_le hφ₀_le] at hφ
    have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hφ₀0, hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
    have hdiff : (Real.cos φ) ^ 2 - c ^ 2 = r ^ 2 - (Real.sin φ) ^ 2 := by
      linarith [Real.cos_sq' φ]
    simp only [Function.comp_apply, g, hdiff, ← Real.cos_sq' φ]
    field_simp [hcos_pos.ne']
  rw [integral_congr heq_on, hchg]
  have hsin_pi4 : Real.sin (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.sin_pi_div_four, Real.sqrt_div_self, one_div]
  have hsin_φ₀ : Real.sin φ₀ = Real.sqrt (r ^ 2 - c ^ 2) / r := by
    have hsin0 : 0 ≤ Real.sin φ₀ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ₀0 (by linarith [hφ₀_le, Real.pi_pos])
    have hsq : (Real.sin φ₀) ^ 2 = (r ^ 2 - c ^ 2) / r ^ 2 := by
      rw [Real.sin_sq φ₀, hφ₀_cos]; field_simp [hr0.ne']
    have hdiff : 0 ≤ r ^ 2 - c ^ 2 := by
      have hle1 : (c / r) ^ 2 ≤ 1 := by rw [← hφ₀_cos]; exact Real.cos_sq_le_one φ₀
      rw [div_pow] at hle1
      linarith [(div_le_one (by positivity)).mp hle1]
    calc
      Real.sin φ₀ = Real.sqrt ((Real.sin φ₀) ^ 2) := (Real.sqrt_sq hsin0).symm
      _ = Real.sqrt ((r ^ 2 - c ^ 2) / r ^ 2) := by rw [hsq]
      _ = Real.sqrt (r ^ 2 - c ^ 2) / r := by rw [Real.sqrt_div hdiff, Real.sqrt_sq hr0.le]
  rw [hsin_pi4, hsin_φ₀]

private lemma trig_to_alg_from_zero {c r φ₁ : ℝ}
    (hc_sq : c ^ 2 + r ^ 2 = 1) (hφ₁0 : 0 ≤ φ₁) (hφ₁_le : φ₁ ≤ Real.pi / 4) :
    (∫ φ in (0 : ℝ)..φ₁, Real.sqrt ((Real.cos φ) ^ 2 - c ^ 2) / Real.cos φ) =
      ∫ u in (0 : ℝ)..(Real.sin φ₁), Real.sqrt (r ^ 2 - u ^ 2) / (1 - u ^ 2) := by
  let g : ℝ → ℝ := fun u ↦ Real.sqrt (r ^ 2 - u ^ 2) / (1 - u ^ 2)
  have hsin_deriv : ∀ x ∈ Ioo (min (0 : ℝ) φ₁) (max (0 : ℝ) φ₁),
      HasDerivWithinAt Real.sin (Real.cos x) (Ioi x) x := fun x _ ↦
    (Real.hasDerivAt_sin x).hasDerivWithinAt
  have hcont_g : ContinuousOn g (Real.sin '' uIcc 0 φ₁) := by
    rintro _ ⟨φ, hφ, rfl⟩
    rw [uIcc_of_le hφ₁0] at hφ
    have hsin0 : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, hφ₁_le, Real.pi_pos])
    have hsin_le : Real.sin φ ≤ 1 / Real.sqrt 2 := by
      calc Real.sin φ ≤ Real.sin (Real.pi / 4) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hφ.1, Real.pi_pos])
              (by linarith [Real.pi_pos]) (hφ.2.trans hφ₁_le)
        _ = 1 / Real.sqrt 2 := by rw [Real.sin_pi_div_four, Real.sqrt_div_self, one_div]
    have hden_ne : 1 - (Real.sin φ) ^ 2 ≠ 0 := by
      have h1 : (Real.sin φ) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hsin0 hsin_le 2
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
      linarith
    exact (Continuous.continuousAt (by fun_prop)).continuousWithinAt.div
      (Continuous.continuousAt (by fun_prop)).continuousWithinAt hden_ne
  have hchg := integral_comp_mul_deriv'' Real.continuous_sin.continuousOn hsin_deriv
    Real.continuous_cos.continuousOn hcont_g
  have heq_on : EqOn (fun φ ↦ Real.sqrt ((Real.cos φ) ^ 2 - c ^ 2) / Real.cos φ)
      (fun φ ↦ (g ∘ Real.sin) φ * Real.cos φ) (uIcc 0 φ₁) := by
    intro φ hφ
    rw [uIcc_of_le hφ₁0] at hφ
    have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, hφ₁_le, Real.pi_pos]⟩
    have hdiff : (Real.cos φ) ^ 2 - c ^ 2 = r ^ 2 - (Real.sin φ) ^ 2 := by
      linarith [Real.cos_sq' φ]
    simp only [Function.comp_apply, g, hdiff, ← Real.cos_sq' φ]
    field_simp [hcos_pos.ne']
  rw [integral_congr heq_on, hchg, Real.sin_zero]

private lemma s_bounds_of_intermediate {s : ℝ}
    (hs_lo : Real.sqrt (3 / 2) < s) (hs_hi : s < Real.sqrt 2) :
    0 < s ∧ 1 ≤ s ∧ 3 / 2 < s ^ 2 ∧ s ^ 2 < 2 := by
  have hs_pos : 0 < s := (Real.sqrt_pos.mpr (by norm_num)).trans hs_lo
  have hs_sq_lo : 3 / 2 < s ^ 2 := by
    have h := pow_lt_pow_left₀ hs_lo (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num)] at h
  have hs_sq_hi : s ^ 2 < 2 := by
    have h := pow_lt_pow_left₀ hs_hi hs_pos.le (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num)] at h
  exact ⟨hs_pos, by nlinarith, hs_sq_lo, hs_sq_hi⟩

private lemma eval_cubeAntideriv_u₁ {s : ℝ} (hs1 : 1 < s) (hs2 : s < Real.sqrt 2) :
    cubeAntideriv (1 / s) (1 / Real.sqrt 2) =
      (Real.pi / 4 + (1 / 2) * Real.arcsin (s ^ 2 - 1)) -
        Real.sqrt (1 - 1 / s ^ 2) * (Real.pi / 4 + (1 / 2) * Real.arcsin (2 * s ^ 2 - 3)) := by
  have hs_pos : 0 < s := by positivity
  have hs_sq_lo : 1 < s ^ 2 := by nlinarith
  have hs_sq_hi : s ^ 2 < 2 := by
    have h := pow_lt_pow_left₀ hs2 hs_pos.le (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num)] at h
  have h1 : Real.arcsin ((1 / Real.sqrt 2) / (1 / s)) =
      Real.pi / 4 + (1 / 2) * Real.arcsin (s ^ 2 - 1) := by
    have harg : (1 / Real.sqrt 2) / (1 / s) = s / Real.sqrt 2 := by field_simp [hs_pos.ne']
    rw [harg]
    have hle1 : s / Real.sqrt 2 ≤ 1 := (div_le_one (by positivity)).mpr hs2.le
    have hsin_sq : (Real.sin (Real.arcsin (s / Real.sqrt 2))) ^ 2 = s ^ 2 / 2 := by
      rw [Real.sin_arcsin (by linarith [div_nonneg hs_pos.le (Real.sqrt_nonneg 2)]) hle1,
        div_pow, Real.sq_sqrt (by norm_num)]
    have h := arcsin_half_angle_of_sin_sq (Real.arcsin_nonneg.mpr (by positivity))
      (Real.arcsin_le_pi_div_two _) hsin_sq
    have hlin : 2 * (s ^ 2 / 2) - 1 = s ^ 2 - 1 := by ring
    rwa [hlin] at h
  have h2 : Real.arctan (Real.sqrt (1 - (1 / s) ^ 2) * (1 / Real.sqrt 2) /
      Real.sqrt ((1 / s) ^ 2 - (1 / Real.sqrt 2) ^ 2)) =
      Real.pi / 4 + (1 / 2) * Real.arcsin (2 * s ^ 2 - 3) := by
    have hnum_sub : 1 - (1 / s) ^ 2 = (s ^ 2 - 1) / s ^ 2 := by field_simp [hs_pos.ne']
    have hhalf_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hden_sub : (1 / s) ^ 2 - (1 / Real.sqrt 2) ^ 2 = (2 - s ^ 2) / (2 * s ^ 2) := by
      rw [hhalf_sq, one_div_pow]; field_simp [hs_pos.ne']
    have harg : Real.sqrt (1 - (1 / s) ^ 2) * (1 / Real.sqrt 2) /
        Real.sqrt ((1 / s) ^ 2 - (1 / Real.sqrt 2) ^ 2) =
        Real.sqrt (s ^ 2 - 1) / Real.sqrt (2 - s ^ 2) := by
      rw [hnum_sub, hden_sub, Real.sqrt_div (by linarith), Real.sqrt_div (by linarith),
        Real.sqrt_sq hs_pos.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq hs_pos.le]
      have hden_ne : Real.sqrt (2 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp [hs_pos.ne', (by positivity : Real.sqrt 2 ≠ 0), hden_ne]
    rw [harg]
    set w := Real.sqrt (s ^ 2 - 1) / Real.sqrt (2 - s ^ 2)
    have hw_sq : w ^ 2 = (s ^ 2 - 1) / (2 - s ^ 2) := by
      dsimp only [w]; rw [div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have hsin_sq : (Real.sin (Real.arctan w)) ^ 2 = s ^ 2 - 1 := by
      have hden_pos : 0 < 1 + w ^ 2 := by linarith [sq_nonneg w]
      rw [Real.sin_arctan, div_pow, Real.sq_sqrt hden_pos.le, hw_sq]
      field_simp [(by linarith : 2 - s ^ 2 ≠ 0)]; ring
    have h := arcsin_half_angle_of_sin_sq (Real.arctan_nonneg.mpr (by positivity))
      (Real.arctan_lt_pi_div_two w).le hsin_sq
    have hlin : 2 * (s ^ 2 - 1) - 1 = 2 * s ^ 2 - 3 := by ring
    rwa [hlin] at h
  dsimp only [cubeAntideriv]
  rw [h1, h2, one_div_pow]

private lemma eval_cubeAntideriv_u₀ {s : ℝ}
    (hs_lo : Real.sqrt (3 / 2) < s) (hs_hi : s < Real.sqrt 2) :
    let r := 1 / s
    let c := Real.sqrt (1 - 1 / s ^ 2)
    let φ₀ := Real.arccos ((Real.tan (criticalAngle s))⁻¹)
    c * (Real.pi / 4 - φ₀) + cubeAntideriv r (Real.sqrt (r ^ 2 - c ^ 2) / r) =
      Real.pi / 2 - Real.arcsin (s ^ 2 - 1) -
        c * (Real.pi / 4 - Real.arcsin (2 * s ^ 2 - 3)) := by
  intro r c φ₀
  obtain ⟨hs_pos, hs1, hs_sq_lo, hs_sq_hi⟩ := s_bounds_of_intermediate hs_lo hs_hi
  have h1s_nonneg : 0 ≤ 1 - 1 / s ^ 2 := by
    have : 1 / s ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hu₀_eq : Real.sqrt (r ^ 2 - c ^ 2) / r = Real.sqrt (2 - s ^ 2) := by
    have hrc : r ^ 2 - c ^ 2 = (2 - s ^ 2) / s ^ 2 := by
      dsimp only [r, c]; rw [Real.sq_sqrt h1s_nonneg]; field_simp [hs_pos.ne']; ring
    rw [hrc, Real.sqrt_div (by linarith), Real.sqrt_sq hs_pos.le]
    dsimp only [r]; field_simp [hs_pos.ne']
  have hφ₀_eq : φ₀ = Real.arccos (Real.sqrt (s ^ 2 - 1)) := by
    dsimp only [φ₀]; rw [cot_criticalAngle hs1]
  have hφ₀_nonneg : 0 ≤ φ₀ := Real.arccos_nonneg _
  have hφ₀_lt : φ₀ < Real.pi / 2 := by
    rw [hφ₀_eq, Real.arccos_eq_pi_div_two_sub_arcsin]
    have hpos : 0 < Real.arcsin (Real.sqrt (s ^ 2 - 1)) :=
      Real.arcsin_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    linarith
  have hφ₀_cos : Real.cos φ₀ = Real.sqrt (s ^ 2 - 1) := by
    rw [hφ₀_eq]
    refine Real.cos_arccos (by linarith [Real.sqrt_nonneg (s ^ 2 - 1)]) ?_
    calc Real.sqrt (s ^ 2 - 1) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hsin_φ₀ : Real.sin φ₀ = Real.sqrt (2 - s ^ 2) := by
    have hsin0 : 0 ≤ Real.sin φ₀ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ₀_nonneg (by linarith [hφ₀_lt, Real.pi_pos])
    have hsq : (Real.sin φ₀) ^ 2 = 2 - s ^ 2 := by
      rw [Real.sin_sq φ₀, hφ₀_cos, Real.sq_sqrt (by linarith)]; ring
    rw [← Real.sqrt_sq hsin0, hsq]
  have hφ₀_val : φ₀ = Real.pi / 4 - (1 / 2) * Real.arcsin (2 * s ^ 2 - 3) := by
    have hsin_sq : (Real.sin φ₀) ^ 2 = 2 - s ^ 2 := by rw [hsin_φ₀, Real.sq_sqrt (by linarith)]
    have hhalf := arcsin_half_angle_of_sin_sq hφ₀_nonneg hφ₀_lt.le hsin_sq
    have hneg : Real.arcsin (2 * (2 - s ^ 2) - 1) = -Real.arcsin (2 * s ^ 2 - 3) := by
      have : 2 * (2 - s ^ 2) - 1 = -(2 * s ^ 2 - 3) := by ring
      rw [this, Real.arcsin_neg]
    linarith
  have h1 : Real.arcsin ((Real.sqrt (r ^ 2 - c ^ 2) / r) / r) =
      Real.pi / 2 - Real.arcsin (s ^ 2 - 1) := by
    rw [hu₀_eq]
    have harg : Real.sqrt (2 - s ^ 2) / r = s * Real.sqrt (2 - s ^ 2) := by
      dsimp only [r]; field_simp [hs_pos.ne']
    rw [harg, Real.arcsin_eq_pi_div_two_sub_arccos]
    congr 1
    have hcos : Real.cos (Real.arcsin (s ^ 2 - 1)) = s * Real.sqrt (2 - s ^ 2) := by
      rw [Real.cos_arcsin]
      have hsub : 1 - (s ^ 2 - 1) ^ 2 = s ^ 2 * (2 - s ^ 2) := by ring
      rw [hsub, Real.sqrt_mul (by positivity), Real.sqrt_sq hs_pos.le]
    rw [← hcos, Real.arccos_cos]
    · linarith [Real.arcsin_nonneg.mpr (by linarith : 0 ≤ s ^ 2 - 1)]
    · exact (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])
  have h2 : Real.arctan (Real.sqrt (1 - r ^ 2) * (Real.sqrt (r ^ 2 - c ^ 2) / r) /
      Real.sqrt (r ^ 2 - (Real.sqrt (r ^ 2 - c ^ 2) / r) ^ 2)) = φ₀ := by
    rw [hu₀_eq]
    have hnum : Real.sqrt (1 - r ^ 2) = Real.sqrt (s ^ 2 - 1) / s := by
      dsimp only [r]
      have : 1 - (1 / s) ^ 2 = (s ^ 2 - 1) / s ^ 2 := by field_simp [hs_pos.ne']
      rw [this, Real.sqrt_div (by linarith), Real.sqrt_sq hs_pos.le]
    have hden : Real.sqrt (r ^ 2 - (Real.sqrt (2 - s ^ 2)) ^ 2) = (s ^ 2 - 1) / s := by
      rw [Real.sq_sqrt (by linarith)]
      dsimp only [r]
      have hsub : (1 / s) ^ 2 - (2 - s ^ 2) = ((s ^ 2 - 1) / s) ^ 2 := by
        field_simp [hs_pos.ne']; ring
      have hpos_div : 0 ≤ (s ^ 2 - 1) / s := div_nonneg (by linarith) hs_pos.le
      rw [hsub, Real.sqrt_sq hpos_div]
    rw [hnum, hden]
    have harg : (Real.sqrt (s ^ 2 - 1) / s) * Real.sqrt (2 - s ^ 2) / ((s ^ 2 - 1) / s) =
        Real.tan φ₀ := by
      rw [Real.tan_eq_sin_div_cos, hφ₀_cos, hsin_φ₀]
      set q := Real.sqrt (s ^ 2 - 1)
      have hq_sq : s ^ 2 - 1 = q ^ 2 := (Real.sq_sqrt (by linarith)).symm
      have hq_ne : q ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      rw [hq_sq]; field_simp [hs_pos.ne', hq_ne]
    rw [harg]
    exact Real.arctan_tan (by linarith [hφ₀_nonneg, Real.pi_pos]) hφ₀_lt
  dsimp only [cubeAntideriv]
  rw [h1, h2]
  have hinv : Real.sqrt (1 - r ^ 2) = c := by dsimp only [r, c]; rw [one_div_pow]
  rw [hinv, hφ₀_val]
  ring

private lemma integral_cubeAntideriv_full {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∫ u in (0 : ℝ)..r, Real.sqrt (r ^ 2 - u ^ 2) / (1 - u ^ 2)) =
      Real.pi / 2 - Real.sqrt (1 - r ^ 2) * (Real.pi / 2) := by
  have hderiv : ∀ u ∈ Ioo 0 r,
      HasDerivAt (cubeAntideriv r) (Real.sqrt (r ^ 2 - u ^ 2) / (1 - u ^ 2)) u := by
    intro u hu
    have habs : |u| < r := by rw [abs_of_pos hu.1]; exact hu.2
    exact hasDerivAt_cubeAntideriv hr0 hr1 habs
  have hint : IntervalIntegrable (fun u ↦ Real.sqrt (r ^ 2 - u ^ 2) / (1 - u ^ 2))
      volume 0 r := by
    refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
    rw [uIcc_of_le hr0.le] at hu
    have hden_ne : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    exact (Continuous.continuousAt (by fun_prop)).continuousWithinAt.div
      (Continuous.continuousAt (by fun_prop)).continuousWithinAt hden_ne
  have ha : Tendsto (cubeAntideriv r) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont0 : ContinuousAt (cubeAntideriv r) 0 :=
      (hasDerivAt_cubeAntideriv hr0 hr1 (by simpa using hr0)).continuousAt
    have h0 : cubeAntideriv r 0 = 0 := by simp [cubeAntideriv]
    simpa [h0] using hcont0.continuousWithinAt.tendsto
  have hb : Tendsto (cubeAntideriv r) (nhdsWithin r (Iio r))
      (nhds (Real.pi / 2 - Real.sqrt (1 - r ^ 2) * (Real.pi / 2))) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.arcsin (x / r)) (nhdsWithin r (Iio r))
        (nhds (Real.pi / 2)) := by
      have hdiv : Tendsto (fun x : ℝ ↦ x / r) (nhdsWithin r (Iio r)) (nhds 1) := by
        have hc : Continuous (fun x : ℝ ↦ x / r) := continuous_id.div_const r
        simpa [div_self hr0.ne'] using (hc.continuousWithinAt (x := r) (s := Iio r)).tendsto
      have harc := Real.continuous_arcsin.continuousAt.tendsto.comp hdiv
      simpa [Function.comp_def, Real.arcsin_one] using harc
    have h2 : Tendsto
        (fun x : ℝ ↦ Real.sqrt (1 - r ^ 2) * x / Real.sqrt (r ^ 2 - x ^ 2))
        (nhdsWithin r (Iio r)) atTop := by
      have hnum_lim : Tendsto (fun x : ℝ ↦ Real.sqrt (1 - r ^ 2) * x)
          (nhdsWithin r (Iio r)) (nhds (Real.sqrt (1 - r ^ 2) * r)) :=
        ((continuous_const.mul continuous_id).continuousWithinAt (x := r) (s := Iio r)).tendsto
      have hnum_pos : 0 < Real.sqrt (1 - r ^ 2) * r :=
        mul_pos (Real.sqrt_pos.mpr (by nlinarith)) hr0
      have hden_lim : Tendsto (fun x : ℝ ↦ Real.sqrt (r ^ 2 - x ^ 2))
          (nhdsWithin r (Iio r)) (nhds 0) := by
        have hc : Continuous (fun x : ℝ ↦ Real.sqrt (r ^ 2 - x ^ 2)) := by fun_prop
        simpa using (hc.continuousWithinAt (x := r) (s := Iio r)).tendsto
      have hden_pos : ∀ᶠ x in nhdsWithin r (Iio r), 0 < Real.sqrt (r ^ 2 - x ^ 2) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : (0 : ℝ) < r))] with x hx1 hx2
        rw [mem_Iio] at hx1; rw [mem_Ioi] at hx2
        exact Real.sqrt_pos.mpr (by nlinarith)
      exact Tendsto.pos_mul_atTop hnum_pos hnum_lim
        (Tendsto.inv_tendsto_nhdsGT_zero
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_lim hden_pos))
    have h3 : Tendsto
        (fun x : ℝ ↦ Real.sqrt (1 - r ^ 2) *
          Real.arctan (Real.sqrt (1 - r ^ 2) * x / Real.sqrt (r ^ 2 - x ^ 2)))
        (nhdsWithin r (Iio r)) (nhds (Real.sqrt (1 - r ^ 2) * (Real.pi / 2))) := by
      have hatan : Tendsto
          (fun x : ℝ ↦ Real.arctan (Real.sqrt (1 - r ^ 2) * x / Real.sqrt (r ^ 2 - x ^ 2)))
          (nhdsWithin r (Iio r)) (nhds (Real.pi / 2)) :=
        tendsto_nhds_of_tendsto_nhdsWithin (Real.tendsto_arctan_atTop.comp h2)
      exact (tendsto_const_nhds (x := Real.sqrt (1 - r ^ 2))).mul hatan
    exact h1.sub h3
  simpa using integral_eq_sub_of_hasDerivAt_of_tendsto hr0 hderiv hint ha hb

/-! ### 3. Trapping Probability and Zero-Scattering Mean Path Length of a Cube -/

/-- Trapping probability $P_T(s)$ in a 3D cube of relative refractive index $s$, computed from the
solid-angle fraction of directions undergoing total internal reflection off all six faces
($16 / (4\pi) = 4/\pi$ times the half-octant integral for $\sqrt{3/2} < s < \sqrt{2}$). -/
noncomputable def trappingProbCube (s : ℝ) : ℝ :=
  if s ≤ Real.sqrt (3 / 2) then 0
  else if Real.sqrt 2 ≤ s then 3 * Real.cos (criticalAngle s) - 2
  else (4 / Real.pi) *
    ∫ φ in (Real.arccos ((Real.tan (criticalAngle s))⁻¹))..(Real.pi / 4),
      ∫ θ in (criticalAngle s)..(Real.arcsin (Real.cos (criticalAngle s) / Real.cos φ)),
        Real.sin θ

@[simp]
theorem trappingProbCube_apply (s : ℝ) :
    trappingProbCube s =
      if s ≤ Real.sqrt (3 / 2) then 0
      else if Real.sqrt 2 ≤ s then 3 * Real.cos (criticalAngle s) - 2
      else (4 / Real.pi) *
        ∫ φ in (Real.arccos ((Real.tan (criticalAngle s))⁻¹))..(Real.pi / 4),
          ∫ θ in (criticalAngle s)..(Real.arcsin (Real.cos (criticalAngle s) / Real.cos φ)),
            Real.sin θ := by rfl

theorem trappingProbCube_of_le_sqrt_three_halves {s : ℝ} (hs : s ≤ Real.sqrt (3 / 2)) :
    trappingProbCube s = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hs h

theorem trappingProbCube_of_sqrt_two_le {s : ℝ} (hs : Real.sqrt 2 ≤ s) :
    trappingProbCube s = 3 * Real.cos (criticalAngle s) - 2 := by
  have hgt : ¬ s ≤ Real.sqrt (3 / 2) :=
    not_le.mpr ((Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_le hs)
  unfold trappingProbCube
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, ite_eq_left_iff.mpr fun h ↦ absurd hs h]

/-- Exact evaluation of the cube trapping probability in the intermediate regime
$\sqrt{3/2} < s < \sqrt{2}$ (Eqs. (27)–(28) of Sec. S.V). -/
theorem trappingProbCube_intermediate {s : ℝ}
    (hs_lo : Real.sqrt (3 / 2) < s) (hs_hi : s < Real.sqrt 2) :
    trappingProbCube s =
      1 - (6 / Real.pi) *
        (Real.arcsin (s ^ 2 - 1) - Real.sqrt (1 - 1 / s ^ 2) * Real.arcsin (2 * s ^ 2 - 3)) := by
  have h1 : ¬ s ≤ Real.sqrt (3 / 2) := not_le.mpr hs_lo
  have h2 : ¬ Real.sqrt 2 ≤ s := not_le.mpr hs_hi
  unfold trappingProbCube
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
  obtain ⟨hs_pos, hs1, hs_sq_lo, hs_sq_hi⟩ := s_bounds_of_intermediate hs_lo hs_hi
  have h1s_nonneg : 0 ≤ 1 - 1 / s ^ 2 := by
    have : 1 / s ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  set r := 1 / s
  set c := Real.cos (criticalAngle s)
  set φ₀ := Real.arccos ((Real.tan (criticalAngle s))⁻¹)
  have hc_eq : c = Real.sqrt (1 - 1 / s ^ 2) := cos_criticalAngle hs1
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := (div_lt_one hs_pos).mpr (by nlinarith)
  have hc_sq : c ^ 2 + r ^ 2 = 1 := by rw [hc_eq, Real.sq_sqrt h1s_nonneg]; dsimp only [r]; ring
  have hφ₀_eq : φ₀ = Real.arccos (Real.sqrt (s ^ 2 - 1)) := by
    dsimp only [φ₀]; rw [cot_criticalAngle hs1]
  have hφ₀_nonneg : 0 ≤ φ₀ := Real.arccos_nonneg _
  have hφ₀_cos : Real.cos φ₀ = c / r := by
    rw [hφ₀_eq, hc_eq]
    have hcos : Real.cos (Real.arccos (Real.sqrt (s ^ 2 - 1))) = Real.sqrt (s ^ 2 - 1) := by
      refine Real.cos_arccos (by linarith [Real.sqrt_nonneg (s ^ 2 - 1)]) ?_
      calc Real.sqrt (s ^ 2 - 1) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    rw [hcos]; dsimp only [r]
    have hsub : 1 - 1 / s ^ 2 = (s ^ 2 - 1) / s ^ 2 := by field_simp [hs_pos.ne']
    rw [hsub, Real.sqrt_div (by linarith), Real.sqrt_sq hs_pos.le]; field_simp [hs_pos.ne']
  have hφ₀_le : φ₀ ≤ Real.pi / 4 := by
    rw [hφ₀_eq]
    have hcos4 : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
      rw [Real.cos_pi_div_four, Real.sqrt_div_self, one_div]
    have hpi4 : Real.pi / 4 = Real.arccos (1 / Real.sqrt 2) := by
      rw [← hcos4, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [hpi4]
    refine Real.arccos_le_arccos ?_
    have : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [this]; exact Real.sqrt_le_sqrt (by linarith)
  have hinner_eq : EqOn
      (fun φ ↦ ∫ θ in (criticalAngle s)..(Real.arcsin (c / Real.cos φ)), Real.sin θ)
      (fun φ ↦ c - Real.sqrt ((Real.cos φ) ^ 2 - c ^ 2) / Real.cos φ)
      (uIcc φ₀ (Real.pi / 4)) := by
    intro φ hφ
    rw [uIcc_of_le hφ₀_le] at hφ
    have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hφ₀_nonneg, hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
    have hcos_ge : 1 / Real.sqrt 2 ≤ Real.cos φ := by
      calc 1 / Real.sqrt 2 = Real.cos (Real.pi / 4) := by
            rw [Real.cos_pi_div_four, Real.sqrt_div_self, one_div]
        _ ≤ Real.cos φ := Real.cos_le_cos_of_nonneg_of_le_pi (hφ₀_nonneg.trans hφ.1)
            (by linarith [hφ.2, Real.pi_pos]) hφ.2
    have hle1 : c / Real.cos φ ≤ 1 := by
      rw [div_le_one hcos_pos, hc_eq]
      calc Real.sqrt (1 - 1 / s ^ 2) ≤ Real.sqrt (1 / 2) := by
            refine Real.sqrt_le_sqrt ?_
            have : 1 / 2 < 1 / s ^ 2 :=
              (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
            linarith
        _ = 1 / Real.sqrt 2 := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
        _ ≤ Real.cos φ := hcos_ge
    exact inner_cube_integral hs1 hcos_pos hle1
  rw [integral_congr hinner_eq]
  have hint_sub :
      (∫ φ in φ₀..(Real.pi / 4), c - Real.sqrt ((Real.cos φ) ^ 2 - c ^ 2) / Real.cos φ) =
        (∫ φ in φ₀..(Real.pi / 4), c) -
          ∫ φ in φ₀..(Real.pi / 4), Real.sqrt ((Real.cos φ) ^ 2 - c ^ 2) / Real.cos φ := by
    refine integral_sub intervalIntegrable_const (ContinuousOn.intervalIntegrable ?_)
    intro φ hφ
    rw [uIcc_of_le hφ₀_le] at hφ
    have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hφ₀_nonneg, hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
    exact (Continuous.continuousAt (by fun_prop)).continuousWithinAt.div
      (Continuous.continuousAt (by fun_prop)).continuousWithinAt hcos_pos.ne'
  rw [hint_sub, intervalIntegral.integral_const, smul_eq_mul, mul_comm (Real.pi / 4 - φ₀) c,
    outer_trig_to_alg hr_pos hc_sq hφ₀_nonneg hφ₀_le hφ₀_cos]
  set u₀ := Real.sqrt (r ^ 2 - c ^ 2) / r
  set u₁ := 1 / Real.sqrt 2
  have hu₀_nonneg : 0 ≤ u₀ := div_nonneg (Real.sqrt_nonneg _) hr_pos.le
  have hu₁_lt_r : u₁ < r := by
    dsimp only [u₁, r]; rw [div_lt_div_iff₀ (by positivity) hs_pos, one_mul, one_mul]; exact hs_hi
  have hu₀_le_u₁ : u₀ ≤ u₁ := by
    have hu₀_val : u₀ = Real.sqrt (2 - s ^ 2) := by
      have hrc : r ^ 2 - c ^ 2 = (2 - s ^ 2) / s ^ 2 := by
        dsimp only [r]; rw [hc_eq, Real.sq_sqrt h1s_nonneg]; field_simp [hs_pos.ne']; ring
      dsimp only [u₀]; rw [hrc, Real.sqrt_div (by linarith), Real.sqrt_sq hs_pos.le]
      dsimp only [r]; field_simp [hs_pos.ne']
    rw [hu₀_val]; dsimp only [u₁]
    have : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [this]; exact Real.sqrt_le_sqrt (by linarith)
  have hftc :
      (∫ u in u₀..u₁, Real.sqrt (r ^ 2 - u ^ 2) / (1 - u ^ 2)) =
        cubeAntideriv r u₁ - cubeAntideriv r u₀ := by
    refine integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_) (ContinuousOn.intervalIntegrable ?_)
    · rw [uIcc_of_le hu₀_le_u₁] at hu
      have habs : |u| < r := by
        rw [abs_of_nonneg (hu₀_nonneg.trans hu.1)]; exact hu.2.trans_lt hu₁_lt_r
      exact hasDerivAt_cubeAntideriv hr_pos hr_lt1 habs
    · intro u hu
      rw [uIcc_of_le hu₀_le_u₁] at hu
      have hu_lt1 : u < 1 := (hu.2.trans_lt hu₁_lt_r).trans hr_lt1
      have hden_ne : 1 - u ^ 2 ≠ 0 := by nlinarith [hu₀_nonneg.trans hu.1]
      exact (Continuous.continuousAt (by fun_prop)).continuousWithinAt.div
        (Continuous.continuousAt (by fun_prop)).continuousWithinAt hden_ne
  rw [hftc]
  have hs1_gt : 1 < s := lt_of_lt_of_le (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) hs_lo.le
  have hu₁_eval := eval_cubeAntideriv_u₁ hs1_gt hs_hi
  have hu₀_eval := eval_cubeAntideriv_u₀ hs_lo hs_hi
  dsimp only [u₁, u₀]
  rw [hc_eq]
  dsimp only [r, φ₀] at hu₀_eval ⊢
  rw [hu₁_eval]
  set A₁ := Real.arcsin (s ^ 2 - 1)
  set A₂ := Real.arcsin (2 * s ^ 2 - 3)
  set sq := Real.sqrt (1 - 1 / s ^ 2)
  have hcomb : sq * (Real.pi / 4 - Real.arccos (Real.tan (criticalAngle s))⁻¹) +
      cubeAntideriv (1 / s) (Real.sqrt ((1 / s) ^ 2 - sq ^ 2) / (1 / s)) =
      Real.pi / 2 - A₁ - sq * (Real.pi / 4 - A₂) := hu₀_eval
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    4 / Real.pi *
        (sq * (Real.pi / 4 - Real.arccos (Real.tan (criticalAngle s))⁻¹) -
          ((Real.pi / 4 + 1 / 2 * A₁ - sq * (Real.pi / 4 + 1 / 2 * A₂)) -
            cubeAntideriv (1 / s) (Real.sqrt ((1 / s) ^ 2 - sq ^ 2) / (1 / s))))
      = 4 / Real.pi *
          ((sq * (Real.pi / 4 - Real.arccos (Real.tan (criticalAngle s))⁻¹) +
              cubeAntideriv (1 / s) (Real.sqrt ((1 / s) ^ 2 - sq ^ 2) / (1 / s))) -
            (Real.pi / 4 + 1 / 2 * A₁ - sq * (Real.pi / 4 + 1 / 2 * A₂))) := by ring
    _ = 4 / Real.pi *
          ((Real.pi / 2 - A₁ - sq * (Real.pi / 4 - A₂)) -
            (Real.pi / 4 + 1 / 2 * A₁ - sq * (Real.pi / 4 + 1 / 2 * A₂))) := by rw [hcomb]
    _ = 1 - 6 / Real.pi * (A₁ - sq * A₂) := by field_simp [hpi_ne]; ring

/-- Zero-scattering mean path length $\langle L_{\mathrm{cube}}^0(a, s) \rangle =
(1 - P_T(s)) \cdot \frac{2}{3} a s^2$ inside a cube of side $a$ and relative refractive
index $s$. -/
noncomputable def cubeZeroScatteringMeanPath (a s : ℝ) : ℝ :=
  (1 - trappingProbCube s) * ((2 / 3) * a * s ^ 2)

@[simp]
theorem cubeZeroScatteringMeanPath_apply (a s : ℝ) :
    cubeZeroScatteringMeanPath a s = (1 - trappingProbCube s) * ((2 / 3) * a * s ^ 2) := by
  unfold cubeZeroScatteringMeanPath; rfl

theorem cubeZeroScatteringMeanPath_def :
    cubeZeroScatteringMeanPath = fun a s ↦ (1 - trappingProbCube s) * ((2 / 3) * a * s ^ 2) := by
  ext a s; exact cubeZeroScatteringMeanPath_apply a s

/-- Regime 1 ($1 \le s \le \sqrt{3/2}$, Eq. (8)): no trapped rays exist ($P_T = 0$), so
$\langle L_{\mathrm{cube}}^0 \rangle = \frac{2}{3} a s^2$. -/
theorem cubeZeroScatteringMeanPath_le_sqrt_three_halves {a s : ℝ} (hs : s ≤ Real.sqrt (3 / 2)) :
    cubeZeroScatteringMeanPath a s = (2 / 3) * a * s ^ 2 := by
  rw [cubeZeroScatteringMeanPath_apply, trappingProbCube_of_le_sqrt_three_halves hs]; ring

/-- Regime 2 ($\sqrt{3/2} < s < \sqrt{2}$, Eq. (10) / Eq. (28)): intermediate trapping regime. -/
theorem cubeZeroScatteringMeanPath_intermediate {a s : ℝ}
    (hs_lo : Real.sqrt (3 / 2) < s) (hs_hi : s < Real.sqrt 2) :
    cubeZeroScatteringMeanPath a s =
      (4 * a * s ^ 2 / Real.pi) *
        (Real.arcsin (s ^ 2 - 1) - Real.sqrt (1 - 1 / s ^ 2) * Real.arcsin (2 * s ^ 2 - 3)) := by
  rw [cubeZeroScatteringMeanPath_apply, trappingProbCube_intermediate hs_lo hs_hi]
  field_simp [Real.pi_ne_zero]; ring

/-- Regime 3 ($s \ge \sqrt{2}$, Eq. (9)): every entering ray exits out the opposite face with
chord length $a / \cos\theta_2$, giving $\langle L_{\mathrm{cube}}^0 \rangle =
2 a s^2 (1 - \sqrt{1 - 1/s^2})$. -/
theorem cubeZeroScatteringMeanPath_sqrt_two_le {a s : ℝ} (hs : Real.sqrt 2 ≤ s) :
    cubeZeroScatteringMeanPath a s = 2 * a * s ^ 2 * (1 - Real.sqrt (1 - 1 / s ^ 2)) := by
  have h1_sqrt2 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs1 : 1 ≤ s := h1_sqrt2.trans hs
  rw [cubeZeroScatteringMeanPath_apply, trappingProbCube_of_sqrt_two_le hs, cos_criticalAngle hs1]
  ring

/-- Direct angular integration `internalAngleAvg3D s (fun θ₂ ↦ a / Real.cos θ₂)` for
$s \ge \sqrt{2}$ agrees with `cubeZeroScatteringMeanPath a s`. -/
theorem cubeZeroScatteringMeanPath_eq_internalAngleAvg3D {a s : ℝ} (hs : Real.sqrt 2 ≤ s) :
    internalAngleAvg3D s (fun θ₂ ↦ a / Real.cos θ₂) = cubeZeroScatteringMeanPath a s := by
  rw [internalAngleAvg3D_apply]
  have h1_sqrt2 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs1 : 1 ≤ s := h1_sqrt2.trans hs
  have hθc0 : 0 ≤ criticalAngle s := criticalAngle_nonneg hs1
  have hθc_le : criticalAngle s ≤ Real.pi / 4 := criticalAngle_le_pi_div_four hs
  have heq : EqOn (fun θ₂ ↦ (a / Real.cos θ₂) * Real.sin (2 * θ₂))
      (fun θ₂ ↦ (2 * a) * Real.sin θ₂) (uIcc 0 (criticalAngle s)) := by
    intro θ₂ hθ₂
    rw [uIcc_of_le hθc0] at hθ₂
    have hcos_pos : 0 < Real.cos θ₂ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ₂.1, Real.pi_pos], by linarith [hθ₂.2, hθc_le, Real.pi_pos]⟩
    dsimp only; rw [Real.sin_two_mul]; field_simp [hcos_pos.ne']
  rw [integral_congr heq, intervalIntegral.integral_const_mul, integral_sin_eq_sub, Real.cos_zero,
    cos_criticalAngle hs1, cubeZeroScatteringMeanPath_sqrt_two_le hs]
  ring

/-- Continuity of `cubeZeroScatteringMeanPath a` at the first transition $s = \sqrt{3/2}$. -/
theorem cubeZeroScatteringMeanPath_continuousAt_sqrt_three_halves (a : ℝ) :
    ContinuousAt (cubeZeroScatteringMeanPath a) (Real.sqrt (3 / 2)) := by
  set s₀ := Real.sqrt (3 / 2)
  have hs₀_sq : s₀ ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hs₀_lt_sqrt2 : s₀ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hval : cubeZeroScatteringMeanPath a s₀ = a := by
    rw [cubeZeroScatteringMeanPath_le_sqrt_three_halves le_rfl, hs₀_sq]; ring
  let g₁ : ℝ → ℝ := fun s ↦ (2 / 3) * a * s ^ 2
  let g₂ : ℝ → ℝ := fun s ↦ (4 * a * s ^ 2 / Real.pi) *
    (Real.arcsin (s ^ 2 - 1) - Real.sqrt (1 - 1 / s ^ 2) * Real.arcsin (2 * s ^ 2 - 3))
  have hg₁ : ContinuousAt g₁ s₀ := by fun_prop
  have hg₂ : ContinuousAt g₂ s₀ := by dsimp only [g₂]; fun_prop (disch := positivity)
  have hg₁_val : g₁ s₀ = a := by dsimp only [g₁]; rw [hs₀_sq]; ring
  have hg₂_val : g₂ s₀ = a := by
    dsimp only [g₂]; rw [hs₀_sq]
    have h1 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    have h2 : 2 * (3 / 2 : ℝ) - 3 = 0 := by norm_num
    have harc_half : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
    rw [h1, h2, harc_half, Real.arcsin_zero, mul_zero, sub_zero]
    field_simp [Real.pi_ne_zero]; ring
  rw [Metric.continuousAt_iff] at hg₁ hg₂ ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := hg₁ ε hε
  obtain ⟨δ₂, hδ₂, h2⟩ := hg₂ ε hε
  refine ⟨min (min δ₁ δ₂) (Real.sqrt 2 - s₀),
    lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hs₀_lt_sqrt2), ?_⟩
  intro s hs
  by_cases hle : s ≤ s₀
  · calc dist (cubeZeroScatteringMeanPath a s) (cubeZeroScatteringMeanPath a s₀)
        = dist (g₁ s) (g₁ s₀) := by
          rw [cubeZeroScatteringMeanPath_le_sqrt_three_halves hle, hval, hg₁_val]
      _ < ε := h1 (lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_left _ _)))
  · push Not at hle
    have hlt2 : s < Real.sqrt 2 := by
      have habs := lt_of_lt_of_le hs (min_le_right _ _)
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hle)] at habs; linarith
    calc dist (cubeZeroScatteringMeanPath a s) (cubeZeroScatteringMeanPath a s₀)
        = dist (g₂ s) (g₂ s₀) := by
          rw [cubeZeroScatteringMeanPath_intermediate hle hlt2, hval, hg₂_val]
      _ < ε := h2 (lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_right _ _)))

/-- Continuity of `cubeZeroScatteringMeanPath a` at the second transition $s = \sqrt{2}$. -/
theorem cubeZeroScatteringMeanPath_continuousAt_sqrt_two (a : ℝ) :
    ContinuousAt (cubeZeroScatteringMeanPath a) (Real.sqrt 2) := by
  set s₁ := Real.sqrt 2
  have hs₁_sq : s₁ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₀_lt_s₁ : Real.sqrt (3 / 2) < s₁ := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsub_half : 1 - 1 / (2 : ℝ) = (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hval : cubeZeroScatteringMeanPath a s₁ = 4 * a * (1 - 1 / Real.sqrt 2) := by
    rw [cubeZeroScatteringMeanPath_sqrt_two_le le_rfl, hs₁_sq, hsub_half,
      Real.sqrt_sq (by positivity)]; ring
  let g₂ : ℝ → ℝ := fun s ↦ (4 * a * s ^ 2 / Real.pi) *
    (Real.arcsin (s ^ 2 - 1) - Real.sqrt (1 - 1 / s ^ 2) * Real.arcsin (2 * s ^ 2 - 3))
  let g₃ : ℝ → ℝ := fun s ↦ 2 * a * s ^ 2 * (1 - Real.sqrt (1 - 1 / s ^ 2))
  have hg₂ : ContinuousAt g₂ s₁ := by dsimp only [g₂]; fun_prop (disch := positivity)
  have hg₃ : ContinuousAt g₃ s₁ := by dsimp only [g₃]; fun_prop (disch := positivity)
  have hg₂_val : g₂ s₁ = 4 * a * (1 - 1 / Real.sqrt 2) := by
    dsimp only [g₂]; rw [hs₁_sq]
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    have h2 : 2 * (2 : ℝ) - 3 = 1 := by norm_num
    rw [h1, h2, hsub_half, Real.arcsin_one, Real.sqrt_sq (by positivity)]
    field_simp [Real.pi_ne_zero]
  have hg₃_val : g₃ s₁ = 4 * a * (1 - 1 / Real.sqrt 2) := by
    dsimp only [g₃]; rw [hs₁_sq, hsub_half, Real.sqrt_sq (by positivity)]; ring
  rw [Metric.continuousAt_iff] at hg₂ hg₃ ⊢
  intro ε hε
  obtain ⟨δ₂, hδ₂, h2⟩ := hg₂ ε hε
  obtain ⟨δ₃, hδ₃, h3⟩ := hg₃ ε hε
  refine ⟨min (min δ₂ δ₃) (s₁ - Real.sqrt (3 / 2)),
    lt_min (lt_min hδ₂ hδ₃) (sub_pos.mpr hs₀_lt_s₁), ?_⟩
  intro s hs
  by_cases hge : s₁ ≤ s
  · calc dist (cubeZeroScatteringMeanPath a s) (cubeZeroScatteringMeanPath a s₁)
        = dist (g₃ s) (g₃ s₁) := by
          rw [cubeZeroScatteringMeanPath_sqrt_two_le hge, hval, hg₃_val]
      _ < ε := h3 (lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_right _ _)))
  · push Not at hge
    have hgt0 : Real.sqrt (3 / 2) < s := by
      have habs := lt_of_lt_of_le hs (min_le_right _ _)
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hge), neg_sub] at habs; linarith
    calc dist (cubeZeroScatteringMeanPath a s) (cubeZeroScatteringMeanPath a s₁)
        = dist (g₂ s) (g₂ s₁) := by
          rw [cubeZeroScatteringMeanPath_intermediate hgt0 hge, hval, hg₂_val]
      _ < ε := h2 (lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_left _ _)))

/-- Counterexample showing that Eq. (27) in Sec. S.V (`P_T = (2 / π) ∫∫ sin θ dθ dφ`) undercounts
the trapping probability by a factor of $2$: at $s = \sqrt{2}$, the half-octant integral equals
$(\pi / 4)(3/\sqrt{2} - 2)$, so the exact $16 / (4\pi) = 4/\pi$ prefactor gives
$3/\sqrt{2} - 2 = P_T(\sqrt{2})$, whereas Eq. (27)'s $2/\pi$ gives $(1/2)(3/\sqrt{2} - 2)$. -/
theorem cube_eq27_prefactor_counterexample :
    let I := ∫ φ in (Real.arccos ((Real.tan (criticalAngle (Real.sqrt 2)))⁻¹))..(Real.pi / 4),
      ∫ θ in (criticalAngle (Real.sqrt 2))..
          (Real.arcsin (Real.cos (criticalAngle (Real.sqrt 2)) / Real.cos φ)),
        Real.sin θ
    (4 / Real.pi) * I = 3 / Real.sqrt 2 - 2 ∧
    (2 / Real.pi) * I = (1 / 2) * (3 / Real.sqrt 2 - 2) ∧
    (2 / Real.pi) * I ≠ trappingProbCube (Real.sqrt 2) := by
  intro I
  have h1_le_sqrt2 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hcos_s1 : Real.cos (criticalAngle (Real.sqrt 2)) = 1 / Real.sqrt 2 := by
    rw [criticalAngle_sqrt_two, Real.cos_pi_div_four, Real.sqrt_div_self, one_div]
  have hpt_val : trappingProbCube (Real.sqrt 2) = 3 / Real.sqrt 2 - 2 := by
    rw [trappingProbCube_of_sqrt_two_le le_rfl, hcos_s1]; ring
  have hφ₀_zero : Real.arccos ((Real.tan (criticalAngle (Real.sqrt 2)))⁻¹) = 0 := by
    rw [criticalAngle_sqrt_two, Real.tan_pi_div_four, inv_one, Real.arccos_one]
  set r := 1 / Real.sqrt 2
  have hr_pos : 0 < r := by positivity
  have hr_sq : r ^ 2 = 1 / 2 := by
    dsimp only [r]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hI_eq : I =
      (Real.pi / 4) * r - ∫ u in (0 : ℝ)..r, Real.sqrt (r ^ 2 - u ^ 2) / (1 - u ^ 2) := by
    dsimp only [I]; rw [hφ₀_zero]
    have hinner : EqOn
        (fun φ ↦ ∫ θ in (criticalAngle (Real.sqrt 2))..
          (Real.arcsin (Real.cos (criticalAngle (Real.sqrt 2)) / Real.cos φ)), Real.sin θ)
        (fun φ ↦ r - Real.sqrt ((Real.cos φ) ^ 2 - r ^ 2) / Real.cos φ)
        (uIcc 0 (Real.pi / 4)) := by
      intro φ hφ
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
      have hcos_ge : r ≤ Real.cos φ := by
        calc r = Real.cos (Real.pi / 4) := by
              dsimp only [r]; rw [Real.cos_pi_div_four, Real.sqrt_div_self, one_div]
          _ ≤ Real.cos φ :=
              Real.cos_le_cos_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos]) hφ.2
      have hle1 : Real.cos (criticalAngle (Real.sqrt 2)) / Real.cos φ ≤ 1 := by
        rw [hcos_s1, div_le_one hcos_pos]; exact hcos_ge
      dsimp only; rw [inner_cube_integral h1_le_sqrt2 hcos_pos hle1, hcos_s1]
    rw [integral_congr hinner]
    have hint_sub :
        (∫ φ in (0 : ℝ)..(Real.pi / 4), r - Real.sqrt ((Real.cos φ) ^ 2 - r ^ 2) / Real.cos φ) =
          (∫ φ in (0 : ℝ)..(Real.pi / 4), r) -
            ∫ φ in (0 : ℝ)..(Real.pi / 4), Real.sqrt ((Real.cos φ) ^ 2 - r ^ 2) / Real.cos φ := by
      refine integral_sub intervalIntegrable_const (ContinuousOn.intervalIntegrable ?_)
      intro φ hφ
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
      exact (Continuous.continuousAt (by fun_prop)).continuousWithinAt.div
        (Continuous.continuousAt (by fun_prop)).continuousWithinAt hcos_pos.ne'
    rw [hint_sub, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    congr 1
    have hchg := outer_trig_to_alg (c := r) (r := r) (φ₀ := 0) hr_pos (by linarith [hr_sq])
      le_rfl (by linarith [Real.pi_pos]) (by rw [Real.cos_zero, div_self hr_pos.ne'])
    have hzero : Real.sqrt (r ^ 2 - r ^ 2) / r = 0 := by simp
    rwa [hzero] at hchg
  have hJ_val :
      (∫ u in (0 : ℝ)..r, Real.sqrt (r ^ 2 - u ^ 2) / (1 - u ^ 2)) =
        Real.pi / 2 - r * (Real.pi / 2) := by
    have hr_lt1 : r < 1 := by nlinarith [hr_sq, hr_pos]
    have hsqrt_eq : Real.sqrt (1 - r ^ 2) = r := by
      have : 1 - r ^ 2 = r ^ 2 := by linarith [hr_sq]
      rw [this, Real.sqrt_sq hr_pos.le]
    simpa [hsqrt_eq] using integral_cubeAntideriv_full hr_pos hr_lt1
  have hI_simp : I = (Real.pi / 4) * (3 / Real.sqrt 2 - 2) := by
    rw [hI_eq, hJ_val]; dsimp only [r]; ring
  have h4 : (4 / Real.pi) * I = 3 / Real.sqrt 2 - 2 := by
    rw [hI_simp]; field_simp [Real.pi_ne_zero]
  have h2 : (2 / Real.pi) * I = (1 / 2) * (3 / Real.sqrt 2 - 2) := by
    rw [hI_simp]; field_simp [Real.pi_ne_zero]; ring
  refine ⟨h4, h2, ?_⟩
  rw [h2, hpt_val]
  have hpos : 0 < 3 / Real.sqrt 2 - 2 := by
    have h94 : Real.sqrt (9 / 4) = 3 / 2 := by
      have : (9 / 4 : ℝ) = (3 / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    have hlt : Real.sqrt 2 < 3 / 2 := by
      linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 9 / 4)]
    rw [lt_sub_iff_add_lt, zero_add, lt_div_iff₀ (by positivity)]
    linarith
  linarith

/-! ### 4. Rectangular Cuboid Scaling (Eq. (11)) -/

/-- Effective cube side length $a_{\mathrm{eff}} = 3abc / (ab + bc + ca)$ for a rectangular
cuboid of edges $a, b, c$ (Eq. (11)). -/
noncomputable def cuboidEffectiveSide (a b c : ℝ) : ℝ :=
  3 * a * b * c / (a * b + b * c + c * a)

@[simp]
theorem cuboidEffectiveSide_apply (a b c : ℝ) :
    cuboidEffectiveSide a b c = 3 * a * b * c / (a * b + b * c + c * a) := by rfl

theorem cuboidEffectiveSide_def :
    cuboidEffectiveSide = fun a b c ↦ 3 * a * b * c / (a * b + b * c + c * a) := by
  ext a b c; rfl

/-- Zero-scattering mean path length inside a rectangular cuboid of edges $a, b, c$ and
relative refractive index $s$ (Eq. (11)). -/
noncomputable def cuboidZeroScatteringMeanPath (a b c s : ℝ) : ℝ :=
  cubeZeroScatteringMeanPath (cuboidEffectiveSide a b c) s

@[simp]
theorem cuboidZeroScatteringMeanPath_apply (a b c s : ℝ) :
    cuboidZeroScatteringMeanPath a b c s =
      cubeZeroScatteringMeanPath (cuboidEffectiveSide a b c) s := by rfl

theorem cuboidZeroScatteringMeanPath_def :
    cuboidZeroScatteringMeanPath =
      fun a b c s ↦ cubeZeroScatteringMeanPath (cuboidEffectiveSide a b c) s := by
  ext a b c s; rfl

/-- Cauchy mean chord length $4V/\Sigma$ of a cuboid of edges $a, b, c$ equals
$\frac{2}{3} a_{\mathrm{eff}}$. -/
theorem cuboid_meanChord_eq (a b c : ℝ) :
    meanChordLength3D (a * b * c) (2 * (a * b + b * c + c * a)) =
      (2 / 3) * cuboidEffectiveSide a b c := by
  rw [meanChordLength3D_apply, cuboidEffectiveSide_apply]
  by_cases h : a * b + b * c + c * a = 0
  · simp [h]
  · field_simp [h]; ring

theorem cuboidEffectiveSide_cube {a : ℝ} (ha : a ≠ 0) :
    cuboidEffectiveSide a a a = a := by
  rw [cuboidEffectiveSide_apply]
  have hden : a * a + a * a + a * a = 3 * a ^ 2 := by ring
  rw [hden]; field_simp [ha]

theorem cuboidZeroScatteringMeanPath_cube {a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    cuboidZeroScatteringMeanPath a a a s = cubeZeroScatteringMeanPath a s := by
  rw [cuboidZeroScatteringMeanPath_apply, cuboidEffectiveSide_cube ha]

theorem cuboidZeroScatteringMeanPath_le_sqrt_three_halves {a b c s : ℝ}
    (hs : s ≤ Real.sqrt (3 / 2)) :
    cuboidZeroScatteringMeanPath a b c s = (2 / 3) * cuboidEffectiveSide a b c * s ^ 2 :=
  cubeZeroScatteringMeanPath_le_sqrt_three_halves hs

theorem cuboidZeroScatteringMeanPath_intermediate {a b c s : ℝ}
    (hs_lo : Real.sqrt (3 / 2) < s) (hs_hi : s < Real.sqrt 2) :
    cuboidZeroScatteringMeanPath a b c s =
      (4 * cuboidEffectiveSide a b c * s ^ 2 / Real.pi) *
        (Real.arcsin (s ^ 2 - 1) - Real.sqrt (1 - 1 / s ^ 2) * Real.arcsin (2 * s ^ 2 - 3)) :=
  cubeZeroScatteringMeanPath_intermediate hs_lo hs_hi

theorem cuboidZeroScatteringMeanPath_sqrt_two_le {a b c s : ℝ} (hs : Real.sqrt 2 ≤ s) :
    cuboidZeroScatteringMeanPath a b c s =
      2 * cuboidEffectiveSide a b c * s ^ 2 * (1 - Real.sqrt (1 - 1 / s ^ 2)) :=
  cubeZeroScatteringMeanPath_sqrt_two_le hs

/-! ### 5. Infinite Square Rod (Sec. S.VII, Eqs. (31)–(32)) -/

/-- Transverse total-internal-reflection condition for a direction $(\alpha, \psi)$
($\alpha$ measured from the rod axis, $\psi$ azimuthal in the cross-sectional plane) inside an
infinite 3D square rod: total internal reflection occurs simultaneously off all four lateral faces
($|\sin\alpha \cos\psi| \le \cos\theta_c$ and $|\sin\alpha \sin\psi| \le \cos\theta_c$). -/
def isTrappedSquareRodDir (s α ψ : ℝ) : Prop :=
  |Real.sin α * Real.cos ψ| ≤ Real.cos (criticalAngle s) ∧
  |Real.sin α * Real.sin ψ| ≤ Real.cos (criticalAngle s)

theorem isTrappedSquareRodDir_iff (s α ψ : ℝ) :
    isTrappedSquareRodDir s α ψ ↔
      |Real.sin α * Real.cos ψ| ≤ Real.cos (criticalAngle s) ∧
      |Real.sin α * Real.sin ψ| ≤ Real.cos (criticalAngle s) := by rfl

theorem isTrappedSquareRodDir_octant_iff {s α ψ : ℝ}
    (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi / 2) (hψ0 : 0 ≤ ψ) (hψπ : ψ ≤ Real.pi / 4) :
    isTrappedSquareRodDir s α ψ ↔
      α ≤ Real.arcsin (min 1 (Real.cos (criticalAngle s) / Real.cos ψ)) := by
  have hsin_α : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
  have hcos_ψ : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_ψ : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [Real.pi_pos])
  have hsin_le_cos : Real.sin ψ ≤ Real.cos ψ := by
    have hcos_sub : Real.cos ψ = Real.sin (Real.pi / 2 - ψ) := (Real.sin_pi_div_two_sub ψ).symm
    rw [hcos_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith)
  rw [isTrappedSquareRodDir_iff, abs_of_nonneg (mul_nonneg hsin_α hcos_ψ.le),
    abs_of_nonneg (mul_nonneg hsin_α hsin_ψ)]
  constructor
  · intro ⟨h1, _⟩
    have hsin_le : Real.sin α ≤ min 1 (Real.cos (criticalAngle s) / Real.cos ψ) :=
      le_min (Real.sin_le_one α) ((le_div_iff₀ hcos_ψ).mpr h1)
    have harc := Real.arcsin_le_arcsin hsin_le
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hαπ] at harc
  · intro hα_le
    have hle1 : min 1 (Real.cos (criticalAngle s) / Real.cos ψ) ≤ 1 := min_le_left _ _
    have hle_neg1 : -1 ≤ min 1 (Real.cos (criticalAngle s) / Real.cos ψ) := by
      have h0 : 0 ≤ Real.cos (criticalAngle s) := by
        rw [criticalAngle_def]; split_ifs
        · exact Real.cos_arcsin_nonneg _
        · simp [Real.cos_pi_div_two]
      linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) (div_nonneg h0 hcos_ψ.le)]
    have hsin_le : Real.sin α ≤ min 1 (Real.cos (criticalAngle s) / Real.cos ψ) := by
      calc Real.sin α ≤ Real.sin (Real.arcsin (min 1 (Real.cos (criticalAngle s) / Real.cos ψ))) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
              (Real.arcsin_le_pi_div_two _) hα_le
        _ = min 1 (Real.cos (criticalAngle s) / Real.cos ψ) := Real.sin_arcsin hle_neg1 hle1
    have h1 : Real.sin α * Real.cos ψ ≤ Real.cos (criticalAngle s) :=
      (le_div_iff₀ hcos_ψ).mp (hsin_le.trans (min_le_right _ _))
    exact ⟨h1, (mul_le_mul_of_nonneg_left hsin_le_cos hsin_α).trans h1⟩

/-- Transverse total-internal-reflection trapping probability $P_T(s)$ in an infinite 3D square
rod of cross-section $a \times a$, computed from the solid-angle fraction of directions
undergoing TIR off all four lateral faces ($16 / (4\pi) = 4/\pi$ times the octant integral over
$\psi \in [0, \pi/4]$, $\sin\alpha \le \min(1, \cos\theta_c(s) / \cos\psi)$). -/
noncomputable def trappingProbSquareRod (s : ℝ) : ℝ :=
  if s < 1 then 0
  else (4 / Real.pi) *
    ∫ ψ in (0 : ℝ)..(Real.pi / 4),
      ∫ α in (0 : ℝ)..(Real.arcsin (min 1 (Real.cos (criticalAngle s) / Real.cos ψ))),
        Real.sin α

@[simp]
theorem trappingProbSquareRod_apply (s : ℝ) :
    trappingProbSquareRod s =
      if s < 1 then 0
      else (4 / Real.pi) *
        ∫ ψ in (0 : ℝ)..(Real.pi / 4),
          ∫ α in (0 : ℝ)..(Real.arcsin (min 1 (Real.cos (criticalAngle s) / Real.cos ψ))),
            Real.sin α := by rfl

private lemma squareRod_sub_integral {c r φ₁ : ℝ} (hc0 : 0 ≤ c) (hc_sq : c ^ 2 + r ^ 2 = 1)
    (hφ₁0 : 0 ≤ φ₁) (hφ₁_le : φ₁ ≤ Real.pi / 4) (hc_le : c ≤ Real.cos φ₁) :
    IntervalIntegrable
        (fun ψ ↦ ∫ α in (0 : ℝ)..(Real.arcsin (min 1 (c / Real.cos ψ))), Real.sin α) volume 0 φ₁ ∧
      (∫ ψ in (0 : ℝ)..φ₁,
          ∫ α in (0 : ℝ)..(Real.arcsin (min 1 (c / Real.cos ψ))), Real.sin α) =
        φ₁ - ∫ u in (0 : ℝ)..(Real.sin φ₁), Real.sqrt (r ^ 2 - u ^ 2) / (1 - u ^ 2) := by
  have heq : EqOn
      (fun ψ ↦ ∫ α in (0 : ℝ)..(Real.arcsin (min 1 (c / Real.cos ψ))), Real.sin α)
      (fun ψ ↦ 1 - Real.sqrt ((Real.cos ψ) ^ 2 - c ^ 2) / Real.cos ψ) (uIcc 0 φ₁) := by
    intro ψ hψ
    rw [uIcc_of_le hφ₁0] at hψ
    have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2, hφ₁_le, Real.pi_pos]⟩
    have hcos_ge : c ≤ Real.cos ψ := hc_le.trans
      (Real.cos_le_cos_of_nonneg_of_le_pi hψ.1 (by linarith [hφ₁_le, Real.pi_pos]) hψ.2)
    have hle1 : c / Real.cos ψ ≤ 1 := (div_le_one hcos_pos).mpr hcos_ge
    have hsub : 1 - (c / Real.cos ψ) ^ 2 = ((Real.cos ψ) ^ 2 - c ^ 2) / (Real.cos ψ) ^ 2 := by
      field_simp [hcos_pos.ne']
    dsimp only
    rw [min_eq_right hle1, integral_sin_eq_sub, Real.cos_zero, Real.cos_arcsin, hsub,
      Real.sqrt_div (by nlinarith), Real.sqrt_sq hcos_pos.le]
  have hcont_sub : ContinuousOn (fun ψ ↦ Real.sqrt ((Real.cos ψ) ^ 2 - c ^ 2) / Real.cos ψ)
      (uIcc 0 φ₁) := by
    intro ψ hψ
    rw [uIcc_of_le hφ₁0] at hψ
    have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2, hφ₁_le, Real.pi_pos]⟩
    exact (Continuous.continuousAt (by fun_prop)).continuousWithinAt.div
      (Continuous.continuousAt (by fun_prop)).continuousWithinAt hcos_pos.ne'
  have hint_sub : IntervalIntegrable
      (fun ψ ↦ 1 - Real.sqrt ((Real.cos ψ) ^ 2 - c ^ 2) / Real.cos ψ) volume 0 φ₁ :=
    intervalIntegrable_const.sub hcont_sub.intervalIntegrable
  refine ⟨hint_sub.congr (fun ψ hψ ↦ (heq (uIoc_subset_uIcc hψ)).symm), ?_⟩
  rw [intervalIntegral.integral_congr heq,
    integral_sub intervalIntegrable_const hcont_sub.intervalIntegrable,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    trig_to_alg_from_zero hc_sq hφ₁0 hφ₁_le]

/-- Exact evaluation of `trappingProbSquareRod s` for $1 \le s < \sqrt{2}$ from the solid-angle
trapping integral via the fundamental theorem of calculus. -/
theorem trappingProbSquareRod_intermediate {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < Real.sqrt 2) :
    trappingProbSquareRod s =
      1 - (2 / Real.pi) *
        (Real.arccos (1 - s ^ 2) - Real.sqrt (1 - 1 / s ^ 2) * Real.arccos (3 - 2 * s ^ 2)) := by
  have hnot : ¬ s < 1 := not_lt.mpr hs1
  rw [trappingProbSquareRod_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  rcases eq_or_lt_of_le hs1 with rfl | hs1_gt
  · have heq : EqOn
        (fun ψ ↦ ∫ α in (0 : ℝ)..(Real.arcsin (min 1 (Real.cos (criticalAngle 1) / Real.cos ψ))),
          Real.sin α) (fun _ ↦ 0) (uIcc 0 (Real.pi / 4)) := fun ψ _ ↦ by
      simp [criticalAngle_one]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    simp [Real.pi_ne_zero]
  · set r := 1 / s
    set c := Real.cos (criticalAngle s)
    have hs_pos : 0 < s := by positivity
    have hc_eq : c = Real.sqrt (1 - 1 / s ^ 2) := cos_criticalAngle hs1
    have hc0 : 0 ≤ c := by rw [hc_eq]; exact Real.sqrt_nonneg _
    have h1s_nonneg : 0 ≤ 1 - 1 / s ^ 2 := by
      have : 1 / s ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
      linarith
    have hc_sq : c ^ 2 + r ^ 2 = 1 := by
      rw [hc_eq, Real.sq_sqrt h1s_nonneg]; dsimp only [r]; ring
    have hs_sq_hi : s ^ 2 < 2 := by
      have h := pow_lt_pow_left₀ hs2 hs_pos.le (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by norm_num)] at h
    have hc_le : c ≤ Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four, Real.sqrt_div_self, ← one_div, hc_eq]
      have : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      rw [this]
      refine Real.sqrt_le_sqrt ?_
      have : 1 / 2 < 1 / s ^ 2 := (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
      linarith
    rw [(squareRod_sub_integral hc0 hc_sq (by linarith [Real.pi_pos]) le_rfl hc_le).2,
      Real.sin_pi_div_four, Real.sqrt_div_self, ← one_div]
    have hr_pos : 0 < r := by positivity
    have hr_lt1 : r < 1 := (div_lt_one hs_pos).mpr hs1_gt
    have hu₁_lt_r : 1 / Real.sqrt 2 < r := by
      dsimp only [r]; rw [div_lt_div_iff₀ (by positivity) hs_pos, one_mul, one_mul]; exact hs2
    have hftc :
        (∫ u in (0 : ℝ)..(1 / Real.sqrt 2), Real.sqrt (r ^ 2 - u ^ 2) / (1 - u ^ 2)) =
          cubeAntideriv r (1 / Real.sqrt 2) - cubeAntideriv r 0 := by
      refine integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_) (ContinuousOn.intervalIntegrable ?_)
      · rw [uIcc_of_le (by positivity)] at hu
        have habs : |u| < r := by rw [abs_of_nonneg hu.1]; exact hu.2.trans_lt hu₁_lt_r
        exact hasDerivAt_cubeAntideriv hr_pos hr_lt1 habs
      · intro u hu
        rw [uIcc_of_le (by positivity)] at hu
        have hu_lt1 : u < 1 := (hu.2.trans_lt hu₁_lt_r).trans hr_lt1
        have hden_ne : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1]
        exact (Continuous.continuousAt (by fun_prop)).continuousWithinAt.div
          (Continuous.continuousAt (by fun_prop)).continuousWithinAt hden_ne
    have h0 : cubeAntideriv r 0 = 0 := by simp [cubeAntideriv]
    rw [hftc, h0, sub_zero]
    dsimp only [r]
    rw [eval_cubeAntideriv_u₁ hs1_gt hs2]
    have ha1 : Real.arccos (1 - s ^ 2) = Real.pi / 2 + Real.arcsin (s ^ 2 - 1) := by
      rw [Real.arccos_eq_pi_div_two_sub_arcsin]
      have hneg : 1 - s ^ 2 = -(s ^ 2 - 1) := by ring
      rw [hneg, Real.arcsin_neg]; ring
    have ha2 : Real.arccos (3 - 2 * s ^ 2) = Real.pi / 2 + Real.arcsin (2 * s ^ 2 - 3) := by
      rw [Real.arccos_eq_pi_div_two_sub_arcsin]
      have hneg : 3 - 2 * s ^ 2 = -(2 * s ^ 2 - 3) := by ring
      rw [hneg, Real.arcsin_neg]; ring
    rw [ha1, ha2]
    field_simp [Real.pi_ne_zero]; ring

/-- Exact evaluation of `trappingProbSquareRod s` for $s \ge \sqrt{2}$ from the solid-angle
trapping integral via the fundamental theorem of calculus. -/
theorem trappingProbSquareRod_of_sqrt_two_le {s : ℝ} (hs : Real.sqrt 2 ≤ s) :
    trappingProbSquareRod s = 1 - 2 * (1 - Real.cos (criticalAngle s)) := by
  have h1_sqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs1 : 1 ≤ s := h1_sqrt2.le.trans hs
  have hs1_gt : 1 < s := h1_sqrt2.trans_le hs
  have hnot : ¬ s < 1 := not_lt.mpr hs1
  rw [trappingProbSquareRod_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  set θc := criticalAngle s
  set r := 1 / s
  set c := Real.cos θc
  have hs_pos : 0 < s := by positivity
  have hθc_pos : 0 < θc := criticalAngle_pos hs1
  have hθc_le : θc ≤ Real.pi / 4 := criticalAngle_le_pi_div_four hs
  have hc_eq : c = Real.sqrt (1 - 1 / s ^ 2) := cos_criticalAngle hs1
  have hc0 : 0 ≤ c := by rw [hc_eq]; exact Real.sqrt_nonneg _
  have hr_eq : Real.sin θc = r := sin_criticalAngle hs1
  have h1s_nonneg : 0 ≤ 1 - 1 / s ^ 2 := by
    have : 1 / s ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  have hc_sq : c ^ 2 + r ^ 2 = 1 := by
    rw [hc_eq, Real.sq_sqrt h1s_nonneg]; dsimp only [r]; ring
  obtain ⟨hint1, hval1⟩ := squareRod_sub_integral hc0 hc_sq hθc_pos.le hθc_le le_rfl
  have heq2 : EqOn
      (fun ψ ↦ ∫ α in (0 : ℝ)..(Real.arcsin (min 1 (c / Real.cos ψ))), Real.sin α)
      (fun _ ↦ 1) (uIcc θc (Real.pi / 4)) := by
    intro ψ hψ
    rw [uIcc_of_le hθc_le] at hψ
    have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθc_pos, hψ.1, Real.pi_pos], by linarith [hψ.2, Real.pi_pos]⟩
    have hcos_le : Real.cos ψ ≤ c :=
      Real.cos_le_cos_of_nonneg_of_le_pi hθc_pos.le (by linarith [hψ.2, Real.pi_pos]) hψ.1
    have hge1 : 1 ≤ c / Real.cos ψ := (one_le_div hcos_pos).mpr hcos_le
    dsimp only
    rw [min_eq_left hge1, Real.arcsin_one, integral_sin_eq_sub, Real.cos_zero, Real.cos_pi_div_two,
      sub_zero]
  have hint2 : IntervalIntegrable
      (fun ψ ↦ ∫ α in (0 : ℝ)..(Real.arcsin (min 1 (c / Real.cos ψ))), Real.sin α)
      volume θc (Real.pi / 4) :=
    (intervalIntegrable_const (c := (1 : ℝ))).congr (fun ψ hψ ↦ (heq2 (uIoc_subset_uIcc hψ)).symm)
  rw [← integral_add_adjacent_intervals hint1 hint2, hval1,
    intervalIntegral.integral_congr heq2, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    hr_eq]
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := (div_lt_one hs_pos).mpr hs1_gt
  rw [integral_cubeAntideriv_full hr_pos hr_lt1]
  have hsqrt_c : Real.sqrt (1 - r ^ 2) = c := by rw [hc_eq]; dsimp only [r]; rw [one_div_pow]
  rw [hsqrt_c]
  field_simp [Real.pi_ne_zero]; ring

/-- Zero-scattering mean path length $\langle L_{\mathrm{square\,rod}}^0(a, s) \rangle =
(1 - P_T(s)) a s^2$ inside an infinite 3D square rod of base $a \times a$ and relative
refractive index $s$. -/
noncomputable def squareRodZeroScatteringMeanPath (a s : ℝ) : ℝ :=
  (1 - trappingProbSquareRod s) * (a * s ^ 2)

@[simp]
theorem squareRodZeroScatteringMeanPath_apply (a s : ℝ) :
    squareRodZeroScatteringMeanPath a s = (1 - trappingProbSquareRod s) * (a * s ^ 2) := by rfl

theorem squareRodZeroScatteringMeanPath_def :
    squareRodZeroScatteringMeanPath = fun a s ↦ (1 - trappingProbSquareRod s) * (a * s ^ 2) := by
  ext a s; rfl

/-- Regime 1 ($1 \le s < \sqrt{2}$, repaired Eq. (31)): exact zero-scattering mean path length
in an infinite square rod of base $a \times a$. -/
theorem squareRodZeroScatteringMeanPath_intermediate {a s : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s < Real.sqrt 2) :
    squareRodZeroScatteringMeanPath a s =
      (2 * a * s ^ 2 / Real.pi) *
        (Real.arccos (1 - s ^ 2) - Real.sqrt (1 - 1 / s ^ 2) * Real.arccos (3 - 2 * s ^ 2)) := by
  rw [squareRodZeroScatteringMeanPath_apply, trappingProbSquareRod_intermediate hs1 hs2]
  field_simp [Real.pi_ne_zero]; ring

/-- Regime 2 ($s \ge \sqrt{2}$, repaired Eq. (32)): every entering ray undergoes TIR off the
lateral faces and exits out the opposite face with chord length $a / \cos\theta_2$. -/
theorem squareRodZeroScatteringMeanPath_sqrt_two_le {a s : ℝ} (hs : Real.sqrt 2 ≤ s) :
    squareRodZeroScatteringMeanPath a s = 2 * a * s ^ 2 * (1 - Real.sqrt (1 - 1 / s ^ 2)) := by
  have h1_sqrt2 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs1 : 1 ≤ s := h1_sqrt2.trans hs
  rw [squareRodZeroScatteringMeanPath_apply, trappingProbSquareRod_of_sqrt_two_le hs,
    cos_criticalAngle hs1]
  ring

/-- Direct angular integration `internalAngleAvg3D s (fun θ₂ ↦ a / Real.cos θ₂)` for
$s \ge \sqrt{2}$ agrees with `squareRodZeroScatteringMeanPath a s`. -/
theorem squareRodZeroScatteringMeanPath_eq_internalAngleAvg3D {a s : ℝ} (hs : Real.sqrt 2 ≤ s) :
    internalAngleAvg3D s (fun θ₂ ↦ a / Real.cos θ₂) =
      squareRodZeroScatteringMeanPath a s := by
  rw [cubeZeroScatteringMeanPath_eq_internalAngleAvg3D hs,
    cubeZeroScatteringMeanPath_sqrt_two_le hs,
    squareRodZeroScatteringMeanPath_sqrt_two_le hs]

/-- Continuity of `squareRodZeroScatteringMeanPath a` at $s = \sqrt{2}$. -/
theorem squareRodZeroScatteringMeanPath_continuousAt_sqrt_two (a : ℝ) :
    ContinuousAt (squareRodZeroScatteringMeanPath a) (Real.sqrt 2) := by
  set s₁ := Real.sqrt 2
  have hs₁_sq : s₁ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1_lt_s₁ : 1 < s₁ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsub_half : 1 - 1 / (2 : ℝ) = (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hval : squareRodZeroScatteringMeanPath a s₁ = 4 * a * (1 - 1 / Real.sqrt 2) := by
    rw [squareRodZeroScatteringMeanPath_sqrt_two_le le_rfl, hs₁_sq, hsub_half,
      Real.sqrt_sq (by positivity)]; ring
  let g₁ : ℝ → ℝ := fun s ↦ (2 * a * s ^ 2 / Real.pi) *
    (Real.arccos (1 - s ^ 2) - Real.sqrt (1 - 1 / s ^ 2) * Real.arccos (3 - 2 * s ^ 2))
  let g₂ : ℝ → ℝ := fun s ↦ 2 * a * s ^ 2 * (1 - Real.sqrt (1 - 1 / s ^ 2))
  have hg₁ : ContinuousAt g₁ s₁ := by dsimp only [g₁]; fun_prop (disch := positivity)
  have hg₂ : ContinuousAt g₂ s₁ := by dsimp only [g₂]; fun_prop (disch := positivity)
  have hg₁_val : g₁ s₁ = 4 * a * (1 - 1 / Real.sqrt 2) := by
    dsimp only [g₁]; rw [hs₁_sq]
    have h1 : (1 : ℝ) - 2 = -1 := by norm_num
    have h2 : 3 - 2 * (2 : ℝ) = -1 := by norm_num
    rw [h1, h2, hsub_half, Real.arccos_neg_one, Real.sqrt_sq (by positivity)]
    field_simp [Real.pi_ne_zero]; ring
  have hg₂_val : g₂ s₁ = 4 * a * (1 - 1 / Real.sqrt 2) := by
    dsimp only [g₂]; rw [hs₁_sq, hsub_half, Real.sqrt_sq (by positivity)]; ring
  rw [Metric.continuousAt_iff] at hg₁ hg₂ ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := hg₁ ε hε
  obtain ⟨δ₂, hδ₂, h2⟩ := hg₂ ε hε
  refine ⟨min (min δ₁ δ₂) (s₁ - 1), lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr h1_lt_s₁), ?_⟩
  intro s hs
  by_cases hge : s₁ ≤ s
  · calc dist (squareRodZeroScatteringMeanPath a s) (squareRodZeroScatteringMeanPath a s₁)
        = dist (g₂ s) (g₂ s₁) := by
          rw [squareRodZeroScatteringMeanPath_sqrt_two_le hge, hval, hg₂_val]
      _ < ε := h2 (lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_right _ _)))
  · push Not at hge
    have h1_le : 1 ≤ s := by
      have habs := lt_of_lt_of_le hs (min_le_right _ _)
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hge), neg_sub] at habs; linarith
    calc dist (squareRodZeroScatteringMeanPath a s) (squareRodZeroScatteringMeanPath a s₁)
        = dist (g₁ s) (g₁ s₁) := by
          rw [squareRodZeroScatteringMeanPath_intermediate h1_le hge, hval, hg₁_val]
      _ < ε := h1 (lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_left _ _)))

/-- Counterexample showing that Eq. (31) of Sec. S.VII misses a factor of $2$: at $s = 1$
(non-refractive index-matched square rod), the exact zero-scattering mean path length equals
the mean chord length $a$, whereas Eq. (31) evaluates to $a / 2$. -/
theorem squareRod_eq31_counterexample {a : ℝ} (ha : a ≠ 0) :
    let eq31 := (a * (1 : ℝ) ^ 2 / Real.pi) *
      (Real.arccos (1 - (1 : ℝ) ^ 2) -
        Real.sqrt (1 - 1 / (1 : ℝ) ^ 2) * Real.arccos (3 - 2 * (1 : ℝ) ^ 2))
    squareRodZeroScatteringMeanPath a 1 = a ∧ eq31 = a / 2 ∧
      eq31 ≠ squareRodZeroScatteringMeanPath a 1 := by
  intro eq31
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hexact : squareRodZeroScatteringMeanPath a 1 = a := by
    rw [squareRodZeroScatteringMeanPath_intermediate le_rfl h1_lt_sqrt2]
    norm_num; field_simp [Real.pi_ne_zero]
  have heq : eq31 = a / 2 := by
    dsimp only [eq31]; norm_num; field_simp [Real.pi_ne_zero]
  refine ⟨hexact, heq, ?_⟩
  rw [hexact, heq]; intro h; apply ha; linarith

/-- Counterexample showing that Eq. (32) of Sec. S.VII misses a factor of $2$: at $s = 2$,
the exact zero-scattering mean path length is $8a(1 - \sqrt{3}/2)$, whereas Eq. (32)
evaluates to $4a(1 - \sqrt{3}/2)$. -/
theorem squareRod_eq32_counterexample {a : ℝ} (ha : a ≠ 0) :
    let eq32 := a * (2 : ℝ) ^ 2 * (1 - Real.sqrt (1 - 1 / (2 : ℝ) ^ 2))
    squareRodZeroScatteringMeanPath a 2 = 8 * a * (1 - Real.sqrt 3 / 2) ∧
    eq32 = 4 * a * (1 - Real.sqrt 3 / 2) ∧
    eq32 ≠ squareRodZeroScatteringMeanPath a 2 := by
  intro eq32
  have hsqrt4 : Real.sqrt 4 = 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hsqrt2_le_2 : Real.sqrt 2 ≤ 2 := by
    linarith [Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)]
  have hsqrt34 : Real.sqrt (1 - 1 / (2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    have hsub : 1 - 1 / (2 : ℝ) ^ 2 = 3 / 4 := by norm_num
    rw [hsub, Real.sqrt_div (by norm_num), hsqrt4]
  have hexact : squareRodZeroScatteringMeanPath a 2 = 8 * a * (1 - Real.sqrt 3 / 2) := by
    rw [squareRodZeroScatteringMeanPath_sqrt_two_le hsqrt2_le_2, hsqrt34]; ring
  have heq : eq32 = 4 * a * (1 - Real.sqrt 3 / 2) := by
    dsimp only [eq32]; rw [hsqrt34]; ring
  refine ⟨hexact, heq, ?_⟩
  rw [hexact, heq]
  have hpos : 0 < 1 - Real.sqrt 3 / 2 := by
    linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 4)]
  intro h
  rcases mul_eq_zero.mp (by linarith : 4 * a * (1 - Real.sqrt 3 / 2) = 0) with h4a | h0
  · exact ha (by linarith)
  · linarith

end

end Papers.arxiv_2107_05308
