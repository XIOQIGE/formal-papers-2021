module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -F. Pommaret, "How Many Structure
   Constants Do Exist in Riemannian Geometry", arXiv:2105.15126 (v1),
   https://arxiv.org/abs/2105.15126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_15126.PlanarNonTensorial
public import Papers.arxiv_2105_15126.RiemannianCurvature

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2105_15126.RiemannianProlongation

/-!
# Poincaré Half-Plane Witness and Split-Metric Equivalence (Remark 3.2)

This module formalizes concrete non-vacuity metric models and Remark 3.2 of Section 3 of
J.-F. Pommaret, *How Many Structure Constants Do Exist in Riemannian Geometry*
(`arXiv:2105.15126v1`):

1. **Poincaré upper half-plane metric**: `poincareHalfPlaneMetric` ($\omega(x) =
   (x_2)^{-2}((dx^1)^2 + (dx^2)^2)$), its Christoffel symbols
   `poincareHalfPlaneMetric_coordChristoffel`, constant negative Ricci curvature $c_1 = -1$
   (`poincareHalfPlaneMetric_coordRicci`), and the full Vessiot witness
   `poincareHalfPlaneMetric_vessiot_witness` on $\{x \mid 0 < x_2\}$.
2. **Remark 3.2 (split-metric equivalence)**: `splitFlatMetric` ($\det = -1$) and
   `splitMetricOfTriple` associated with an Example 2.2 section $(\omega_1, \omega_2, \omega_3)$,
   identification of `pullbackMetric (fun _ ↦ splitFlatMetric) y` with `invPhi1`–`invPhi3`
   (`pullbackMetric_splitFlatMetric_eq_ex22_invariants`,
   `ex22_invariants_iff_splitFlatMetric_pullback`), determinant law $-\Delta^2$
   (`det_pullbackMetric_splitFlatMetric`), equivalence of Killing Medolaghi systems with
   `ex22Omega1`–`ex22Omega3` (`killingMedolaghi_splitMetricOfTriple_eq_zero_iff`), compatibility
   condition $d_{11}\Omega_{22} + d_{22}\Omega_{11} - 2 d_{12}\Omega_{12} = 0$
   (`killingMedolaghi_splitFlatMetric_cc`), and impossibility of pulling back `splitFlatMetric` to
   `euclidMetric2` (`no_pullback_splitFlatMetric_eq_euclidMetric2`).

## Main declarations

- `poincareHalfPlaneMetric`, `poincareHalfPlaneMetric_def`, `poincareHalfPlaneMetric_apply`,
  `poincareHalfPlaneMetric_isSymm`, `poincareHalfPlaneMetric_det`,
  `poincareHalfPlaneMetric_coordChristoffel`, `poincareHalfPlaneMetric_coordRicci`,
  `poincareHalfPlaneMetric_vessiot_witness`
- `splitFlatMetric`, `splitFlatMetric_def`, `splitFlatMetric_apply`, `splitFlatMetric_isSymm`,
  `det_splitFlatMetric`
- `splitMetricOfTriple`, `splitMetricOfTriple_def`, `splitMetricOfTriple_apply`,
  `splitMetricOfTriple_isSymm`, `det_splitMetricOfTriple`
- `pullbackMetric_splitFlatMetric_entries`, `pullbackMetric_splitFlatMetric_eq_ex22_invariants`,
  `ex22_invariants_iff_splitFlatMetric_pullback`, `det_pullbackMetric_splitFlatMetric`
- `killingMedolaghi_splitMetricOfTriple_entries`,
  `killingMedolaghi_splitMetricOfTriple_eq_zero_iff`, `killingMedolaghi_splitFlatMetric_entries`,
  `killingMedolaghi_splitFlatMetric_cc`, `no_pullback_splitFlatMetric_eq_euclidMetric2`

## Source correspondence

Read against `main.tex` (`arXiv:2105.15126v1`):
- Section 3 (`main.tex:237–242`): constant-curvature non-vacuity witness ($c_1 = -1, c_2 = 0$) via
  the Poincaré half-plane metric.
- Section 3, Remark 3.2 (`main.tex:245–251`): identification of Example 2.2 with the flat split
  metric of determinant $-1$, second-order linearized CC, and determinant obstruction
  $\Delta^2 = -1$ against `euclidMetric2`.

## Formalization Notes

None. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_15126

open Filter Set Topology
open scoped Matrix

/-! ### 1. Poincaré upper half-plane metric witness ($c_1 = -1$, $c_2 = 0$) -/

/-- Poincaré upper half-plane metric $\omega(x) = (x_2)^{-2}((dx^1)^2 + (dx^2)^2)$ of constant
negative curvature $c_1 = -1$. -/
noncomputable def poincareHalfPlaneMetric (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (x 1)⁻¹ ^ 2 • euclidMetric2

/-- Definitional unfolding of `poincareHalfPlaneMetric`. -/
theorem poincareHalfPlaneMetric_def :
    poincareHalfPlaneMetric = fun x ↦ (x 1)⁻¹ ^ 2 • euclidMetric2 := by rfl

/-- Entry evaluation of `poincareHalfPlaneMetric`. -/
@[simp] theorem poincareHalfPlaneMetric_apply (x : Fin 2 → ℝ) (i j : Fin 2) :
    poincareHalfPlaneMetric x i j = if i = j then (x 1)⁻¹ ^ 2 else 0 := by
  simp [poincareHalfPlaneMetric_def, Matrix.smul_apply, euclidMetric2_apply, smul_eq_mul]

/-- Symmetry of `poincareHalfPlaneMetric`. -/
theorem poincareHalfPlaneMetric_isSymm (x : Fin 2 → ℝ) : (poincareHalfPlaneMetric x).IsSymm := by
  ext i j; simp [poincareHalfPlaneMetric_apply, eq_comm]

/-- Determinant of `poincareHalfPlaneMetric`: $\det\omega(x) = (x_2)^{-4}$. -/
theorem poincareHalfPlaneMetric_det (x : Fin 2 → ℝ) :
    (poincareHalfPlaneMetric x).det = (x 1)⁻¹ ^ 4 := by
  rw [poincareHalfPlaneMetric_def, Matrix.det_smul, Fintype.card_fin, euclidMetric2_def,
    Matrix.det_one, mul_one]; ring

private noncomputable def poincareConn (y : Fin 2 → ℝ) (k i j : Fin 2) : ℝ :=
  match k, i, j with
  | 0, 0, 1 | 0, 1, 0 | 1, 1, 1 => -(y 1)⁻¹ | 1, 0, 0 => (y 1)⁻¹ | _, _, _ => 0

private lemma riemPartial_poincareScale {x : Fin 2 → ℝ} (hx1 : x 1 ≠ 0) :
    (riemPartial 0 (fun y ↦ (y 1)⁻¹ ^ 2) x = 0 ∧
      riemPartial 1 (fun y ↦ (y 1)⁻¹ ^ 2) x = -2 * (x 1 ^ 3)⁻¹) ∧
    (riemPartial 0 (fun y ↦ (y 1)⁻¹) x = 0 ∧
      riemPartial 1 (fun y ↦ (y 1)⁻¹) x = -(x 1 ^ 2)⁻¹) := by
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let inv1 : (Fin 2 → ℝ) → ℝ := fun y ↦ (y 1)⁻¹
  have hinv1 : DifferentiableAt ℝ inv1 x := p1.differentiableAt.inv hx1
  have hinv_d (i : Fin 2) : riemPartial i inv1 x = if i = 1 then -(x 1 ^ 2)⁻¹ else 0 := by
    have hfd := (hasDerivAt_inv hx1).comp_hasFDerivAt x p1.hasFDerivAt
    rw [riemPartial_apply, show inv1 = Inv.inv ∘ p1 from rfl, hfd.fderiv, smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Pi.single_apply]; fin_cases i <;> simp
  have hsq (i : Fin 2) : riemPartial i (fun y ↦ (y 1)⁻¹ ^ 2) x =
      2 * (x 1)⁻¹ * riemPartial i inv1 x := by
    rw [show (fun y : Fin 2 → ℝ ↦ (y 1)⁻¹ ^ 2) = fun y ↦ inv1 y * inv1 y from
      funext fun _ ↦ pow_two _, riemPartial_mul i hinv1 hinv1]; ring
  exact ⟨⟨by rw [hsq 0, hinv_d 0]; simp,
      by rw [hsq 1, hinv_d 1]; simp only [↓reduceIte]; field_simp [hx1]⟩, hinv_d 0, hinv_d 1⟩

private lemma riemPartial_poincareMetric {x : Fin 2 → ℝ} (hx1 : x 1 ≠ 0) (r a b : Fin 2) :
    riemPartial r (fun y ↦ poincareHalfPlaneMetric y a b) x =
      if a = b ∧ r = 1 then -2 * (x 1 ^ 3)⁻¹ else 0 := by
  have hsc := (riemPartial_poincareScale hx1).1
  by_cases hab : a = b
  · rw [show (fun y ↦ poincareHalfPlaneMetric y a b) = fun y ↦ (y 1)⁻¹ ^ 2 from
      funext fun y ↦ by simp only [poincareHalfPlaneMetric_apply, hab, ↓reduceIte]]
    fin_cases r
    · change riemPartial 0 _ x = if a = b ∧ (0 : Fin 2) = 1 then _ else _
      rw [hsc.1]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by decide)).symm
    · change riemPartial 1 _ x = if a = b ∧ (1 : Fin 2) = 1 then _ else _
      rw [hsc.2]; exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hab, rfl⟩ h).symm
  · rw [show (fun y ↦ poincareHalfPlaneMetric y a b) = fun _ ↦ 0 from
      funext fun y ↦ by simp only [poincareHalfPlaneMetric_apply, hab, ↓reduceIte],
      riemPartial_const]; simp [hab]

/-- Explicit Christoffel symbols of `poincareHalfPlaneMetric` on `x 1 ≠ 0`. -/
theorem poincareHalfPlaneMetric_coordChristoffel {x : Fin 2 → ℝ} (hx1 : x 1 ≠ 0) (k i j : Fin 2) :
    coordChristoffel poincareHalfPlaneMetric x k i j =
      match k, i, j with
      | 0, 0, 1 => -(x 1)⁻¹ | 0, 1, 0 => -(x 1)⁻¹
      | 1, 0, 0 => (x 1)⁻¹  | 1, 1, 1 => -(x 1)⁻¹ | _, _, _ => 0 := by
  have hinv : (poincareHalfPlaneMetric x)⁻¹ = x 1 ^ 2 • euclidMetric2 := by
    have : Invertible ((x 1)⁻¹ ^ 2) := invertibleOfNonzero (pow_ne_zero 2 (inv_ne_zero hx1))
    rw [poincareHalfPlaneMetric_def, euclidMetric2_def,
      Matrix.inv_smul (1 : Matrix (Fin 2) (Fin 2) ℝ) ((x 1)⁻¹ ^ 2) (by simp), inv_one,
      invOf_eq_inv, inv_pow, inv_inv]
  simp only [coordChristoffel_apply, hinv, Matrix.smul_apply, smul_eq_mul, euclidMetric2_apply,
    riemPartial_poincareMetric hx1, Fin.sum_univ_two]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp [hx1]

/-- Constant negative curvature of `poincareHalfPlaneMetric` on `x 1 ≠ 0`:
`coordRicci (coordChristoffel poincareHalfPlaneMetric) x i j =`
`(-1) * poincareHalfPlaneMetric x i j`. -/
theorem poincareHalfPlaneMetric_coordRicci {x : Fin 2 → ℝ} (hx1 : x 1 ≠ 0) (i j : Fin 2) :
    coordRicci (coordChristoffel poincareHalfPlaneMetric) x i j =
      (-1 : ℝ) * poincareHalfPlaneMetric x i j := by
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hγ_eq (k a b) : (fun y ↦ coordChristoffel poincareHalfPlaneMetric y k a b) =ᶠ[𝓝 x]
      fun y ↦ poincareConn y k a b :=
    (p1.continuous.continuousAt.eventually_ne hx1).mono fun y hy ↦
      (poincareHalfPlaneMetric_coordChristoffel hy k a b).trans
        (by fin_cases k <;> fin_cases a <;> fin_cases b <;> rfl)
  have hρ_eq : coordRicci (coordChristoffel poincareHalfPlaneMetric) x i j =
      coordRicci poincareConn x i j := by
    simp only [coordRicci_apply, coordRiemann_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [riemPartial_congr_nhds r (hγ_eq r i j), riemPartial_congr_nhds j (hγ_eq r i r)]
    simp_rw [fun k a b ↦ (hγ_eq k a b).self_of_nhds]
  have hsc := (riemPartial_poincareScale hx1).2
  have hneg (c : Fin 2) : riemPartial c (fun y ↦ -(y 1)⁻¹) x =
      if c = 1 then (x 1 ^ 2)⁻¹ else 0 := by
    rw [show (fun y : Fin 2 → ℝ ↦ -(y 1)⁻¹) = fun y ↦ (-1 : ℝ) * (y 1)⁻¹ from
        funext fun _ ↦ by ring,
      riemPartial_const_mul c (-1)
        (show DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ (y 1)⁻¹) x from p1.differentiableAt.inv hx1)]
    fin_cases c <;> first | (change (-1 : ℝ) * riemPartial 0 _ x = _; rw [hsc.1]; simp) |
      (change (-1 : ℝ) * riemPartial 1 _ x = _; rw [hsc.2]; simp)
  have hd_pc (c k a b : Fin 2) : riemPartial c (fun y ↦ poincareConn y k a b) x =
      match k, a, b, c with
      | 0, 0, 1, 1 | 0, 1, 0, 1 | 1, 1, 1, 1 => (x 1 ^ 2)⁻¹
      | 1, 0, 0, 1 => -(x 1 ^ 2)⁻¹ | _, _, _, _ => 0 := by
    fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> dsimp only [poincareConn] <;>
      first | exact (hneg 1).trans (by simp) | exact (hneg 0).trans (by simp) |
        exact hsc.2 | exact hsc.1 | exact riemPartial_const _ 0 x
  rw [hρ_eq]; simp only [coordRicci_apply, coordRiemann_apply, Fin.sum_univ_two, hd_pc]
  fin_cases i <;> fin_cases j <;> simp [poincareConn]

/-- Non-vacuity witness for `poincareHalfPlaneMetric` on `{x | 0 < x 1}`: all hypotheses of both
Vessiot structure equations and Levi-Civita elimination hold with `c₁ = -1` and `c₂ = 0`, together
with the nontrivial Killing field `ξ y = ![1, 0]`. -/
theorem poincareHalfPlaneMetric_vessiot_witness :
    let U : Set (Fin 2 → ℝ) := {x | 0 < x 1}
    let ω := poincareHalfPlaneMetric
    let γ := coordChristoffel ω
    let ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![1, 0]
    IsOpen U ∧ IsPreconnected U ∧ (![0, 1] : Fin 2 → ℝ) ∈ U ∧
    (∀ x ∈ U, (ω x).IsSymm) ∧ (∀ x ∈ U, 0 < (ω x).det) ∧
    (∀ x ∈ U, ∀ a b, ContDiffAt ℝ 2 (fun y ↦ ω y a b) x) ∧
    (∀ x ∈ U, ∀ i j,
      (1 / 2 : ℝ) * (coordRicci γ x i j + coordRicci γ x j i) = (-1) * ω x i j) ∧
    (∀ x ∈ U, (1 / 2 : ℝ) * coordSkewRicci γ x 0 1 = 0 * Real.sqrt (ω x).det) ∧
    (∀ x ∈ U, ∀ i j, killingMedolaghi ω ξ x i j = 0) ∧ ξ ![0, 1] ≠ 0 := by
  intro U ω γ ξ
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    change 0 < a * x 1 + b * y 1; rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa [U] using hy
    · linarith [mul_pos ha_pos hx, mul_nonneg hb hy.le]
  have hc2 (x) (hx : x ∈ U) (a b) : ContDiffAt ℝ 2 (fun y ↦ ω y a b) x := by
    have hp1 : ContDiffAt ℝ 2 (fun y : Fin 2 → ℝ ↦ y 1) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt
    rw [show (fun y ↦ ω y a b) = fun y ↦ if a = b then (y 1)⁻¹ ^ 2 else 0 from
      funext fun y ↦ poincareHalfPlaneMetric_apply y a b]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; exact (hp1.inv hx.ne').pow 2
    · simp only [hab, ↓reduceIte]; exact contDiffAt_const
  have hkill (x) (hx : x ∈ U) (i j) : killingMedolaghi ω ξ x i j = 0 := by
    have hξd (c k : Fin 2) : riemPartial c (fun y ↦ ξ y k) x = 0 := by
      fin_cases k <;> exact riemPartial_const c _ x
    dsimp only [ω]; simp only [killingMedolaghi_apply, hξd, mul_zero, zero_add,
      Fin.sum_univ_two, riemPartial_poincareMetric hx.ne']
    fin_cases i <;> fin_cases j <;> simp [ξ]
  refine ⟨isOpen_lt continuous_const (continuous_apply 1), hU_conv.isPreconnected,
    by change (0 : ℝ) < (![0, 1] : Fin 2 → ℝ) 1; norm_num,
    fun x _ ↦ poincareHalfPlaneMetric_isSymm x,
    fun x hx ↦ by rw [poincareHalfPlaneMetric_det]; exact pow_pos (inv_pos.mpr hx) 4, hc2,
    fun x hx i j ↦ by dsimp only [ω]; rw [poincareHalfPlaneMetric_coordRicci hx.ne' i j,
      poincareHalfPlaneMetric_coordRicci hx.ne' j i,
      (poincareHalfPlaneMetric_isSymm x).apply j i]; ring,
    fun x hx ↦ by rw [coordSkewRicci_apply, poincareHalfPlaneMetric_coordRicci hx.ne' 0 1,
      poincareHalfPlaneMetric_coordRicci hx.ne' 1 0,
      (poincareHalfPlaneMetric_isSymm x).apply 0 1]; ring,
    hkill, fun h ↦ by have h0 := congrFun h 0; simp [ξ] at h0⟩

/-! ### 2. Remark 3.2: Split-metric equivalence with Example 2.2 and Euclidean non-equivalence -/

/-- The flat split metric $\omega_{00} = 0, \omega_{11} = 0, \omega_{01} = \omega_{10} = 1$
(`main.tex:251`), having $\det\omega = -1 < 0$. -/
def splitFlatMetric : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional unfolding of `splitFlatMetric`. -/
theorem splitFlatMetric_def :
    splitFlatMetric = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 := by rfl

/-- Entry evaluation of `splitFlatMetric`. -/
@[simp] theorem splitFlatMetric_apply (i j : Fin 2) :
    splitFlatMetric i j = if i = j then 0 else 1 := by rfl

/-- Symmetry of `splitFlatMetric`. -/
theorem splitFlatMetric_isSymm : splitFlatMetric.IsSymm := by
  ext i j; simp [splitFlatMetric_apply, eq_comm]

/-- Determinant of `splitFlatMetric`: $\det\omega = -1$. -/
theorem det_splitFlatMetric : splitFlatMetric.det = -1 := by
  rw [Matrix.det_fin_two]; simp [splitFlatMetric_apply]

/-- Metric associated to an Example 2.2 section triple $(\omega_1, \omega_2, \omega_3)$
(`main.tex:249`): $\omega_{00} = 2\omega_2\omega_3$, $\omega_{11} = 2\omega_1\omega_3$, and
$\omega_{01} = \omega_{10} = \omega_3(1 + \omega_1\omega_2)$. -/
def splitMetricOfTriple (ω₁ ω₂ ω₃ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 * ω₂ x * ω₃ x | 1, 1 => 2 * ω₁ x * ω₃ x | _, _ => ω₃ x * (1 + ω₁ x * ω₂ x)

/-- Definitional unfolding of `splitMetricOfTriple`. -/
theorem splitMetricOfTriple_def (ω₁ ω₂ ω₃ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    splitMetricOfTriple ω₁ ω₂ ω₃ x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2 * ω₂ x * ω₃ x | 1, 1 => 2 * ω₁ x * ω₃ x | _, _ => ω₃ x * (1 + ω₁ x * ω₂ x) :=
  by rfl

/-- Entry evaluation of `splitMetricOfTriple`. -/
@[simp] theorem splitMetricOfTriple_apply (ω₁ ω₂ ω₃ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ)
    (i j : Fin 2) :
    splitMetricOfTriple ω₁ ω₂ ω₃ x i j = match i, j with
      | 0, 0 => 2 * ω₂ x * ω₃ x | 1, 1 => 2 * ω₁ x * ω₃ x | _, _ => ω₃ x * (1 + ω₁ x * ω₂ x) :=
  by rfl

/-- Symmetry of `splitMetricOfTriple`. -/
theorem splitMetricOfTriple_isSymm (ω₁ ω₂ ω₃ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    (splitMetricOfTriple ω₁ ω₂ ω₃ x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [splitMetricOfTriple_apply]

/-- Determinant of `splitMetricOfTriple`:
$\det(\omega) = -(\omega_3(1 - \omega_1\omega_2))^2$. -/
theorem det_splitMetricOfTriple (ω₁ ω₂ ω₃ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    (splitMetricOfTriple ω₁ ω₂ ω₃ x).det = -(ω₃ x * (1 - ω₁ x * ω₂ x)) ^ 2 := by
  rw [Matrix.det_fin_two]; simp [splitMetricOfTriple_apply]; ring

/-- Explicit pullback entries of `splitFlatMetric` (`main.tex:246–247`):
$\Phi_{00} = 2 \partial_0 y^0 \partial_0 y^1$, $\Phi_{11} = 2 \partial_1 y^0 \partial_1 y^1$, and
$\Phi_{01} = \Phi_{10} = \partial_0 y^0 \partial_1 y^1 + \partial_1 y^0 \partial_0 y^1$. -/
theorem pullbackMetric_splitFlatMetric_entries (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    pullbackMetric (fun _ ↦ splitFlatMetric) y x 0 0 =
        2 * riemPartial 0 (fun z ↦ y z 0) x * riemPartial 0 (fun z ↦ y z 1) x ∧
      pullbackMetric (fun _ ↦ splitFlatMetric) y x 1 1 =
        2 * riemPartial 1 (fun z ↦ y z 0) x * riemPartial 1 (fun z ↦ y z 1) x ∧
      pullbackMetric (fun _ ↦ splitFlatMetric) y x 0 1 =
        riemPartial 0 (fun z ↦ y z 0) x * riemPartial 1 (fun z ↦ y z 1) x +
          riemPartial 1 (fun z ↦ y z 0) x * riemPartial 0 (fun z ↦ y z 1) x ∧
      pullbackMetric (fun _ ↦ splitFlatMetric) y x 1 0 =
        pullbackMetric (fun _ ↦ splitFlatMetric) y x 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pullbackMetric_apply, Fin.sum_univ_two,
    splitFlatMetric_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, zero_add,
    add_zero] <;> ring

/-- Identification between `pullbackMetric (fun _ ↦ splitFlatMetric) y` and the Example 2.2
generating invariants `invPhi1`, `invPhi2`, `invPhi3` (`main.tex:246–247`). -/
theorem pullbackMetric_splitFlatMetric_eq_ex22_invariants
    (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ)
    (hy0 : partial2 0 (fun z ↦ y z 0) x ≠ 0) (hy1 : partial2 1 (fun z ↦ y z 1) x ≠ 0) :
    pullbackMetric (fun _ ↦ splitFlatMetric) y x 0 0 = 2 * invPhi2 y x * invPhi3 y x ∧
      pullbackMetric (fun _ ↦ splitFlatMetric) y x 1 1 = 2 * invPhi1 y x * invPhi3 y x ∧
      pullbackMetric (fun _ ↦ splitFlatMetric) y x 0 1 =
        invPhi3 y x * (1 + invPhi1 y x * invPhi2 y x) ∧
      pullbackMetric (fun _ ↦ splitFlatMetric) y x =
        splitMetricOfTriple (invPhi1 y) (invPhi2 y) (invPhi3 y) x := by
  have he := pullbackMetric_splitFlatMetric_entries y x
  simp only [← partial2_eq_riemPartial] at he
  have hm : pullbackMetric (fun _ ↦ splitFlatMetric) y x =
      splitMetricOfTriple (invPhi1 y) (invPhi2 y) (invPhi3 y) x := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, splitMetricOfTriple_apply, he.1, he.2.1,
        he.2.2.1, he.2.2.2, invPhi1_apply, invPhi2_apply, invPhi3_apply] <;>
      field_simp [hy0, hy1]
  exact ⟨by rw [hm]; simp, by rw [hm]; simp, by rw [hm]; simp, hm⟩

/-- Equivalence between the Example 2.2 normalized Lie form `(Φ¹, Φ², Φ³) = (0, 0, 1)` and the
split-flat metric Lie form `y^* splitFlatMetric = splitFlatMetric` (`main.tex:246–247`). -/
theorem ex22_invariants_iff_splitFlatMetric_pullback
    (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ)
    (hy0 : partial2 0 (fun z ↦ y z 0) x ≠ 0) (hy1 : partial2 1 (fun z ↦ y z 1) x ≠ 0) :
    (invPhi1 y x = 0 ∧ invPhi2 y x = 0 ∧ invPhi3 y x = 1) ↔
      pullbackMetric (fun _ ↦ splitFlatMetric) y x = splitFlatMetric := by
  have hpb := pullbackMetric_splitFlatMetric_eq_ex22_invariants y x hy0 hy1
  constructor
  · rintro ⟨h1, h2, h3⟩; rw [hpb.2.2.2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [splitMetricOfTriple_apply, splitFlatMetric_apply, h1, h2, h3] <;> norm_num
  · intro heq
    have h00 : 2 * invPhi2 y x * invPhi3 y x = 0 := by rw [← hpb.1, heq]; simp
    have h11 : 2 * invPhi1 y x * invPhi3 y x = 0 := by rw [← hpb.2.1, heq]; simp
    have h01 : invPhi3 y x * (1 + invPhi1 y x * invPhi2 y x) = 1 := by rw [← hpb.2.2.1, heq]; simp
    have h3ne : invPhi3 y x ≠ 0 := by rw [invPhi3_apply]; exact mul_ne_zero hy0 hy1
    have h2 : invPhi2 y x = 0 := by linarith [(mul_eq_zero.mp h00).resolve_right h3ne]
    have h1 : invPhi1 y x = 0 := by linarith [(mul_eq_zero.mp h11).resolve_right h3ne]
    exact ⟨h1, h2, by rwa [h1, h2, zero_mul, add_zero, mul_one] at h01⟩

/-- Determinant identity for the pullback of `splitFlatMetric` (`main.tex:251`):
$\Phi_{00}\Phi_{11} - \Phi_{01}^2 = -\Delta^2$. -/
theorem det_pullbackMetric_splitFlatMetric (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    (pullbackMetric (fun _ ↦ splitFlatMetric) y x).det = -(jacobianMat y x).det ^ 2 ∧
      pullbackMetric (fun _ ↦ splitFlatMetric) y x 0 0 *
          pullbackMetric (fun _ ↦ splitFlatMetric) y x 1 1 -
        pullbackMetric (fun _ ↦ splitFlatMetric) y x 0 1 ^ 2 = -(jacDet2 y x) ^ 2 := by
  have hdet : (pullbackMetric (fun _ ↦ splitFlatMetric) y x).det = -(jacobianMat y x).det ^ 2 := by
    rw [det_pullbackMetric, det_splitFlatMetric]; ring
  refine ⟨hdet, ?_⟩
  rw [jacDet2_eq_det_jacobianMat, ← hdet, Matrix.det_fin_two,
    (pullbackMetric_splitFlatMetric_entries y x).2.2.2]; ring

/-- Killing Medolaghi operator of `splitMetricOfTriple ω₁ ω₂ ω₃` expressed in terms of the
Example 2.2 Medolaghi operators `ex22Omega1`–`ex22Omega3` (`main.tex:249–250`). -/
theorem killingMedolaghi_splitMetricOfTriple_entries {ω₁ ω₂ ω₃ : (Fin 2 → ℝ) → ℝ}
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {x : Fin 2 → ℝ}
    (h1 : DifferentiableAt ℝ ω₁ x) (h2 : DifferentiableAt ℝ ω₂ x)
    (h3 : DifferentiableAt ℝ ω₃ x) :
    let Ω := killingMedolaghi (splitMetricOfTriple ω₁ ω₂ ω₃) ξ x
    let Ω1 := ex22Omega1 ω₁ ξ x
    let Ω2 := ex22Omega2 ω₂ ξ x
    let Ω3 := ex22Omega3 ω₁ ω₂ ω₃ ξ x
    Ω 0 0 = 2 * ω₃ x * Ω2 + 2 * ω₂ x * Ω3 ∧
      Ω 1 1 = 2 * ω₃ x * Ω1 + 2 * ω₁ x * Ω3 ∧
      Ω 0 1 = ω₂ x * ω₃ x * Ω1 + ω₁ x * ω₃ x * Ω2 + (1 + ω₁ x * ω₂ x) * Ω3 ∧
      Ω 1 0 = Ω 0 1 ∧
      (1 - ω₁ x * ω₂ x) * Ω3 =
        Ω 0 1 - (1 / 2 : ℝ) * ω₁ x * Ω 0 0 - (1 / 2 : ℝ) * ω₂ x * Ω 1 1 := by
  intro Ω Ω1 Ω2 Ω3
  have hd00 (r) : riemPartial r (fun y ↦ splitMetricOfTriple ω₁ ω₂ ω₃ y 0 0) x =
      2 * (riemPartial r ω₂ x * ω₃ x + ω₂ x * riemPartial r ω₃ x) := by
    rw [show (fun y ↦ splitMetricOfTriple ω₁ ω₂ ω₃ y 0 0) = fun y ↦ 2 * (ω₂ y * ω₃ y) from
      funext fun y ↦ by simp [mul_assoc], riemPartial_const_mul r 2 (h2.fun_mul h3),
      riemPartial_mul r h2 h3]
  have hd11 (r) : riemPartial r (fun y ↦ splitMetricOfTriple ω₁ ω₂ ω₃ y 1 1) x =
      2 * (riemPartial r ω₁ x * ω₃ x + ω₁ x * riemPartial r ω₃ x) := by
    rw [show (fun y ↦ splitMetricOfTriple ω₁ ω₂ ω₃ y 1 1) = fun y ↦ 2 * (ω₁ y * ω₃ y) from
      funext fun y ↦ by simp [mul_assoc], riemPartial_const_mul r 2 (h1.fun_mul h3),
      riemPartial_mul r h1 h3]
  have hd01 (r) : riemPartial r (fun y ↦ splitMetricOfTriple ω₁ ω₂ ω₃ y 0 1) x =
      riemPartial r ω₃ x * (1 + ω₁ x * ω₂ x) +
        ω₃ x * (riemPartial r ω₁ x * ω₂ x + ω₁ x * riemPartial r ω₂ x) := by
    rw [show (fun y ↦ splitMetricOfTriple ω₁ ω₂ ω₃ y 0 1) = fun y ↦ ω₃ y * (1 + ω₁ y * ω₂ y) from
        rfl, riemPartial_mul r h3 ((differentiableAt_const 1).fun_add (h1.fun_mul h2)),
      riemPartial_add r (differentiableAt_const 1) (h1.fun_mul h2), riemPartial_const, zero_add,
      riemPartial_mul r h1 h2]
  have hd10 (r) : riemPartial r (fun y ↦ splitMetricOfTriple ω₁ ω₂ ω₃ y 1 0) x =
      riemPartial r (fun y ↦ splitMetricOfTriple ω₁ ω₂ ω₃ y 0 1) x :=
    riemPartial_congr_nhds r (Filter.Eventually.of_forall fun y ↦
      (splitMetricOfTriple_isSymm ω₁ ω₂ ω₃ y).apply 0 1)
  have h00 : Ω 0 0 = 2 * ω₃ x * Ω2 + 2 * ω₂ x * Ω3 := by
    simp_rw [Ω, Ω2, Ω3, killingMedolaghi_apply, Fin.sum_univ_two, hd00, splitMetricOfTriple_apply,
      ex22Omega2_apply, ex22Omega3_apply, partial2_eq_riemPartial]; ring
  have h11 : Ω 1 1 = 2 * ω₃ x * Ω1 + 2 * ω₁ x * Ω3 := by
    simp_rw [Ω, Ω1, Ω3, killingMedolaghi_apply, Fin.sum_univ_two, hd11, splitMetricOfTriple_apply,
      ex22Omega1_apply, ex22Omega3_apply, partial2_eq_riemPartial]; ring
  have h01 : Ω 0 1 = ω₂ x * ω₃ x * Ω1 + ω₁ x * ω₃ x * Ω2 + (1 + ω₁ x * ω₂ x) * Ω3 := by
    simp_rw [Ω, Ω1, Ω2, Ω3, killingMedolaghi_apply, Fin.sum_univ_two, hd01,
      splitMetricOfTriple_apply, ex22Omega1_apply, ex22Omega2_apply, ex22Omega3_apply,
      partial2_eq_riemPartial]; ring
  have h10 : Ω 1 0 = Ω 0 1 := by
    simp_rw [Ω, killingMedolaghi_apply, Fin.sum_univ_two, hd10, splitMetricOfTriple_apply]; ring
  exact ⟨h00, h11, h01, h10, by rw [h00, h11, h01]; ring⟩

/-- Nondegenerate equivalence of Killing systems (`main.tex:249–250`): when
$\omega_3(1 - \omega_1\omega_2) \neq 0$, the Killing Medolaghi equations of
`splitMetricOfTriple ω₁ ω₂ ω₃` vanish iff the Example 2.2 Medolaghi operators `Ω¹, Ω², Ω³` all
vanish. -/
theorem killingMedolaghi_splitMetricOfTriple_eq_zero_iff {ω₁ ω₂ ω₃ : (Fin 2 → ℝ) → ℝ}
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {x : Fin 2 → ℝ}
    (h1 : DifferentiableAt ℝ ω₁ x) (h2 : DifferentiableAt ℝ ω₂ x)
    (h3 : DifferentiableAt ℝ ω₃ x) (hdet : ω₃ x * (1 - ω₁ x * ω₂ x) ≠ 0) :
    (∀ i j, killingMedolaghi (splitMetricOfTriple ω₁ ω₂ ω₃) ξ x i j = 0) ↔
      (ex22Omega1 ω₁ ξ x = 0 ∧ ex22Omega2 ω₂ ξ x = 0 ∧ ex22Omega3 ω₁ ω₂ ω₃ ξ x = 0) := by
  have he := killingMedolaghi_splitMetricOfTriple_entries ξ h1 h2 h3
  have hω3 : 2 * ω₃ x ≠ 0 := mul_ne_zero two_ne_zero (left_ne_zero_of_mul hdet)
  constructor
  · intro hΩ
    have h30 : ex22Omega3 ω₁ ω₂ ω₃ ξ x = 0 := (mul_eq_zero.mp (by
      have := he.2.2.2.2; rw [hΩ 0 1, hΩ 0 0, hΩ 1 1] at this; linarith)).resolve_left
        (right_ne_zero_of_mul hdet)
    have h20 : ex22Omega2 ω₂ ξ x = 0 := (mul_eq_zero.mp (by
      have := he.1; rw [hΩ 0 0, h30, mul_zero, add_zero] at this; linarith)).resolve_left hω3
    have h10 : ex22Omega1 ω₁ ξ x = 0 := (mul_eq_zero.mp (by
      have := he.2.1; rw [hΩ 1 1, h30, mul_zero, add_zero] at this; linarith)).resolve_left hω3
    exact ⟨h10, h20, h30⟩
  · rintro ⟨ho1, ho2, ho3⟩ i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, he.1, he.2.1, he.2.2.1, he.2.2.2.1,
        ho1, ho2, ho3] <;> ring

/-- Killing Medolaghi entries of the flat split metric `splitFlatMetric`:
$\Omega_{00} = 2\partial_0 \xi^1$, $\Omega_{11} = 2\partial_1 \xi^0$, and
$\Omega_{01} = \Omega_{10} = \partial_0 \xi^0 + \partial_1 \xi^1$. -/
theorem killingMedolaghi_splitFlatMetric_entries (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    killingMedolaghi (fun _ ↦ splitFlatMetric) ξ x 0 0 =
        2 * riemPartial 0 (fun y ↦ ξ y 1) x ∧
      killingMedolaghi (fun _ ↦ splitFlatMetric) ξ x 1 1 =
        2 * riemPartial 1 (fun y ↦ ξ y 0) x ∧
      killingMedolaghi (fun _ ↦ splitFlatMetric) ξ x 0 1 =
        riemPartial 0 (fun y ↦ ξ y 0) x + riemPartial 1 (fun y ↦ ξ y 1) x ∧
      killingMedolaghi (fun _ ↦ splitFlatMetric) ξ x 1 0 =
        riemPartial 0 (fun y ↦ ξ y 0) x + riemPartial 1 (fun y ↦ ξ y 1) x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [killingMedolaghi_apply, Fin.sum_univ_two,
    splitFlatMetric_apply, riemPartial_const, mul_zero, add_zero, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, zero_mul, one_mul, zero_add] <;> ring

/-- Second-order Riemann compatibility condition for the flat split metric Killing operator
(`main.tex:250`): $d_{11}\Omega_{22} + d_{22}\Omega_{11} - 2 d_{12}\Omega_{12} = 0$. -/
theorem killingMedolaghi_splitFlatMetric_cc {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hξ : ContDiffAt ℝ 3 ξ x) :
    riemPartial 0 (riemPartial 0
        (fun y ↦ killingMedolaghi (fun _ ↦ splitFlatMetric) ξ y 1 1)) x +
      riemPartial 1 (riemPartial 1
        (fun y ↦ killingMedolaghi (fun _ ↦ splitFlatMetric) ξ y 0 0)) x -
      2 * riemPartial 0 (riemPartial 1
        (fun y ↦ killingMedolaghi (fun _ ↦ splitFlatMetric) ξ y 0 1)) x = 0 := by
  simp_rw [fun y ↦ (killingMedolaghi_splitFlatMetric_entries ξ y).2.1,
    fun y ↦ (killingMedolaghi_splitFlatMetric_entries ξ y).1,
    fun y ↦ (killingMedolaghi_splitFlatMetric_entries ξ y).2.2.1]
  exact riemPartial_linearized_cc
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt.comp x
      hξ)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt.comp x
      hξ)

/-- Non-equivalence between `splitFlatMetric` ($\det = -1$) and `euclidMetric2` ($\det = 1$)
(`main.tex:251`): no map `f` satisfies `f^* splitFlatMetric = euclidMetric2` or
`f^* euclidMetric2 = splitFlatMetric` at any point `x`, since taking determinants yields
`Δ² = -1`. -/
theorem no_pullback_splitFlatMetric_eq_euclidMetric2
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    pullbackMetric (fun _ ↦ splitFlatMetric) f x ≠ euclidMetric2 ∧
      pullbackMetric (fun _ ↦ euclidMetric2) f x ≠ splitFlatMetric := by
  constructor <;> intro h <;> have hdet := congrArg Matrix.det h <;>
    · rw [det_pullbackMetric, det_splitFlatMetric, euclidMetric2_def, Matrix.det_one] at hdet
      linarith [sq_nonneg (jacobianMat f x).det]

end Papers.arxiv_2105_15126
