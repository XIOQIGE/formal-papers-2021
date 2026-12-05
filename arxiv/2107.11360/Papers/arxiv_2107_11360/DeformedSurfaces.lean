module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Matos, Bruno Mera, José M. Mourão,
   Paulo D. Mourão, João P. Nunes, "Laughlin States Change Under Large Geometry Deformations and
   Imaginary Time Hamiltonian Dynamics", arXiv:2107.11360, https://arxiv.org/abs/2107.11360,
   DOI: https://doi.org/10.1007/s00220-022-04590-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Toric.SymplecticPotentials
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Deformed Toric Kähler Surfaces for the Lowest Landau Level

Toric symplectic geometry, half-form moment polytopes, imaginary-time Mabuchi deformations,
repaired Abreu scalar curvature formulas, curvature concentration limits, strict/strong convexity,
and closed-form integer weight evaluations on the sphere and the plane for Sections 2.1, 2.2, 3.1,
and 3.2 of Matos–Mera–Mourão–Mourão–Nunes (`arXiv:2107.11360`).

## Main declarations

- `ToricAngle`, `toricComplexCoord`: $2\pi$-periodic angle `AddCircle (2*π)`
  and toric holomorphic coordinate $w(x, \theta) = \exp(g'(x)) e^{i \theta}$.
- `IsPlanckQuantizedInterval`, `symplecticArea_iteratedIntegral`,
  `symplecticArea_toricCylinder`: symplectic area $2\pi(b - a)$ and Planck integrality.
- `spherePolytope`, `sphereInterior`, `sphereLatticeEquiv`,
  `planePolytope`, `planeInterior`, `planeLatticeEquiv`:
  half-form polytopes $[-1/2, N - 1/2]$ and $[-1/2, \infty)$ and Bohr–Sommerfeld lattice bijections.
- `spherePotentialGen`, `spherePotential`,
  `deformedSpherePotentialGen`, `deformedSpherePotential`,
  `sphereInverseMetric`: sphere potentials, smooth rational reciprocal Hessian on
  $[a, a + N]$ with boundary slopes $\pm 2$, repaired Hessian and Abreu scalar curvature,
  coordinate/Hessian/curvature discrepancy counterexamples, Gauss–Bonnet integral $4$, and
  $s \to \infty$ pole concentration.
- `planeCanonicalPotential`, `planePotential`,
  `deformedPlanePotential`, `planeInverseMetric`: canonical and
  gauge-modified plane potentials, flat undeformed curvature, deformed curvature
  $8 s / (2 s (x + 1/2) + 1)^3$, total curvature jump $0 \mapsto 2$, and $s \to \infty$ origin
  concentration $2 \phi(-1/2)$ for bounded continuous test functions.
- `continuous_spherePotential`, `continuous_planePotential`,
  `strictConvexOn_spherePotential`, `strictConvexOn_planePotential`,
  `convexOn_two_mul_spherePotential_sub_quad`,
  `convexOn_two_mul_planePotential_sub_quad`,
  `exp_two_mul_spherePotential_nat`, `exp_two_mul_planePotential_nat`:
  continuity, strict/strong convexity, and exact `log`-free integer evaluations of
  $\exp(2 g_P(m))$.

## Source correspondence

From `M4N.tex`:
- ``, ``, ``, ``,
  ``, ``, ``: `ToricAngle`,
  `toricComplexCoord`, `toricComplexCoord_mabuchi_rotational`.
- ``, ``, ``, ``:
  `isDelzant_sphereInterval_iff`, `symplecticArea_iteratedIntegral`,
  `symplecticArea_toricCylinder`, `IsPlanckQuantizedInterval`,
  `spherePolytope`, `sphereInterior`,
  `spherePolytope_intPoints_eq_range`, `sphereLatticeEquiv`,
  `planePolytope`, `planeInterior`,
  `planePolytope_intPoints_eq_range`, `planeLatticeEquiv`.
- ``, ``, ``, ``, ``,
  ``, ``, ``, ``, ``:
  `spherePotentialGen`, `spherePotential`,
  `deformedSpherePotentialGen`, `deformedSpherePotential`,
  `exp_deriv_deformedSpherePotentialGen`,
  `deriv_deriv_deformedSpherePotentialGen`, `sphereInverseMetric`,
  `abreuScalarCurvature1D_deformedSpherePotentialGen`,
  `intervalIntegral_abreuScalarCurvature1D_deformedSpherePotential`,
  `tendsto_intervalIntegral_abreuScalarCurvature1D_deformedSpherePotential`.
- ``, ``, ``, ``:
  `planeCanonicalPotential`, `planePotential`,
  `deriv_deriv_planePotential`, `abreuScalarCurvature1D_planePotential`,
  `deriv_deriv_deformedPlanePotential`,
  `abreuScalarCurvature1D_deformedPlanePotential`,
  `integral_planePolytope_abreuScalarCurvature1D_deformedPlanePotential`,
  `tendsto_integral_planePolytope_deformedPlaneCurvature_mul`,
  `tendsto_integral_planePolytope_abreuScalarCurvature1D_deformedPlanePotential`.
- ``: `continuous_spherePotential`,
  `continuous_planePotential`, `strictConvexOn_spherePotential`,
  `strictConvexOn_planePotential`,
  `convexOn_two_mul_spherePotential_sub_quad`,
  `convexOn_two_mul_planePotential_sub_quad`,
  `exp_two_mul_spherePotential_nat`,
  `exp_two_mul_spherePotential_nat_odd`,
  `exp_two_mul_planePotential_nat`.

## Formalization Notes

In `M4N.tex` Section 3.1 (lines 446–464; see
`README.md#formalization-notes` items 1–2):
1. `\eqref{wsESFERA}` omits $-x$ in $N + a - x$; refuted for $x \neq 0$ in
   `erratum_deformedSpherePotentialGen_coord_modulus_ne` and repaired in
   `exp_deriv_deformedSpherePotentialGen`.
2. `\eqref{eq23b}`, `\eqref{eq24b}`, and `\eqref{roundsphere}` omit the numerator factor $N$ in
   $g_P''(x) = \frac{N}{2(x - a)(N + a - x)}$ (giving $s = 0$ curvature $4$ instead of $4 / N$);
   refuted in `erratum_deformedSpherePotentialGen_hessian_ne` and
   `erratum_spherePotential_scalarCurvature_ne_four`, and repaired in
   `deriv_deriv_deformedSpherePotentialGen`, `abreuScalarCurvature1D_deformedSpherePotentialGen`,
   and `abreuScalarCurvature1D_spherePotential`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set ToricSymplectic
open scoped Topology Interval Real

namespace Papers.arxiv_2107_11360

/-! ### Section 1: Action-Angle Toric Coordinates, Symplectic Area & Half-Form Polytopes -/

section PolytopesAndQuantization

/-- The $2\pi$-periodic toric angle coordinate $\theta \in \mathbb{R} / 2\pi\mathbb{Z}$. -/
abbrev ToricAngle : Type := AddCircle (2 * π)

/-- Positivity fact `0 < 2 * π` enabling Fourier and Haar-measure instances on `ToricAngle`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The toric holomorphic coordinate $w(x, \theta) = \exp(g'(x)) e^{i\theta} \in \mathbb{C}$. -/
def toricComplexCoord (g : ℝ → ℝ) (x : ℝ) (θ : ToricAngle) : ℂ :=
  (Real.exp (toricLogRadius g x) : ℂ) * (AddCircle.toCircle θ : ℂ)

theorem toricComplexCoord_def (g : ℝ → ℝ) (x : ℝ) (θ : ToricAngle) :
    toricComplexCoord g x θ =
      (Real.exp (toricLogRadius g x) : ℂ) * (AddCircle.toCircle θ : ℂ) := (rfl)

/-- Complex exponential evaluation of `toricComplexCoord` on a lifted real angle `t : ℝ`. -/
theorem toricComplexCoord_coe (g : ℝ → ℝ) (x t : ℝ) :
    toricComplexCoord g x (t : ToricAngle) =
      Complex.exp ((toricLogRadius g x : ℂ) + Complex.I * t) := by
  have hcircle : (AddCircle.toCircle (t : ToricAngle) : ℂ) = Complex.exp (Complex.I * t) := by
    have hf := @fourier_coe_apply (2 * π) 1 t
    rw [fourier_one] at hf; rw [hf]; congr 1
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
  rw [toricComplexCoord_def, Complex.exp_add, Complex.ofReal_exp, hcircle]

@[simp, grind =] theorem norm_toricComplexCoord (g : ℝ → ℝ) (x : ℝ) (θ : ToricAngle) :
    ‖toricComplexCoord g x θ‖ = Real.exp (toricLogRadius g x) := by
  rw [toricComplexCoord_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one]

/-- Imaginary-time rotational evolution rescales `toricComplexCoord` by `exp (s * x)`. -/
theorem toricComplexCoord_mabuchi_rotational {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) (s : ℝ) (θ : ToricAngle) :
    toricComplexCoord
        (mabuchiDeformedPotential g rotationalHamiltonian1D s) x θ =
      (Real.exp (s * x) : ℂ) * toricComplexCoord g x θ := by
  rw [toricComplexCoord_def, toricComplexCoord_def,
    toricLogRadius_mabuchi_rotational hg s, Real.exp_add, Complex.ofReal_mul]; ring

/-- Delzant characterization of the general sphere moment interval $[a, b]$ (`a < b`). -/
theorem isDelzant_sphereInterval_iff {a b : ℝ} :
    TauCeti.Toric.IsDelzant (Int.castAddHom ℝ) ![1, -1] ![a, -b] ↔ a < b :=
  ToricSymplectic.isDelzant_shifted_interval_iff

/-- Iterated action-angle symplectic area $\int_a^b \int_0^{2\pi} 1\,d\theta\,dx = 2\pi(b - a)$. -/
theorem symplecticArea_iteratedIntegral (a b : ℝ) :
    (∫ _x in a..b, ∫ _θ in (0 : ℝ)..(2 * π), (1 : ℝ)) = 2 * π * (b - a) := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]; ring

/-- Symplectic area of $[a, b] \times (\mathbb{R} / 2\pi\mathbb{Z})$ equals $2\pi(b - a)$
(`a ≤ b`). -/
theorem symplecticArea_toricCylinder {a b : ℝ} (hab : a ≤ b) :
    (∫ _p in Icc a b ×ˢ (univ : Set ToricAngle), (1 : ℝ)) = 2 * π * (b - a) := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, AddCircle.volume_eq_smul_haarAddCircle,
    smul_apply, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab) Real.two_pi_pos.le)]; ring

/-- Prequantum Planck integrality condition on $[a, b]$ at $\hbar > 0$: $a < b$ and
$(b - a) / \hbar \in \mathbb{Z}$. -/
def IsPlanckQuantizedInterval (ħ a b : ℝ) : Prop :=
  0 < ħ ∧ a < b ∧ ∃ k : ℤ, (b - a) / ħ = (k : ℝ)

theorem isPlanckQuantizedInterval_def (ħ a b : ℝ) :
    IsPlanckQuantizedInterval ħ a b ↔ 0 < ħ ∧ a < b ∧ ∃ k : ℤ, (b - a) / ħ = (k : ℝ) := Iff.rfl

@[simp, grind =] theorem isPlanckQuantizedInterval_iff_nat {ħ a b : ℝ} :
    IsPlanckQuantizedInterval ħ a b ↔ 0 < ħ ∧ ∃ N : ℕ, 0 < N ∧ b = a + (N : ℝ) * ħ := by
  rw [isPlanckQuantizedInterval_def]; constructor
  · rintro ⟨hħ, hab, k, hk⟩
    have hk_pos : 0 < k := Int.cast_pos.mp (hk ▸ div_pos (sub_pos.mpr hab) hħ)
    refine ⟨hħ, k.toNat, Int.pos_iff_toNat_pos.mp hk_pos, ?_⟩
    have hcast : (k.toNat : ℝ) = (k : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hk_pos.le]
    have hsub : b - a = (k.toNat : ℝ) * ħ := by rw [hcast, ← hk, div_mul_cancel₀ _ hħ.ne']
    linarith
  · rintro ⟨hħ, N, hN, rfl⟩
    refine ⟨hħ, lt_add_of_pos_right a (mul_pos (Nat.cast_pos.mpr hN) hħ), (N : ℤ), ?_⟩
    rw [Int.cast_natCast, add_sub_cancel_left, mul_div_cancel_right₀ _ hħ.ne']

/-- The half-form shifted sphere moment polytope $P = [-1/2, N - 1/2] \subset \mathbb{R}$. -/
def spherePolytope (N : ℕ) : Set ℝ := Icc (-(1 / 2 : ℝ)) ((N : ℝ) - 1 / 2)

theorem spherePolytope_def (N : ℕ) :
    spherePolytope N = Icc (-(1 / 2 : ℝ)) ((N : ℝ) - 1 / 2) := (rfl)

@[simp, grind =] theorem mem_spherePolytope_iff {N : ℕ} {x : ℝ} :
    x ∈ spherePolytope N ↔ -(1 / 2 : ℝ) ≤ x ∧ x ≤ (N : ℝ) - 1 / 2 := Iff.rfl

/-- The open interior $(-1/2, N - 1/2)$ of the half-form sphere moment polytope. -/
def sphereInterior (N : ℕ) : Set ℝ := Ioo (-(1 / 2 : ℝ)) ((N : ℝ) - 1 / 2)

theorem sphereInterior_def (N : ℕ) :
    sphereInterior N = Ioo (-(1 / 2 : ℝ)) ((N : ℝ) - 1 / 2) := (rfl)

@[simp, grind =] theorem mem_sphereInterior_iff {N : ℕ} {x : ℝ} :
    x ∈ sphereInterior N ↔ -(1 / 2 : ℝ) < x ∧ x < (N : ℝ) - 1 / 2 := Iff.rfl

/-- Positive witness: for `0 < N`, `spherePolytope N` is Delzant and Planck-quantized at `ħ = 1`. -/
theorem isDelzant_spherePolytope {N : ℕ} (hN : 0 < N) :
    TauCeti.Toric.IsDelzant (Int.castAddHom ℝ) ![1, -1] ![-(1 / 2 : ℝ), -((N : ℝ) - 1 / 2)] ∧
      IsPlanckQuantizedInterval 1 (-(1 / 2 : ℝ)) ((N : ℝ) - 1 / 2) := by
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact ⟨isDelzant_sphereInterval_iff.mpr (by linarith),
    isPlanckQuantizedInterval_iff_nat.mpr ⟨zero_lt_one, N, hN, by ring⟩⟩

/-- Negative witness on `ℝ`: `[0, 1/2]` fails Planck integrality at `ħ = 1`. -/
theorem not_isPlanckQuantizedInterval_zero_half : ¬ IsPlanckQuantizedInterval 1 0 (1 / 2) := by
  rw [isPlanckQuantizedInterval_iff_nat]
  rintro ⟨_, N, hN, hEq⟩
  linarith [Nat.one_le_cast (α := ℝ).mpr hN]

@[grind =] theorem intCast_mem_spherePolytope_iff {N : ℕ} {m : ℤ} :
    (m : ℝ) ∈ spherePolytope N ↔ 0 ≤ m ∧ m < (N : ℤ) := by
  rw [mem_spherePolytope_iff]; constructor
  · rintro ⟨h₁, h₂⟩
    have hm1 : (-1 : ℤ) < m := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
    have hm2 : m < (N : ℤ) := Int.cast_lt (R := ℝ).mp (by rw [Int.cast_natCast]; linarith)
    omega
  · rintro ⟨h₁, h₂⟩
    have h1' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h₁
    have h2' : (m : ℝ) ≤ (((N : ℤ) - 1 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
    push_cast at h2'; exact ⟨by linarith, by linarith⟩

@[grind =] theorem intCast_mem_sphereInterior_iff {N : ℕ} {m : ℤ} :
    (m : ℝ) ∈ sphereInterior N ↔ 0 ≤ m ∧ m < (N : ℤ) := by
  rw [mem_sphereInterior_iff]; constructor
  · rintro ⟨h₁, h₂⟩; exact intCast_mem_spherePolytope_iff.mp ⟨h₁.le, h₂.le⟩
  · rintro ⟨h₁, h₂⟩
    have h1' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h₁
    have h2' : (m : ℝ) ≤ (((N : ℤ) - 1 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
    push_cast at h2'; exact ⟨by linarith, by linarith⟩

/-- Exact Bohr–Sommerfeld lattice-point identity on `spherePolytope N`. -/
theorem spherePolytope_intPoints_eq_range (N : ℕ) :
    {m : ℤ | (m : ℝ) ∈ spherePolytope N} =
      (((Finset.range N).image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) := by
  ext m
  simp only [mem_ofPred_eq, intCast_mem_spherePolytope_iff, Finset.coe_image, Finset.coe_range,
    mem_image, mem_Iio]
  exact ⟨fun ⟨h0, hN⟩ ↦ ⟨m.toNat, by omega, Int.toNat_of_nonneg h0⟩,
    fun ⟨k, hk, heq⟩ ↦ heq ▸ ⟨Nat.cast_nonneg k, Nat.cast_lt.mpr hk⟩⟩

/-- Exact interior lattice-point identity on `sphereInterior N`. -/
theorem sphereInterior_intPoints_eq_range (N : ℕ) :
    {m : ℤ | (m : ℝ) ∈ sphereInterior N} =
      (((Finset.range N).image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) := by
  ext m
  simp only [mem_ofPred_eq, intCast_mem_sphereInterior_iff, ← intCast_mem_spherePolytope_iff]
  exact Set.ext_iff.mp (spherePolytope_intPoints_eq_range N) m

/-- Explicit equivalence between the integer points of `spherePolytope N` and `Fin N`. -/
def sphereLatticeEquiv (N : ℕ) : {m : ℤ // (m : ℝ) ∈ spherePolytope N} ≃ Fin N where
  toFun m := ⟨m.1.toNat, by obtain ⟨h0, hN⟩ := intCast_mem_spherePolytope_iff.mp m.2; omega⟩
  invFun k := ⟨(k.1 : ℤ), intCast_mem_spherePolytope_iff.mpr
    ⟨Nat.cast_nonneg k.1, Nat.cast_lt.mpr k.2⟩⟩
  left_inv m := Subtype.ext (Int.toNat_of_nonneg (intCast_mem_spherePolytope_iff.mp m.2).1)
  right_inv k := Fin.ext (Int.toNat_natCast k.1)

@[simp, grind =] theorem sphereLatticeEquiv_apply_val {N : ℕ}
    (m : {m : ℤ // (m : ℝ) ∈ spherePolytope N}) :
    (sphereLatticeEquiv N m : ℕ) = m.1.toNat := (rfl)

@[simp, grind =] theorem sphereLatticeEquiv_symm_apply_val {N : ℕ} (k : Fin N) :
    ((sphereLatticeEquiv N).symm k : ℤ) = (k : ℤ) := (rfl)

/-- Cardinality of integer Bohr–Sommerfeld points in `spherePolytope N` equals `N`. -/
theorem card_sphereLattice (N : ℕ) :
    Nat.card {m : ℤ // (m : ℝ) ∈ spherePolytope N} = N := by
  rw [Nat.card_congr (sphereLatticeEquiv N), Nat.card_fin]

/-- The half-form shifted plane moment polytope $P = [-1/2, \infty) \subset \mathbb{R}$. -/
def planePolytope : Set ℝ := Ici (-(1 / 2 : ℝ))

theorem planePolytope_def : planePolytope = Ici (-(1 / 2 : ℝ)) := (rfl)

@[simp, grind =] theorem mem_planePolytope_iff {x : ℝ} :
    x ∈ planePolytope ↔ -(1 / 2 : ℝ) ≤ x := Iff.rfl

/-- The open interior $(-1/2, \infty)$ of the half-form plane moment polytope. -/
def planeInterior : Set ℝ := Ioi (-(1 / 2 : ℝ))

theorem planeInterior_def : planeInterior = Ioi (-(1 / 2 : ℝ)) := (rfl)

@[simp, grind =] theorem mem_planeInterior_iff {x : ℝ} :
    x ∈ planeInterior ↔ -(1 / 2 : ℝ) < x := Iff.rfl

@[grind =] theorem intCast_mem_planePolytope_iff {m : ℤ} :
    (m : ℝ) ∈ planePolytope ↔ 0 ≤ m := by
  rw [mem_planePolytope_iff]; constructor
  · intro h
    have hm : (-1 : ℤ) < m := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
    omega
  · intro h; linarith [show (0 : ℝ) ≤ (m : ℝ) by exact_mod_cast h]

@[grind =] theorem intCast_mem_planeInterior_iff {m : ℤ} :
    (m : ℝ) ∈ planeInterior ↔ 0 ≤ m := by
  rw [mem_planeInterior_iff]; constructor
  · exact fun h ↦ intCast_mem_planePolytope_iff.mp h.le
  · intro h; linarith [show (0 : ℝ) ≤ (m : ℝ) by exact_mod_cast h]

/-- Exact Bohr–Sommerfeld lattice-point identity on `planePolytope`. -/
theorem planePolytope_intPoints_eq_range :
    {m : ℤ | (m : ℝ) ∈ planePolytope} = range (Nat.cast : ℕ → ℤ) := by
  ext m
  simp only [mem_ofPred_eq, intCast_mem_planePolytope_iff, mem_range]
  exact ⟨fun hm ↦ ⟨m.toNat, Int.toNat_of_nonneg hm⟩, fun ⟨k, hk⟩ ↦ hk ▸ Nat.cast_nonneg k⟩

/-- Exact interior lattice-point identity on `planeInterior`. -/
theorem planeInterior_intPoints_eq_range :
    {m : ℤ | (m : ℝ) ∈ planeInterior} = range (Nat.cast : ℕ → ℤ) := by
  ext m
  simp only [mem_ofPred_eq, intCast_mem_planeInterior_iff, ← intCast_mem_planePolytope_iff]
  exact Set.ext_iff.mp planePolytope_intPoints_eq_range m

/-- Explicit equivalence between the integer points of `planePolytope` and `ℕ`. -/
def planeLatticeEquiv : {m : ℤ // (m : ℝ) ∈ planePolytope} ≃ ℕ where
  toFun m := m.1.toNat
  invFun k := ⟨(k : ℤ), intCast_mem_planePolytope_iff.mpr (Nat.cast_nonneg k)⟩
  left_inv m := Subtype.ext (Int.toNat_of_nonneg (intCast_mem_planePolytope_iff.mp m.2))
  right_inv k := Int.toNat_natCast k

@[simp, grind =] theorem planeLatticeEquiv_apply (m : {m : ℤ // (m : ℝ) ∈ planePolytope}) :
    planeLatticeEquiv m = m.1.toNat := (rfl)

@[simp, grind =] theorem planeLatticeEquiv_symm_apply (k : ℕ) :
    ((planeLatticeEquiv.symm k : {m : ℤ // (m : ℝ) ∈ planePolytope}) : ℤ) = (k : ℤ) := (rfl)

end PolytopesAndQuantization

/-! ### Section 2: Deformed Sphere Geometry, Metric, Repaired Curvature & Pole Concentration -/

section DeformedSphere

private lemma exp_half_mul_log {u : ℝ} (hu : 0 < u) :
    Real.exp ((1 / 2) * Real.log u) = Real.sqrt u := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hu]; congr 1; ring

/-- The general-offset Guillemin sphere symplectic potential on $[a, a + N]$. -/
def spherePotentialGen (a : ℝ) (N : ℕ) : ℝ → ℝ :=
  guilleminIntervalPotential a (a + (N : ℝ))

theorem spherePotentialGen_def (a : ℝ) (N : ℕ) :
    spherePotentialGen a N = guilleminIntervalPotential a (a + (N : ℝ)) := (rfl)

theorem spherePotentialGen_apply (a : ℝ) (N : ℕ) (x : ℝ) :
    spherePotentialGen a N x =
      (1 / 2) * ((x - a) * Real.log (x - a) +
        ((N : ℝ) + a - x) * Real.log ((N : ℝ) + a - x)) := by
  rw [spherePotentialGen_def, guilleminIntervalPotential_def,
    toricFacetPotential_def, toricFacetPotential_def]
  have hsub : a + (N : ℝ) - x = (N : ℝ) + a - x := by ring
  rw [hsub]; ring

/-- The canonical half-form sphere Guillemin potential ($a = -1/2$) on `[-1/2, N - 1/2]`. -/
def spherePotential (N : ℕ) : ℝ → ℝ := spherePotentialGen (-(1 / 2 : ℝ)) N

theorem spherePotential_def (N : ℕ) :
    spherePotential N = spherePotentialGen (-(1 / 2 : ℝ)) N := (rfl)

theorem spherePotential_apply (N : ℕ) (x : ℝ) :
    spherePotential N x =
      (1 / 2) * ((x + 1 / 2) * Real.log (x + 1 / 2) +
        ((N : ℝ) - 1 / 2 - x) * Real.log ((N : ℝ) - 1 / 2 - x)) := by
  rw [spherePotential_def, spherePotentialGen_apply]
  have h1 : x - -(1 / 2 : ℝ) = x + 1 / 2 := by ring
  have h2 : (N : ℝ) + -(1 / 2 : ℝ) - x = (N : ℝ) - 1 / 2 - x := by ring
  rw [h1, h2]

/-- The rotational imaginary-time deformed sphere potential $g_s(x) = g_P(x) + \frac{s}{2} x^2$
on $[a, a + N]$. -/
def deformedSpherePotentialGen (a : ℝ) (N : ℕ) (s : ℝ) : ℝ → ℝ :=
  mabuchiDeformedPotential (spherePotentialGen a N) rotationalHamiltonian1D s

theorem deformedSpherePotentialGen_def (a : ℝ) (N : ℕ) (s : ℝ) :
    deformedSpherePotentialGen a N s =
      mabuchiDeformedPotential (spherePotentialGen a N)
        rotationalHamiltonian1D s := (rfl)

theorem deformedSpherePotentialGen_apply (a : ℝ) (N : ℕ) (s x : ℝ) :
    deformedSpherePotentialGen a N s x = spherePotentialGen a N x + (s / 2) * x ^ 2 := by
  rw [deformedSpherePotentialGen_def, mabuchiDeformedPotential_def,
    rotationalHamiltonian1D_def]; ring

@[simp, grind =] theorem deformedSpherePotentialGen_zero (a : ℝ) (N : ℕ) (x : ℝ) :
    deformedSpherePotentialGen a N 0 x = spherePotentialGen a N x :=
  mabuchiDeformedPotential_zero_param _ _ _

/-- The canonical half-form deformed sphere potential on `[-1/2, N - 1/2]`. -/
def deformedSpherePotential (N : ℕ) (s : ℝ) : ℝ → ℝ :=
  deformedSpherePotentialGen (-(1 / 2 : ℝ)) N s

theorem deformedSpherePotential_def (N : ℕ) (s : ℝ) :
    deformedSpherePotential N s = deformedSpherePotentialGen (-(1 / 2 : ℝ)) N s := (rfl)

theorem deformedSpherePotential_apply (N : ℕ) (s x : ℝ) :
    deformedSpherePotential N s x = spherePotential N x + (s / 2) * x ^ 2 :=
  deformedSpherePotentialGen_apply (-(1 / 2 : ℝ)) N s x

@[simp, grind =] theorem deformedSpherePotential_zero (N : ℕ) (x : ℝ) :
    deformedSpherePotential N 0 x = spherePotential N x :=
  deformedSpherePotentialGen_zero (-(1 / 2 : ℝ)) N x

private lemma hasDerivAt_spherePotentialGen {a : ℝ} {N : ℕ} {x : ℝ}
    (hx : x ∈ Ioo a (a + (N : ℝ))) :
    HasDerivAt (spherePotentialGen a N)
      ((1 / 2) * (Real.log (x - a) - Real.log ((N : ℝ) + a - x))) x := by
  have hd := hasDerivAt_guilleminIntervalPotential hx
  have hsub : a + (N : ℝ) - x = (N : ℝ) + a - x := by ring
  rwa [hsub] at hd

private lemma hasDerivAt_deriv_spherePotentialGen {a : ℝ} {N : ℕ} {x : ℝ}
    (hx : x ∈ Ioo a (a + (N : ℝ))) :
    HasDerivAt (deriv (spherePotentialGen a N))
      ((N : ℝ) / (2 * (x - a) * ((N : ℝ) + a - x))) x :=
  (hasDerivAt_deriv_guilleminIntervalPotential hx).congr_deriv (by ring)

/-- First derivative $g_s'(x) = \frac{1}{2}\log\frac{x - a}{N + a - x} + s x$ on `(a, a + N)`. -/
theorem deriv_deformedSpherePotentialGen {a : ℝ} {N : ℕ} {x : ℝ}
    (hx : x ∈ Ioo a (a + (N : ℝ))) (s : ℝ) :
    deriv (deformedSpherePotentialGen a N s) x =
      (1 / 2) * Real.log ((x - a) / ((N : ℝ) + a - x)) + s * x := by
  have hlog := toricLogRadius_mabuchi_rotational
    (hasDerivAt_spherePotentialGen hx).differentiableAt s
  rw [toricLogRadius_def, toricLogRadius_def] at hlog
  have hsub : a + (N : ℝ) - x = (N : ℝ) + a - x := by ring
  rw [deformedSpherePotentialGen_def, hlog, spherePotentialGen_def,
    deriv_guilleminIntervalPotential hx, hsub]

/-- **Repaired coordinate modulus**: on `(a, a + N)`, $|w_s(x)| = \exp(g_s'(x)) =
\sqrt{\frac{x - a}{N + a - x}}\, e^{s x}$. -/
theorem exp_deriv_deformedSpherePotentialGen {a : ℝ} {N : ℕ} {x : ℝ}
    (hx : x ∈ Ioo a (a + (N : ℝ))) (s : ℝ) :
    Real.exp (deriv (deformedSpherePotentialGen a N s) x) =
      Real.sqrt ((x - a) / ((N : ℝ) + a - x)) * Real.exp (s * x) := by
  have hbx : 0 < (N : ℝ) + a - x := by linarith [hx.2]
  rw [deriv_deformedSpherePotentialGen hx s, Real.exp_add,
    exp_half_mul_log (div_pos (sub_pos.mpr hx.1) hbx)]

/-- **Repaired deformed sphere Hessian**: on `(a, a + N)`, the deformed sphere Hessian equals
$\frac{N}{2(x - a)(N + a - x)} + s = \frac{2 s (x - a)(N + a - x) + N}{2(x - a)(N + a - x)}$. -/
theorem deriv_deriv_deformedSpherePotentialGen {a : ℝ} {N : ℕ} {x : ℝ}
    (hx : x ∈ Ioo a (a + (N : ℝ))) (s : ℝ) :
    deriv (deriv (deformedSpherePotentialGen a N s)) x =
      (N : ℝ) / (2 * (x - a) * ((N : ℝ) + a - x)) + s ∧
      deriv (deriv (deformedSpherePotentialGen a N s)) x =
        (2 * s * (x - a) * ((N : ℝ) + a - x) + (N : ℝ)) /
          (2 * (x - a) * ((N : ℝ) + a - x)) := by
  have hg_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ (spherePotentialGen a N) t :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦
      (hasDerivAt_spherePotentialGen ht).differentiableAt
  have h1 : deriv (deriv (deformedSpherePotentialGen a N s)) x =
      (N : ℝ) / (2 * (x - a) * ((N : ℝ) + a - x)) + s := by
    rw [deformedSpherePotentialGen_def, deriv_deriv_mabuchi_rotational hg_ev
      (hasDerivAt_deriv_spherePotentialGen hx).differentiableAt s,
      (hasDerivAt_deriv_spherePotentialGen hx).deriv]
  refine ⟨h1, ?_⟩
  have hden : 2 * (x - a) * ((N : ℝ) + a - x) ≠ 0 := by
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hbx : 0 < (N : ℝ) + a - x := by linarith [hx.2]
    positivity
  rw [h1, div_add' _ _ _ hden]; congr 1; ring

/-- Strict positivity of the deformed sphere Hessian on `(a, a + N)` for `0 ≤ s`. -/
theorem deriv_deriv_deformedSpherePotentialGen_pos {a : ℝ} {N : ℕ} {s x : ℝ}
    (hs : 0 ≤ s) (hx : x ∈ Ioo a (a + (N : ℝ))) :
    0 < deriv (deriv (deformedSpherePotentialGen a N s)) x := by
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < (N : ℝ) + a - x := by linarith [hx.2]
  have hN : 0 < (N : ℝ) := by linarith [hx.1, hx.2]
  rw [(deriv_deriv_deformedSpherePotentialGen hx s).1]; positivity

/-- Positive definiteness of the `2 × 2` Kähler action-angle block metric of the deformed sphere
on `(a, a + N)` for `0 ≤ s`. -/
theorem toricBlockMetric_deformedSpherePotentialGen_posDef {a : ℝ} {N : ℕ} {s x : ℝ}
    (hs : 0 ≤ s) (hx : x ∈ Ioo a (a + (N : ℝ))) :
    (PaperLib.Geometry.Complex.toricBlockMetric
      (toricHessianMat1D (deformedSpherePotentialGen a N s) x)).PosDef :=
  toricBlockMetric_toricHessianMat1D_posDef
    (deriv_deriv_deformedSpherePotentialGen_pos hs hx)

/-- Smooth rational extension of the deformed sphere reciprocal Hessian to `[a, a + N]`:
$u_s(x) = \frac{2(x - a)(N + a - x)}{2 s (x - a)(N + a - x) + N}$. -/
def sphereInverseMetric (a : ℝ) (N : ℕ) (s x : ℝ) : ℝ :=
  2 * (x - a) * ((N : ℝ) + a - x) / (2 * s * (x - a) * ((N : ℝ) + a - x) + (N : ℝ))

theorem sphereInverseMetric_def (a : ℝ) (N : ℕ) (s x : ℝ) :
    sphereInverseMetric a N s x =
      2 * (x - a) * ((N : ℝ) + a - x) /
        (2 * s * (x - a) * ((N : ℝ) + a - x) + (N : ℝ)) := (rfl)

@[simp, grind =] theorem sphereInverseMetric_left (a : ℝ) (N : ℕ) (s : ℝ) :
    sphereInverseMetric a N s a = 0 := by simp [sphereInverseMetric_def]

@[simp, grind =] theorem sphereInverseMetric_right (a : ℝ) (N : ℕ) (s : ℝ) :
    sphereInverseMetric a N s (a + (N : ℝ)) = 0 := by
  have h : (N : ℝ) + a - (a + (N : ℝ)) = 0 := by ring
  simp [sphereInverseMetric_def, h]

private lemma sphereInverseMetric_denom_pos {a : ℝ} {N : ℕ} {s x : ℝ}
    (hN : 0 < N) (hs : 0 ≤ s) (hx : x ∈ Icc a (a + (N : ℝ))) :
    0 < 2 * s * (x - a) * ((N : ℝ) + a - x) + (N : ℝ) := by
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
  have hbx : 0 ≤ (N : ℝ) + a - x := by linarith [hx.2]
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  positivity

/-- Agreement of `sphereInverseMetric` with `abreuInverseMetric` on `(a, a + N)`. -/
theorem sphereInverseMetric_eq_abreuInverseMetric {a : ℝ} {N : ℕ} {s x : ℝ}
    (hx : x ∈ Ioo a (a + (N : ℝ))) :
    sphereInverseMetric a N s x =
      abreuInverseMetric (deformedSpherePotentialGen a N s) x := by
  rw [abreuInverseMetric_def, (deriv_deriv_deformedSpherePotentialGen hx s).2,
    inv_div, sphereInverseMetric_def]

/-- Smoothness (`ContDiffAt ℝ ⊤` and `ContDiffOn ℝ ⊤`) of `sphereInverseMetric` on `[a, a + N]`
for `0 < N` and `0 ≤ s`. -/
theorem contDiffOn_sphereInverseMetric {a : ℝ} {N : ℕ} {s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) :
    (∀ x ∈ Icc a (a + (N : ℝ)), ContDiffAt ℝ ⊤ (sphereInverseMetric a N s) x) ∧
      ContDiffOn ℝ ⊤ (sphereInverseMetric a N s) (Icc a (a + (N : ℝ))) := by
  have hnum : ContDiff ℝ ⊤ (fun x : ℝ ↦ 2 * (x - a) * ((N : ℝ) + a - x)) := by fun_prop
  have hden : ContDiff ℝ ⊤ (fun x : ℝ ↦ 2 * s * (x - a) * ((N : ℝ) + a - x) + (N : ℝ)) := by
    fun_prop
  have hat : ∀ x ∈ Icc a (a + (N : ℝ)), ContDiffAt ℝ ⊤ (sphereInverseMetric a N s) x :=
    fun x hx ↦ hnum.contDiffAt.div hden.contDiffAt (sphereInverseMetric_denom_pos hN hs hx).ne'
  exact ⟨hat, fun x hx ↦ (hat x hx).contDiffWithinAt⟩

private lemma hasDerivAt_sphereQuad (a : ℝ) (N : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t - a) * ((N : ℝ) + a - t)) ((N : ℝ) + 2 * a - 2 * x) x :=
  (((hasDerivAt_id' x).sub_const a).fun_mul
    ((hasDerivAt_const x ((N : ℝ) + a)).fun_sub (hasDerivAt_id' x))).congr_deriv (by ring)

private lemma hasDerivAt_sphereInverseMetric {a : ℝ} {N : ℕ} {s x : ℝ}
    (hd : 2 * s * (x - a) * ((N : ℝ) + a - x) + (N : ℝ) ≠ 0) :
    HasDerivAt (sphereInverseMetric a N s)
      (2 * (N : ℝ) * ((N : ℝ) + 2 * a - 2 * x) /
        (2 * s * (x - a) * ((N : ℝ) + a - x) + (N : ℝ)) ^ 2) x := by
  have hw := hasDerivAt_sphereQuad a N x
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (t - a) * ((N : ℝ) + a - t))
      (2 * ((N : ℝ) + 2 * a - 2 * x)) x :=
    (hw.const_mul 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * s * (t - a) * ((N : ℝ) + a - t) + (N : ℝ))
      (2 * s * ((N : ℝ) + 2 * a - 2 * x)) x :=
    ((hw.const_mul (2 * s)).add_const (N : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring)
  refine (hnum.div hden hd).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (sphereInverseMetric_def _ _ _ _).symm) |>.congr_deriv ?_
  congr 1; ring

@[simp, grind =] theorem deriv_sphereInverseMetric_left {a : ℝ} {N : ℕ} (hN : 0 < N) (s : ℝ) :
    deriv (sphereInverseMetric a N s) a = 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hd : 2 * s * (a - a) * ((N : ℝ) + a - a) + (N : ℝ) ≠ 0 := by simp [hN_ne]
  rw [(hasDerivAt_sphereInverseMetric hd).deriv]; field_simp [hN_ne]; ring

@[simp, grind =] theorem deriv_sphereInverseMetric_right {a : ℝ} {N : ℕ} (hN : 0 < N) (s : ℝ) :
    deriv (sphereInverseMetric a N s) (a + (N : ℝ)) = -2 := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hzero : (N : ℝ) + a - (a + (N : ℝ)) = 0 := by ring
  have hd : 2 * s * (a + (N : ℝ) - a) * ((N : ℝ) + a - (a + (N : ℝ))) + (N : ℝ) ≠ 0 := by
    rw [hzero]; simp [hN_ne]
  rw [(hasDerivAt_sphereInverseMetric hd).deriv, hzero]; field_simp [hN_ne]; ring

private lemma hasDerivAt_deriv_sphereInverseMetric {a : ℝ} {N : ℕ} {s x : ℝ}
    (hd : 2 * s * (x - a) * ((N : ℝ) + a - x) + (N : ℝ) ≠ 0) :
    HasDerivAt (deriv (sphereInverseMetric a N s))
      (-4 * (N : ℝ) * ((N : ℝ) + 2 * s * (N : ℝ) ^ 2 -
          6 * s * (x - a) * ((N : ℝ) + a - x)) /
        (2 * s * (x - a) * ((N : ℝ) + a - x) + (N : ℝ)) ^ 3) x := by
  have hopen : IsOpen {t : ℝ | 2 * s * (t - a) * ((N : ℝ) + a - t) + (N : ℝ) ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hev : deriv (sphereInverseMetric a N s) =ᶠ[𝓝 x] fun t ↦
      2 * (N : ℝ) * ((N : ℝ) + 2 * a - 2 * t) /
        (2 * s * (t - a) * ((N : ℝ) + a - t) + (N : ℝ)) ^ 2 :=
    Filter.eventually_of_mem (hopen.mem_nhds hd) fun _ ht ↦
      (hasDerivAt_sphereInverseMetric ht).deriv
  have hden2 : HasDerivAt (fun t : ℝ ↦ (2 * s * (t - a) * ((N : ℝ) + a - t) + (N : ℝ)) ^ 2)
      (2 * (2 * s * (x - a) * ((N : ℝ) + a - x) + (N : ℝ)) ^ (2 - 1) *
        (2 * s * ((N : ℝ) + 2 * a - 2 * x))) x :=
    ((((hasDerivAt_sphereQuad a N x |>.const_mul (2 * s)).add_const (N : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring)).pow 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hnum1 : HasDerivAt (fun t : ℝ ↦ 2 * (N : ℝ) * ((N : ℝ) + 2 * a - 2 * t))
      (-4 * (N : ℝ)) x :=
    (((hasDerivAt_const x ((N : ℝ) + 2 * a)).fun_sub
      ((hasDerivAt_id' x).const_mul 2)).const_mul (2 * (N : ℝ))).congr_deriv (by ring)
  refine ((hnum1.div hden2 (pow_ne_zero 2 hd)).congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hd]; ring

/-- **Repaired deformed sphere curvature**: on `(a, a + N)` for `0 ≤ s`, the deformed sphere Abreu
scalar curvature equals
$\frac{4 N (N + 2 s N^2 - 6 s (x - a)(N + a - x))}{(2 s (x - a)(N + a - x) + N)^3}$. -/
theorem abreuScalarCurvature1D_deformedSpherePotentialGen {a : ℝ} {N : ℕ} {s x : ℝ}
    (hs : 0 ≤ s) (hx : x ∈ Ioo a (a + (N : ℝ))) :
    abreuScalarCurvature1D (deformedSpherePotentialGen a N s) x =
      4 * (N : ℝ) * ((N : ℝ) + 2 * s * (N : ℝ) ^ 2 -
          6 * s * (x - a) * ((N : ℝ) + a - x)) /
        (2 * s * (x - a) * ((N : ℝ) + a - x) + (N : ℝ)) ^ 3 := by
  have hN_pos : 0 < N := Nat.cast_pos.mp (by linarith [hx.1, hx.2] : (0 : ℝ) < (N : ℝ))
  have hd := (sphereInverseMetric_denom_pos hN_pos hs (Ioo_subset_Icc_self hx)).ne'
  have hev : abreuInverseMetric (deformedSpherePotentialGen a N s) =ᶠ[𝓝 x]
      sphereInverseMetric a N s :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy ↦
      (sphereInverseMetric_eq_abreuInverseMetric hy).symm
  have hev' : deriv (abreuInverseMetric (deformedSpherePotentialGen a N s)) =ᶠ[𝓝 x]
      deriv (sphereInverseMetric a N s) :=
    hev.eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.deriv_eq hy
  rw [abreuScalarCurvature1D_def, hev'.deriv_eq,
    (hasDerivAt_deriv_sphereInverseMetric hd).deriv]; ring

/-- **Repaired undeformed sphere curvature**: `spherePotential N` has constant Abreu scalar
curvature `4 / N` on `sphereInterior N`. -/
theorem abreuScalarCurvature1D_spherePotential {N : ℕ} {x : ℝ} (hx : x ∈ sphereInterior N) :
    abreuScalarCurvature1D (spherePotential N) x = 4 / (N : ℝ) := by
  have hx' : x ∈ Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + (N : ℝ)) := ⟨hx.1, by linarith [hx.2]⟩
  have hN_ne : (N : ℝ) ≠ 0 := (by linarith [hx.1, hx.2] : (0 : ℝ) < (N : ℝ)).ne'
  have heq : spherePotential N = deformedSpherePotentialGen (-(1 / 2 : ℝ)) N 0 :=
    funext fun t ↦ (deformedSpherePotentialGen_zero _ N t).symm
  rw [heq, abreuScalarCurvature1D_deformedSpherePotentialGen le_rfl hx']
  field_simp [hN_ne]; ring

/-- **Discrepancy counterexample (sphere Hessian)**: the unscaled Hessian omitting the factor $N$
disagrees with `deriv (deriv (deformedSpherePotentialGen a N s)) x` for every $N \neq 1$ and
$x \in (a, a + N)$. -/
theorem erratum_deformedSpherePotentialGen_hessian_ne {a : ℝ} {N : ℕ} (hN1 : N ≠ 1)
    {x : ℝ} (hx : x ∈ Ioo a (a + (N : ℝ))) (s : ℝ) :
    deriv (deriv (deformedSpherePotentialGen a N s)) x ≠
      (2 * s * (x - a) * ((N : ℝ) + a - x) + 1) / (2 * (x - a) * ((N : ℝ) + a - x)) := by
  rw [(deriv_deriv_deformedSpherePotentialGen hx s).2]; intro heq
  have hden : 2 * (x - a) * ((N : ℝ) + a - x) ≠ 0 := by
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hbx : 0 < (N : ℝ) + a - x := by linarith [hx.2]
    positivity
  have hmul := mul_right_cancel₀ hden ((div_eq_div_iff hden hden).mp heq)
  exact hN1 (Nat.cast_injective (by push_cast; linarith : (N : ℝ) = ((1 : ℕ) : ℝ)))

/-- Concrete sphere Hessian discrepancy witness ($N = 2, a = -1/2, x = 1/2, s = 0$): actual
Hessian `1 ≠ 1 / 2`. -/
theorem erratum_deformedSpherePotential_hessian_witness :
    deriv (deriv (deformedSpherePotential 2 0)) (1 / 2) = 1 ∧
      deriv (deriv (deformedSpherePotential 2 0)) (1 / 2) ≠
        (2 * (0 : ℝ) * ((1 / 2 : ℝ) - -(1 / 2)) * ((2 : ℝ) + -(1 / 2) - 1 / 2) + 1) /
          (2 * ((1 / 2 : ℝ) - -(1 / 2)) * ((2 : ℝ) + -(1 / 2) - 1 / 2)) := by
  have hx : (1 / 2 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + ((2 : ℕ) : ℝ)) := by norm_num
  have hval : deriv (deriv (deformedSpherePotential 2 0)) (1 / 2) = 1 := by
    rw [deformedSpherePotential_def, (deriv_deriv_deformedSpherePotentialGen hx 0).1]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Discrepancy counterexample (sphere scalar curvature)**: for every $N \ge 2$ and
$x \in \mathrm{sphereInterior}\ N$, `abreuScalarCurvature1D (spherePotential N) x ≠ 4`. -/
theorem erratum_spherePotential_scalarCurvature_ne_four {N : ℕ} (hN2 : 2 ≤ N)
    {x : ℝ} (hx : x ∈ sphereInterior N) :
    abreuScalarCurvature1D (spherePotential N) x ≠ 4 := by
  rw [abreuScalarCurvature1D_spherePotential hx]
  have hge : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN2
  intro heq
  have hpos : (0 : ℝ) < (N : ℝ) := by linarith
  linarith [(div_eq_iff hpos.ne').mp heq]

/-- **Discrepancy counterexample (sphere coordinate modulus)**: for every $x \in (a, a + N)$ with
$x \neq 0$, the truncated modulus $\sqrt{(x - a) / (N + a)}\, e^{s x}$ disagrees with
$\exp(g_s'(x))$. -/
theorem erratum_deformedSpherePotentialGen_coord_modulus_ne {a : ℝ} {N : ℕ} {x : ℝ}
    (hx : x ∈ Ioo a (a + (N : ℝ))) (hx0 : x ≠ 0) (s : ℝ) :
    Real.exp (deriv (deformedSpherePotentialGen a N s) x) ≠
      Real.sqrt ((x - a) / ((N : ℝ) + a)) * Real.exp (s * x) := by
  rw [exp_deriv_deformedSpherePotentialGen hx s]; intro heq
  have hsqrt := mul_right_cancel₀ (Real.exp_pos (s * x)).ne' heq
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < (N : ℝ) + a - x := by linarith [hx.2]
  have hrhs_arg_pos : 0 < (x - a) / ((N : ℝ) + a) :=
    Real.sqrt_pos.mp (hsqrt ▸ Real.sqrt_pos.mpr (div_pos hxa hbx))
  have hsq : (x - a) / ((N : ℝ) + a - x) = (x - a) / ((N : ℝ) + a) := by
    have h := congrArg (fun z : ℝ ↦ z ^ 2) hsqrt
    rwa [Real.sq_sqrt (div_pos hxa hbx).le, Real.sq_sqrt hrhs_arg_pos.le] at h
  have hna_ne : (N : ℝ) + a ≠ 0 := fun h0 ↦
    lt_irrefl (0 : ℝ) (by rwa [h0, div_zero] at hrhs_arg_pos)
  have hden_eq := mul_left_cancel₀ hxa.ne' ((div_eq_div_iff hbx.ne' hna_ne).mp hsq)
  exact hx0 (by linarith)

/-- Concrete sphere coordinate modulus witness at $N = 1, a = -1/2, x = 1/4, s = 0$. -/
theorem erratum_deformedSpherePotential_coord_modulus_witness :
    Real.exp (deriv (deformedSpherePotential 1 0) (1 / 4)) ≠
      Real.sqrt (((1 / 4 : ℝ) - -(1 / 2)) / (((1 : ℕ) : ℝ) + -(1 / 2))) *
        Real.exp (0 * (1 / 4)) := by
  rw [deformedSpherePotential_def]
  have hx : (1 / 4 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + ((1 : ℕ) : ℝ)) := by norm_num
  exact erratum_deformedSpherePotentialGen_coord_modulus_ne hx (by norm_num) 0

private lemma intervalIntegral_sphereCurvature_ibp {a : ℝ} {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : 0 ≤ s) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (∫ x in a..(a + (N : ℝ)),
        abreuScalarCurvature1D (deformedSpherePotentialGen a N s) x * φ x) =
      2 * φ a + 2 * φ (a + (N : ℝ)) -
        ∫ x in a..(a + (N : ℝ)), sphereInverseMetric a N s x * deriv (deriv φ) x := by
  have hab : a ≤ a + (N : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg N)
  set u := sphereInverseMetric a N s
  set u' := fun x : ℝ ↦ 2 * (N : ℝ) * ((N : ℝ) + 2 * a - 2 * x) /
    (2 * s * (x - a) * ((N : ℝ) + a - x) + (N : ℝ)) ^ 2
  set u'' := fun x : ℝ ↦
    -4 * (N : ℝ) * ((N : ℝ) + 2 * s * (N : ℝ) ^ 2 -
        6 * s * (x - a) * ((N : ℝ) + a - x)) /
      (2 * s * (x - a) * ((N : ℝ) + a - x) + (N : ℝ)) ^ 3
  have hden_ne : ∀ x ∈ Icc a (a + (N : ℝ)),
      2 * s * (x - a) * ((N : ℝ) + a - x) + (N : ℝ) ≠ 0 :=
    fun x hx ↦ (sphereInverseMetric_denom_pos hN hs hx).ne'
  have hu_cont := (contDiffOn_sphereInverseMetric (a := a) hN hs).2.continuousOn
  have hu'_cont : ContinuousOn u' (Icc a (a + (N : ℝ))) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ pow_ne_zero 2 (hden_ne x hx)
  have hu''_cont : ContinuousOn u'' (Icc a (a + (N : ℝ))) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ pow_ne_zero 3 (hden_ne x hx)
  have hu'_d : ∀ x ∈ Ioo a (a + (N : ℝ)), HasDerivAt u' (u'' x) x := fun x hx ↦ by
    have hopen : IsOpen {t : ℝ | 2 * s * (t - a) * ((N : ℝ) + a - t) + (N : ℝ) ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    refine (hasDerivAt_deriv_sphereInverseMetric
      (hden_ne x (Ioo_subset_Icc_self hx))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds (hden_ne x (Ioo_subset_Icc_self hx)))
        fun _ ht ↦ (hasDerivAt_sphereInverseMetric ht).deriv.symm)
  have hibp := intervalIntegral_neg_second_deriv_mul hab hu_cont hu'_cont
    hφ.continuous.continuousOn (hφ.continuous_deriv (by decide)).continuousOn
    (fun x hx ↦ hasDerivAt_sphereInverseMetric (hden_ne x (Ioo_subset_Icc_self hx))) hu'_d
    (fun x _ ↦ (hφ.differentiable (by decide) x).hasDerivAt)
    (fun x _ ↦ (hφ.differentiable_deriv_two x).hasDerivAt)
    ((hu''_cont.mono (by rw [uIcc_of_le hab])).intervalIntegrable)
    (hφ.deriv'.continuous_deriv_one.intervalIntegrable a (a + (N : ℝ)))
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hu'a : u' a = 2 := by dsimp only [u']; field_simp [hN_ne]; ring
  have hu'b : u' (a + (N : ℝ)) = -2 := by
    dsimp only [u']
    have hz : (N : ℝ) + a - (a + (N : ℝ)) = 0 := by ring
    rw [hz]; field_simp [hN_ne]; ring
  have hnot_b : ∀ᵐ x ∂volume, x ≠ a + (N : ℝ) := ae_iff.mpr (by simp)
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc a (a + (N : ℝ)) →
      abreuScalarCurvature1D (deformedSpherePotentialGen a N s) x * φ x = -u'' x * φ x := by
    filter_upwards [hnot_b] with x hxb hx_mem
    rw [uIoc_of_le hab] at hx_mem
    rw [abreuScalarCurvature1D_deformedSpherePotentialGen hs
      ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxb⟩]
    dsimp only [u'']; ring
  rw [intervalIntegral.integral_congr_ae hae, hibp,
    sphereInverseMetric_left, sphereInverseMetric_right, hu'a, hu'b]; ring

/-- **Gauss–Bonnet Total Curvature on `[-1/2, N - 1/2]`**: for every `0 < N` and `0 ≤ s`,
$\int_{-1/2}^{N - 1/2} \mathrm{Sc}_s^{\mathrm{sph}}(x)\,dx = 4$. -/
theorem intervalIntegral_abreuScalarCurvature1D_deformedSpherePotential
    {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in (-(1 / 2 : ℝ))..((N : ℝ) - 1 / 2),
      abreuScalarCurvature1D (deformedSpherePotential N s) x) = 4 := by
  have hb : (N : ℝ) - 1 / 2 = -(1 / 2 : ℝ) + (N : ℝ) := by ring
  have h := intervalIntegral_sphereCurvature_ibp (a := -(1 / 2 : ℝ)) hN hs
    (contDiff_const (c := (1 : ℝ)))
  simp only [mul_one, deriv_const', mul_zero, intervalIntegral.integral_zero, sub_zero] at h
  rw [hb, deformedSpherePotential_def]; linarith

/-- Concrete sphere scalar curvature witness at $N = 2$: pointwise curvature is $2 \neq 4$, while
the total Gauss–Bonnet integral over $[-1/2, 3/2]$ equals $4$. -/
theorem erratum_spherePotential_scalarCurvature_witness :
    abreuScalarCurvature1D (spherePotential 2) (1 / 2) = 2 ∧
      abreuScalarCurvature1D (spherePotential 2) (1 / 2) ≠ 4 ∧
      (∫ x in (-(1 / 2 : ℝ))..((2 : ℝ) - 1 / 2),
        abreuScalarCurvature1D (spherePotential 2) x) = 4 := by
  have hx : (1 / 2 : ℝ) ∈ sphereInterior 2 := by rw [mem_sphereInterior_iff]; norm_num
  have hval : abreuScalarCurvature1D (spherePotential 2) (1 / 2) = 2 := by
    rw [abreuScalarCurvature1D_spherePotential hx]; norm_num
  have heq : spherePotential 2 = deformedSpherePotential 2 0 :=
    funext fun t ↦ (deformedSpherePotential_zero 2 t).symm
  exact ⟨hval, by rw [hval]; norm_num, heq ▸
    intervalIntegral_abreuScalarCurvature1D_deformedSpherePotential (by decide) le_rfl⟩

/-- **Large-`s` Pole Concentration on `[-1/2, N - 1/2]`**: for `0 < N` and `C²` test function `φ`,
$\lim_{s \to \infty} \int_{-1/2}^{N - 1/2} \mathrm{Sc}_s^{\mathrm{sph}}(x)\,\phi(x)\,dx =
2\phi(-1/2) + 2\phi(N - 1/2)$. -/
theorem tendsto_intervalIntegral_abreuScalarCurvature1D_deformedSpherePotential
    {N : ℕ} (hN : 0 < N) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Tendsto (fun s : ℝ ↦ ∫ x in (-(1 / 2 : ℝ))..((N : ℝ) - 1 / 2),
        abreuScalarCurvature1D (deformedSpherePotential N s) x * φ x)
      atTop (𝓝 (2 * φ (-(1 / 2 : ℝ)) + 2 * φ ((N : ℝ) - 1 / 2))) := by
  set a : ℝ := -(1 / 2 : ℝ)
  have hb : (N : ℝ) - 1 / 2 = a + (N : ℝ) := by dsimp only [a]; ring
  have hab : a ≤ a + (N : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg N)
  have hφ'' : Continuous (deriv (deriv φ)) := hφ.deriv'.continuous_deriv_one
  obtain ⟨M, hM⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Icc a (a + (N : ℝ))) hφ''.continuousOn
  have hrem : Tendsto (fun s : ℝ ↦ ∫ x in a..(a + (N : ℝ)),
      sphereInverseMetric a N s x * deriv (deriv φ) x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hzero : Tendsto (fun s : ℝ ↦ (N : ℝ) * max M 0 * s⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul ((N : ℝ) * max M 0)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    refine (eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le hab]
    have hu_cont := (contDiffOn_sphereInverseMetric (a := a) hN hs.le).2.continuousOn
    calc
      ‖∫ x in Ioc a (a + (N : ℝ)), sphereInverseMetric a N s x * deriv (deriv φ) x‖
        ≤ ∫ x in Ioc a (a + (N : ℝ)),
            ‖sphereInverseMetric a N s x * deriv (deriv φ) x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x in Ioc a (a + (N : ℝ)), max M 0 * s⁻¹ := by
          refine setIntegral_mono_on
            (((hu_cont.mul hφ''.continuousOn).norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
            (integrableOn_const (by simp)) measurableSet_Ioc fun x hx ↦ ?_
          have hxIcc : x ∈ Icc a (a + (N : ℝ)) := Ioc_subset_Icc_self hx
          have hxa : 0 ≤ x - a := sub_nonneg.mpr hxIcc.1
          have hbx : 0 ≤ (N : ℝ) + a - x := by linarith [hxIcc.2]
          have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          have hu_nn : 0 ≤ sphereInverseMetric a N s x := by
            rw [sphereInverseMetric_def]; positivity
          have hu_le : sphereInverseMetric a N s x ≤ s⁻¹ := by
            rw [sphereInverseMetric_def, ← one_div,
              div_le_div_iff₀ (sphereInverseMetric_denom_pos hN hs.le hxIcc) hs]
            nlinarith
          rw [norm_mul, Real.norm_of_nonneg hu_nn, mul_comm]
          exact (mul_le_mul_of_nonneg_right ((hM x hxIcc).trans (le_max_left M 0)) hu_nn).trans
            (mul_le_mul_of_nonneg_left hu_le (le_max_right M 0))
      _ = (N : ℝ) * max M 0 * s⁻¹ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
            add_sub_cancel_left, ENNReal.toReal_ofReal (Nat.cast_nonneg N)]; ring
  have hlim : Tendsto (fun s : ℝ ↦ 2 * φ a + 2 * φ (a + (N : ℝ)) -
      ∫ x in a..(a + (N : ℝ)), sphereInverseMetric a N s x * deriv (deriv φ) x)
      atTop (𝓝 (2 * φ a + 2 * φ (a + (N : ℝ)) - 0)) := tendsto_const_nhds.sub hrem
  rw [sub_zero, ← hb] at hlim
  refine hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
  dsimp only
  rw [hb, deformedSpherePotential_def]
  exact (intervalIntegral_sphereCurvature_ibp hN hs hφ).symm

end DeformedSphere

/-! ### Section 3: Plane Symplectic Potential, Affine Gauge Modification & Deformed Curvature -/

section DeformedPlane

/-- The canonical single-facet Guillemin ray potential on `[-1/2, ∞)`. -/
def planeCanonicalPotential : ℝ → ℝ := guilleminRayPotential (-(1 / 2 : ℝ))

theorem planeCanonicalPotential_def :
    planeCanonicalPotential = guilleminRayPotential (-(1 / 2 : ℝ)) := (rfl)

theorem planeCanonicalPotential_apply (x : ℝ) :
    planeCanonicalPotential x = (1 / 2) * (x + 1 / 2) * Real.log (x + 1 / 2) := by
  rw [planeCanonicalPotential_def, guilleminRayPotential_def,
    toricFacetPotential_def]
  have h : x - -(1 / 2 : ℝ) = x + 1 / 2 := by ring
  rw [h]

/-- The affine-gauge-modified plane potential
$\tilde{g}_P(x) = \frac{1}{2}(x + 1/2)\log(2(x + 1/2)) - x / 2$. -/
def planePotential (x : ℝ) : ℝ :=
  (1 / 2) * (x + 1 / 2) * Real.log (2 * (x + 1 / 2)) - x / 2

theorem planePotential_def (x : ℝ) :
    planePotential x = (1 / 2) * (x + 1 / 2) * Real.log (2 * (x + 1 / 2)) - x / 2 := (rfl)

@[grind =] theorem planePotential_neg_half : planePotential (-(1 / 2 : ℝ)) = 1 / 4 := by
  rw [planePotential_def]; norm_num

@[simp, grind =] theorem planePotential_neg_inv_two : planePotential (-2⁻¹) = 1 / 4 := by
  rw [planePotential_def]; norm_num

@[simp, grind =] theorem planePotential_zero : planePotential 0 = 0 := by
  rw [planePotential_def]; norm_num

/-- Affine gauge relation $\tilde{g}_P(x) - g_P^{\mathrm{can}}(x) =
\frac{\log 2 - 1}{2} x + \frac{\log 2}{4}$ on `planeInterior`. -/
theorem planePotential_sub_planeCanonicalPotential {x : ℝ} (hx : x ∈ planeInterior) :
    planePotential x - planeCanonicalPotential x =
      ((Real.log 2 - 1) / 2) * x + Real.log 2 / 4 := by
  have hxpos : 0 < x + 1 / 2 := by linarith [mem_planeInterior_iff.mp hx]
  rw [planePotential_def, planeCanonicalPotential_apply, Real.log_mul two_ne_zero hxpos.ne']
  ring

private lemma hasDerivAt_planePotential {x : ℝ} (hx : x ∈ planeInterior) :
    HasDerivAt planePotential ((1 / 2) * Real.log (2 * (x + 1 / 2))) x := by
  have hv_pos : 0 < 2 * (x + 1 / 2) := by linarith [mem_planeInterior_iff.mp hx]
  have hcomp := (hasDerivAt_toricFacetPotential hv_pos).comp x
    (((hasDerivAt_id' x).add_const (1 / 2 : ℝ)).const_mul 2)
  refine (((hcomp.const_mul (1 / 2 : ℝ)).fun_sub
    ((hasDerivAt_id' x).div_const 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
  dsimp only [Function.comp_apply]
  rw [toricFacetPotential_def, planePotential_def]; ring

/-- First derivative $\tilde{g}_P'(x) = \frac{1}{2}\log(2(x + 1/2))$ and coordinate modulus
$|w_0(x)| = \sqrt{2(x + 1/2)}$ on `planeInterior`. -/
theorem deriv_planePotential {x : ℝ} (hx : x ∈ planeInterior) :
    deriv planePotential x = (1 / 2) * Real.log (2 * (x + 1 / 2)) ∧
      Real.exp (deriv planePotential x) = Real.sqrt (2 * (x + 1 / 2)) := by
  have hv_pos : 0 < 2 * (x + 1 / 2) := by linarith [mem_planeInterior_iff.mp hx]
  have hd := (hasDerivAt_planePotential hx).deriv
  exact ⟨hd, by rw [hd, exp_half_mul_log hv_pos]⟩

private lemma hasDerivAt_deriv_planePotential {x : ℝ} (hx : x ∈ planeInterior) :
    HasDerivAt (deriv planePotential) (1 / (2 * (x + 1 / 2))) x := by
  have hv_pos : 0 < 2 * (x + 1 / 2) := by linarith [mem_planeInterior_iff.mp hx]
  have hev : deriv planePotential =ᶠ[𝓝 x] fun t ↦ (1 / 2) * Real.log (2 * (t + 1 / 2)) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ ht ↦ (deriv_planePotential ht).1
  refine ((((Real.hasDerivAt_log hv_pos.ne').comp x
    (((hasDerivAt_id' x).add_const (1 / 2 : ℝ)).const_mul 2)).const_mul
      (1 / 2)).congr_of_eventuallyEq hev).congr_deriv ?_
  have hne : 2 * x + 1 ≠ 0 := by linarith
  field_simp [hne]

/-- Affine gauge invariance of the plane Hessian on `planeInterior`. -/
theorem deriv_deriv_planePotential {x : ℝ} (hx : x ∈ planeInterior) :
    deriv (deriv planePotential) x = deriv (deriv planeCanonicalPotential) x ∧
      deriv (deriv planePotential) x = 1 / (2 * (x + 1 / 2)) := by
  have h1 := (hasDerivAt_deriv_planePotential hx).deriv
  have h2 := (deriv_deriv_guilleminRayPotential hx).2
  have hsub : x - -(1 / 2 : ℝ) = x + 1 / 2 := by ring
  exact ⟨by rw [planeCanonicalPotential_def, h2, hsub, h1], h1⟩

/-- Flatness of the undeformed plane: `planePotential` and `planeCanonicalPotential` have zero
Abreu scalar curvature on `planeInterior`. -/
theorem abreuScalarCurvature1D_planePotential {x : ℝ} (hx : x ∈ planeInterior) :
    abreuScalarCurvature1D planePotential x = 0 ∧
      abreuScalarCurvature1D planeCanonicalPotential x = 0 := by
  have hlin : deriv (deriv fun t : ℝ ↦ 2 * (t + 1 / 2)) x = 0 := by
    have hd1 : (deriv fun t : ℝ ↦ 2 * (t + 1 / 2)) = fun _ ↦ 2 := funext fun t ↦ by
      rw [(((hasDerivAt_id' t).add_const (1 / 2 : ℝ)).const_mul 2).deriv, mul_one]
    rw [hd1, deriv_const]
  have hcurv : ∀ g : ℝ → ℝ, EqOn (abreuInverseMetric g)
      (fun t : ℝ ↦ 2 * (t + 1 / 2)) planeInterior → abreuScalarCurvature1D g x = 0 := by
    intro g heq
    have hev : abreuInverseMetric g =ᶠ[𝓝 x] fun t ↦ 2 * (t + 1 / 2) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ hy ↦ heq hy
    have hev' : deriv (abreuInverseMetric g) =ᶠ[𝓝 x]
        deriv (fun t ↦ 2 * (t + 1 / 2)) :=
      hev.eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.deriv_eq hy
    rw [abreuScalarCurvature1D_def, hev'.deriv_eq, hlin, neg_zero]
  refine ⟨hcurv _ fun t ht ↦ ?_, hcurv _ fun t ht ↦ ?_⟩
  · rw [abreuInverseMetric_def, (deriv_deriv_planePotential ht).2, one_div, inv_inv]
  · rw [abreuInverseMetric_def, ← (deriv_deriv_planePotential ht).1,
      (deriv_deriv_planePotential ht).2, one_div, inv_inv]

/-- Deformed plane potential $g_s(x) = \tilde{g}_P(x) + \frac{s}{2} x^2$. -/
def deformedPlanePotential (s : ℝ) : ℝ → ℝ :=
  mabuchiDeformedPotential planePotential rotationalHamiltonian1D s

theorem deformedPlanePotential_def (s : ℝ) :
    deformedPlanePotential s =
      mabuchiDeformedPotential planePotential rotationalHamiltonian1D s := (rfl)

theorem deformedPlanePotential_apply (s x : ℝ) :
    deformedPlanePotential s x = planePotential x + (s / 2) * x ^ 2 := by
  rw [deformedPlanePotential_def, mabuchiDeformedPotential_def,
    rotationalHamiltonian1D_def]; ring

@[simp, grind =] theorem deformedPlanePotential_zero (x : ℝ) :
    deformedPlanePotential 0 x = planePotential x :=
  mabuchiDeformedPotential_zero_param _ _ _

/-- First derivative $g_s'(x) = \frac{1}{2}\log(2(x + 1/2)) + s x$ on `planeInterior`. -/
theorem deriv_deformedPlanePotential {x : ℝ} (hx : x ∈ planeInterior) (s : ℝ) :
    deriv (deformedPlanePotential s) x = (1 / 2) * Real.log (2 * (x + 1 / 2)) + s * x := by
  have hlog := toricLogRadius_mabuchi_rotational
    (hasDerivAt_planePotential hx).differentiableAt s
  rw [toricLogRadius_def, toricLogRadius_def] at hlog
  rw [deformedPlanePotential_def, hlog, (deriv_planePotential hx).1]

/-- Deformed plane complex coordinate modulus $|w_s(x)| = \sqrt{2(x + 1/2)}\, e^{s x}$ on
`planeInterior`. -/
theorem exp_deriv_deformedPlanePotential {x : ℝ} (hx : x ∈ planeInterior) (s : ℝ) :
    Real.exp (deriv (deformedPlanePotential s) x) =
      Real.sqrt (2 * (x + 1 / 2)) * Real.exp (s * x) := by
  have hv_pos : 0 < 2 * (x + 1 / 2) := by linarith [mem_planeInterior_iff.mp hx]
  rw [deriv_deformedPlanePotential hx s, Real.exp_add, exp_half_mul_log hv_pos]

/-- Deformed plane Hessian $g_s''(x) = \frac{2 s (x + 1/2) + 1}{2(x + 1/2)}$ on
`planeInterior`. -/
theorem deriv_deriv_deformedPlanePotential {x : ℝ} (hx : x ∈ planeInterior) (s : ℝ) :
    deriv (deriv (deformedPlanePotential s)) x =
      (2 * s * (x + 1 / 2) + 1) / (2 * (x + 1 / 2)) := by
  have hg_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ planePotential t :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ ht ↦
      (hasDerivAt_planePotential ht).differentiableAt
  have hne : 2 * (x + 1 / 2) ≠ 0 :=
    (by linarith [mem_planeInterior_iff.mp hx] : 0 < 2 * (x + 1 / 2)).ne'
  rw [deformedPlanePotential_def, deriv_deriv_mabuchi_rotational hg_ev
    (hasDerivAt_deriv_planePotential hx).differentiableAt s,
    (hasDerivAt_deriv_planePotential hx).deriv, div_add' _ _ _ hne]
  congr 1; ring

/-- Positive definiteness of the `2 × 2` Kähler block metric of the deformed plane on
`planeInterior` for `0 ≤ s`. -/
theorem toricBlockMetric_deformedPlanePotential_posDef {s x : ℝ}
    (hs : 0 ≤ s) (hx : x ∈ planeInterior) :
    (PaperLib.Geometry.Complex.toricBlockMetric
      (toricHessianMat1D (deformedPlanePotential s) x)).PosDef := by
  have hxpos : 0 < x + 1 / 2 := by linarith [mem_planeInterior_iff.mp hx]
  refine toricBlockMetric_toricHessianMat1D_posDef ?_
  rw [deriv_deriv_deformedPlanePotential hx s]; positivity

/-- Smooth rational reciprocal Hessian $u_s(x) = \frac{2(x + 1/2)}{2 s (x + 1/2) + 1}$ of the
deformed plane. -/
def planeInverseMetric (s x : ℝ) : ℝ := 2 * (x + 1 / 2) / (2 * s * (x + 1 / 2) + 1)

theorem planeInverseMetric_def (s x : ℝ) :
    planeInverseMetric s x = 2 * (x + 1 / 2) / (2 * s * (x + 1 / 2) + 1) := (rfl)

@[grind =] theorem planeInverseMetric_neg_half (s : ℝ) :
    planeInverseMetric s (-(1 / 2 : ℝ)) = 0 := by simp [planeInverseMetric_def]

@[simp, grind =] theorem planeInverseMetric_neg_inv_two (s : ℝ) :
    planeInverseMetric s (-2⁻¹) = 0 := by simp [planeInverseMetric_def]

/-- Agreement of `planeInverseMetric s` with `abreuInverseMetric (deformedPlanePotential s)` on
`planeInterior`. -/
theorem planeInverseMetric_eq_abreuInverseMetric {s x : ℝ} (hx : x ∈ planeInterior) :
    planeInverseMetric s x = abreuInverseMetric (deformedPlanePotential s) x := by
  rw [abreuInverseMetric_def, deriv_deriv_deformedPlanePotential hx s, inv_div,
    planeInverseMetric_def]

private lemma hasDerivAt_div_planeDenom_sq (c s x : ℝ) (hd : 2 * s * (x + 1 / 2) + 1 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c / (2 * s * (t + 1 / 2) + 1) ^ 2)
      (-4 * c * s / (2 * s * (x + 1 / 2) + 1) ^ 3) x := by
  have hden2 : HasDerivAt (fun t : ℝ ↦ (2 * s * (t + 1 / 2) + 1) ^ 2)
      (2 * (2 * s * (x + 1 / 2) + 1) ^ (2 - 1) * (2 * s)) x :=
    ((((((hasDerivAt_id' x).add_const (1 / 2 : ℝ)).const_mul (2 * s)).add_const 1).congr_deriv
      (mul_one (2 * s))).pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine ((hasDerivAt_const x c).div hden2 (pow_ne_zero 2 hd)).congr_deriv ?_
  exact (div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hd)) (pow_ne_zero 3 hd)).mpr (by ring)

/-- Deformed plane Abreu scalar curvature $\mathrm{Sc}_s(x) = \frac{8 s}{(2 s (x + 1/2) + 1)^3}$
on `planeInterior` for `0 ≤ s`. -/
theorem abreuScalarCurvature1D_deformedPlanePotential {s x : ℝ}
    (hs : 0 ≤ s) (hx : x ∈ planeInterior) :
    abreuScalarCurvature1D (deformedPlanePotential s) x =
      8 * s / (2 * s * (x + 1 / 2) + 1) ^ 3 := by
  have hxpos : 0 < x + 1 / 2 := by linarith [mem_planeInterior_iff.mp hx]
  have hd : 2 * s * (x + 1 / 2) + 1 ≠ 0 := (by positivity : 0 < 2 * s * (x + 1 / 2) + 1).ne'
  have hd1 : ∀ t, 2 * s * (t + 1 / 2) + 1 ≠ 0 →
      HasDerivAt (planeInverseMetric s) (2 / (2 * s * (t + 1 / 2) + 1) ^ 2) t := fun t hdt ↦ by
    have hnum := (((hasDerivAt_id' t).add_const (1 / 2 : ℝ)).const_mul 2).congr_deriv (mul_one 2)
    have hden := ((((hasDerivAt_id' t).add_const (1 / 2 : ℝ)).const_mul (2 * s)).add_const
      1).congr_deriv (mul_one (2 * s))
    refine (hnum.div hden hdt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (planeInverseMetric_def _ _).symm) |>.congr_deriv ?_
    congr 1; ring
  have hopen : IsOpen {t : ℝ | 2 * s * (t + 1 / 2) + 1 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hev_d : deriv (planeInverseMetric s) =ᶠ[𝓝 x] fun t ↦ 2 / (2 * s * (t + 1 / 2) + 1) ^ 2 :=
    Filter.eventually_of_mem (hopen.mem_nhds hd) fun t ht ↦ (hd1 t ht).deriv
  have hd2 := (hasDerivAt_div_planeDenom_sq 2 s x hd).congr_of_eventuallyEq hev_d
  have hev : abreuInverseMetric (deformedPlanePotential s) =ᶠ[𝓝 x]
      planeInverseMetric s :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ hy ↦
      (planeInverseMetric_eq_abreuInverseMetric hy).symm
  have hev' : deriv (abreuInverseMetric (deformedPlanePotential s)) =ᶠ[𝓝 x]
      deriv (planeInverseMetric s) :=
    hev.eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.deriv_eq hy
  rw [abreuScalarCurvature1D_def, hev'.deriv_eq, hd2.deriv]; ring

private lemma integral_Ici_deformedPlaneCurvature_tail {b s : ℝ}
    (hb : -(1 / 2 : ℝ) ≤ b) (hs : 0 < s) :
    IntegrableOn (fun x ↦ 8 * s / (2 * s * (x + 1 / 2) + 1) ^ 3) (Ici b) ∧
      (∫ x in Ici b, 8 * s / (2 * s * (x + 1 / 2) + 1) ^ 3) =
        2 / (2 * s * (b + 1 / 2) + 1) ^ 2 := by
  set F : ℝ → ℝ := fun x ↦ -2 / (2 * s * (x + 1 / 2) + 1) ^ 2
  set f : ℝ → ℝ := fun x ↦ 8 * s / (2 * s * (x + 1 / 2) + 1) ^ 3
  have hderiv : ∀ x ∈ Ici b, HasDerivAt F (f x) x := fun x hx ↦ by
    have hxnn : 0 ≤ x + 1 / 2 := by linarith [mem_Ici.mp hx]
    have hd : 2 * s * (x + 1 / 2) + 1 ≠ 0 := (by positivity : 0 < 2 * s * (x + 1 / 2) + 1).ne'
    exact (hasDerivAt_div_planeDenom_sq (-2) s x hd).congr_deriv (by dsimp only [f]; ring)
  have hnonneg : ∀ x ∈ Ioi b, 0 ≤ f x := fun x hx ↦ by
    dsimp only [f]; have hxnn : 0 ≤ x + 1 / 2 := by linarith [mem_Ioi.mp hx]
    positivity
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ ↦ 2 * s * (x + 1 / 2) + 1) atTop atTop :=
      ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)).atTop_add
        tendsto_const_nhds
    have h0 := (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlin)).const_mul (-2 : ℝ)
    rw [mul_zero] at h0
    exact h0.congr fun x ↦ by dsimp only [F, Function.comp_apply]; ring
  have hint_oi := integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim
  have hval_oi := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  refine ⟨hint_oi.congr_set_ae Ioi_ae_eq_Ici.symm, ?_⟩
  rw [integral_Ici_eq_integral_Ioi, hval_oi]; dsimp only [F]; ring

/-- Total scalar curvature on `[-1/2, ∞)` for `s > 0` equals `2` (single-pole curvature $4\pi$,
contrasting with `0` at `s = 0`). -/
theorem integral_planePolytope_abreuScalarCurvature1D_deformedPlanePotential
    {s : ℝ} (hs : 0 < s) :
    (∫ x in Ici (-(1 / 2 : ℝ)), 8 * s / (2 * s * (x + 1 / 2) + 1) ^ 3) = 2 ∧
      (∫ x in planePolytope, abreuScalarCurvature1D (deformedPlanePotential s) x) = 2 ∧
      (∫ x in planePolytope, abreuScalarCurvature1D (deformedPlanePotential 0) x) = 0 := by
  have h1 : (∫ x in Ici (-(1 / 2 : ℝ)), 8 * s / (2 * s * (x + 1 / 2) + 1) ^ 3) = 2 := by
    rw [(integral_Ici_deformedPlaneCurvature_tail le_rfl hs).2]; norm_num
  have h2 : (∫ x in planePolytope,
      abreuScalarCurvature1D (deformedPlanePotential s) x) = 2 := by
    rw [planePolytope_def, integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi
        (fun x hx ↦ abreuScalarCurvature1D_deformedPlanePotential hs.le hx),
      ← integral_Ici_eq_integral_Ioi, h1]
  have h3 : (∫ x in planePolytope,
      abreuScalarCurvature1D (deformedPlanePotential 0) x) = 0 := by
    have heq : deformedPlanePotential 0 = planePotential := funext deformedPlanePotential_zero
    rw [heq, planePolytope_def, integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi
        (fun x hx ↦ (abreuScalarCurvature1D_planePotential hx).1),
      integral_zero]
  exact ⟨h1, h2, h3⟩

/-- **Large-`s` Origin Concentration on `[-1/2, ∞)`**: for every bounded continuous `φ : ℝ → ℝ`
on `[-1/2, ∞)`, $\lim_{s \to \infty} \int_{[-1/2, \infty)}
\frac{8 s}{(2 s (x + 1/2) + 1)^3}\phi(x)\,dx = 2\phi(-1/2)$. -/
theorem tendsto_integral_planePolytope_deformedPlaneCurvature_mul {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Ici (-(1 / 2 : ℝ))))
    (hφ_bdd : ∃ M : ℝ, ∀ x ∈ Ici (-(1 / 2 : ℝ)), |φ x| ≤ M) :
    Tendsto (fun s : ℝ ↦
        ∫ x in Ici (-(1 / 2 : ℝ)), (8 * s / (2 * s * (x + 1 / 2) + 1) ^ 3) * φ x)
      atTop (𝓝 (2 * φ (-(1 / 2 : ℝ)))) ∧
      Tendsto (fun s : ℝ ↦
        ∫ x in planePolytope, abreuScalarCurvature1D (deformedPlanePotential s) x * φ x)
        atTop (𝓝 (2 * φ (-(1 / 2 : ℝ)))) := by
  have hmain : Tendsto (fun s : ℝ ↦
      ∫ x in Ici (-(1 / 2 : ℝ)), (8 * s / (2 * s * (x + 1 / 2) + 1) ^ 3) * φ x)
      atTop (𝓝 (2 * φ (-(1 / 2 : ℝ)))) := by
    obtain ⟨M, hM⟩ := hφ_bdd
    set C : ℝ := max M 0 + |φ (-(1 / 2 : ℝ))| + 1
    have hC_pos : 0 < C := by
      linarith [le_max_right M 0, abs_nonneg (φ (-(1 / 2 : ℝ)))]
    have hdiff_le_C : ∀ x ∈ Ici (-(1 / 2 : ℝ)), |φ x - φ (-(1 / 2 : ℝ))| ≤ C := fun x hx ↦ by
      linarith [abs_sub (φ x) (φ (-(1 / 2 : ℝ))), (hM x hx).trans (le_max_left M 0)]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (hφ_cont (-(1 / 2 : ℝ)) self_mem_Ici) (ε / 4) (by positivity)
    refine ⟨max 1 (4 * C / (ε * (δ / 2))), fun s hs ↦ ?_⟩
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs)
    set K : ℝ → ℝ := fun x ↦ 8 * s / (2 * s * (x + 1 / 2) + 1) ^ 3
    have hK_nonneg : ∀ x ∈ Ici (-(1 / 2 : ℝ)), 0 ≤ K x := fun x hx ↦ by
      dsimp only [K]; have hxnn : 0 ≤ x + 1 / 2 := by linarith [mem_Ici.mp hx]
      positivity
    have hK_int := (integral_Ici_deformedPlaneCurvature_tail le_rfl hs_pos).1
    have hK_tot := (integral_planePolytope_abreuScalarCurvature1D_deformedPlanePotential hs_pos).1
    have hKφ_int : IntegrableOn (fun x ↦ K x * φ x) (Ici (-(1 / 2 : ℝ))) := by
      have hbdd_ae : ∀ᵐ x ∂volume.restrict (Ici (-(1 / 2 : ℝ))), ‖φ x‖ ≤ max M 0 :=
        (ae_restrict_mem measurableSet_Ici).mono fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact (hM x hx).trans (le_max_left M 0)
      exact (hK_int.bdd_mul (hφ_cont.aestronglyMeasurable measurableSet_Ici) hbdd_ae).congr
        (Eventually.of_forall fun x ↦ mul_comm _ _)
    have hdiff_eq : (∫ x in Ici (-(1 / 2 : ℝ)), K x * φ x) - 2 * φ (-(1 / 2 : ℝ)) =
        ∫ x in Ici (-(1 / 2 : ℝ)), K x * (φ x - φ (-(1 / 2 : ℝ))) := by
      have hconst :
          2 * φ (-(1 / 2 : ℝ)) = ∫ x in Ici (-(1 / 2 : ℝ)), K x * φ (-(1 / 2 : ℝ)) := by
        rw [integral_mul_const, hK_tot]
      rw [hconst, ← integral_sub hKφ_int (hK_int.mul_const _)]
      exact setIntegral_congr_fun measurableSet_Ici fun x _ ↦ by ring
    set b : ℝ := -(1 / 2 : ℝ) + δ / 2
    have hab : -(1 / 2 : ℝ) ≤ b := by dsimp only [b]; linarith
    have htail_int : IntegrableOn ((Ici b).indicator K) (Ici (-(1 / 2 : ℝ))) :=
      hK_int.indicator measurableSet_Ici
    have hpw : ∀ x ∈ Ici (-(1 / 2 : ℝ)), ‖K x * (φ x - φ (-(1 / 2 : ℝ)))‖ ≤
        (ε / 4) * K x + C * (Ici b).indicator K x := fun x hx ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hK_nonneg x hx)]
      by_cases hxb : x ∈ Ici b
      · rw [indicator_of_mem hxb]
        linarith [mul_le_mul_of_nonneg_left (hdiff_le_C x hx) (hK_nonneg x hx),
          mul_nonneg (by positivity : 0 ≤ ε / 4) (hK_nonneg x hx)]
      · rw [indicator_of_notMem hxb, mul_zero, add_zero]
        have hlt : x < -(1 / 2 : ℝ) + δ / 2 := not_le.mp hxb
        have hdist : dist x (-(1 / 2 : ℝ)) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx)]; linarith
        have hclose : |φ x - φ (-(1 / 2 : ℝ))| ≤ ε / 4 := by
          rw [← Real.dist_eq]; exact (hδ hx hdist).le
        nlinarith [hK_nonneg x hx]
    have htail_eq : (∫ x in Ici (-(1 / 2 : ℝ)), (Ici b).indicator K x) =
        2 / (s * δ + 1) ^ 2 := by
      rw [setIntegral_indicator measurableSet_Ici, Ici_inter_Ici, max_eq_right hab,
        (integral_Ici_deformedPlaneCurvature_tail hab hs_pos).2]
      congr 1; dsimp only [b]; ring
    rw [Real.dist_eq, hdiff_eq, ← Real.norm_eq_abs]
    calc
      ‖∫ x in Ici (-(1 / 2 : ℝ)), K x * (φ x - φ (-(1 / 2 : ℝ)))‖
        ≤ ∫ x in Ici (-(1 / 2 : ℝ)), ‖K x * (φ x - φ (-(1 / 2 : ℝ)))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ici (-(1 / 2 : ℝ)), ((ε / 4) * K x + C * (Ici b).indicator K x) := by
          have hsub_int : IntegrableOn (fun x ↦ K x * (φ x - φ (-(1 / 2 : ℝ))))
              (Ici (-(1 / 2 : ℝ))) :=
            (hKφ_int.sub (hK_int.mul_const (φ (-(1 / 2 : ℝ))))).congr
              (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
          exact setIntegral_mono_on hsub_int.norm
            ((hK_int.const_mul (ε / 4)).add (htail_int.const_mul C)) measurableSet_Ici hpw
      _ = ε / 2 + 2 * C / (s * δ + 1) ^ 2 := by
          rw [integral_add (hK_int.const_mul (ε / 4)) (htail_int.const_mul C),
            integral_const_mul, integral_const_mul, hK_tot, htail_eq]; ring
      _ < ε := by
          have hs_ge : 4 * C / (ε * (δ / 2)) ≤ s := (le_max_right _ _).trans hs
          have hmul_sd : 4 * C ≤ s * (ε * (δ / 2)) := (div_le_iff₀ (by positivity)).mp hs_ge
          have htail_lt : 2 * C / (s * δ + 1) ^ 2 < ε / 2 := by
            rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
            nlinarith [mul_pos hs_pos hδ_pos, sq_nonneg (s * δ)]
          linarith
  refine ⟨hmain, hmain.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)⟩
  dsimp only
  rw [planePolytope_def, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
    rw [abreuScalarCurvature1D_deformedPlanePotential hs.le hx]

/-- Large-`s` origin concentration of `abreuScalarCurvature1D (deformedPlanePotential s)` on
`planePolytope` against any bounded continuous test function `φ`. -/
theorem tendsto_integral_planePolytope_abreuScalarCurvature1D_deformedPlanePotential {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ planePolytope)
    (hφ_bdd : ∃ M : ℝ, ∀ x ∈ planePolytope, |φ x| ≤ M) :
    Tendsto (fun s : ℝ ↦
        ∫ x in planePolytope, abreuScalarCurvature1D (deformedPlanePotential s) x * φ x)
      atTop (𝓝 (2 * φ (-(1 / 2 : ℝ)))) :=
  (tendsto_integral_planePolytope_deformedPlaneCurvature_mul hφ_cont hφ_bdd).2

end DeformedPlane

/-! ### Section 4: Strict Convexity, Strong Convexity Lower Bounds & Integer Evaluations -/

section ConvexityAndIntegerWeights

/-- Continuity of `spherePotential N` on all of `ℝ`. -/
@[fun_prop] theorem continuous_spherePotential (N : ℕ) : Continuous (spherePotential N) := by
  have heq : spherePotential N = fun x ↦
      toricFacetPotential (x - -(1 / 2 : ℝ)) +
        toricFacetPotential (-(1 / 2 : ℝ) + (N : ℝ) - x) := by
    funext x
    rw [spherePotential_def, spherePotentialGen_def, guilleminIntervalPotential_def]
  rw [heq]
  exact (continuous_toricFacetPotential.comp (continuous_id.sub continuous_const)).add
    (continuous_toricFacetPotential.comp (continuous_const.sub continuous_id))

/-- Strict convexity of `spherePotential N` on `sphereInterior N`. -/
theorem strictConvexOn_spherePotential (N : ℕ) :
    StrictConvexOn ℝ (sphereInterior N) (spherePotential N) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
    (continuous_spherePotential N).continuousOn fun x hx ↦ ?_
  rw [Function.iterate_succ_apply', Function.iterate_one,
    show spherePotential N = deformedSpherePotentialGen (-(1 / 2 : ℝ)) N 0 from
      funext fun t ↦ (deformedSpherePotentialGen_zero _ N t).symm]
  exact deriv_deriv_deformedSpherePotentialGen_pos le_rfl ⟨hx.1, by linarith [hx.2]⟩

/-- Continuity of `planePotential` on all of `ℝ`. -/
@[fun_prop] theorem continuous_planePotential : Continuous planePotential := by
  have heq : planePotential = fun x ↦
      (1 / 4 : ℝ) * ((2 * (x + 1 / 2)) * Real.log (2 * (x + 1 / 2))) - x / 2 := by
    funext x; rw [planePotential_def]; ring
  rw [heq]
  exact (continuous_const.mul (Real.continuous_mul_log.comp (by fun_prop))).sub (by fun_prop)

/-- Strict convexity of `planePotential` on `planeInterior`. -/
theorem strictConvexOn_planePotential : StrictConvexOn ℝ planeInterior planePotential := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi _)
    continuous_planePotential.continuousOn fun x hx ↦ ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, (deriv_deriv_planePotential hx).2]
  have hxpos : 0 < x + 1 / 2 := by linarith [mem_planeInterior_iff.mp hx]
  positivity

/-- Strong convexity lower bound on `sphereInterior N` (`0 < N`):
$x \mapsto 2 g_P^{\mathrm{sph}}(x) - \frac{2}{N} x^2$ is convex on `sphereInterior N`. -/
theorem convexOn_two_mul_spherePotential_sub_quad {N : ℕ} (hN : 0 < N) :
    ConvexOn ℝ (sphereInterior N)
      (fun x ↦ 2 * spherePotential N x - (2 / (N : ℝ)) * x ^ 2) := by
  set F : ℝ → ℝ := fun x ↦ 2 * spherePotential N x - (2 / (N : ℝ)) * x ^ 2
  have hd1 : ∀ x ∈ sphereInterior N,
      HasDerivAt F (2 * deriv (spherePotential N) x - (4 / (N : ℝ)) * x) x := fun x hx ↦ by
    have hx' : x ∈ Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + (N : ℝ)) := ⟨hx.1, by linarith [hx.2]⟩
    have hg := (hasDerivAt_spherePotentialGen hx').differentiableAt.hasDerivAt
    refine ((hg.const_mul 2).fun_sub
      ((hasDerivAt_pow 2 x).const_mul (2 / (N : ℝ)))).congr_deriv ?_
    rw [spherePotential_def]; ring
  have hd2 : ∀ x ∈ sphereInterior N,
      HasDerivAt (deriv F) ((N : ℝ) / ((x + 1 / 2) * ((N : ℝ) - 1 / 2 - x)) - 4 / (N : ℝ)) x := by
    intro x hx
    have hx' : x ∈ Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + (N : ℝ)) := ⟨hx.1, by linarith [hx.2]⟩
    have hev : deriv F =ᶠ[𝓝 x]
        fun t ↦ 2 * deriv (spherePotentialGen (-(1 / 2 : ℝ)) N) t - (4 / (N : ℝ)) * t :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ (hd1 t ht).deriv
    refine ((((hasDerivAt_deriv_spherePotentialGen hx').const_mul 2).fun_sub
      ((hasDerivAt_id' x).const_mul (4 / (N : ℝ)))).congr_of_eventuallyEq hev).congr_deriv ?_
    have hxa : 0 < x + 1 / 2 := by linarith [hx.1]
    have hbx : 0 < (N : ℝ) - 1 / 2 - x := by linarith [hx.2]
    have h1 : x - -(1 / 2 : ℝ) = x + 1 / 2 := by ring
    have h2 : (N : ℝ) + -(1 / 2 : ℝ) - x = (N : ℝ) - 1 / 2 - x := by ring
    rw [h1, h2, mul_one, mul_div_assoc', sub_left_inj]
    exact (div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hxa.ne') hbx.ne')
      (mul_ne_zero hxa.ne' hbx.ne')).mpr (by ring)
  refine convexOn_of_deriv2_nonneg' (convex_Ioo _ _)
    (fun x hx ↦ (hd1 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd2 x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, (hd2 x hx).deriv]
  have hxa : 0 < x + 1 / 2 := by linarith [hx.1]
  have hbx : 0 < (N : ℝ) - 1 / 2 - x := by linarith [hx.2]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsq : (N : ℝ) / ((x + 1 / 2) * ((N : ℝ) - 1 / 2 - x)) - 4 / (N : ℝ) =
      (2 * x - ((N : ℝ) - 1)) ^ 2 / ((x + 1 / 2) * ((N : ℝ) - 1 / 2 - x) * (N : ℝ)) := by
    rw [div_sub_div _ _ (mul_ne_zero hxa.ne' hbx.ne') hN_pos.ne']; congr 1; ring
  rw [hsq]; positivity

/-- Strong convexity lower bound on `[0, B]` (`0 ≤ B`):
$x \mapsto 2 \tilde{g}_P(x) - \frac{1}{2 B + 1} x^2$ is convex on `Set.Icc 0 B`. -/
theorem convexOn_two_mul_planePotential_sub_quad {B : ℝ} (hB : 0 ≤ B) :
    ConvexOn ℝ (Icc 0 B) (fun x ↦ 2 * planePotential x - (1 / (2 * B + 1)) * x ^ 2) := by
  set G : ℝ → ℝ := fun x ↦ 2 * planePotential x - (1 / (2 * B + 1)) * x ^ 2
  have hd1 : ∀ x ∈ planeInterior,
      HasDerivAt G (2 * deriv planePotential x - (2 / (2 * B + 1)) * x) x := fun x hx ↦ by
    refine (((hasDerivAt_planePotential hx).differentiableAt.hasDerivAt.const_mul 2).fun_sub
      ((hasDerivAt_pow 2 x).const_mul (1 / (2 * B + 1)))).congr_deriv ?_
    ring
  have hd2 : ∀ x ∈ planeInterior,
      HasDerivAt (deriv G) (2 / (2 * x + 1) - 2 / (2 * B + 1)) x := fun x hx ↦ by
    have hev : deriv G =ᶠ[𝓝 x] fun t ↦ 2 * deriv planePotential t - (2 / (2 * B + 1)) * t :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht ↦ (hd1 t ht).deriv
    refine ((((hasDerivAt_deriv_planePotential hx).const_mul 2).fun_sub
      ((hasDerivAt_id' x).const_mul (2 / (2 * B + 1)))).congr_of_eventuallyEq hev).congr_deriv ?_
    have hpos : 0 < 2 * x + 1 := by linarith [mem_planeInterior_iff.mp hx]
    have h2 : 2 * (x + 1 / 2) = 2 * x + 1 := by ring
    rw [h2]; ring
  have hsub : Icc 0 B ⊆ planeInterior := fun x hx ↦ by rw [mem_planeInterior_iff]; linarith [hx.1]
  refine convexOn_of_deriv2_nonneg' (convex_Icc 0 B)
    (fun x hx ↦ (hd1 x (hsub hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd2 x (hsub hx)).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, (hd2 x (hsub hx)).deriv]
  have hxpos : 0 < 2 * x + 1 := by linarith [hx.1]
  have hBpos : 0 < 2 * B + 1 := by linarith [hB]
  have hbx : 0 ≤ B - x := sub_nonneg.mpr hx.2
  have hdiff : 2 / (2 * x + 1) - 2 / (2 * B + 1) =
      4 * (B - x) / ((2 * x + 1) * (2 * B + 1)) := by
    rw [div_sub_div _ _ hxpos.ne' hBpos.ne']; congr 1; ring
  rw [hdiff]; positivity

private lemma exp_nat_add_half_mul_log {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Real.exp (((n : ℝ) + 1 / 2) * Real.log u) = u ^ n * Real.sqrt u := by
  have hsplit : ((n : ℝ) + 1 / 2) * Real.log u = n * Real.log u + (1 / 2) * Real.log u := by ring
  rw [hsplit, Real.exp_add, Real.exp_nat_mul, Real.exp_log hu, exp_half_mul_log hu]

/-- Exact `log`-free algebraic evaluation of $\exp(2 g_P^{\mathrm{sph}}(m))$ for $m < N$. -/
theorem exp_two_mul_spherePotential_nat {N m : ℕ} (hm : m < N) :
    Real.exp (2 * spherePotential N (m : ℝ)) =
      ((m : ℝ) + 1 / 2) ^ m * ((N : ℝ) - 1 / 2 - (m : ℝ)) ^ (N - 1 - m) *
        Real.sqrt (((m : ℝ) + 1 / 2) * ((N : ℝ) - 1 / 2 - (m : ℝ))) := by
  set k : ℕ := N - 1 - m
  have hk_cast : ((k : ℕ) : ℝ) = (N : ℝ) - 1 - (m : ℝ) := by
    dsimp only [k]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hu₁ : 0 < (m : ℝ) + 1 / 2 := by positivity
  have hu₂ : 0 < (N : ℝ) - 1 / 2 - (m : ℝ) := by
    linarith [show (m : ℝ) + 1 ≤ (N : ℝ) by exact_mod_cast hm]
  have hexp : 2 * spherePotential N (m : ℝ) =
      ((m : ℝ) + 1 / 2) * Real.log ((m : ℝ) + 1 / 2) +
        (((k : ℕ) : ℝ) + 1 / 2) * Real.log ((N : ℝ) - 1 / 2 - (m : ℝ)) := by
    rw [spherePotential_apply, hk_cast]; ring
  rw [hexp, Real.exp_add, exp_nat_add_half_mul_log hu₁ m, exp_nat_add_half_mul_log hu₂ k,
    Real.sqrt_mul hu₁.le]; ring

/-- Odd-integer power form of $\exp(2 g_P^{\mathrm{sph}}(m))$ for $m < N$. -/
theorem exp_two_mul_spherePotential_nat_odd {N m : ℕ} (hm : m < N) :
    Real.exp (2 * spherePotential N (m : ℝ)) =
      ((2 * (m : ℝ) + 1) ^ m * Real.sqrt (2 * (m : ℝ) + 1)) *
        ((2 * ((N - 1 - m : ℕ) : ℝ) + 1) ^ (N - 1 - m) *
          Real.sqrt (2 * ((N - 1 - m : ℕ) : ℝ) + 1)) / 2 ^ N := by
  set k : ℕ := N - 1 - m
  have hk_eq : N - 1 - m = k := rfl
  have hk_sum : m + k + 1 = N := by omega
  have hk_cast : (N : ℝ) - 1 / 2 - (m : ℝ) = (2 * (k : ℝ) + 1) / 2 := by
    have h1 : ((k : ℕ) : ℝ) = (N : ℝ) - 1 - (m : ℝ) := by
      dsimp only [k]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [h1]; ring
  have hm_cast : (m : ℝ) + 1 / 2 = (2 * (m : ℝ) + 1) / 2 := by ring
  rw [exp_two_mul_spherePotential_nat hm, hk_eq, hm_cast, hk_cast, div_pow, div_pow,
    show ((2 * (m : ℝ) + 1) / 2) * ((2 * (k : ℝ) + 1) / 2) =
      (2 * (m : ℝ) + 1) * (2 * (k : ℝ) + 1) / 2 ^ 2 by ring,
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← hk_sum, pow_add, pow_add, pow_one]
  field_simp

/-- Exact algebraic evaluation $\exp(2 \tilde{g}_P(m)) = (2 m + 1)^m \sqrt{2 m + 1}\, e^{-m}$ on
the plane for all $m \in \mathbb{N}$. -/
theorem exp_two_mul_planePotential_nat (m : ℕ) :
    Real.exp (2 * planePotential (m : ℝ)) =
      (2 * (m : ℝ) + 1) ^ m * Real.sqrt (2 * (m : ℝ) + 1) * Real.exp (-(m : ℝ)) := by
  have hu : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hexp : 2 * planePotential (m : ℝ) =
      ((m : ℝ) + 1 / 2) * Real.log (2 * (m : ℝ) + 1) + -(m : ℝ) := by
    rw [planePotential_def]
    have h2 : 2 * ((m : ℝ) + 1 / 2) = 2 * (m : ℝ) + 1 := by ring
    rw [h2]; ring
  rw [hexp, Real.exp_add, exp_nat_add_half_mul_log hu m]

end ConvexityAndIntegerWeights

end Papers.arxiv_2107_11360
