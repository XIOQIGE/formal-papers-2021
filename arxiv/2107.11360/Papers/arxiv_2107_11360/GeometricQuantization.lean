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

public import PaperLib.MeasureTheory.Integral.GaussianLocalization
public import Papers.arxiv_2107_11360.DeformedSurfaces

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Geometric Quantization, Half-Form Orbitals, and GCST Localization on Toric Surfaces

Formalization of Secs. 2.1, 2.3, 3.1–3.3, and 5.2 of Matos–Mera–Mourão–Mourão–Nunes
(`arXiv:2107.11360`, `M4N.tex`): $S^1$-orbit lengths, action-angle
$J$ similarity, toric divisors, pre-quantum $\bar\partial$, holomorphic sections, GCST semigroups,
half-form profiles, Proposition 1 and $L^2$-norm limits, and $U_s^{\mathrm{pre}}$ divergence.

## Main declarations

- **Geometry & divisors**: `toricOrbitLength`, `toricActionAngleAlmostComplex_eq_conj`,
  `toricTransitionFunc`, `int_divisor_regular_iff`, `halfForm_divisor_regular_iff`,
  `halfForm_divisor_sphere_iff`.
- **Pre-quantum & GCST**: `toricDbar`, `toricPreQuantumDbar`, `holomorphicSectionCoeff`,
  `toricPreQuantumDbar_holomorphicSectionCoeff`, `preQuantumOpQuad`, `quantumOpQuad`,
  `preQuantumEvolMode`, `gcstEvolMode`, `gcstEvolMode_holomorphicSection`.
- **Localization & asymptotics**: `sphereHessian`, `sphereBaseOrbitalFactor`,
  `sphereOrbitalProfile`, `sphereGCSTOrbitalProfile`, `sphereGCSTSectionCoeff`, `planeHessian`,
  `planeBaseOrbitalFactor`, `planeOrbitalProfile`, `planeGCSTOrbitalProfile`,
  `planeGCSTSectionCoeff`, `tendsto_integral_sphereGCSTSectionCoeff_mul`,
  `tendsto_integral_norm_sq_sphereGCSTOrbitalProfile_mul`,
  `tendsto_integral_norm_sq_sphereOrbitalProfile_atTop`,
  `tendsto_integral_planeGCSTSectionCoeff_mul`,
  `tendsto_integral_norm_sq_planeGCSTOrbitalProfile_mul`,
  `tendsto_integral_norm_sq_planeOrbitalProfile_atTop`, `erratum_halfFormNorm_sq_diverges`.

## Source correspondence (`M4N.tex`)

- ``, ``, ``, ``,
  ``: `toricOrbitLength`, `toricActionAngleAlmostComplex_eq_conj`,
  `toricTransitionFunc`, `int_divisor_regular_iff`, `halfForm_divisor_regular_iff`,
  `halfForm_divisor_sphere_iff`.
- ``, ``, ``,
  ``, ``, ``, ``,
  ``, ``, ``: `toricPreQuantumDbar`,
  `holomorphicSectionCoeff`, `preQuantumOpQuad`, `quantumOpQuad`, `preQuantumEvolMode`,
  `gcstEvolMode`, `sphereOrbitalProfile`, `planeOrbitalProfile`.
- ``, ``, ``,
  ``, ``, ``, ``,
  ``: `tendsto_integral_sphereGCSTSectionCoeff_mul`,
  `tendsto_integral_planeGCSTSectionCoeff_mul`,
  `tendsto_integral_norm_sq_sphereGCSTOrbitalProfile_mul`,
  `tendsto_integral_norm_sq_planeGCSTOrbitalProfile_mul`,
  `tendsto_integral_norm_sq_sphereOrbitalProfile_atTop`,
  `tendsto_integral_norm_sq_planeOrbitalProfile_atTop`.

## Formalization Notes

In `M4N.tex` Sec. 3.3 (L677–679 vs. L523, L883–887;
`README.md#formalization-notes` #3):
using $\|\sqrt{dz_s}\| = \sqrt{g_s''}$ causes the $L^2$ norm squared to diverge
(`erratum_halfFormNorm_sq_diverges`), while $(g_s'')^{1/4}$ gives vanishing $L^1$ integral and
preserves `\eqref{finallimit}`.
-/

public section
noncomputable section
open Filter Matrix MeasureTheory Metric Set ToricSymplectic
open scoped Topology Interval Real Papers.arxiv_2107_11360

namespace Papers.arxiv_2107_11360

/-! ### Section 1: $S^1$-Orbit Geometry, Action-Angle $J$ Similarity & Toric Divisors -/

/-- Circumference $2\pi / \sqrt{g''(x)}$ of the $S^1$-orbit at action coordinate `x`. -/
def toricOrbitLength (g : ℝ → ℝ) (x : ℝ) : ℝ := 2 * π / Real.sqrt (deriv (deriv g) x)
theorem toricOrbitLength_def (g : ℝ → ℝ) (x : ℝ) :
    toricOrbitLength g x = 2 * π / Real.sqrt (deriv (deriv g) x) := (rfl)
/-- Arc-length integral representation of `toricOrbitLength g x` over $\theta \in [0, 2\pi]$. -/
theorem toricOrbitLength_eq_intervalIntegral (g : ℝ → ℝ) (x : ℝ) :
    toricOrbitLength g x = ∫ _θ in (0 : ℝ)..(2 * π), (Real.sqrt (deriv (deriv g) x))⁻¹ := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, toricOrbitLength_def, div_eq_mul_inv]
private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun s ↦ (Real.sqrt_eq_rpow s).symm
/-- Collapse of $S^1$-orbit circumferences to $0$ on `(a, a + N)` as $s \to +\infty$. -/
theorem tendsto_toricOrbitLength_deformedSpherePotentialGen {a : ℝ} {N : ℕ} {x : ℝ}
    (hx : x ∈ Ioo a (a + (N : ℝ))) :
    Tendsto (fun s ↦ toricOrbitLength (deformedSpherePotentialGen a N s) x) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp
    (((tendsto_const_nhds (x := (N : ℝ) / (2 * (x - a) * ((N : ℝ) + a - x)))).add_atTop
      tendsto_id).congr fun s ↦ (deriv_deriv_deformedSpherePotentialGen hx s).1.symm))
/-- Collapse of $S^1$-orbit circumferences to $0$ on `sphereInterior N` as $s \to +\infty$. -/
theorem tendsto_toricOrbitLength_deformedSpherePotential {N : ℕ} {x : ℝ}
    (hx : x ∈ sphereInterior N) :
    Tendsto (fun s ↦ toricOrbitLength (deformedSpherePotential N s) x) atTop (𝓝 0) :=
  (tendsto_toricOrbitLength_deformedSpherePotentialGen (a := -(1 / 2 : ℝ)) (N := N)
    ⟨(mem_sphereInterior_iff.mp hx).1, by linarith [(mem_sphereInterior_iff.mp hx).2]⟩).congr
    fun _ ↦ by rw [deformedSpherePotential_def]
/-- Collapse of $S^1$-orbit circumferences to $0$ on `planeInterior` as $s \to +\infty$. -/
theorem tendsto_toricOrbitLength_deformedPlanePotential {x : ℝ} (hx : x ∈ planeInterior) :
    Tendsto (fun s ↦ toricOrbitLength (deformedPlanePotential s) x) atTop (𝓝 0) := by
  have hxpos : 0 < 2 * (x + 1 / 2) := by linarith [mem_planeInterior_iff.mp hx]
  refine tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (((tendsto_const_nhds
    (x := 1 / (2 * (x + 1 / 2)))).add_atTop tendsto_id).congr fun s ↦ by
      dsimp only [id_eq]; rw [deriv_deriv_deformedPlanePotential hx s, div_add' _ _ _ hxpos.ne']
      congr 1; ring))

/-- Standard complex structure $J_0 = [[0, 1], [-1, 0]]$ in $(y, \theta)$ coordinates. -/
def toricStandardAlmostComplex2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
theorem toricStandardAlmostComplex2_def : toricStandardAlmostComplex2 =
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := (rfl)
/-- Action-angle complex structure $J(u) = [[0, u^{-1}], [-u, 0]]$. -/
def toricActionAngleAlmostComplex (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then u⁻¹ else if i = 1 ∧ j = 0 then -u else 0
theorem toricActionAngleAlmostComplex_def (u : ℝ) : toricActionAngleAlmostComplex u =
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then u⁻¹ else if i = 1 ∧ j = 0 then -u else 0 := (rfl)
/-- Diagonal Jacobian matrix $\mathrm{diag}(u, 1)$ implementing $\partial_x = g'' \partial_y$. -/
def toricBasisChangeDiag (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![u, 1]
theorem toricBasisChangeDiag_def (u : ℝ) : toricBasisChangeDiag u = Matrix.diagonal ![u, 1] := (rfl)
/-- Similarity identity $\mathrm{diag}(u^{-1}, 1)\, J_0\, \mathrm{diag}(u, 1) = J(u)$. -/
theorem toricActionAngleAlmostComplex_eq_conj (u : ℝ) :
    toricBasisChangeDiag u⁻¹ * toricStandardAlmostComplex2 * toricBasisChangeDiag u =
      toricActionAngleAlmostComplex u := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toricBasisChangeDiag_def, toricStandardAlmostComplex2_def,
      toricActionAngleAlmostComplex_def, Matrix.mul_apply]
/-- Involution $J(u)^2 = -I_2$ for every $u \neq 0$. -/
theorem toricActionAngleAlmostComplex_sq {u : ℝ} (hu : u ≠ 0) :
    toricActionAngleAlmostComplex u ^ 2 = -1 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [toricActionAngleAlmostComplex_def, Matrix.mul_apply, hu]

/-- Toric line-bundle transition function $f_{1, 2}(w) = w^{-(l_1 + l_2)}$ on $U_1 \cap U_2$. -/
def toricTransitionFunc (l₁ l₂ : ℤ) (w : ℂ) : ℂ := w ^ (-(l₁ + l₂))
theorem toricTransitionFunc_def (l₁ l₂ : ℤ) (w : ℂ) :
    toricTransitionFunc l₁ l₂ w = w ^ (-(l₁ + l₂)) := (rfl)
/-- Cocycle compatibility $(w^{-1})^{l_2} = f_{1, 2}(w)\, w^{l_1}$ for $w \neq 0$. -/
theorem toricTransitionFunc_cocycle (l₁ l₂ : ℤ) {w : ℂ} (hw : w ≠ 0) :
    w⁻¹ ^ l₂ = toricTransitionFunc l₁ l₂ w * w ^ l₁ := by
  rw [toricTransitionFunc_def, ← zpow_add₀ hw, _root_.inv_zpow, ← _root_.zpow_neg]; congr 1; ring
/-- Integer divisor regularity: $m + l_1 \ge 0 \land -m + l_2 \ge 0 \iff m \in [-l_1, l_2]$. -/
theorem int_divisor_regular_iff (l₁ l₂ m : ℤ) :
    0 ≤ m + l₁ ∧ 0 ≤ -m + l₂ ↔ (m : ℝ) ∈ Icc (-(l₁ : ℝ)) (l₂ : ℝ) := by
  rw [mem_Icc, ← Int.cast_neg, Int.cast_le, Int.cast_le]; omega
/-- Half-form toric divisor regularity for half-integer weights $l_j = k_j + 1/2$. -/
theorem halfForm_divisor_regular_iff (k₁ k₂ m : ℤ) :
    0 ≤ (m : ℝ) + ((k₁ : ℝ) + 1 / 2) - 1 / 2 ∧ 0 ≤ -(m : ℝ) + ((k₂ : ℝ) + 1 / 2) - 1 / 2 ↔
      (m : ℝ) ∈ Icc (-((k₁ : ℝ) + 1 / 2)) ((k₂ : ℝ) + 1 / 2) := by
  rw [mem_Icc]; refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have : -k₁ - 1 < m := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
  have : m < k₂ + 1 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
  have h1 : (-(k₁ : ℝ)) ≤ m := by exact_mod_cast (show -k₁ ≤ m by omega)
  have h2 : (m : ℝ) ≤ k₂ := by exact_mod_cast (show m ≤ k₂ by omega)
  exact ⟨by linarith, by linarith⟩
/-- Half-form sphere divisor specialization ($k_1 = 0, k_2 = N - 1$) giving `spherePolytope N`. -/
theorem halfForm_divisor_sphere_iff (N : ℕ) (m : ℤ) :
    0 ≤ (m : ℝ) + (1 / 2 : ℝ) - 1 / 2 ∧ 0 ≤ -(m : ℝ) + ((N : ℝ) - 1 / 2) - 1 / 2 ↔
      (m : ℝ) ∈ spherePolytope N := by
  have h := halfForm_divisor_regular_iff 0 ((N : ℤ) - 1) m
  rwa [show ((0 : ℤ) : ℝ) + 1 / 2 = (1 / 2 : ℝ) by norm_num,
    show (((N : ℤ) - 1 : ℤ) : ℝ) + 1 / 2 = (N : ℝ) - 1 / 2 by push_cast; ring,
    ← spherePolytope_def] at h

/-! ### Section 2: Pre-Quantum Connection, Holomorphic Polarization & GCST Operators -/

/-- Toric Wirtinger $\bar\partial$-operator $((g'')^{-1}\partial_x + i\partial_\theta)f/2$. -/
def toricDbar (g : ℝ → ℝ) (f : ℝ → ℝ → ℂ) (x θ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (((deriv (deriv g) x : ℝ) : ℂ)⁻¹ * deriv (fun t ↦ f t θ) x +
    Complex.I * deriv (fun t ↦ f x t) θ)
theorem toricDbar_def (g : ℝ → ℝ) (f : ℝ → ℝ → ℂ) (x θ : ℝ) :
    toricDbar g f x θ = (1 / 2 : ℂ) * (((deriv (deriv g) x : ℝ) : ℂ)⁻¹ *
      deriv (fun t ↦ f t θ) x + Complex.I * deriv (fun t ↦ f x t) θ) := (rfl)
/-- Pre-quantum operator $\nabla_{\partial_{\bar z}} f = \partial_{\bar z} f + (x/2) f$. -/
def toricPreQuantumDbar (g : ℝ → ℝ) (f : ℝ → ℝ → ℂ) (x θ : ℝ) : ℂ :=
  toricDbar g f x θ + ((x / 2 : ℝ) : ℂ) * f x θ
theorem toricPreQuantumDbar_def (g : ℝ → ℝ) (f : ℝ → ℝ → ℂ) (x θ : ℝ) :
    toricPreQuantumDbar g f x θ = toricDbar g f x θ + ((x / 2 : ℝ) : ℂ) * f x θ := (rfl)
/-- Intertwining: $\partial_{\bar z}(e^\kappa f) = e^\kappa \nabla_{\partial_{\bar z}} f$. -/
theorem toricDbar_exp_kahlerConjugate_mul {g : ℝ → ℝ} {f : ℝ → ℝ → ℂ} {x θ : ℝ}
    (hg : DifferentiableAt ℝ g x) (hg₂ : DifferentiableAt ℝ (deriv g) x)
    (hg₂_ne : deriv (deriv g) x ≠ 0) (hf_x : DifferentiableAt ℝ (fun t ↦ f t θ) x) :
    toricDbar g (fun t φ ↦ (Real.exp (toricKahlerConjugate g t) : ℂ) * f t φ) x θ =
      (Real.exp (toricKahlerConjugate g x) : ℂ) * toricPreQuantumDbar g f x θ := by
  have hdx : deriv (fun t ↦ (Real.exp (toricKahlerConjugate g t) : ℂ) * f t θ) x =
      ((Real.exp (toricKahlerConjugate g x) * (x * deriv (deriv g) x) : ℝ) : ℂ) * f x θ +
        (Real.exp (toricKahlerConjugate g x) : ℂ) * deriv (fun t ↦ f t θ) x :=
    ((((hasDerivAt_toricKahlerConjugate hg hg₂.hasDerivAt).exp).ofReal_comp).mul
      hf_x.hasDerivAt).deriv
  have hg₂_c : ((deriv (deriv g) x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg₂_ne
  rw [toricDbar_def, hdx, deriv_const_mul_field, toricPreQuantumDbar_def, toricDbar_def]
  push_cast; field_simp [hg₂_c]; ring
/-- Equivalence $\nabla_{\partial_{\bar z}} f = 0 \iff \partial_{\bar z}(e^\kappa f) = 0$. -/
theorem toricPreQuantumDbar_eq_zero_iff {g : ℝ → ℝ} {f : ℝ → ℝ → ℂ} {x θ : ℝ}
    (hg : DifferentiableAt ℝ g x) (hg₂ : DifferentiableAt ℝ (deriv g) x)
    (hg₂_ne : deriv (deriv g) x ≠ 0) (hf_x : DifferentiableAt ℝ (fun t ↦ f t θ) x) :
    toricPreQuantumDbar g f x θ = 0 ↔
      toricDbar g (fun t φ ↦ (Real.exp (toricKahlerConjugate g t) : ℂ) * f t φ) x θ = 0 := by
  rw [toricDbar_exp_kahlerConjugate_mul hg hg₂ hg₂_ne hf_x, mul_eq_zero]
  exact ⟨Or.inr, fun h ↦ h.resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')⟩

/-- Unitary-frame amplitude $e^{-\kappa(x)}$ of the canonical toric section $\sigma_{P, s}$. -/
def holomorphicBaseAmplitude (g : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (-toricKahlerConjugate g x)
theorem holomorphicBaseAmplitude_def (g : ℝ → ℝ) (x : ℝ) :
    holomorphicBaseAmplitude g x = Real.exp (-toricKahlerConjugate g x) := (rfl)
/-- Unitary-frame coefficient of $w(x, \theta)^m e^{-\kappa(x)} \tilde s_0$. -/
def holomorphicSectionCoeff (g : ℝ → ℝ) (m : ℕ) (x θ : ℝ) : ℂ :=
  (toricComplexCoord g x (θ : ToricAngle)) ^ m * (holomorphicBaseAmplitude g x : ℂ)
theorem holomorphicSectionCoeff_def (g : ℝ → ℝ) (m : ℕ) (x θ : ℝ) :
    holomorphicSectionCoeff g m x θ =
      (toricComplexCoord g x (θ : ToricAngle)) ^ m * (holomorphicBaseAmplitude g x : ℂ) := (rfl)
/-- Explicit exponential formula for `holomorphicSectionCoeff g m x θ`. -/
theorem holomorphicSectionCoeff_eq_exp (g : ℝ → ℝ) (m : ℕ) (x θ : ℝ) :
    holomorphicSectionCoeff g m x θ =
      (Real.exp ((m : ℝ) * toricLogRadius g x - toricKahlerConjugate g x) : ℂ) *
        Complex.exp (Complex.I * (m : ℝ) * θ) := by
  rw [holomorphicSectionCoeff_def, toricComplexCoord_coe, ← Complex.exp_nat_mul,
    holomorphicBaseAmplitude_def, Complex.ofReal_exp, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
@[simp, grind =] theorem norm_holomorphicSectionCoeff (g : ℝ → ℝ) (m : ℕ) (x θ : ℝ) :
    ‖holomorphicSectionCoeff g m x θ‖ =
      Real.exp ((m : ℝ) * toricLogRadius g x - toricKahlerConjugate g x) := by
  rw [holomorphicSectionCoeff_eq_exp, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _),
    show Complex.I * (m : ℝ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
private lemma deriv_fourierMode_angle (m : ℕ) (c : ℂ) (θ : ℝ) :
    deriv (fun t : ℝ ↦ c * Complex.exp (Complex.I * (m : ℝ) * (t : ℂ))) θ =
      (Complex.I * (m : ℝ)) * (c * Complex.exp (Complex.I * (m : ℝ) * (θ : ℂ))) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.I * (m : ℝ) * (t : ℂ)) (Complex.I * (m : ℝ)) θ :=
    ((hasDerivAt_id' θ).ofReal_comp.const_mul (Complex.I * (m : ℝ))).congr_deriv (mul_one _)
  rw [((hd.cexp).const_mul c).deriv]; ring
/-- Holomorphicity of equivariant basis sections: $\nabla_{\partial_{\bar z}}(w^m \sigma_P) = 0$. -/
theorem toricPreQuantumDbar_holomorphicSectionCoeff {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) (hg₂ : DifferentiableAt ℝ (deriv g) x)
    (hg₂_ne : deriv (deriv g) x ≠ 0) (m : ℕ) (θ : ℝ) :
    toricPreQuantumDbar g (holomorphicSectionCoeff g m) x θ = 0 := by
  have hκ := (hasDerivAt_toricKahlerConjugate hg hg₂.hasDerivAt).differentiableAt
  have hf_x : DifferentiableAt ℝ (fun t ↦ holomorphicSectionCoeff g m t θ) x := by
    rw [show (fun t : ℝ ↦ holomorphicSectionCoeff g m t θ) = fun t ↦
      (Real.exp ((m : ℝ) * deriv g t - toricKahlerConjugate g t) : ℂ) *
        Complex.exp (Complex.I * (m : ℝ) * (θ : ℂ)) from
      funext fun t ↦ by rw [holomorphicSectionCoeff_eq_exp, toricLogRadius_def] ]
    exact (((hg₂.const_mul (m : ℝ)).sub hκ).exp.hasDerivAt.ofReal_comp.differentiableAt).mul_const _
  rw [toricPreQuantumDbar_eq_zero_iff hg hg₂ hg₂_ne hf_x,
    show (fun (t φ : ℝ) ↦ (Real.exp (toricKahlerConjugate g t) : ℂ) *
        holomorphicSectionCoeff g m t φ) = fun (t φ : ℝ) ↦
      (Real.exp ((m : ℝ) * deriv g t) : ℂ) * Complex.exp (Complex.I * (m : ℝ) * (φ : ℂ)) from
    funext fun t ↦ funext fun φ ↦ by
      rw [holomorphicSectionCoeff_eq_exp, toricLogRadius_def, ← mul_assoc,
        ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring,
    toricDbar_def, (((hg₂.hasDerivAt.const_mul (m : ℝ)).exp).ofReal_comp.mul_const
      (Complex.exp (Complex.I * (m : ℝ) * (θ : ℂ)))).deriv, deriv_fourierMode_angle]
  have hg₂_c : ((deriv (deriv g) x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg₂_ne
  push_cast; field_simp [hg₂_c]; ring_nf; simp only [Complex.I_sq]; ring

/-- General $S^1$-invariant pre-quantum operator $Q_{\mathrm{pre}}(H)(f \tilde s_0)$. -/
def preQuantumOp1D (H : ℝ → ℝ) (f : ℝ → ℝ → ℂ) (x θ : ℝ) : ℂ :=
  Complex.I * (-((deriv H x : ℝ) : ℂ) * deriv (fun t ↦ f x t) θ -
      Complex.I * (-(x * deriv H x : ℝ) : ℂ) * f x θ) + (H x : ℂ) * f x θ
theorem preQuantumOp1D_def (H : ℝ → ℝ) (f : ℝ → ℝ → ℂ) (x θ : ℝ) :
    preQuantumOp1D H f x θ = Complex.I * (-((deriv H x : ℝ) : ℂ) * deriv (fun t ↦ f x t) θ -
      Complex.I * (-(x * deriv H x : ℝ) : ℂ) * f x θ) + (H x : ℂ) * f x θ := (rfl)
/-- Pre-quantum operator $Q_{\mathrm{pre}}(x^2 / 2) f = -i x \partial_\theta f - (x^2 / 2) f$. -/
def preQuantumOpQuad (f : ℝ → ℝ → ℂ) (x θ : ℝ) : ℂ :=
  -Complex.I * (x : ℂ) * deriv (fun t ↦ f x t) θ - ((x ^ 2 / 2 : ℝ) : ℂ) * f x θ
theorem preQuantumOpQuad_def (f : ℝ → ℝ → ℂ) (x θ : ℝ) : preQuantumOpQuad f x θ =
    -Complex.I * (x : ℂ) * deriv (fun t ↦ f x t) θ - ((x ^ 2 / 2 : ℝ) : ℂ) * f x θ := (rfl)
/-- Derivation of `preQuantumOpQuad` from `preQuantumOp1D rotationalHamiltonian1D`. -/
theorem preQuantumOp1D_rotationalHamiltonian1D (f : ℝ → ℝ → ℂ) (x θ : ℝ) :
    preQuantumOp1D rotationalHamiltonian1D f x θ = preQuantumOpQuad f x θ := by
  rw [preQuantumOp1D_def, preQuantumOpQuad_def, deriv_rotationalHamiltonian1D,
    rotationalHamiltonian1D_def]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
/-- Pre-quantum coordinate operator $Q_{\mathrm{pre}}(x) f = -i \partial_\theta f$. -/
def preQuantumOpCoord (f : ℝ → ℝ → ℂ) (x θ : ℝ) : ℂ := -Complex.I * deriv (fun t ↦ f x t) θ
theorem preQuantumOpCoord_def (f : ℝ → ℝ → ℂ) (x θ : ℝ) :
    preQuantumOpCoord f x θ = -Complex.I * deriv (fun t ↦ f x t) θ := (rfl)
/-- Derivation of `preQuantumOpCoord` from `preQuantumOp1D id`. -/
theorem preQuantumOp1D_id (f : ℝ → ℝ → ℂ) (x θ : ℝ) :
    preQuantumOp1D id f x θ = preQuantumOpCoord f x θ := by
  rw [preQuantumOp1D_def, preQuantumOpCoord_def, deriv_id, id_eq]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring
/-- Polarization-preserving quantum operator $Q(x^2 / 2) = \frac{1}{2} Q_{\mathrm{pre}}(x)^2$. -/
def quantumOpQuad (f : ℝ → ℝ → ℂ) (x θ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * preQuantumOpCoord (preQuantumOpCoord f) x θ
theorem quantumOpQuad_def (f : ℝ → ℝ → ℂ) (x θ : ℝ) :
    quantumOpQuad f x θ = (1 / 2 : ℂ) * preQuantumOpCoord (preQuantumOpCoord f) x θ := (rfl)
/-- Explicit second-derivative formula $Q(x^2 / 2) f = -\frac{1}{2} \partial_\theta^2 f$. -/
theorem quantumOpQuad_eq_neg_half_second_deriv (f : ℝ → ℝ → ℂ) (x θ : ℝ) :
    quantumOpQuad f x θ = -(1 / 2 : ℂ) * deriv (fun t ↦ deriv (fun u ↦ f x u) t) θ := by
  rw [quantumOpQuad_def, preQuantumOpCoord_def,
    show (fun t : ℝ ↦ preQuantumOpCoord f x t) = fun t ↦ -Complex.I * deriv (fun u ↦ f x u) t
      from funext fun _ ↦ preQuantumOpCoord_def f x _, deriv_const_mul_field]
  ring_nf; simp only [Complex.I_sq]; ring
/-- Eigenvalue $m$ of $Q_{\mathrm{pre}}(x)$ on Fourier mode $R(x) e^{i m \theta}$. -/
theorem preQuantumOpCoord_fourierMode (m : ℕ) (R : ℝ → ℂ) (x θ : ℝ) :
    preQuantumOpCoord (fun u φ ↦ R u * Complex.exp (Complex.I * (m : ℝ) * (φ : ℂ))) x θ =
      ((m : ℝ) : ℂ) * (R x * Complex.exp (Complex.I * (m : ℝ) * (θ : ℂ))) := by
  rw [preQuantumOpCoord_def, deriv_fourierMode_angle]; ring_nf; simp only [Complex.I_sq]; ring
/-- Eigenvalue $m x - x^2 / 2$ of $Q_{\mathrm{pre}}(x^2 / 2)$ on Fourier modes. -/
theorem preQuantumOpQuad_fourierMode (m : ℕ) (R : ℝ → ℂ) (x θ : ℝ) :
    preQuantumOpQuad (fun u φ ↦ R u * Complex.exp (Complex.I * (m : ℝ) * (φ : ℂ))) x θ =
      (((m : ℝ) * x - x ^ 2 / 2 : ℝ) : ℂ) *
        (R x * Complex.exp (Complex.I * (m : ℝ) * (θ : ℂ))) := by
  rw [preQuantumOpQuad_def, deriv_fourierMode_angle]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring
/-- Eigenvalue $m^2 / 2$ of $Q(x^2 / 2)$ on Fourier modes. -/
theorem quantumOpQuad_fourierMode (m : ℕ) (R : ℝ → ℂ) (x θ : ℝ) :
    quantumOpQuad (fun u φ ↦ R u * Complex.exp (Complex.I * (m : ℝ) * (φ : ℂ))) x θ =
      (((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * (R x * Complex.exp (Complex.I * (m : ℝ) * (θ : ℂ))) := by
  rw [quantumOpQuad_eq_neg_half_second_deriv,
    show (fun t : ℝ ↦ deriv (fun u : ℝ ↦ R x * Complex.exp (Complex.I * (m : ℝ) * (u : ℂ))) t) =
      fun t : ℝ ↦ (Complex.I * (m : ℝ) * R x) * Complex.exp (Complex.I * (m : ℝ) * (t : ℂ)) from
      funext fun t ↦ by rw [deriv_fourierMode_angle]; ring, deriv_fourierMode_angle]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring

/-- Pre-quantum imaginary-time evolution $U_s^{\mathrm{pre}} = e^{s Q_{\mathrm{pre}}(H)}$. -/
def preQuantumEvolMode (s : ℝ) (m : ℕ) (R : ℝ → ℂ) (x θ : ℝ) : ℂ :=
  (Real.exp (s * ((m : ℝ) * x - x ^ 2 / 2)) : ℂ) * R x * Complex.exp (Complex.I * (m : ℝ) * (θ : ℂ))
theorem preQuantumEvolMode_def (s : ℝ) (m : ℕ) (R : ℝ → ℂ) (x θ : ℝ) :
    preQuantumEvolMode s m R x θ = (Real.exp (s * ((m : ℝ) * x - x ^ 2 / 2)) : ℂ) * R x *
      Complex.exp (Complex.I * (m : ℝ) * (θ : ℂ)) := (rfl)
/-- Generalized coherent state transform $U_s = e^{s Q_{\mathrm{pre}}(H)} e^{-s Q(H)}$. -/
def gcstEvolMode (s : ℝ) (m : ℕ) (R : ℝ → ℂ) (x θ : ℝ) : ℂ :=
  (Real.exp (-s * ((m : ℝ) ^ 2 / 2)) : ℂ) * preQuantumEvolMode s m R x θ
theorem gcstEvolMode_def (s : ℝ) (m : ℕ) (R : ℝ → ℂ) (x θ : ℝ) : gcstEvolMode s m R x θ =
    (Real.exp (-s * ((m : ℝ) ^ 2 / 2)) : ℂ) * preQuantumEvolMode s m R x θ := (rfl)
/-- Imaginary-time semigroup ODE for $U_s^{\mathrm{pre}}$. -/
theorem hasDerivAt_preQuantumEvolMode (s : ℝ) (m : ℕ) (R : ℝ → ℂ) (x θ : ℝ) :
    HasDerivAt (fun t ↦ preQuantumEvolMode t m R x θ)
      (preQuantumOpQuad (preQuantumEvolMode s m R) x θ) s := by
  set r : ℝ := (m : ℝ) * x - x ^ 2 / 2
  rw [show (fun t ↦ preQuantumEvolMode t m R x θ) =
      fun t ↦ (Real.exp (t * r) : ℂ) * (R x * Complex.exp (Complex.I * (m : ℝ) * (θ : ℂ))) from
    funext fun t ↦ by rw [preQuantumEvolMode_def]; ring]
  refine (((((hasDerivAt_id' s).mul_const r).congr_deriv (one_mul r)).exp).ofReal_comp.mul_const
    _).congr_deriv ?_
  rw [show preQuantumEvolMode s m R = fun (u φ : ℝ) ↦ ((Real.exp (s * ((m : ℝ) * u - u ^ 2 / 2)) :
      ℂ) * R u) * Complex.exp (Complex.I * (m : ℝ) * (φ : ℂ)) from
    funext fun u ↦ funext fun φ ↦ preQuantumEvolMode_def s m R u φ, preQuantumOpQuad_fourierMode]
  dsimp only [r]; push_cast; ring
/-- Imaginary-time semigroup ODE for $U_s$. -/
theorem hasDerivAt_gcstEvolMode (s : ℝ) (m : ℕ) (R : ℝ → ℂ) (x θ : ℝ) :
    HasDerivAt (fun t ↦ gcstEvolMode t m R x θ)
      (preQuantumOpQuad (gcstEvolMode s m R) x θ - quantumOpQuad (gcstEvolMode s m R) x θ) s := by
  set r : ℝ := (m : ℝ) * x - x ^ 2 / 2 - (m : ℝ) ^ 2 / 2
  have hexp : ∀ t : ℝ, (Real.exp (-t * ((m : ℝ) ^ 2 / 2)) : ℂ) *
      (Real.exp (t * ((m : ℝ) * x - x ^ 2 / 2)) : ℂ) = (Real.exp (t * r) : ℂ) := fun t ↦ by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; dsimp only [r]; ring
  rw [show (fun t ↦ gcstEvolMode t m R x θ) = fun t ↦ (Real.exp (t * r) : ℂ) * (R x *
      Complex.exp (Complex.I * (m : ℝ) * (θ : ℂ))) from funext fun t ↦ by
    rw [gcstEvolMode_def, preQuantumEvolMode_def, ← mul_assoc, ← mul_assoc, hexp t]; ring]
  refine (((((hasDerivAt_id' s).mul_const r).congr_deriv (one_mul r)).exp).ofReal_comp.mul_const
    _).congr_deriv ?_
  rw [show gcstEvolMode s m R = fun (u φ : ℝ) ↦ ((Real.exp (-s * ((m : ℝ) ^ 2 / 2)) : ℂ) *
      ((Real.exp (s * ((m : ℝ) * u - u ^ 2 / 2)) : ℂ) * R u)) *
      Complex.exp (Complex.I * (m : ℝ) * (φ : ℂ)) from
    funext fun u ↦ funext fun φ ↦ by rw [gcstEvolMode_def, preQuantumEvolMode_def]; ring,
    preQuantumOpQuad_fourierMode, quantumOpQuad_fourierMode, ← sub_mul,
    ← mul_assoc (Real.exp (-s * ((m : ℝ) ^ 2 / 2)) : ℂ), hexp s]; dsimp only [r]; push_cast; ring
/-- Pre-quantum evolution maps $J_0$-holomorphic basis sections to $J_s$-holomorphic ones. -/
theorem preQuantumEvolMode_holomorphicSection {g : ℝ → ℝ} {x : ℝ} (hg : DifferentiableAt ℝ g x)
    (s : ℝ) (m : ℕ) (θ : ℝ) : preQuantumEvolMode s m
      (fun t ↦ (Real.exp ((m : ℝ) * toricLogRadius g t - toricKahlerConjugate g t) : ℂ)) x θ =
      holomorphicSectionCoeff (mabuchiDeformedPotential g rotationalHamiltonian1D s) m x θ := by
  rw [preQuantumEvolMode_def, holomorphicSectionCoeff_eq_exp,
    toricLogRadius_mabuchi_rotational hg s, toricKahlerConjugate_mabuchi_rotational hg s,
    ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
/-- GCST action on holomorphic basis sections: $U_s(\sigma_0^m) = e^{-s m^2/2}\sigma_s^m$. -/
theorem gcstEvolMode_holomorphicSection {g : ℝ → ℝ} {x : ℝ} (hg : DifferentiableAt ℝ g x)
    (s : ℝ) (m : ℕ) (θ : ℝ) : gcstEvolMode s m
      (fun t ↦ (Real.exp ((m : ℝ) * toricLogRadius g t - toricKahlerConjugate g t) : ℂ)) x θ =
      (Real.exp (-s * (m : ℝ) ^ 2 / 2) : ℂ) *
        holomorphicSectionCoeff (mabuchiDeformedPotential g rotationalHamiltonian1D s) m x θ := by
  rw [gcstEvolMode_def, preQuantumEvolMode_holomorphicSection hg s m θ]; congr 3; ring
/-- Exact real modulus of the GCST-evolved holomorphic section via Gaussian square completion. -/
theorem norm_gcstEvolMode_holomorphicSection {g : ℝ → ℝ} {x : ℝ} (hg : DifferentiableAt ℝ g x)
    (s : ℝ) (m : ℕ) (θ : ℝ) :
    ‖gcstEvolMode s m
        (fun t ↦ (Real.exp ((m : ℝ) * toricLogRadius g t - toricKahlerConjugate g t) : ℂ)) x θ‖ =
        Real.exp (-(s / 2) * (x - (m : ℝ)) ^ 2) *
          Real.exp ((m : ℝ) * toricLogRadius g x - toricKahlerConjugate g x) ∧
      ‖gcstEvolMode s m
          (fun t ↦ (Real.exp ((m : ℝ) * toricLogRadius g t - toricKahlerConjugate g t) : ℂ))
          x θ‖ = Real.exp (-(s / 2) * (x - (m : ℝ)) ^ 2 - deriv g x * (x - (m : ℝ)) + g x) := by
  have h1 : -s * (m : ℝ) ^ 2 / 2 +
      ((m : ℝ) * toricLogRadius (mabuchiDeformedPotential g rotationalHamiltonian1D s) x -
        toricKahlerConjugate (mabuchiDeformedPotential g rotationalHamiltonian1D s) x) =
      -(s / 2) * (x - (m : ℝ)) ^ 2 - deriv g x * (x - (m : ℝ)) + g x := by
    linarith [mabuchi_rotational_exponent_eq hg s (m : ℝ)]
  rw [gcstEvolMode_holomorphicSection hg s m θ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), norm_holomorphicSectionCoeff, ← Real.exp_add, h1]
  exact ⟨by rw [← Real.exp_add, toricLogRadius_def, toricKahlerConjugate_def]; congr 1; ring, rfl⟩

/-! ### Section 3: Explicit Sphere & Plane Half-Form Orbitals, Localization & Norm Asymptotics -/

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
private lemma tendsto_div_add_const (c x : ℝ) : Tendsto (fun s : ℝ ↦ c / s + x) atTop (𝓝 x) := by
  simpa only [zero_add, id_eq] using
    ((tendsto_const_nhds (x := c)).div_atTop tendsto_id).add (tendsto_const_nhds (x := x))
private lemma tendsto_exp_mul_pos_atTop {f : ℝ → ℝ} {L m : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hf : Tendsto (fun s ↦ Real.exp (-s * m ^ 2) * f s) atTop (𝓝 L)) : Tendsto f atTop atTop :=
  ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const
    (sq_pos_of_pos hm))).atTop_mul_pos hL hf).congr fun s ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [← mul_assoc, ← Real.exp_add]; simp
private lemma integrableOn_of_gcst_sq {S : Set ℝ} {G O : ℝ → ℂ} {s : ℝ} {m : ℕ}
    (hG : IntegrableOn (fun x ↦ ‖G x‖ ^ 2) S)
    (hscale : ∀ x, ‖G x‖ ^ 2 = Real.exp (-s * (m : ℝ) ^ 2) * ‖O x‖ ^ 2) :
    IntegrableOn (fun x ↦ ‖O x‖ ^ 2) S :=
  (hG.const_mul (Real.exp (s * (m : ℝ) ^ 2))).congr (Eventually.of_forall fun x ↦ by
    dsimp only; rw [hscale, ← mul_assoc, ← Real.exp_add]; simp)
private lemma integral_pos_of_gcst_sq {S : Set ℝ} (hS : MeasurableSet S) {G O : ℝ → ℂ} {s : ℝ}
    {m : ℕ} (hpos : 0 < ∫ x in S, ‖G x‖ ^ 2)
    (hscale : ∀ x, ‖G x‖ ^ 2 = Real.exp (-s * (m : ℝ) ^ 2) * ‖O x‖ ^ 2) :
    0 < ∫ x in S, ‖O x‖ ^ 2 := by
  have heq : (∫ x in S, ‖G x‖ ^ 2) = Real.exp (-s * (m : ℝ) ^ 2) * ∫ x in S, ‖O x‖ ^ 2 := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun hS fun x _ ↦ hscale x
  exact pos_of_mul_pos_right (heq ▸ hpos) (Real.exp_nonneg _)
private lemma tendsto_exp_mul_of_gcst_sq {S : Set ℝ} (hS : MeasurableSet S) {G O : ℝ → ℝ → ℂ}
    {m : ℕ} {L : ℝ} (hG : Tendsto (fun s ↦ ∫ x in S, ‖G s x‖ ^ 2) atTop (𝓝 L))
    (hscale : ∀ s x, ‖G s x‖ ^ 2 = Real.exp (-s * (m : ℝ) ^ 2) * ‖O s x‖ ^ 2) :
    Tendsto (fun s ↦ Real.exp (-s * (m : ℝ) ^ 2) * ∫ x in S, ‖O s x‖ ^ 2) atTop (𝓝 L) :=
  hG.congr fun s ↦ by rw [← integral_const_mul]; exact setIntegral_congr_fun hS fun x _ ↦ hscale s x
private lemma norm_sq_orbitalProfile_aux {g : ℝ → ℝ} {x : ℝ} (m : ℕ) (θ : ToricAngle) {z : ℂ}
    (hpos : 0 < deriv (deriv g) x) (hz : z = (((deriv (deriv g) x) ^ (1 / 4 : ℝ) *
        Real.exp (-toricKahlerConjugate g x) : ℝ) : ℂ) * (Real.exp (toricLogRadius g x) : ℂ) ^ m) :
    ‖z‖ ^ 2 = Real.sqrt (deriv (deriv g) x) *
      Real.exp (-2 * toricKahlerConjugate g x) * ‖toricComplexCoord g x θ‖ ^ (2 * m) := by
  rw [hz, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hpos.le _) (Real.exp_nonneg _)),
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, mul_pow, ← Real.rpow_natCast (_ ^ _),
    ← Real.rpow_mul hpos.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.exp_nat_mul, ← pow_mul, mul_comm m 2, norm_toricComplexCoord]; congr 3; push_cast; ring
private lemma norm_sq_gcst_exp_mul_aux (s : ℝ) (m : ℕ) (z : ℂ) :
    ‖(Real.exp (-s * (m : ℝ) ^ 2 / 2) : ℂ) * z‖ ^ 2 = Real.exp (-s * (m : ℝ) ^ 2) * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow,
    ← Real.exp_nat_mul]; congr 2; push_cast; ring
private lemma norm_sq_gcst_sqrt_exp_aux {h B : ℝ} (hh : 0 ≤ h) (s : ℝ) (m : ℕ) (x : ℝ) :
    Real.exp (-s * (m : ℝ) ^ 2) *
        (h ^ (1 / 4 : ℝ) * Real.exp (s * (m : ℝ) * x - s * x ^ 2 / 2) * B) ^ 2 =
      Real.sqrt h * Real.exp (-s * (x - (m : ℝ)) ^ 2) * B ^ 2 := by
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hh,
    show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.exp_nat_mul,
    show Real.exp (-s * (m : ℝ) ^ 2) * (Real.sqrt h * Real.exp ((2 : ℕ) *
      (s * (m : ℝ) * x - s * x ^ 2 / 2)) * B ^ 2) = Real.sqrt h * (Real.exp (-s * (m : ℝ) ^ 2) *
        Real.exp ((2 : ℕ) * (s * (m : ℝ) * x - s * x ^ 2 / 2))) * B ^ 2 by ring, ← Real.exp_add]
  congr 3; push_cast; ring
private lemma tendstoUniformlyOn_sqrt_hessian_ratio {S : Set ℝ} {h₀ F : ℝ → ℝ} {B M : ℝ}
    (hB : 0 ≤ B) (hh₀ : ∀ x ∈ S, 0 ≤ h₀ x ∧ h₀ x ≤ B) (hF : ∀ x ∈ S, |F x| ≤ M) :
    TendstoUniformlyOn (fun s x ↦ Real.sqrt (h₀ x / s + 1) * F x) F atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [eventually_gt_atTop (max 0 (B * max M 0 / ε))] with s hs x hx
  have hs_pos : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
  have hdiv_nn : 0 ≤ h₀ x / s := div_nonneg (hh₀ x hx).1 hs_pos.le
  have hge : 1 ≤ Real.sqrt (h₀ x / s + 1) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hle : Real.sqrt (h₀ x / s + 1) ≤ h₀ x / s + 1 :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  have h1 : |Real.sqrt (h₀ x / s + 1) - 1| ≤ B / s := by
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    exact (by linarith : _ ≤ h₀ x / s).trans (div_le_div_of_nonneg_right (hh₀ x hx).2 hs_pos.le)
  have h2 : B / s * max M 0 < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs_pos]
    exact ((div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hs)).trans_eq (mul_comm _ _)
  rw [Real.dist_eq, show F x - Real.sqrt (h₀ x / s + 1) * F x =
    -(Real.sqrt (h₀ x / s + 1) - 1) * F x by ring, abs_mul, abs_neg]
  exact (mul_le_mul h1 ((hF x hx).trans (le_max_left M 0)) (abs_nonneg _)
    (div_nonneg hB hs_pos.le)).trans_lt h2
private lemma tendsto_setIntegral_sqrt_hessian_gaussian
    {α m δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {S : Set ℝ} (hS : MeasurableSet S)
    (hball : ball m δ ⊆ S) (hcb : closedBall m δ ⊆ S) {h₀ A φ G : ℝ → ℝ} {B M_φ : ℝ} (hB : 0 ≤ B)
    (hmeas : ∀ᶠ s in atTop, AEStronglyMeasurable (fun x ↦ Real.sqrt (h₀ x + s) *
      Real.exp (-α * s * (x - m) ^ 2) * A x * φ x) (volume.restrict S))
    (hA_cont : ContinuousOn A (closedBall m δ)) (hφ_cont : ContinuousOn φ S)
    (hh₀ : ∀ x ∈ ball m δ, 0 ≤ h₀ x ∧ h₀ x ≤ B) (hφ_bdd : ∀ x ∈ S, |φ x| ≤ M_φ)
    (hG_int : IntegrableOn G S)
    (hbound : ∀ s ≥ 0, ∀ x ∈ S, |Real.sqrt (h₀ x + s) * A x| ≤ (1 + Real.sqrt s) * G x) :
    Tendsto
      (fun s ↦ ∫ x in S, Real.sqrt (h₀ x + s) * Real.exp (-α * s * (x - m) ^ 2) * A x * φ x)
      atTop (𝓝 (Real.sqrt (π / α) * (A m * φ m))) := by
  set F : ℝ → ℝ := fun x ↦ A x * φ x; set C_φ : ℝ := max M_φ 0
  have hF_cb : ContinuousOn F (closedBall m δ) := hA_cont.mul (hφ_cont.mono hcb)
  obtain ⟨M_F, hM_F⟩ := (isCompact_closedBall m δ).exists_bound_of_continuousOn hF_cb
  have hK_ball : ∀ᶠ s in atTop, ∀ x ∈ ball m δ,
      Real.sqrt (h₀ x + s) * Real.exp (-α * s * (x - m) ^ 2) * A x * φ x =
        Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * (Real.sqrt (h₀ x / s + 1) * F x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs x _
    have hsq : Real.sqrt (h₀ x + s) = Real.sqrt s * Real.sqrt (h₀ x / s + 1) := by
      rw [← Real.sqrt_mul hs.le]; congr 1; field_simp [hs.ne']
    rw [hsq]; dsimp only [F]; ring
  have hK_tail : ∀ᶠ s in atTop, ∀ x ∈ S \ ball m δ,
      |Real.sqrt (h₀ x + s) * Real.exp (-α * s * (x - m) ^ 2) * A x * φ x| ≤
        (1 + Real.sqrt s) * Real.exp (-(α * δ ^ 2) * s) * (C_φ * G x) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs x hx
    have hsq : δ ^ 2 ≤ (x - m) ^ 2 := by
      rw [← sq_abs (x - m)]
      have hdist : δ ≤ |x - m| := by simpa [Real.dist_eq] using not_lt.mp (mt mem_ball.mpr hx.2)
      exact pow_le_pow_left₀ hδ.le hdist 2
    have hexp : Real.exp (-α * s * (x - m) ^ 2) ≤ Real.exp (-(α * δ ^ 2) * s) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hα.le hs])
    have h1 := hbound s hs x hx.1; have h2 : |φ x| ≤ C_φ := (hφ_bdd x hx.1).trans (le_max_left _ 0)
    rw [show Real.sqrt (h₀ x + s) * Real.exp (-α * s * (x - m) ^ 2) * A x * φ x =
        Real.exp (-α * s * (x - m) ^ 2) * (Real.sqrt (h₀ x + s) * A x) * φ x by ring,
      abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    linarith [mul_le_mul (mul_le_mul hexp h1 (abs_nonneg _) (Real.exp_nonneg _)) h2
      (abs_nonneg _) (mul_nonneg (Real.exp_nonneg _) ((abs_nonneg _).trans h1))]
  exact MeasureTheory.tendsto_setIntegral_gaussian_localization_of_bounded
    hα hδ (by positivity) hS hball hmeas hK_ball
    (tendstoUniformlyOn_sqrt_hessian_ratio hB hh₀ fun x hx ↦ by
      simpa only [Real.norm_eq_abs] using hM_F x (ball_subset_closedBall hx))
    (hF_cb.continuousAt (closedBall_mem_nhds m hδ))
    ⟨M_F, fun x hx ↦ by simpa only [Real.norm_eq_abs] using hM_F x (ball_subset_closedBall hx)⟩
    (IntegrableOn.mono_set (hG_int.const_mul C_φ) sdiff_subset) hK_tail
private lemma integrableOn_sphere_endpoint_singularity {N : ℕ} (hN : 0 < N) :
    IntegrableOn (fun x : ℝ ↦ (x + 1 / 2) ^ (-(1 / 4 : ℝ)) *
      ((N : ℝ) - 1 / 2 - x) ^ (-(1 / 4 : ℝ))) (spherePolytope N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hS : MeasurableSet (spherePolytope N) := spherePolytope_def N ▸ measurableSet_Icc
  have hrpow : Integrable ((Icc 0 (N : ℝ)).indicator (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ)))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hN_pos.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 4 : ℝ)) (by norm_num)))
  have hleft : IntegrableOn (fun x : ℝ ↦ (x + 1 / 2) ^ (-(1 / 4 : ℝ))) (spherePolytope N) := by
    rw [← integrable_indicator_iff hS]
    refine (hrpow.comp_add_right (1 / 2 : ℝ)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only; by_cases hx : x ∈ spherePolytope N
    · have hI := mem_spherePolytope_iff.mp hx
      rw [indicator_of_mem hx, indicator_of_mem (mem_Icc.mpr ⟨by linarith, by linarith⟩)]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h ↦
        hx (mem_spherePolytope_iff.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)]
  have hright : IntegrableOn (fun x : ℝ ↦ ((N : ℝ) - 1 / 2 - x) ^ (-(1 / 4 : ℝ)))
      (spherePolytope N) := by
    rw [← integrable_indicator_iff hS]
    refine (hrpow.comp_sub_left ((N : ℝ) - 1 / 2)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only; by_cases hx : x ∈ spherePolytope N
    · have hI := mem_spherePolytope_iff.mp hx
      rw [indicator_of_mem hx, indicator_of_mem (mem_Icc.mpr ⟨by linarith, by linarith⟩)]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h ↦
        hx (mem_spherePolytope_iff.mpr ⟨by linarith [h.2], by linarith [h.1]⟩)]
  refine ((hleft.add hright).const_mul (((N : ℝ) / 2) ^ (-(1 / 4 : ℝ)))).mono'
    (by fun_prop : Measurable fun x : ℝ ↦ (x + 1 / 2) ^ (-(1 / 4 : ℝ)) *
      ((N : ℝ) - 1 / 2 - x) ^ (-(1 / 4 : ℝ))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  have hI := mem_spherePolytope_iff.mp hx
  have hu : 0 ≤ x + 1 / 2 := by linarith [hI.1]
  have hv : 0 ≤ (N : ℝ) - 1 / 2 - x := by linarith [hI.2]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]
  by_cases hmid : (N : ℝ) / 2 ≤ x + 1 / 2
  · have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hmid (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    nlinarith [mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ ((N : ℝ) - 1 / 2 - x) ^ (-(1 / 4 : ℝ))),
      show 0 ≤ ((N : ℝ) / 2) ^ (-(1 / 4 : ℝ)) * (x + 1 / 2) ^ (-(1 / 4 : ℝ)) by positivity]
  · have h1 := Real.rpow_le_rpow_of_nonpos (by positivity)
      (show (N : ℝ) / 2 ≤ (N : ℝ) - 1 / 2 - x by linarith) (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (x + 1 / 2) ^ (-(1 / 4 : ℝ))),
      show 0 ≤ ((N : ℝ) / 2) ^ (-(1 / 4 : ℝ)) * ((N : ℝ) - 1 / 2 - x) ^ (-(1 / 4 : ℝ))
        by positivity]
private lemma integrableOn_plane_rpow_exp {p b : ℝ} (hp : -1 < p) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ (x + 1 / 2) ^ p * Real.exp (-b * x)) planePolytope := by
  have hind : Integrable (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-u) * u ^ p) t) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (by
      simpa only [add_sub_cancel_right] using
        Real.GammaIntegral_convergent (s := p + 1) (by linarith))
  rw [planePolytope_def, integrableOn_Ici_iff_integrableOn_Ioi,
    ← integrable_indicator_iff measurableSet_Ioi]
  refine (((hind.comp_mul_left' hb.ne').comp_add_right (1 / 2 : ℝ)).const_mul
    (Real.exp (b / 2) * b ^ (-p))).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only; by_cases hx : x ∈ Ioi (-(1 / 2 : ℝ))
  · have hpos : 0 < x + 1 / 2 := by linarith [mem_Ioi.mp hx]
    rw [indicator_of_mem hx, indicator_of_mem (mem_Ioi.mpr (mul_pos hb hpos)),
      Real.mul_rpow hb.le hpos.le,
      show Real.exp (b / 2) * b ^ (-p) * (Real.exp (-(b * (x + 1 / 2))) *
          (b ^ p * (x + 1 / 2) ^ p)) = (Real.exp (b / 2) * Real.exp (-(b * (x + 1 / 2)))) *
            (b ^ (-p) * b ^ p) * (x + 1 / 2) ^ p by ring,
      ← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero, mul_one, ← Real.exp_add,
      show b / 2 + -(b * (x + 1 / 2)) = -b * x by ring, mul_comm]
  · rw [indicator_of_notMem hx, indicator_of_notMem fun hmem ↦ hx (mem_Ioi.mpr
      (by linarith [pos_of_mul_pos_right (mem_Ioi.mp hmem) hb.le])), mul_zero]

/-! #### Sphere Half-Form Orbitals, Section Localization & $L^2$-Norm Asymptotics -/

/-- Explicit deformed sphere Hessian $g_s''(x) = \frac{N}{2(x + 1/2)(N - 1/2 - x)} + s$. -/
def sphereHessian (N : ℕ) (s x : ℝ) : ℝ :=
  (N : ℝ) / (2 * (x + 1 / 2) * ((N : ℝ) - 1 / 2 - x)) + s
theorem sphereHessian_def (N : ℕ) (s x : ℝ) :
    sphereHessian N s x = (N : ℝ) / (2 * (x + 1 / 2) * ((N : ℝ) - 1 / 2 - x)) + s := (rfl)
/-- Agreement of `sphereHessian N s` with `deriv (deriv (deformedSpherePotential N s))`. -/
theorem sphereHessian_eq_deriv_deriv {N : ℕ} {x : ℝ} (hx : x ∈ sphereInterior N) (s : ℝ) :
    sphereHessian N s x = deriv (deriv (deformedSpherePotential N s)) x := by
  rw [mem_sphereInterior_iff] at hx
  rw [deformedSpherePotential_def,
    (deriv_deriv_deformedSpherePotentialGen ⟨hx.1, by linarith [hx.2]⟩ s).1, sphereHessian_def,
    show x - -(1 / 2 : ℝ) = x + 1 / 2 by ring,
    show (N : ℝ) + -(1 / 2 : ℝ) - x = (N : ℝ) - 1 / 2 - x by ring]
/-- Nonnegativity of `sphereHessian N s x` on `spherePolytope N` for `0 ≤ s`. -/
theorem sphereHessian_nonneg {N : ℕ} {s x : ℝ} (hs : 0 ≤ s) (hx : x ∈ spherePolytope N) :
    0 ≤ sphereHessian N s x := by
  have hxI := mem_spherePolytope_iff.mp hx; have : 0 ≤ x + 1 / 2 := by linarith [hxI.1]
  have : 0 ≤ (N : ℝ) - 1 / 2 - x := by linarith [hxI.2]
  rw [sphereHessian_def]; positivity
private lemma sphereHessian_mul_quad {N : ℕ} {s x : ℝ} (hu : 0 < x + 1 / 2)
    (hv : 0 < (N : ℝ) - 1 / 2 - x) :
    sphereHessian N s x * ((x + 1 / 2) * ((N : ℝ) - 1 / 2 - x)) =
      (N : ℝ) / 2 + s * (x + 1 / 2) * ((N : ℝ) - 1 / 2 - x) := by
  have hden : 2 * (x + 1 / 2) * ((N : ℝ) - 1 / 2 - x) ≠ 0 := by positivity
  rw [sphereHessian_def, div_add' _ _ _ hden, div_mul_eq_mul_div, div_eq_iff hden]; ring
/-- Large-$s$ Hessian ratio $\lim_{s \to +\infty} g_s''(x) / s = 1$ on the sphere. -/
theorem tendsto_sphereHessian_div_self (N : ℕ) (x : ℝ) :
    Tendsto (fun s ↦ sphereHessian N s x / s) atTop (𝓝 1) :=
  (tendsto_div_add_const ((N : ℝ) / (2 * (x + 1 / 2) * ((N : ℝ) - 1 / 2 - x))) 1).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ by
      dsimp only; rw [sphereHessian_def, add_div, div_self hs.ne'])
/-- Large-$s$ logarithmic-radius ratio $\lim_{s \to +\infty} y_s(x) / s = x$ on the sphere. -/
theorem tendsto_toricLogRadius_deformedSpherePotential_div_self {N : ℕ} {x : ℝ}
    (hx : x ∈ sphereInterior N) :
    Tendsto (fun s ↦ toricLogRadius (deformedSpherePotential N s) x / s) atTop (𝓝 x) := by
  have hxI := mem_sphereInterior_iff.mp hx
  exact (tendsto_div_add_const ((1 / 2) * Real.log ((x - -(1 / 2 : ℝ)) /
    ((N : ℝ) + -(1 / 2 : ℝ) - x))) x).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ by
      dsimp only; rw [toricLogRadius_def, deformedSpherePotential_def,
        deriv_deformedSpherePotentialGen ⟨hxI.1, by linarith [hxI.2]⟩ s, add_div,
        mul_div_cancel_left₀ x hs.ne'])

/-- Undeformed radial amplitude $(x + 1/2)^{m/2 + 1/4} (N - 1/2 - x)^{(N - 1 - m)/2 + 1/4}$. -/
def sphereBaseOrbitalFactor (N m : ℕ) (x : ℝ) : ℝ :=
  (x + 1 / 2) ^ ((m : ℝ) / 2 + 1 / 4) *
    ((N : ℝ) - 1 / 2 - x) ^ ((((N : ℝ) - 1 - (m : ℝ)) / 2) + 1 / 4)
theorem sphereBaseOrbitalFactor_def (N m : ℕ) (x : ℝ) :
    sphereBaseOrbitalFactor N m x = (x + 1 / 2) ^ ((m : ℝ) / 2 + 1 / 4) *
      ((N : ℝ) - 1 / 2 - x) ^ ((((N : ℝ) - 1 - (m : ℝ)) / 2) + 1 / 4) := (rfl)
private lemma measurable_sphereBaseOrbitalFactor (N m : ℕ) :
    Measurable (sphereBaseOrbitalFactor N m) := by
  rw [show sphereBaseOrbitalFactor N m = fun x ↦ (x + 1 / 2) ^ ((m : ℝ) / 2 + 1 / 4) *
    ((N : ℝ) - 1 / 2 - x) ^ ((((N : ℝ) - 1 - (m : ℝ)) / 2) + 1 / 4) from
    funext (sphereBaseOrbitalFactor_def N m)]; fun_prop
private lemma continuousOn_sphereBaseOrbitalFactor {N m : ℕ} (hm : m < N) (S : Set ℝ) :
    ContinuousOn (sphereBaseOrbitalFactor N m) S := by
  have hmn : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
  rw [show sphereBaseOrbitalFactor N m = fun x ↦ (x + 1 / 2) ^ ((m : ℝ) / 2 + 1 / 4) *
    ((N : ℝ) - 1 / 2 - x) ^ ((((N : ℝ) - 1 - (m : ℝ)) / 2) + 1 / 4) from
    funext (sphereBaseOrbitalFactor_def N m)]
  exact (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by positivity)).mul
    (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by linarith))
/-- Nonnegativity of `sphereBaseOrbitalFactor N m x` on `spherePolytope N`. -/
theorem sphereBaseOrbitalFactor_nonneg (N m : ℕ) {x : ℝ} (hx : x ∈ spherePolytope N) :
    0 ≤ sphereBaseOrbitalFactor N m x :=
  mul_nonneg (Real.rpow_nonneg (by linarith [(mem_spherePolytope_iff.mp hx).1]) _)
    (Real.rpow_nonneg (by linarith [(mem_spherePolytope_iff.mp hx).2]) _)
/-- Exact interior identification `sphereBaseOrbitalFactor N m x = exp (m * y₀(x) - κ₀(x))`. -/
theorem sphereBaseOrbitalFactor_eq_exp {N : ℕ} (m : ℕ) {x : ℝ} (hx : x ∈ sphereInterior N) :
    sphereBaseOrbitalFactor N m x = Real.exp ((m : ℝ) * toricLogRadius (spherePotential N) x -
      toricKahlerConjugate (spherePotential N) x) := by
  rw [mem_sphereInterior_iff] at hx
  have hexp : (m : ℝ) * toricLogRadius (spherePotential N) x -
      toricKahlerConjugate (spherePotential N) x = Real.log (x + 1 / 2) * ((m : ℝ) / 2 + 1 / 4) +
        Real.log ((N : ℝ) - 1 / 2 - x) * ((((N : ℝ) - 1 - (m : ℝ)) / 2) + 1 / 4) := by
    rw [toricLogRadius_def, toricKahlerConjugate_def, spherePotential_def, spherePotentialGen_def]
    set g := guilleminIntervalPotential (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + (N : ℝ))
    rw [show (m : ℝ) * deriv g x - (x * deriv g x - g x) = -deriv g x * (x - m) + g x by ring,
      guilleminIntervalPotential_legendre_exponent ⟨hx.1, by linarith [hx.2]⟩ (m : ℝ),
      show x - -(1 / 2 : ℝ) = x + 1 / 2 by ring,
      show -(1 / 2 : ℝ) + (N : ℝ) - x = (N : ℝ) - 1 / 2 - x by ring]; ring
  rw [hexp, Real.exp_add, ← Real.rpow_def_of_pos (by linarith [hx.1]),
    ← Real.rpow_def_of_pos (by linarith [hx.2]), sphereBaseOrbitalFactor_def]
/-- Exact value `sphereBaseOrbitalFactor N m m = exp (spherePotential N m)` for `m < N`. -/
@[simp, grind =] theorem sphereBaseOrbitalFactor_at_nat {N m : ℕ} (hm : m < N) :
    sphereBaseOrbitalFactor N m (m : ℝ) = Real.exp (spherePotential N (m : ℝ)) := by
  have hmem : (m : ℝ) ∈ sphereInterior N := by
    rw [← Int.cast_natCast (R := ℝ), intCast_mem_sphereInterior_iff]
    exact ⟨Nat.cast_nonneg m, Nat.cast_lt.mpr hm⟩
  rw [sphereBaseOrbitalFactor_eq_exp m hmem, toricLogRadius_def, toricKahlerConjugate_def]
  congr 1; ring
/-- Algebraic square of `sphereBaseOrbitalFactor N m x` on `spherePolytope N` for `m < N`. -/
theorem sphereBaseOrbitalFactor_sq {N m : ℕ} (hm : m < N) {x : ℝ} (hx : x ∈ spherePolytope N) :
    sphereBaseOrbitalFactor N m x ^ 2 = (x + 1 / 2) ^ m * ((N : ℝ) - 1 / 2 - x) ^ (N - 1 - m) *
      Real.sqrt ((x + 1 / 2) * ((N : ℝ) - 1 / 2 - x)) := by
  have hxI := mem_spherePolytope_iff.mp hx; have hu : 0 ≤ x + 1 / 2 := by linarith [hxI.1]
  have hv : 0 ≤ (N : ℝ) - 1 / 2 - x := by linarith [hxI.2]
  have hk : ((N - 1 - m : ℕ) : ℝ) = (N : ℝ) - 1 - (m : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [sphereBaseOrbitalFactor_def, mul_pow, ← Real.rpow_natCast (_ ^ _),
    ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hu, ← Real.rpow_mul hv, ← hk,
    show ((m : ℝ) / 2 + 1 / 4) * (2 : ℕ) = (m : ℝ) + 1 / 2 by push_cast; ring,
    show (((N - 1 - m : ℕ) : ℝ) / 2 + 1 / 4) * (2 : ℕ) = ((N - 1 - m : ℕ) : ℝ) + 1 / 2 by
      push_cast; ring, Real.sqrt_mul hu]
  rcases eq_or_lt_of_le hu with hu0 | hupos
  · rw [← hu0, Real.zero_rpow (by positivity), zero_mul, Real.sqrt_zero, zero_mul, mul_zero]
  · rcases eq_or_lt_of_le hv with hv0 | hvpos
    · rw [← hv0, Real.zero_rpow (by positivity), mul_zero, Real.sqrt_zero, mul_zero, mul_zero]
    · rw [Real.rpow_add hupos, Real.rpow_add hvpos, Real.rpow_natCast, Real.rpow_natCast,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]; ring

/-- Half-form radial orbital profile on the deformed sphere. -/
def sphereOrbitalProfile (N : ℕ) (s : ℝ) (m : ℕ) (x : ℝ) : ℂ :=
  (((sphereHessian N s x) ^ (1 / 4 : ℝ) * Real.exp (s * (m : ℝ) * x - s * x ^ 2 / 2) *
    sphereBaseOrbitalFactor N m x : ℝ) : ℂ)
theorem sphereOrbitalProfile_def (N : ℕ) (s : ℝ) (m : ℕ) (x : ℝ) :
    sphereOrbitalProfile N s m x = (((sphereHessian N s x) ^ (1 / 4 : ℝ) *
      Real.exp (s * (m : ℝ) * x - s * x ^ 2 / 2) * sphereBaseOrbitalFactor N m x : ℝ) : ℂ) := (rfl)
/-- GCST-evolved half-form radial orbital profile $e^{-s m^2 / 2}\, R_s^m(x)$ on the sphere. -/
def sphereGCSTOrbitalProfile (N : ℕ) (s : ℝ) (m : ℕ) (x : ℝ) : ℂ :=
  (Real.exp (-s * (m : ℝ) ^ 2 / 2) : ℂ) * sphereOrbitalProfile N s m x
theorem sphereGCSTOrbitalProfile_def (N : ℕ) (s : ℝ) (m : ℕ) (x : ℝ) : sphereGCSTOrbitalProfile N s
    m x = (Real.exp (-s * (m : ℝ) ^ 2 / 2) : ℂ) * sphereOrbitalProfile N s m x := (rfl)
@[simp, grind =] theorem sphereGCSTOrbitalProfile_zero (N m : ℕ) (x : ℝ) :
    sphereGCSTOrbitalProfile N 0 m x = sphereOrbitalProfile N 0 m x := by
  simp [sphereGCSTOrbitalProfile_def]
/-- Half-form section coefficient relative to $s_0 \otimes \sqrt{dx}$ on the sphere. -/
def sphereGCSTSectionCoeff (N : ℕ) (s : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (sphereHessian N s x) * Real.exp (-(s / 2) * (x - (m : ℝ)) ^ 2) *
    sphereBaseOrbitalFactor N m x
theorem sphereGCSTSectionCoeff_def (N : ℕ) (s : ℝ) (m : ℕ) (x : ℝ) :
    sphereGCSTSectionCoeff N s m x = Real.sqrt (sphereHessian N s x) *
      Real.exp (-(s / 2) * (x - (m : ℝ)) ^ 2) * sphereBaseOrbitalFactor N m x := (rfl)
/-- Interior factorization of `sphereOrbitalProfile` as half-form weight times $|w_s(x)|^m$. -/
theorem sphereOrbitalProfile_eq_base_mul_pow {N : ℕ} (s : ℝ) (m : ℕ) {x : ℝ}
    (hx : x ∈ sphereInterior N) : sphereOrbitalProfile N s m x =
      (((deriv (deriv (deformedSpherePotential N s)) x) ^ (1 / 4 : ℝ) *
          Real.exp (-toricKahlerConjugate (deformedSpherePotential N s) x) : ℝ) : ℂ) *
        (Real.exp (toricLogRadius (deformedSpherePotential N s) x) : ℂ) ^ m := by
  have hxI := mem_sphereInterior_iff.mp hx
  have hg : DifferentiableAt ℝ (spherePotential N) x := by
    rw [spherePotential_def, spherePotentialGen_def]
    exact (hasDerivAt_guilleminIntervalPotential ⟨hxI.1, by linarith [hxI.2]⟩).differentiableAt
  rw [sphereOrbitalProfile_def, sphereHessian_eq_deriv_deriv hx s,
    sphereBaseOrbitalFactor_eq_exp m hx, deformedSpherePotential_def,
    deformedSpherePotentialGen_def, ← spherePotential_def,
    toricLogRadius_mabuchi_rotational hg s, toricKahlerConjugate_mabuchi_rotational hg s,
    ← Complex.ofReal_pow, ← Real.exp_nat_mul, ← Complex.ofReal_mul]
  congr 1; rw [mul_assoc ((deriv (deriv _) x) ^ (1 / 4 : ℝ)),
    mul_assoc ((deriv (deriv _) x) ^ (1 / 4 : ℝ)), ← Real.exp_add, ← Real.exp_add]; congr 2; ring
/-- Exact norm of `sphereOrbitalProfile N s m x` on `spherePolytope N` for `0 ≤ s`. -/
theorem norm_sphereOrbitalProfile {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (m : ℕ) {x : ℝ}
    (hx : x ∈ spherePolytope N) : ‖sphereOrbitalProfile N s m x‖ = (sphereHessian N s x) ^
      (1 / 4 : ℝ) * Real.exp (s * (m : ℝ) * x - s * x ^ 2 / 2) * sphereBaseOrbitalFactor N m x := by
  rw [sphereOrbitalProfile_def, Complex.norm_real]
  exact Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg
    (sphereHessian_nonneg hs hx) _) (Real.exp_nonneg _)) (sphereBaseOrbitalFactor_nonneg N m hx))
/-- Exact pointwise Hermitian norm squared of `sphereOrbitalProfile` on `sphereInterior N`. -/
theorem norm_sq_sphereOrbitalProfile {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (m : ℕ) {x : ℝ}
    (hx : x ∈ sphereInterior N) (θ : ToricAngle) : ‖sphereOrbitalProfile N s m x‖ ^ 2 =
      Real.sqrt (deriv (deriv (deformedSpherePotential N s)) x) *
        Real.exp (-2 * toricKahlerConjugate (deformedSpherePotential N s) x) *
        ‖toricComplexCoord (deformedSpherePotential N s) x θ‖ ^ (2 * m) :=
  norm_sq_orbitalProfile_aux m θ (by
    have hx' := mem_sphereInterior_iff.mp hx; rw [deformedSpherePotential_def]
    exact deriv_deriv_deformedSpherePotentialGen_pos hs ⟨hx'.1, by linarith [hx'.2]⟩)
    (sphereOrbitalProfile_eq_base_mul_pow s m hx)
/-- Scaling relation `‖sphereGCSTOrbitalProfile N s m x‖ ^ 2 = exp (-s * m²) * ‖σ_s^m‖²`. -/
theorem norm_sq_sphereGCSTOrbitalProfile_eq_exp_mul (N : ℕ) (s : ℝ) (m : ℕ) (x : ℝ) :
    ‖sphereGCSTOrbitalProfile N s m x‖ ^ 2 =
      Real.exp (-s * (m : ℝ) ^ 2) * ‖sphereOrbitalProfile N s m x‖ ^ 2 :=
  norm_sq_gcst_exp_mul_aux s m _
private lemma norm_sq_sphereGCSTOrbitalProfile_eq_sqrt_exp {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (m : ℕ)
    {x : ℝ} (hx : x ∈ spherePolytope N) :
    ‖sphereGCSTOrbitalProfile N s m x‖ ^ 2 = Real.sqrt (sphereHessian N s x) *
      Real.exp (-s * (x - (m : ℝ)) ^ 2) * sphereBaseOrbitalFactor N m x ^ 2 := by
  rw [norm_sq_sphereGCSTOrbitalProfile_eq_exp_mul, norm_sphereOrbitalProfile hs m hx]
  exact norm_sq_gcst_sqrt_exp_aux (sphereHessian_nonneg hs hx) s m x
/-- Closed-form squared norm of `sphereGCSTOrbitalProfile` on `spherePolytope N`. -/
theorem norm_sq_sphereGCSTOrbitalProfile {N m : ℕ} (hm : m < N) {s : ℝ} (hs : 0 ≤ s) {x : ℝ}
    (hx : x ∈ spherePolytope N) : ‖sphereGCSTOrbitalProfile N s m x‖ ^ 2 =
      Real.sqrt (sphereHessian N s x * (x + 1 / 2) * ((N : ℝ) - 1 / 2 - x)) * (x + 1 / 2) ^ m *
        ((N : ℝ) - 1 / 2 - x) ^ (N - 1 - m) * Real.exp (-s * (x - (m : ℝ)) ^ 2) := by
  rw [norm_sq_sphereGCSTOrbitalProfile_eq_sqrt_exp hs m hx, sphereBaseOrbitalFactor_sq hm hx,
    show sphereHessian N s x * (x + 1 / 2) * ((N : ℝ) - 1 / 2 - x) =
      sphereHessian N s x * ((x + 1 / 2) * ((N : ℝ) - 1 / 2 - x)) by ring,
    Real.sqrt_mul (sphereHessian_nonneg hs hx)]; ring
private lemma norm_sq_sphereGCSTOrbitalProfile_interior {N m : ℕ} (hm : m < N) {s : ℝ} (hs : 0 ≤ s)
    {x : ℝ} (hx : x ∈ sphereInterior N) : ‖sphereGCSTOrbitalProfile N s m x‖ ^ 2 =
      Real.sqrt ((N : ℝ) / 2 + s * (x + 1 / 2) * ((N : ℝ) - 1 / 2 - x)) * (x + 1 / 2) ^ m *
        ((N : ℝ) - 1 / 2 - x) ^ (N - 1 - m) * Real.exp (-s * (x - (m : ℝ)) ^ 2) := by
  have hxI := mem_sphereInterior_iff.mp hx
  rw [norm_sq_sphereGCSTOrbitalProfile hm hs (mem_spherePolytope_iff.mpr ⟨hxI.1.le, hxI.2.le⟩),
    mul_assoc (sphereHessian N s x),
    sphereHessian_mul_quad (by linarith [hxI.1]) (by linarith [hxI.2])]

/-- Integrability of `‖sphereGCSTOrbitalProfile N s m‖ ^ 2` on `spherePolytope N`. -/
theorem integrableOn_norm_sq_sphereGCSTOrbitalProfile {N m : ℕ} (hm : m < N) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun x ↦ ‖sphereGCSTOrbitalProfile N s m x‖ ^ 2) (spherePolytope N) := by
  set g : ℝ → ℝ := fun x ↦ Real.sqrt ((N : ℝ) / 2 + s * (x + 1 / 2) * ((N : ℝ) - 1 / 2 - x)) *
    (x + 1 / 2) ^ m * ((N : ℝ) - 1 / 2 - x) ^ (N - 1 - m) * Real.exp (-s * (x - (m : ℝ)) ^ 2)
  rw [spherePolytope_def]
  exact (((by dsimp only [g]; fun_prop : Continuous g).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self).congr_fun (fun x hx ↦
      (norm_sq_sphereGCSTOrbitalProfile_interior hm hs (mem_sphereInterior_iff.mpr hx)).symm)
    measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Icc.symm
/-- Integrability of `‖sphereOrbitalProfile N s m‖ ^ 2` on `spherePolytope N`. -/
theorem integrableOn_norm_sq_sphereOrbitalProfile {N m : ℕ} (hm : m < N) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun x ↦ ‖sphereOrbitalProfile N s m x‖ ^ 2) (spherePolytope N) :=
  integrableOn_of_gcst_sq (integrableOn_norm_sq_sphereGCSTOrbitalProfile hm hs)
    (norm_sq_sphereGCSTOrbitalProfile_eq_exp_mul N s m)
/-- Strict positivity of `∫ x in spherePolytope N, ‖sphereGCSTOrbitalProfile N s m x‖ ^ 2`. -/
theorem integral_norm_sq_sphereGCSTOrbitalProfile_pos {N m : ℕ} (hm : m < N) {s : ℝ} (hs : 0 ≤ s) :
    0 < ∫ x in spherePolytope N, ‖sphereGCSTOrbitalProfile N s m x‖ ^ 2 := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (integrableOn_norm_sq_sphereGCSTOrbitalProfile hm hs)]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hvol : 0 < volume (sphereInterior N) := by
    rw [sphereInterior_def, Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  refine lt_of_lt_of_le hvol (measure_mono (show sphereInterior N ⊆
    Function.support (fun x ↦ ‖sphereGCSTOrbitalProfile N s m x‖ ^ 2) ∩ spherePolytope N from
      fun x hx ↦ ?_))
  have hxI := mem_sphereInterior_iff.mp hx; have : 0 < x + 1 / 2 := by linarith [hxI.1]
  have : 0 < (N : ℝ) - 1 / 2 - x := by linarith [hxI.2]
  refine ⟨?_, mem_spherePolytope_iff.mpr ⟨hxI.1.le, hxI.2.le⟩⟩
  rw [Function.mem_support, norm_sq_sphereGCSTOrbitalProfile_interior hm hs hx]
  have hpos : 0 < Real.sqrt ((N : ℝ) / 2 + s * (x + 1 / 2) * ((N : ℝ) - 1 / 2 - x)) *
      (x + 1 / 2) ^ m * ((N : ℝ) - 1 / 2 - x) ^ (N - 1 - m) * Real.exp (-s * (x - (m : ℝ)) ^ 2) :=
    by positivity
  exact hpos.ne'
/-- Strict positivity of `∫ x in spherePolytope N, ‖sphereOrbitalProfile N s m x‖ ^ 2`. -/
theorem integral_norm_sq_sphereOrbitalProfile_pos {N m : ℕ} (hm : m < N) {s : ℝ} (hs : 0 ≤ s) :
    0 < ∫ x in spherePolytope N, ‖sphereOrbitalProfile N s m x‖ ^ 2 :=
  integral_pos_of_gcst_sq (spherePolytope_def N ▸ measurableSet_Icc)
    (integral_norm_sq_sphereGCSTOrbitalProfile_pos hm hs)
    (norm_sq_sphereGCSTOrbitalProfile_eq_exp_mul N s m)

private lemma sphere_sqrt_quad_bound {N : ℕ} (hN : 0 < N) {s u v : ℝ} (hs : 0 ≤ s)
    (huv : u * v ≤ (N : ℝ) ^ 2) :
    Real.sqrt ((N : ℝ) / 2 + s * u * v) ≤
      (1 + Real.sqrt s) * (Real.sqrt ((N : ℝ) / 2) + (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : Real.sqrt ((N : ℝ) / 2 + s * u * v) ≤ Real.sqrt ((N : ℝ) / 2) + Real.sqrt s * N := by
    refine (Real.sqrt_le_sqrt (show (N : ℝ) / 2 + s * u * v ≤ (N : ℝ) / 2 + s * (N : ℝ) ^ 2 by
      nlinarith)).trans ((sqrt_add_le_add_sqrt (by positivity) (by positivity)).trans_eq ?_)
    rw [Real.sqrt_mul hs, Real.sqrt_sq hN_pos.le]
  nlinarith [Real.sqrt_nonneg ((N : ℝ) / 2), Real.sqrt_nonneg s]
private lemma sphere_sqrt_hessian_base_bound {N m : ℕ} (hm : m < N) {s : ℝ} (hs : 0 ≤ s)
    {x : ℝ} (hx : x ∈ spherePolytope N) :
    |Real.sqrt (sphereHessian N s x) * sphereBaseOrbitalFactor N m x| ≤
      (1 + Real.sqrt s) * ((N : ℝ) ^ (((N : ℝ) - 1) / 2) * (Real.sqrt ((N : ℝ) / 2) + (N : ℝ)) *
        ((x + 1 / 2) ^ (-(1 / 4 : ℝ)) * ((N : ℝ) - 1 / 2 - x) ^ (-(1 / 4 : ℝ)))) := by
  have hxI := mem_spherePolytope_iff.mp hx; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmn : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
  have hu_nn : 0 ≤ x + 1 / 2 := by linarith [hxI.1]
  have hv_nn : 0 ≤ (N : ℝ) - 1 / 2 - x := by linarith [hxI.2]
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sphereBaseOrbitalFactor_nonneg N m hx))]
  rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
  · rw [sphereBaseOrbitalFactor_def, ← hu0, Real.zero_rpow (by positivity), zero_mul, mul_zero]
    positivity
  · rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
    · rw [sphereBaseOrbitalFactor_def, ← hv0,
        Real.zero_rpow (show (((N : ℝ) - 1 - m) / 2) + 1 / 4 ≠ 0 by linarith), mul_zero, mul_zero]
      positivity
    · set u := x + 1 / 2; set v := (N : ℝ) - 1 / 2 - x
      have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
      have hbase : sphereBaseOrbitalFactor N m x ≤
          (N : ℝ) ^ (((N : ℝ) - 1) / 2) * (u * v) ^ (1 / 4 : ℝ) := by
        rw [sphereBaseOrbitalFactor_def, Real.rpow_add hu_pos, Real.rpow_add hv_pos,
          Real.mul_rpow hu_pos.le hv_pos.le]
        have h1 := Real.rpow_le_rpow hu_pos.le (by dsimp [u]; linarith [hxI.2] : u ≤ N)
          (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)
        have h2 := Real.rpow_le_rpow hv_pos.le (by dsimp [v]; linarith [hxI.1] : v ≤ N)
          (by linarith : (0 : ℝ) ≤ ((N : ℝ) - 1 - m) / 2)
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
          (by positivity : 0 ≤ u ^ (1 / 4 : ℝ) * v ^ (1 / 4 : ℝ))
        rw [← Real.rpow_add hN_pos,
          show (m : ℝ) / 2 + ((N : ℝ) - 1 - m) / 2 = ((N : ℝ) - 1) / 2 by ring] at h3; linarith
      have hprod_id : Real.sqrt (sphereHessian N s x) * (u * v) ^ (1 / 4 : ℝ) =
          Real.sqrt ((N : ℝ) / 2 + s * u * v) * (u ^ (-(1 / 4 : ℝ)) * v ^ (-(1 / 4 : ℝ))) := by
        rw [(eq_div_iff huv_pos.ne').mpr (sphereHessian_mul_quad hu_pos hv_pos),
          Real.sqrt_div (by positivity), div_eq_mul_inv, Real.sqrt_eq_rpow (u * v),
          ← Real.rpow_neg huv_pos.le, mul_assoc, ← Real.rpow_add huv_pos,
          show -(1 / 2 : ℝ) + 1 / 4 = -(1 / 4 : ℝ) by norm_num, Real.mul_rpow hu_pos.le hv_pos.le]
      have hsq := sphere_sqrt_quad_bound (by omega : 0 < N) hs
        (by dsimp only [u, v]; nlinarith [hxI.1, hxI.2] : u * v ≤ (N : ℝ) ^ 2)
      have hA := mul_le_mul_of_nonneg_left hbase (Real.sqrt_nonneg (sphereHessian N s x))
      have hB := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq
        (by positivity : 0 ≤ u ^ (-(1 / 4 : ℝ)) * v ^ (-(1 / 4 : ℝ))))
        (by positivity : 0 ≤ (N : ℝ) ^ (((N : ℝ) - 1) / 2))
      rw [show Real.sqrt (sphereHessian N s x) * ((N : ℝ) ^ (((N : ℝ) - 1) / 2) *
          (u * v) ^ (1 / 4 : ℝ)) = (N : ℝ) ^ (((N : ℝ) - 1) / 2) *
            (Real.sqrt (sphereHessian N s x) * (u * v) ^ (1 / 4 : ℝ)) by ring, hprod_id] at hA
      linarith
private lemma sphere_sqrt_hessian_base_sq_bound {N m : ℕ} (hm : m < N) {s : ℝ} (hs : 0 ≤ s)
    {x : ℝ} (hx : x ∈ spherePolytope N) :
    |Real.sqrt (sphereHessian N s x) * sphereBaseOrbitalFactor N m x ^ 2| ≤
      (1 + Real.sqrt s) * ((N : ℝ) ^ (N - 1) * (Real.sqrt ((N : ℝ) / 2) + (N : ℝ))) := by
  have hxI := mem_spherePolytope_iff.mp hx
  have hu_nn : 0 ≤ x + 1 / 2 := by linarith [hxI.1]
  have hv_nn : 0 ≤ (N : ℝ) - 1 / 2 - x := by linarith [hxI.2]
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)),
    sphereBaseOrbitalFactor_sq hm hx]
  have hpow : (x + 1 / 2) ^ m * ((N : ℝ) - 1 / 2 - x) ^ (N - 1 - m) ≤ (N : ℝ) ^ (N - 1) := by
    have : x + 1 / 2 ≤ N := by linarith [hxI.2]
    have : (N : ℝ) - 1 / 2 - x ≤ N := by linarith [hxI.1]
    exact (by gcongr : _ ≤ (N : ℝ) ^ m * (N : ℝ) ^ (N - 1 - m)).trans_eq
      (by rw [← pow_add]; congr 1; omega)
  have hsqrt : Real.sqrt (sphereHessian N s x * ((x + 1 / 2) * ((N : ℝ) - 1 / 2 - x))) ≤
      (1 + Real.sqrt s) * (Real.sqrt ((N : ℝ) / 2) + (N : ℝ)) := by
    rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · rw [← hu0, zero_mul, mul_zero, Real.sqrt_zero]; positivity
    · rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
      · rw [← hv0, mul_zero, mul_zero, Real.sqrt_zero]; positivity
      · rw [sphereHessian_mul_quad hu_pos hv_pos]
        exact sphere_sqrt_quad_bound (by omega : 0 < N) hs (by nlinarith [hxI.1, hxI.2])
  have hmul := mul_le_mul hsqrt hpow (by positivity) (by positivity)
  rw [Real.sqrt_mul (sphereHessian_nonneg hs hx)] at hmul; linarith
private lemma tendsto_sphere_gaussian_aux {N m : ℕ} (hm : m < N) {α : ℝ} (hα : 0 < α)
    {A φ G : ℝ → ℝ} (hA_meas : Measurable A) (hA_cont : ContinuousOn A (closedBall (m : ℝ) (1 / 4)))
    (hφ : ContinuousOn φ (spherePolytope N)) (hG_int : IntegrableOn G (spherePolytope N))
    (hbound : ∀ s ≥ 0, ∀ x ∈ spherePolytope N,
      |Real.sqrt (sphereHessian N s x) * A x| ≤ (1 + Real.sqrt s) * G x) :
    Tendsto (fun s ↦ ∫ x in spherePolytope N, Real.sqrt (sphereHessian N s x) *
        Real.exp (-α * s * (x - (m : ℝ)) ^ 2) * A x * φ x)
      atTop (𝓝 (Real.sqrt (π / α) * (A (m : ℝ) * φ (m : ℝ)))) := by
  have hS : MeasurableSet (spherePolytope N) := spherePolytope_def N ▸ measurableSet_Icc
  have hmn : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
  obtain ⟨M_φ, hM_φ⟩ := (spherePolytope_def N ▸ isCompact_Icc).exists_bound_of_continuousOn hφ
  set h₀ : ℝ → ℝ := fun x ↦ (N : ℝ) / (2 * (x + 1 / 2) * ((N : ℝ) - 1 / 2 - x))
  refine tendsto_setIntegral_sqrt_hessian_gaussian (m := (m : ℝ)) (h₀ := h₀) hα
    (by norm_num : (0 : ℝ) < 1 / 4) hS
    (fun x hx ↦ let h := mem_Ioo.mp (Real.ball_eq_Ioo (m : ℝ) (1 / 4) ▸ hx)
      mem_spherePolytope_iff.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
    (fun x hx ↦ let h := mem_Icc.mp (Real.closedBall_eq_Icc ▸ hx)
      mem_spherePolytope_iff.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
    (B := 8 * (N : ℝ)) (M_φ := M_φ) (by positivity)
    (Eventually.of_forall fun s ↦ ((by fun_prop : Measurable fun x ↦ Real.sqrt (h₀ x + s) *
      Real.exp (-α * s * (x - (m : ℝ)) ^ 2)).mul hA_meas).aestronglyMeasurable.mul
      (hφ.aestronglyMeasurable hS))
    hA_cont hφ (fun x hx ↦ ?_)
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hM_φ x hx) hG_int hbound
  have h := mem_Ioo.mp (Real.ball_eq_Ioo (m : ℝ) (1 / 4) ▸ hx)
  have hu : (1 / 4 : ℝ) ≤ x + 1 / 2 := by linarith [h.1]
  have hv : (1 / 4 : ℝ) ≤ (N : ℝ) - 1 / 2 - x := by linarith [h.2]
  have huv : (1 / 8 : ℝ) ≤ 2 * (x + 1 / 2) * ((N : ℝ) - 1 / 2 - x) := by nlinarith
  exact ⟨by positivity,
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) N])⟩

/-- **GCST Section Localization on the Sphere**: integral against `φ` tends to
$\sqrt{2\pi}\, e^{g_P(m)}\phi(m)$. -/
theorem tendsto_integral_sphereGCSTSectionCoeff_mul {N m : ℕ} (hm : m < N) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (spherePolytope N)) :
    Tendsto (fun s ↦ ∫ x in spherePolytope N, sphereGCSTSectionCoeff N s m x * φ x)
      atTop (𝓝 (Real.sqrt (2 * π) * Real.exp (spherePotential N (m : ℝ)) * φ (m : ℝ))) := by
  have hS : MeasurableSet (spherePolytope N) := spherePolytope_def N ▸ measurableSet_Icc
  have hloc := tendsto_sphere_gaussian_aux hm (by norm_num : (0 : ℝ) < 1 / 2)
    (measurable_sphereBaseOrbitalFactor N m) (continuousOn_sphereBaseOrbitalFactor hm _) hφ
    ((integrableOn_sphere_endpoint_singularity (by omega : 0 < N)).const_mul _)
    (fun s hs x hx ↦ sphere_sqrt_hessian_base_bound hm hs hx)
  rw [sphereBaseOrbitalFactor_at_nat hm, show π / (1 / 2 : ℝ) = 2 * π by ring, ← mul_assoc] at hloc
  refine hloc.congr fun s ↦ setIntegral_congr_fun hS fun x _ ↦ ?_
  rw [sphereGCSTSectionCoeff_def,
    show -(1 / 2 : ℝ) * s * (x - (m : ℝ)) ^ 2 = -(s / 2) * (x - (m : ℝ)) ^ 2 by ring]
/-- Constant-test specialization of GCST section localization on the sphere (`φ ≡ 1`). -/
theorem tendsto_integral_sphereGCSTSectionCoeff {N m : ℕ} (hm : m < N) :
    Tendsto (fun s ↦ ∫ x in spherePolytope N, sphereGCSTSectionCoeff N s m x)
      atTop (𝓝 (Real.sqrt (2 * π) * Real.exp (spherePotential N (m : ℝ)))) := by
  simpa only [mul_one] using
    tendsto_integral_sphereGCSTSectionCoeff_mul hm (continuousOn_const (c := (1 : ℝ)))
/-- **Squared-Norm Density Localization on the Sphere** for $m < N$. -/
theorem tendsto_integral_norm_sq_sphereGCSTOrbitalProfile_mul {N m : ℕ} (hm : m < N) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (spherePolytope N)) :
    Tendsto (fun s ↦ ∫ x in spherePolytope N, ‖sphereGCSTOrbitalProfile N s m x‖ ^ 2 * φ x)
      atTop (𝓝 (Real.sqrt π * Real.exp (2 * spherePotential N (m : ℝ)) * φ (m : ℝ))) := by
  have hS : MeasurableSet (spherePolytope N) := spherePolytope_def N ▸ measurableSet_Icc
  have hloc := tendsto_sphere_gaussian_aux hm one_pos
    ((measurable_sphereBaseOrbitalFactor N m).pow_const 2)
    ((continuousOn_sphereBaseOrbitalFactor hm _).pow 2) hφ
    (integrableOn_const (by rw [spherePolytope_def]; exact measure_Icc_lt_top.ne))
    (fun s hs x hx ↦ sphere_sqrt_hessian_base_sq_bound hm hs hx)
  rw [div_one, sphereBaseOrbitalFactor_at_nat hm, ← Real.exp_nat_mul, Nat.cast_ofNat,
    ← mul_assoc] at hloc
  refine hloc.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ setIntegral_congr_fun hS
    fun x hx ↦ by rw [norm_sq_sphereGCSTOrbitalProfile_eq_sqrt_exp hs m hx, neg_one_mul])
/-- **$L^2$-Norm Asymptotics on the Sphere**: limit $\sqrt{\pi}\, e^{2 g_P(m)}$. -/
theorem tendsto_integral_norm_sq_sphereGCSTOrbitalProfile {N m : ℕ} (hm : m < N) :
    Tendsto (fun s ↦ ∫ x in spherePolytope N, ‖sphereGCSTOrbitalProfile N s m x‖ ^ 2)
      atTop (𝓝 (Real.sqrt π * Real.exp (2 * spherePotential N (m : ℝ)))) := by
  simpa only [mul_one] using
    tendsto_integral_norm_sq_sphereGCSTOrbitalProfile_mul hm (continuousOn_const (c := (1 : ℝ)))
/-- Rescaled $L^2$-norm limit $e^{-s m^2} \|\sigma_s^m\|_{L^2}^2 \to \sqrt{\pi}\, e^{2 g_P(m)}$. -/
theorem tendsto_exp_mul_integral_norm_sq_sphereOrbitalProfile {N m : ℕ} (hm : m < N) :
    Tendsto (fun s ↦ Real.exp (-s * (m : ℝ) ^ 2) *
        ∫ x in spherePolytope N, ‖sphereOrbitalProfile N s m x‖ ^ 2)
      atTop (𝓝 (Real.sqrt π * Real.exp (2 * spherePotential N (m : ℝ)))) :=
  tendsto_exp_mul_of_gcst_sq (spherePolytope_def N ▸ measurableSet_Icc)
    (tendsto_integral_norm_sq_sphereGCSTOrbitalProfile hm)
    (fun s x ↦ norm_sq_sphereGCSTOrbitalProfile_eq_exp_mul N s m x)
/-- **Non-unitarity of $U_s^{\mathrm{pre}}$ on the Sphere**: $\|\sigma_s^m\|_{L^2}^2\to+\infty$. -/
theorem tendsto_integral_norm_sq_sphereOrbitalProfile_atTop {N m : ℕ} (hm1 : 1 ≤ m) (hm : m < N) :
    Tendsto (fun s ↦ ∫ x in spherePolytope N, ‖sphereOrbitalProfile N s m x‖ ^ 2) atTop atTop :=
  tendsto_exp_mul_pos_atTop (Nat.cast_pos.mpr (by omega)) (by positivity)
    (tendsto_exp_mul_integral_norm_sq_sphereOrbitalProfile hm)

/-! #### Plane Half-Form Orbitals, Section Localization & $L^2$-Norm Asymptotics -/

/-- Explicit deformed plane Hessian $g_s''(x) = \frac{1}{2(x + 1/2)} + s$. -/
def planeHessian (s x : ℝ) : ℝ := 1 / (2 * (x + 1 / 2)) + s
theorem planeHessian_def (s x : ℝ) : planeHessian s x = 1 / (2 * (x + 1 / 2)) + s := (rfl)
/-- Agreement of `planeHessian s` with `deriv (deriv (deformedPlanePotential s))`. -/
theorem planeHessian_eq_deriv_deriv {x : ℝ} (hx : x ∈ planeInterior) (s : ℝ) :
    planeHessian s x = deriv (deriv (deformedPlanePotential s)) x := by
  have hxpos : 0 < 2 * (x + 1 / 2) := by linarith [mem_planeInterior_iff.mp hx]
  rw [deriv_deriv_deformedPlanePotential hx s, planeHessian_def, div_add' _ _ _ hxpos.ne']
  congr 1; ring
/-- Nonnegativity of `planeHessian s x` on `planePolytope` for `0 ≤ s`. -/
theorem planeHessian_nonneg {s x : ℝ} (hs : 0 ≤ s) (hx : x ∈ planePolytope) :
    0 ≤ planeHessian s x := by
  have : 0 ≤ x + 1 / 2 := by linarith [mem_planePolytope_iff.mp hx]
  rw [planeHessian_def]; positivity
private lemma planeHessian_mul_lin {s x : ℝ} (hu : 0 < x + 1 / 2) :
    planeHessian s x * (2 * (x + 1 / 2)) = 1 + 2 * s * (x + 1 / 2) := by
  rw [planeHessian_def, add_mul, one_div_mul_cancel (by positivity : 2 * (x + 1 / 2) ≠ 0)]; ring
/-- Large-$s$ Hessian ratio $\lim_{s \to +\infty} g_s''(x) / s = 1$ on the plane. -/
theorem tendsto_planeHessian_div_self (x : ℝ) :
    Tendsto (fun s ↦ planeHessian s x / s) atTop (𝓝 1) :=
  (tendsto_div_add_const (1 / (2 * (x + 1 / 2))) 1).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ by
      dsimp only; rw [planeHessian_def, add_div, div_self hs.ne'])
/-- Large-$s$ logarithmic-radius ratio $\lim_{s \to +\infty} y_s(x) / s = x$ on `planeInterior`. -/
theorem tendsto_toricLogRadius_deformedPlanePotential_div_self {x : ℝ} (hx : x ∈ planeInterior) :
    Tendsto (fun s ↦ toricLogRadius (deformedPlanePotential s) x / s) atTop (𝓝 x) :=
  (tendsto_div_add_const ((1 / 2) * Real.log (2 * (x + 1 / 2))) x).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ by
      dsimp only; rw [toricLogRadius_def, deriv_deformedPlanePotential hx s, add_div,
        mul_div_cancel_left₀ x hs.ne'])

/-- Undeformed radial amplitude $(2(x + 1/2))^{m/2 + 1/4} e^{-x / 2}$ on the plane. -/
def planeBaseOrbitalFactor (m : ℕ) (x : ℝ) : ℝ :=
  (2 * (x + 1 / 2)) ^ ((m : ℝ) / 2 + 1 / 4) * Real.exp (-x / 2)
theorem planeBaseOrbitalFactor_def (m : ℕ) (x : ℝ) : planeBaseOrbitalFactor m x =
    (2 * (x + 1 / 2)) ^ ((m : ℝ) / 2 + 1 / 4) * Real.exp (-x / 2) := (rfl)
private lemma measurable_planeBaseOrbitalFactor (m : ℕ) :
    Measurable (planeBaseOrbitalFactor m) := by
  rw [show planeBaseOrbitalFactor m = fun x ↦ (2 * (x + 1 / 2)) ^ ((m : ℝ) / 2 + 1 / 4) *
    Real.exp (-x / 2) from funext (planeBaseOrbitalFactor_def m)]; fun_prop
private lemma continuousOn_planeBaseOrbitalFactor (m : ℕ) (S : Set ℝ) :
    ContinuousOn (planeBaseOrbitalFactor m) S := by
  rw [show planeBaseOrbitalFactor m = fun x ↦ (2 * (x + 1 / 2)) ^ ((m : ℝ) / 2 + 1 / 4) *
    Real.exp (-x / 2) from funext (planeBaseOrbitalFactor_def m)]
  exact (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by positivity)).mul (by fun_prop)
/-- Nonnegativity of `planeBaseOrbitalFactor m x` on `planePolytope`. -/
theorem planeBaseOrbitalFactor_nonneg (m : ℕ) {x : ℝ} (hx : x ∈ planePolytope) :
    0 ≤ planeBaseOrbitalFactor m x :=
  mul_nonneg (Real.rpow_nonneg (by linarith [mem_planePolytope_iff.mp hx]) _) (Real.exp_nonneg _)
/-- Exact interior identification `planeBaseOrbitalFactor m x = exp (m * y₀(x) - κ₀(x))`. -/
theorem planeBaseOrbitalFactor_eq_exp (m : ℕ) {x : ℝ} (hx : x ∈ planeInterior) :
    planeBaseOrbitalFactor m x = Real.exp ((m : ℝ) * toricLogRadius planePotential x -
      toricKahlerConjugate planePotential x) := by
  have hw : 0 < 2 * (x + 1 / 2) := by linarith [mem_planeInterior_iff.mp hx]
  have hexp : (m : ℝ) * toricLogRadius planePotential x - toricKahlerConjugate planePotential x =
      Real.log (2 * (x + 1 / 2)) * ((m : ℝ) / 2 + 1 / 4) + (-x / 2) := by
    rw [toricLogRadius_def, toricKahlerConjugate_def, (deriv_planePotential hx).1,
      planePotential_def]; ring
  rw [hexp, Real.exp_add, ← Real.rpow_def_of_pos hw, planeBaseOrbitalFactor_def]
/-- Exact value `planeBaseOrbitalFactor m m = exp (planePotential m)` for every `m : ℕ`. -/
@[simp, grind =] theorem planeBaseOrbitalFactor_at_nat (m : ℕ) :
    planeBaseOrbitalFactor m (m : ℝ) = Real.exp (planePotential (m : ℝ)) := by
  rw [planeBaseOrbitalFactor_eq_exp m (mem_planeInterior_iff.mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) m])), toricLogRadius_def, toricKahlerConjugate_def]
  congr 1; ring
/-- Algebraic square of `planeBaseOrbitalFactor m x` on `planePolytope`. -/
theorem planeBaseOrbitalFactor_sq (m : ℕ) {x : ℝ} (hx : x ∈ planePolytope) :
    planeBaseOrbitalFactor m x ^ 2 =
      (2 * (x + 1 / 2)) ^ m * Real.sqrt (2 * (x + 1 / 2)) * Real.exp (-x) := by
  have hw : 0 ≤ 2 * (x + 1 / 2) := by linarith [mem_planePolytope_iff.mp hx]
  rw [planeBaseOrbitalFactor_def, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hw,
    show ((m : ℝ) / 2 + 1 / 4) * (2 : ℕ) = (m : ℝ) + 1 / 2 by push_cast; ring,
    ← Real.exp_nat_mul, show (2 : ℕ) * (-x / 2) = -x by push_cast; ring]
  rcases eq_or_lt_of_le hw with hw0 | hwpos
  · rw [← hw0, Real.zero_rpow (by positivity), zero_mul, Real.sqrt_zero, mul_zero, zero_mul]
  · rw [Real.rpow_add hwpos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]

/-- Half-form radial orbital profile on the deformed plane. -/
def planeOrbitalProfile (s : ℝ) (m : ℕ) (x : ℝ) : ℂ :=
  (((planeHessian s x) ^ (1 / 4 : ℝ) * Real.exp (s * (m : ℝ) * x - s * x ^ 2 / 2) *
    planeBaseOrbitalFactor m x : ℝ) : ℂ)
theorem planeOrbitalProfile_def (s : ℝ) (m : ℕ) (x : ℝ) :
    planeOrbitalProfile s m x = (((planeHessian s x) ^ (1 / 4 : ℝ) *
      Real.exp (s * (m : ℝ) * x - s * x ^ 2 / 2) * planeBaseOrbitalFactor m x : ℝ) : ℂ) := (rfl)
/-- GCST-evolved half-form radial orbital profile $e^{-s m^2 / 2}\, R_s^m(x)$ on the plane. -/
def planeGCSTOrbitalProfile (s : ℝ) (m : ℕ) (x : ℝ) : ℂ :=
  (Real.exp (-s * (m : ℝ) ^ 2 / 2) : ℂ) * planeOrbitalProfile s m x
theorem planeGCSTOrbitalProfile_def (s : ℝ) (m : ℕ) (x : ℝ) : planeGCSTOrbitalProfile s m x =
    (Real.exp (-s * (m : ℝ) ^ 2 / 2) : ℂ) * planeOrbitalProfile s m x := (rfl)
@[simp, grind =] theorem planeGCSTOrbitalProfile_zero (m : ℕ) (x : ℝ) :
    planeGCSTOrbitalProfile 0 m x = planeOrbitalProfile 0 m x := by
  simp [planeGCSTOrbitalProfile_def]
/-- Half-form section coefficient relative to $s_0 \otimes \sqrt{dx}$ on the plane. -/
def planeGCSTSectionCoeff (s : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (planeHessian s x) * Real.exp (-(s / 2) * (x - (m : ℝ)) ^ 2) *
    planeBaseOrbitalFactor m x
theorem planeGCSTSectionCoeff_def (s : ℝ) (m : ℕ) (x : ℝ) : planeGCSTSectionCoeff s m x =
    Real.sqrt (planeHessian s x) * Real.exp (-(s / 2) * (x - (m : ℝ)) ^ 2) *
      planeBaseOrbitalFactor m x := (rfl)
/-- Interior factorization of `planeOrbitalProfile` as half-form weight times $|w_s(x)|^m$. -/
theorem planeOrbitalProfile_eq_base_mul_pow (s : ℝ) (m : ℕ) {x : ℝ} (hx : x ∈ planeInterior) :
    planeOrbitalProfile s m x = (((deriv (deriv (deformedPlanePotential s)) x) ^ (1 / 4 : ℝ) *
        Real.exp (-toricKahlerConjugate (deformedPlanePotential s) x) : ℝ) : ℂ) *
      (Real.exp (toricLogRadius (deformedPlanePotential s) x) : ℂ) ^ m := by
  have hlog : DifferentiableAt ℝ planePotential x := by
    have hv : 0 < 2 * (x + 1 / 2) := by linarith [mem_planeInterior_iff.mp hx]
    rw [show planePotential = fun t ↦ (1 / 2 : ℝ) * toricFacetPotential (2 * (t + 1 / 2)) - t / 2
      from funext fun t ↦ by rw [planePotential_def, toricFacetPotential_def]; ring]
    exact (((hasDerivAt_toricFacetPotential hv).comp x
      (((hasDerivAt_id' x).add_const (1 / 2 : ℝ)).const_mul 2)).differentiableAt.const_mul
      (1 / 2 : ℝ)).sub (differentiableAt_id.div_const 2)
  rw [planeOrbitalProfile_def, planeHessian_eq_deriv_deriv hx s,
    planeBaseOrbitalFactor_eq_exp m hx, deformedPlanePotential_def,
    toricLogRadius_mabuchi_rotational hlog s, toricKahlerConjugate_mabuchi_rotational hlog s,
    ← Complex.ofReal_pow, ← Real.exp_nat_mul, ← Complex.ofReal_mul]
  congr 1; rw [mul_assoc ((deriv (deriv _) x) ^ (1 / 4 : ℝ)),
    mul_assoc ((deriv (deriv _) x) ^ (1 / 4 : ℝ)), ← Real.exp_add, ← Real.exp_add]; congr 2; ring
/-- Exact norm of `planeOrbitalProfile s m x` on `planePolytope` for `0 ≤ s`. -/
theorem norm_planeOrbitalProfile {s : ℝ} (hs : 0 ≤ s) (m : ℕ) {x : ℝ} (hx : x ∈ planePolytope) :
    ‖planeOrbitalProfile s m x‖ = (planeHessian s x) ^ (1 / 4 : ℝ) *
      Real.exp (s * (m : ℝ) * x - s * x ^ 2 / 2) * planeBaseOrbitalFactor m x := by
  rw [planeOrbitalProfile_def, Complex.norm_real]
  exact Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (planeHessian_nonneg hs hx) _)
    (Real.exp_nonneg _)) (planeBaseOrbitalFactor_nonneg m hx))
/-- Exact pointwise Hermitian norm squared of `planeOrbitalProfile` on `planeInterior`. -/
theorem norm_sq_planeOrbitalProfile {s : ℝ} (hs : 0 ≤ s) (m : ℕ) {x : ℝ} (hx : x ∈ planeInterior)
    (θ : ToricAngle) : ‖planeOrbitalProfile s m x‖ ^ 2 =
      Real.sqrt (deriv (deriv (deformedPlanePotential s)) x) *
        Real.exp (-2 * toricKahlerConjugate (deformedPlanePotential s) x) *
        ‖toricComplexCoord (deformedPlanePotential s) x θ‖ ^ (2 * m) := by
  have hu : 0 < x + 1 / 2 := by linarith [mem_planeInterior_iff.mp hx]
  exact norm_sq_orbitalProfile_aux m θ
    (by rw [← planeHessian_eq_deriv_deriv hx s, planeHessian_def]; positivity)
    (planeOrbitalProfile_eq_base_mul_pow s m hx)
/-- Scaling relation `‖planeGCSTOrbitalProfile s m x‖ ^ 2 = exp (-s * m²) * ‖σ_s^m‖²`. -/
theorem norm_sq_planeGCSTOrbitalProfile_eq_exp_mul (s : ℝ) (m : ℕ) (x : ℝ) :
    ‖planeGCSTOrbitalProfile s m x‖ ^ 2 =
      Real.exp (-s * (m : ℝ) ^ 2) * ‖planeOrbitalProfile s m x‖ ^ 2 :=
  norm_sq_gcst_exp_mul_aux s m _
private lemma norm_sq_planeGCSTOrbitalProfile_eq_sqrt_exp {s : ℝ} (hs : 0 ≤ s) (m : ℕ) {x : ℝ}
    (hx : x ∈ planePolytope) : ‖planeGCSTOrbitalProfile s m x‖ ^ 2 = Real.sqrt (planeHessian s x) *
      Real.exp (-s * (x - (m : ℝ)) ^ 2) * planeBaseOrbitalFactor m x ^ 2 := by
  rw [norm_sq_planeGCSTOrbitalProfile_eq_exp_mul, norm_planeOrbitalProfile hs m hx]
  exact norm_sq_gcst_sqrt_exp_aux (planeHessian_nonneg hs hx) s m x
/-- Closed-form squared norm of `planeGCSTOrbitalProfile` on `planePolytope` for `0 ≤ s`. -/
theorem norm_sq_planeGCSTOrbitalProfile {s : ℝ} (hs : 0 ≤ s) (m : ℕ) {x : ℝ}
    (hx : x ∈ planePolytope) :
    ‖planeGCSTOrbitalProfile s m x‖ ^ 2 = Real.sqrt (planeHessian s x * (2 * (x + 1 / 2))) *
      (2 * (x + 1 / 2)) ^ m * Real.exp (-x) * Real.exp (-s * (x - (m : ℝ)) ^ 2) := by
  rw [norm_sq_planeGCSTOrbitalProfile_eq_sqrt_exp hs m hx, planeBaseOrbitalFactor_sq m hx,
    Real.sqrt_mul (planeHessian_nonneg hs hx)]; ring
private lemma norm_sq_planeGCSTOrbitalProfile_interior {s : ℝ} (hs : 0 ≤ s) (m : ℕ) {x : ℝ}
    (hx : x ∈ planeInterior) :
    ‖planeGCSTOrbitalProfile s m x‖ ^ 2 = Real.sqrt (1 + 2 * s * (x + 1 / 2)) *
      (2 * (x + 1 / 2)) ^ m * Real.exp (-x) * Real.exp (-s * (x - (m : ℝ)) ^ 2) := by
  have hx' := mem_planeInterior_iff.mp hx
  rw [norm_sq_planeGCSTOrbitalProfile hs m (mem_planePolytope_iff.mpr hx'.le),
    planeHessian_mul_lin (by linarith)]
private lemma plane_sqrt_hessian_base_bound {s : ℝ} (hs : 0 ≤ s) (m : ℕ) {x : ℝ}
    (hx : x ∈ planePolytope) :
    |Real.sqrt (planeHessian s x) * planeBaseOrbitalFactor m x| ≤
      (1 + Real.sqrt s) *
        ((2 : ℝ) ^ ((m : ℝ) / 2 - 1 / 4) * ((x + 1 / 2) ^ ((m : ℝ) / 2 - 1 / 4) *
            Real.exp (-(1 / 2 : ℝ) * x)) +
          (2 : ℝ) ^ ((m : ℝ) / 2 + 1 / 4) * ((x + 1 / 2) ^ ((m : ℝ) / 2 + 1 / 4) *
            Real.exp (-(1 / 2 : ℝ) * x))) := by
  have hu_nn : 0 ≤ x + 1 / 2 := by linarith [mem_planePolytope_iff.mp hx]
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (planeBaseOrbitalFactor_nonneg m hx))]
  rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
  · rw [planeBaseOrbitalFactor_def, ← hu0, mul_zero, Real.zero_rpow (by positivity),
      zero_mul, mul_zero]; positivity
  · have hw_pos : 0 < 2 * (x + 1 / 2) := by positivity
    have hterm1 : Real.sqrt (1 / (2 * (x + 1 / 2))) * (2 * (x + 1 / 2)) ^ ((m : ℝ) / 2 + 1 / 4) =
        (2 : ℝ) ^ ((m : ℝ) / 2 - 1 / 4) * (x + 1 / 2) ^ ((m : ℝ) / 2 - 1 / 4) := by
      rw [one_div, Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hw_pos.le,
        ← Real.rpow_add hw_pos, show -(1 / 2 : ℝ) + ((m : ℝ) / 2 + 1 / 4) = (m : ℝ) / 2 - 1 / 4 by
          ring, Real.mul_rpow (by norm_num) hu_pos.le]
    have ha := mul_le_mul_of_nonneg_right
      (sqrt_add_le_add_sqrt (by positivity : 0 ≤ 1 / (2 * (x + 1 / 2))) hs)
      (Real.rpow_nonneg hw_pos.le ((m : ℝ) / 2 + 1 / 4))
    rw [← planeHessian_def, add_mul, hterm1, Real.mul_rpow (by norm_num) hu_pos.le] at ha
    have h1 : Real.sqrt (planeHessian s x) * (2 * (x + 1 / 2)) ^ ((m : ℝ) / 2 + 1 / 4) ≤
        (1 + Real.sqrt s) *
          ((2 : ℝ) ^ ((m : ℝ) / 2 - 1 / 4) * (x + 1 / 2) ^ ((m : ℝ) / 2 - 1 / 4) +
            (2 : ℝ) ^ ((m : ℝ) / 2 + 1 / 4) * (x + 1 / 2) ^ ((m : ℝ) / 2 + 1 / 4)) := by
      rw [Real.mul_rpow (by norm_num) hu_pos.le]
      nlinarith [mul_nonneg (Real.sqrt_nonneg s)
          (by positivity : 0 ≤ (2 : ℝ) ^ ((m : ℝ) / 2 - 1 / 4) *
            (x + 1 / 2) ^ ((m : ℝ) / 2 - 1 / 4)),
        (by positivity : 0 ≤ (2 : ℝ) ^ ((m : ℝ) / 2 + 1 / 4) *
          (x + 1 / 2) ^ ((m : ℝ) / 2 + 1 / 4))]
    rw [planeBaseOrbitalFactor_def, show -x / 2 = -(1 / 2 : ℝ) * x by ring]
    linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(1 / 2 : ℝ) * x))]
private lemma plane_sqrt_hessian_base_sq_bound {s : ℝ} (hs : 0 ≤ s) (m : ℕ) {x : ℝ}
    (hx : x ∈ planePolytope) :
    |Real.sqrt (planeHessian s x) * planeBaseOrbitalFactor m x ^ 2| ≤
      (1 + Real.sqrt s) *
        ((2 : ℝ) ^ m * ((x + 1 / 2) ^ (m : ℝ) * Real.exp (-1 * x)) +
          (2 : ℝ) ^ m * Real.sqrt 2 * ((x + 1 / 2) ^ ((m : ℝ) + 1 / 2) * Real.exp (-1 * x))) := by
  have hu_nn : 0 ≤ x + 1 / 2 := by linarith [mem_planePolytope_iff.mp hx]
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)), planeBaseOrbitalFactor_sq m hx]
  rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
  · rw [← hu0, mul_zero, Real.sqrt_zero, mul_zero, zero_mul, mul_zero]; positivity
  · have hsqrt_le : Real.sqrt (1 + 2 * s * (x + 1 / 2)) ≤
        1 + Real.sqrt s * (Real.sqrt 2 * (x + 1 / 2) ^ (1 / 2 : ℝ)) := by
      refine (sqrt_add_le_add_sqrt zero_le_one (by positivity)).trans_eq ?_
      rw [Real.sqrt_one, show 2 * s * (x + 1 / 2) = s * (2 * (x + 1 / 2)) by ring,
        Real.sqrt_mul hs, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow (x + 1 / 2)]
    have hpow : (2 * (x + 1 / 2)) ^ m = (2 : ℝ) ^ m * (x + 1 / 2) ^ (m : ℝ) := by
      rw [mul_pow, Real.rpow_natCast]
    have ha := mul_le_mul_of_nonneg_right hsqrt_le (by positivity : 0 ≤ (2 * (x + 1 / 2)) ^ m)
    rw [hpow, add_mul, one_mul, show Real.sqrt s * (Real.sqrt 2 * (x + 1 / 2) ^ (1 / 2 : ℝ)) *
          ((2 : ℝ) ^ m * (x + 1 / 2) ^ (m : ℝ)) = Real.sqrt s * ((2 : ℝ) ^ m * Real.sqrt 2 *
            (x + 1 / 2) ^ ((m : ℝ) + 1 / 2)) by
        rw [add_comm (m : ℝ), Real.rpow_add hu_pos]; ring] at ha
    have h1 : Real.sqrt (1 + 2 * s * (x + 1 / 2)) * (2 * (x + 1 / 2)) ^ m ≤
        (1 + Real.sqrt s) * ((2 : ℝ) ^ m * (x + 1 / 2) ^ (m : ℝ) +
          (2 : ℝ) ^ m * Real.sqrt 2 * (x + 1 / 2) ^ ((m : ℝ) + 1 / 2)) := by
      rw [hpow]; nlinarith [(by positivity : 0 ≤ Real.sqrt s * ((2 : ℝ) ^ m *
          (x + 1 / 2) ^ (m : ℝ))),
        (by positivity : 0 ≤ (2 : ℝ) ^ m * Real.sqrt 2 * (x + 1 / 2) ^ ((m : ℝ) + 1 / 2))]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-x))
    rw [show Real.sqrt (planeHessian s x) * ((2 * (x + 1 / 2)) ^ m * Real.sqrt (2 * (x + 1 / 2)) *
        Real.exp (-x)) = (Real.sqrt (planeHessian s x) * Real.sqrt (2 * (x + 1 / 2))) *
          (2 * (x + 1 / 2)) ^ m * Real.exp (-x) by ring,
      ← Real.sqrt_mul (planeHessian_nonneg hs hx), planeHessian_mul_lin hu_pos,
      show -1 * x = -x by ring]; linarith
private lemma integrableOn_plane_base_sq_majorant (m : ℕ) :
    IntegrableOn (fun x ↦ (2 : ℝ) ^ m * ((x + 1 / 2) ^ (m : ℝ) * Real.exp (-1 * x)) +
        (2 : ℝ) ^ m * Real.sqrt 2 * ((x + 1 / 2) ^ ((m : ℝ) + 1 / 2) * Real.exp (-1 * x)))
      planePolytope :=
  ((integrableOn_plane_rpow_exp (by linarith [Nat.cast_nonneg (α := ℝ) m]) one_pos).const_mul
    _).add ((integrableOn_plane_rpow_exp (by linarith [Nat.cast_nonneg (α := ℝ) m])
      one_pos).const_mul _)

/-- Integrability of `‖planeGCSTOrbitalProfile s m‖ ^ 2` on `planePolytope` for `0 ≤ s`. -/
theorem integrableOn_norm_sq_planeGCSTOrbitalProfile {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    IntegrableOn (fun x ↦ ‖planeGCSTOrbitalProfile s m x‖ ^ 2) planePolytope := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖planeGCSTOrbitalProfile s m x‖ ^ 2)
      (volume.restrict planePolytope) := by
    rw [planePolytope_def, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact ((by fun_prop : Continuous fun x ↦ Real.sqrt (1 + 2 * s * (x + 1 / 2)) *
        (2 * (x + 1 / 2)) ^ m * Real.exp (-x) * Real.exp (-s * (x - (m : ℝ)) ^ 2))
      |>.aestronglyMeasurable).congr ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
        (norm_sq_planeGCSTOrbitalProfile_interior hs m (mem_planeInterior_iff.mpr hx)).symm)
  refine ((integrableOn_plane_base_sq_majorant m).const_mul (1 + Real.sqrt s)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (planePolytope_def ▸ measurableSet_Ici)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_sq_planeGCSTOrbitalProfile_eq_sqrt_exp
    hs m hx]
  have hexp1 : Real.exp (-s * (x - (m : ℝ)) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - (m : ℝ))])
  have hb := plane_sqrt_hessian_base_sq_bound hs m hx
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))] at hb
  linarith [mul_le_mul hexp1 hb (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) zero_le_one]
/-- Integrability of `‖planeOrbitalProfile s m‖ ^ 2` on `planePolytope` for `0 ≤ s`. -/
theorem integrableOn_norm_sq_planeOrbitalProfile {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    IntegrableOn (fun x ↦ ‖planeOrbitalProfile s m x‖ ^ 2) planePolytope :=
  integrableOn_of_gcst_sq (integrableOn_norm_sq_planeGCSTOrbitalProfile hs m)
    (norm_sq_planeGCSTOrbitalProfile_eq_exp_mul s m)
/-- Strict positivity of `∫ x in planePolytope, ‖planeGCSTOrbitalProfile s m x‖ ^ 2`. -/
theorem integral_norm_sq_planeGCSTOrbitalProfile_pos {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    0 < ∫ x in planePolytope, ‖planeGCSTOrbitalProfile s m x‖ ^ 2 := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (integrableOn_norm_sq_planeGCSTOrbitalProfile hs m)]
  refine lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by norm_num))
    (measure_mono (show Ioo (0 : ℝ) 1 ⊆ Function.support
      (fun x ↦ ‖planeGCSTOrbitalProfile s m x‖ ^ 2) ∩ planePolytope from
      fun x hx ↦ ⟨?_, mem_planePolytope_iff.mpr (by linarith [hx.1])⟩))
  have : 0 < x + 1 / 2 := by linarith [hx.1]
  rw [Function.mem_support, norm_sq_planeGCSTOrbitalProfile_interior hs m
    (mem_planeInterior_iff.mpr (by linarith [hx.1]))]
  exact (by positivity : 0 < Real.sqrt (1 + 2 * s * (x + 1 / 2)) * (2 * (x + 1 / 2)) ^ m *
    Real.exp (-x) * Real.exp (-s * (x - (m : ℝ)) ^ 2)).ne'
/-- Strict positivity of `∫ x in planePolytope, ‖planeOrbitalProfile s m x‖ ^ 2`. -/
theorem integral_norm_sq_planeOrbitalProfile_pos {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    0 < ∫ x in planePolytope, ‖planeOrbitalProfile s m x‖ ^ 2 :=
  integral_pos_of_gcst_sq (planePolytope_def ▸ measurableSet_Ici)
    (integral_norm_sq_planeGCSTOrbitalProfile_pos hs m)
    (norm_sq_planeGCSTOrbitalProfile_eq_exp_mul s m)

private lemma tendsto_plane_gaussian_aux (m : ℕ) {α : ℝ} (hα : 0 < α) {A φ G : ℝ → ℝ}
    (hA_meas : Measurable A) (hA_cont : ContinuousOn A (closedBall (m : ℝ) (1 / 4)))
    (hφ_cont : ContinuousOn φ planePolytope) (hφ_bdd : ∃ C : ℝ, ∀ x ∈ planePolytope, |φ x| ≤ C)
    (hG_int : IntegrableOn G planePolytope)
    (hbound : ∀ s ≥ 0, ∀ x ∈ planePolytope,
      |Real.sqrt (planeHessian s x) * A x| ≤ (1 + Real.sqrt s) * G x) :
    Tendsto (fun s ↦ ∫ x in planePolytope, Real.sqrt (planeHessian s x) *
        Real.exp (-α * s * (x - (m : ℝ)) ^ 2) * A x * φ x)
      atTop (𝓝 (Real.sqrt (π / α) * (A (m : ℝ) * φ (m : ℝ)))) := by
  obtain ⟨M_φ, hM_φ⟩ := hφ_bdd
  have hS : MeasurableSet planePolytope := planePolytope_def ▸ measurableSet_Ici
  set h₀ : ℝ → ℝ := fun x ↦ 1 / (2 * (x + 1 / 2))
  refine tendsto_setIntegral_sqrt_hessian_gaussian (m := (m : ℝ)) (h₀ := h₀)
    hα (by norm_num : (0 : ℝ) < 1 / 4) hS
    (fun x hx ↦ mem_planePolytope_iff.mpr (by
      linarith [(mem_Ioo.mp (Real.ball_eq_Ioo (m : ℝ) (1 / 4) ▸ hx)).1,
        Nat.cast_nonneg (α := ℝ) m]))
    (fun x hx ↦ mem_planePolytope_iff.mpr
      (by linarith [(mem_Icc.mp (Real.closedBall_eq_Icc ▸ hx)).1, Nat.cast_nonneg (α := ℝ) m]))
    (B := 2) (M_φ := M_φ) (by norm_num)
    (Eventually.of_forall fun s ↦ ((by fun_prop : Measurable fun x ↦ Real.sqrt (h₀ x + s) *
      Real.exp (-α * s * (x - (m : ℝ)) ^ 2)).mul hA_meas).aestronglyMeasurable.mul
      (hφ_cont.aestronglyMeasurable hS))
    hA_cont hφ_cont (fun x hx ↦ ?_) hM_φ hG_int hbound
  have hu : (1 / 4 : ℝ) ≤ x + 1 / 2 := by
    linarith [(mem_Ioo.mp (Real.ball_eq_Ioo (m : ℝ) (1 / 4) ▸ hx)).1, Nat.cast_nonneg (α := ℝ) m]
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- **GCST Section Localization on the Plane**: integral against `φ` tends to
$\sqrt{2\pi}e^{\tilde g_P(m)}\phi(m)$. -/
theorem tendsto_integral_planeGCSTSectionCoeff_mul (m : ℕ) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ planePolytope) (hφ_bdd : ∃ C : ℝ, ∀ x ∈ planePolytope, |φ x| ≤ C) :
    Tendsto (fun s ↦ ∫ x in planePolytope, planeGCSTSectionCoeff s m x * φ x)
      atTop (𝓝 (Real.sqrt (2 * π) * Real.exp (planePotential (m : ℝ)) * φ (m : ℝ))) := by
  have hS : MeasurableSet planePolytope := planePolytope_def ▸ measurableSet_Ici
  have hloc := tendsto_plane_gaussian_aux m (by norm_num : (0 : ℝ) < 1 / 2)
    (measurable_planeBaseOrbitalFactor m) (continuousOn_planeBaseOrbitalFactor m _) hφ_cont hφ_bdd
    (((integrableOn_plane_rpow_exp (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (by norm_num)).const_mul _).add ((integrableOn_plane_rpow_exp
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num)).const_mul _))
    (fun s hs x hx ↦ plane_sqrt_hessian_base_bound hs m hx)
  rw [planeBaseOrbitalFactor_at_nat m, show π / (1 / 2 : ℝ) = 2 * π by ring, ← mul_assoc] at hloc
  refine hloc.congr fun s ↦ setIntegral_congr_fun hS fun x _ ↦ by
    rw [planeGCSTSectionCoeff_def, show -(1 / 2 : ℝ) * s * (x - (m : ℝ)) ^ 2 =
      -(s / 2) * (x - (m : ℝ)) ^ 2 by ring]
/-- Constant-test specialization of GCST section localization on the plane (`φ ≡ 1`). -/
theorem tendsto_integral_planeGCSTSectionCoeff (m : ℕ) :
    Tendsto (fun s ↦ ∫ x in planePolytope, planeGCSTSectionCoeff s m x)
      atTop (𝓝 (Real.sqrt (2 * π) * Real.exp (planePotential (m : ℝ)))) := by
  simpa only [mul_one] using tendsto_integral_planeGCSTSectionCoeff_mul m
    (continuousOn_const (c := (1 : ℝ))) ⟨1, fun _ _ ↦ by norm_num⟩
/-- **Squared-Norm Density Localization on the Plane** for bounded continuous $\phi$. -/
theorem tendsto_integral_norm_sq_planeGCSTOrbitalProfile_mul (m : ℕ) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ planePolytope) (hφ_bdd : ∃ C : ℝ, ∀ x ∈ planePolytope, |φ x| ≤ C) :
    Tendsto (fun s ↦ ∫ x in planePolytope, ‖planeGCSTOrbitalProfile s m x‖ ^ 2 * φ x)
      atTop (𝓝 (Real.sqrt π * Real.exp (2 * planePotential (m : ℝ)) * φ (m : ℝ))) := by
  have hS : MeasurableSet planePolytope := planePolytope_def ▸ measurableSet_Ici
  have hloc := tendsto_plane_gaussian_aux m one_pos
    ((measurable_planeBaseOrbitalFactor m).pow_const 2)
    ((continuousOn_planeBaseOrbitalFactor m _).pow 2) hφ_cont hφ_bdd
    (integrableOn_plane_base_sq_majorant m)
    (fun s hs x hx ↦ plane_sqrt_hessian_base_sq_bound hs m hx)
  rw [div_one, planeBaseOrbitalFactor_at_nat m, ← Real.exp_nat_mul, Nat.cast_ofNat,
    ← mul_assoc] at hloc
  refine hloc.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ setIntegral_congr_fun hS
    fun x hx ↦ by rw [norm_sq_planeGCSTOrbitalProfile_eq_sqrt_exp hs m hx, neg_one_mul])
/-- **$L^2$-Norm Asymptotics on the Plane**: limit $\sqrt{\pi}\, e^{2\tilde g_P(m)}$. -/
theorem tendsto_integral_norm_sq_planeGCSTOrbitalProfile (m : ℕ) :
    Tendsto (fun s ↦ ∫ x in planePolytope, ‖planeGCSTOrbitalProfile s m x‖ ^ 2)
      atTop (𝓝 (Real.sqrt π * Real.exp (2 * planePotential (m : ℝ)))) := by
  simpa only [mul_one] using tendsto_integral_norm_sq_planeGCSTOrbitalProfile_mul m
    (continuousOn_const (c := (1 : ℝ))) ⟨1, fun _ _ ↦ by norm_num⟩
/-- Rescaled $L^2$-norm limit $e^{-sm^2}\|\sigma_s^m\|^2 \to \sqrt{\pi}e^{2\tilde g_P(m)}$. -/
theorem tendsto_exp_mul_integral_norm_sq_planeOrbitalProfile (m : ℕ) :
    Tendsto (fun s ↦ Real.exp (-s * (m : ℝ) ^ 2) *
        ∫ x in planePolytope, ‖planeOrbitalProfile s m x‖ ^ 2)
      atTop (𝓝 (Real.sqrt π * Real.exp (2 * planePotential (m : ℝ)))) :=
  tendsto_exp_mul_of_gcst_sq (planePolytope_def ▸ measurableSet_Ici)
    (tendsto_integral_norm_sq_planeGCSTOrbitalProfile m)
    (fun s x ↦ norm_sq_planeGCSTOrbitalProfile_eq_exp_mul s m x)
/-- **Non-unitarity of $U_s^{\mathrm{pre}}$ on the Plane**: $\|\sigma_s^m\|_{L^2}^2 \to +\infty$. -/
theorem tendsto_integral_norm_sq_planeOrbitalProfile_atTop {m : ℕ} (hm1 : 1 ≤ m) :
    Tendsto (fun s ↦ ∫ x in planePolytope, ‖planeOrbitalProfile s m x‖ ^ 2) atTop atTop :=
  tendsto_exp_mul_pos_atTop (Nat.cast_pos.mpr (by omega)) (by positivity)
    (tendsto_exp_mul_integral_norm_sq_planeOrbitalProfile m)

/-! #### Proof-Step Discrepancy Check for the Half-Form Norm Exponent -/

/-- With $\|\sqrt{dz_s}\| = (g_s'')^{1/4}$, the sphere $L^1$ integral vanishes as $s\to\infty$. -/
theorem tendsto_integral_norm_sphereGCSTOrbitalProfile_zero {N m : ℕ} (hm : m < N) :
    Tendsto (fun s ↦ ∫ x in spherePolytope N, ‖sphereGCSTOrbitalProfile N s m x‖) atTop (𝓝 0) := by
  have hS : MeasurableSet (spherePolytope N) := spherePolytope_def N ▸ measurableSet_Icc
  set C₀ : ℝ := (N : ℝ) ^ (N - 1) * (Real.sqrt ((N : ℝ) / 2) + (N : ℝ))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4))
      |>.const_mul (Real.sqrt (2 * C₀) * Real.sqrt (2 * π))))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hs_pos : 0 < s := by linarith
  have h1_le : 1 ≤ Real.sqrt s := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hs)
  have hpt : ∀ x ∈ spherePolytope N, ‖sphereGCSTOrbitalProfile N s m x‖ ≤
      Real.sqrt (2 * C₀) * s ^ (1 / 4 : ℝ) * Real.exp (-(s / 2) * (x - (m : ℝ)) ^ 2) := by
    intro x hx; have hb := sphere_sqrt_hessian_base_sq_bound hm hs_pos.le hx
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))] at hb
    have hsq_le : ‖sphereGCSTOrbitalProfile N s m x‖ ^ 2 ≤
        (2 * C₀ * Real.sqrt s) * Real.exp (-s * (x - (m : ℝ)) ^ 2) := by
      rw [norm_sq_sphereGCSTOrbitalProfile_eq_sqrt_exp hs_pos.le m hx]
      linarith [mul_le_mul_of_nonneg_right
        (show Real.sqrt (sphereHessian N s x) * sphereBaseOrbitalFactor N m x ^ 2 ≤
          2 * C₀ * Real.sqrt s by nlinarith [show 0 ≤ C₀ by positivity])
        (Real.exp_nonneg (-s * (x - (m : ℝ)) ^ 2))]
    refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le ((Real.sqrt_le_sqrt hsq_le).trans_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow (Real.sqrt s), Real.sqrt_eq_rpow s, ← Real.rpow_mul hs_pos.le,
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
      show Real.exp (-s * (x - (m : ℝ)) ^ 2) = Real.exp (-(s / 2) * (x - (m : ℝ)) ^ 2) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring, Real.sqrt_sq (Real.exp_nonneg _)]
  have hint_g : Integrable (fun x : ℝ ↦ Real.exp (-(s / 2) * (x - (m : ℝ)) ^ 2)) :=
    MeasureTheory.integrable_exp_neg_mul_sub_sq (by positivity) (m : ℝ)
  have hint_norm : IntegrableOn (fun x ↦ ‖sphereGCSTOrbitalProfile N s m x‖) (spherePolytope N) :=
    (hint_g.integrableOn.const_mul _).mono' ((Real.continuous_sqrt.comp_aestronglyMeasurable
      (integrableOn_norm_sq_sphereGCSTOrbitalProfile hm hs_pos.le).aestronglyMeasurable).congr
      (Eventually.of_forall fun _ ↦ Real.sqrt_sq (norm_nonneg _)))
      ((ae_restrict_mem hS).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt x hx)
  calc ∫ x in spherePolytope N, ‖sphereGCSTOrbitalProfile N s m x‖
      ≤ Real.sqrt (2 * C₀) * s ^ (1 / 4 : ℝ) *
          ∫ x in spherePolytope N, Real.exp (-(s / 2) * (x - (m : ℝ)) ^ 2) := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on hint_norm (hint_g.integrableOn.const_mul _) hS hpt
    _ ≤ Real.sqrt (2 * C₀) * s ^ (1 / 4 : ℝ) * ∫ x : ℝ, Real.exp (-(s / 2) * (x - (m : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hint_g
          (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)) (by positivity)
    _ = Real.sqrt (2 * C₀) * Real.sqrt (2 * π) * s ^ (-(1 / 4 : ℝ)) := by
        rw [MeasureTheory.integral_exp_neg_mul_sub_sq (s / 2) (m : ℝ),
          show π / (s / 2) = (2 * π) / s by field_simp [hs_pos.ne'],
          Real.sqrt_div (by positivity), div_eq_mul_inv (Real.sqrt (2 * π)),
          Real.sqrt_eq_rpow s, ← Real.rpow_neg hs_pos.le, mul_mul_mul_comm,
          ← Real.rpow_add hs_pos]; norm_num

/-- **Half-Form Norm Discrepancy Check**: using $\sqrt{g_s''}$ makes the $m = 0$ plane $L^2$-norm
squared diverge to $+\infty$, while $(g_s'')^{1/4}$ makes the sphere $L^1$ integral vanish. -/
theorem erratum_halfFormNorm_sq_diverges :
    Tendsto (fun s ↦ ∫ x in planePolytope,
        planeHessian s x * Real.exp (-s * x ^ 2) * planeBaseOrbitalFactor 0 x ^ 2) atTop atTop ∧
      ¬ Tendsto (fun s ↦ ∫ x in planePolytope,
        planeHessian s x * Real.exp (-s * x ^ 2) * planeBaseOrbitalFactor 0 x ^ 2)
        atTop (𝓝 (Real.sqrt π * Real.exp (2 * planePotential 0))) ∧
      ∀ {N m : ℕ}, m < N → Tendsto (fun s ↦
        ∫ x in spherePolytope N, ‖sphereGCSTOrbitalProfile N s m x‖) atTop (𝓝 0) := by
  have hP : MeasurableSet planePolytope := planePolytope_def ▸ measurableSet_Ici
  have hdiv : Tendsto (fun s ↦ ∫ x in planePolytope,
      planeHessian s x * Real.exp (-s * x ^ 2) * planeBaseOrbitalFactor 0 x ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_sqrt_atTop.atTop_mul_pos (by positivity)
      (tendsto_integral_norm_sq_planeGCSTOrbitalProfile 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hint_bad : IntegrableOn (fun x ↦ planeHessian s x * Real.exp (-s * x ^ 2) *
        planeBaseOrbitalFactor 0 x ^ 2) planePolytope := by
      set G : ℝ → ℝ := fun x ↦ (Real.sqrt 2)⁻¹ * ((x + 1 / 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * x))
        + s * Real.sqrt 2 * ((x + 1 / 2) ^ (1 / 2 : ℝ) * Real.exp (-1 * x))
      have hG : IntegrableOn G planePolytope :=
        ((integrableOn_plane_rpow_exp (by norm_num) one_pos).const_mul _).add
          ((integrableOn_plane_rpow_exp (by norm_num) one_pos).const_mul _)
      refine hG.mono' (((by fun_prop : Measurable fun x ↦ (1 / (2 * (x + 1 / 2)) + s) *
          Real.exp (-s * x ^ 2)).mul ((measurable_planeBaseOrbitalFactor 0).pow_const
            2)).aestronglyMeasurable) ?_
      rw [planePolytope_def, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hu : 0 < x + 1 / 2 := by linarith [mem_Ioi.mp hx]
      have hxP : x ∈ planePolytope := mem_planePolytope_iff.mpr (mem_Ioi.mp hx).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (planeHessian_nonneg hs.le hxP)
        (Real.exp_nonneg _)) (sq_nonneg _)), planeBaseOrbitalFactor_sq 0 hxP, pow_zero, one_mul,
        planeHessian_def]
      have h1 : 1 / (2 * (x + 1 / 2)) * Real.sqrt (2 * (x + 1 / 2)) =
          (Real.sqrt 2)⁻¹ * (x + 1 / 2) ^ (-(1 / 2 : ℝ)) := by
        rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity),
          show (-1 : ℝ) + 1 / 2 = -(1 / 2 : ℝ) by norm_num, Real.mul_rpow (by norm_num) hu.le,
          Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      have h2 : s * Real.sqrt (2 * (x + 1 / 2)) = s * Real.sqrt 2 * (x + 1 / 2) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow (x + 1 / 2)]; ring
      have hexp1 : Real.exp (-s * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1
        (by positivity : 0 ≤ 1 / (2 * (x + 1 / 2)) + s))
        (by positivity : 0 ≤ Real.sqrt (2 * (x + 1 / 2)) * Real.exp (-x))
      have heqG : (1 / (2 * (x + 1 / 2)) + s) * 1 *
          (Real.sqrt (2 * (x + 1 / 2)) * Real.exp (-x)) = G x := by
        rw [mul_one, add_mul, ← mul_assoc (1 / _), h1, ← mul_assoc s, h2]
        dsimp only [G]; simp only [neg_one_mul]; ring
      linarith
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((integrableOn_norm_sq_planeGCSTOrbitalProfile hs.le 0).const_mul
      (Real.sqrt s)) hint_bad hP fun x hx ↦ ?_
    have hu : 0 ≤ x + 1 / 2 := by linarith [mem_planePolytope_iff.mp hx]
    have hge : s ≤ planeHessian s x := by
      rw [planeHessian_def]; linarith [show 0 ≤ 1 / (2 * (x + 1 / 2)) by positivity]
    rw [norm_sq_planeGCSTOrbitalProfile_eq_sqrt_exp hs.le 0 hx, Nat.cast_zero, sub_zero]
    have hle : Real.sqrt s * Real.sqrt (planeHessian s x) ≤ planeHessian s x :=
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hge) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt (planeHessian_nonneg hs.le hx))
    linarith [mul_le_mul_of_nonneg_right hle
      (mul_nonneg (Real.exp_nonneg (-s * x ^ 2)) (sq_nonneg (planeBaseOrbitalFactor 0 x)))]
  exact ⟨hdiv, fun hconv ↦ not_tendsto_nhds_of_tendsto_atTop hdiv _ hconv,
    fun hm ↦ tendsto_integral_norm_sphereGCSTOrbitalProfile_zero hm⟩

end Papers.arxiv_2107_11360
