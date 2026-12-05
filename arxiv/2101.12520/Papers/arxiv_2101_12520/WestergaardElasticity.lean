module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Pandolfi, Kerstin Weinberg, Michael
   Ortiz, "A comparative accuracy and convergence study of eigenerosion and phase-field models
   of fracture", arXiv:2101.12520, https://arxiv.org/abs/2101.12520, DOI:
   https://doi.org/10.1016/j.cma.2021.114078. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.Analysis.PDE.PlanarViscoelasticStress
public import Papers.arxiv_2101_12520.MultifieldModels
public import Papers.arxiv_2101_12520.WestergaardPotential

/-!
# Plane-Strain Hooke's Law, Westergaard Displacement, Strain Energy, and Far-Field Bounds

Formalization of Section 3.1 (`\label{sec:theoreticalExample}`,
`\ref{eq:constitutive}`–`\ref{jdMnF7}`, compiled Eq. (366), and far-field circle expansions) of
Pandolfi, Weinberg, and Ortiz (`arXiv:2101.12520v1`) under standard Lean axioms:

1. **Plane-strain compliance and Hooke inversion (`\ref{eq:constitutive}`)**:
   - `planeStrainCompliance`, engineering shear strain `two_mul_planeStrainCompliance_zero_one`,
     and exact inversion `hookeStress_planeStrainCompliance` with `Elasticity.hookeStress`.
2. **Mode-I Westergaard displacement and compatibility (`\ref{eq:strains}`)**:
   - Planar Jacobian `planarJacobian`, Kolosov–Muskhelishvili displacement `westergaardDisp`,
     exact strain compatibility `symmStrainMat_planarJacobian_westergaardDisp`, explicit first
     column formulas `planarJacobian_westergaardDisp_col0`, $x_1$-reflection symmetry
     `planarJacobian_westergaardDisp_reflect_re`, continuity off the slit
     `continuousOn_planarJacobian_westergaardDisp_col0`, far-field strain `farFieldStrain`
     (`\ref{eq:farFieldStrains}`), and crack-free reduction `westergaardDisp_zero_crack`.
3. **Plane-strain energy density and compiled Eq. (366) erratum (`\ref{jdMnF7}`)**:
   - `planeStrainEnergyDensity`, equivalence `planeStrainEnergyDensity_eq_isotropicStrainEnergy`
     with `isotropicStrainEnergy`, far-field energy `farFieldStrainEnergyDensity`, exact identity
     `planeStrainEnergyDensity_farFieldStrain`, and proof with concrete counterexample that
     `compiledEq366EnergyDensity` evaluates to $2\nu W_0 \ne W_0$ when $\nu \ne 1/2$.
4. **Quantitative circle asymptotics (`0 < R`, `2 * |a| ≤ R`)**:
   - First-order $O(a^2/R)$ displacement and $O(a^2/R^2)$ traction corrections
     `westergaardFirstOrderDisp` and `westergaardFirstOrderTraction`, with explicit error bounds
     `westergaardDisp_circle_approx_bound` and `westergaardStress_circle_mulVec_approx_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_12520

open Complex Matrix Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Plane-Strain Hooke's Law, Displacement Compatibility, and Strain Energy -/

section PlaneStrainConstitutive

/-- Plane-strain linear elastic compliance (`\ref{eq:constitutive}`) mapping symmetric Cauchy
stress $\sigma$ to infinitesimal strain $\varepsilon$:
$\varepsilon_{11} = \frac{1-\nu^2}{E}\sigma_{11} - \frac{\nu(1+\nu)}{E}\sigma_{22}$,
$\varepsilon_{22} = \frac{1-\nu^2}{E}\sigma_{22} - \frac{\nu(1+\nu)}{E}\sigma_{11}$,
$\varepsilon_{12} = \varepsilon_{21} = \frac{1+\nu}{E}\sigma_{12}$. -/
def planeStrainCompliance (E ν : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![((1 - ν ^ 2) / E) * σ 0 0 - (ν * (1 + ν) / E) * σ 1 1,
     ((1 + ν) / E) * σ 0 1;
     ((1 + ν) / E) * σ 1 0,
     ((1 - ν ^ 2) / E) * σ 1 1 - (ν * (1 + ν) / E) * σ 0 0]

theorem planeStrainCompliance_def (E ν : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainCompliance E ν σ =
      !![((1 - ν ^ 2) / E) * σ 0 0 - (ν * (1 + ν) / E) * σ 1 1,
         ((1 + ν) / E) * σ 0 1;
         ((1 + ν) / E) * σ 1 0,
         ((1 - ν ^ 2) / E) * σ 1 1 - (ν * (1 + ν) / E) * σ 0 0] := by rfl

@[simp, grind =]
theorem planeStrainCompliance_apply_zero_zero (E ν : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainCompliance E ν σ 0 0 =
      ((1 - ν ^ 2) / E) * σ 0 0 - (ν * (1 + ν) / E) * σ 1 1 := by rfl

@[simp, grind =]
theorem planeStrainCompliance_apply_zero_one (E ν : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainCompliance E ν σ 0 1 = ((1 + ν) / E) * σ 0 1 := by rfl

@[simp, grind =]
theorem planeStrainCompliance_apply_one_zero (E ν : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainCompliance E ν σ 1 0 = ((1 + ν) / E) * σ 1 0 := by rfl

@[simp, grind =]
theorem planeStrainCompliance_apply_one_one (E ν : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainCompliance E ν σ 1 1 =
      ((1 - ν ^ 2) / E) * σ 1 1 - (ν * (1 + ν) / E) * σ 0 0 := by rfl

/-- Engineering shear strain $\gamma_{12} = 2\varepsilon_{12} = \frac{2(1+\nu)}{E}\sigma_{12}$
(`\ref{eq:constitutive}`). -/
theorem two_mul_planeStrainCompliance_zero_one (E ν : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    2 * planeStrainCompliance E ν σ 0 1 = (2 * (1 + ν) / E) * σ 0 1 := by
  simp [planeStrainCompliance_apply_zero_one]; ring

/-- Plane-strain Hooke's law `Elasticity.hookeStress` inverts `planeStrainCompliance` on every
$2 \times 2$ stress tensor whenever $E \ne 0$, $1 + \nu \ne 0$, and $1 - 2\nu \ne 0$. -/
theorem hookeStress_planeStrainCompliance {E ν : ℝ} (hE : E ≠ 0) (hν1 : 1 + ν ≠ 0)
    (hν2 : 1 - 2 * ν ≠ 0) (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    Elasticity.hookeStress (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
      (planeStrainCompliance E ν σ) = σ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Elasticity.hookeStress_apply, Elasticity.lameFirstParam_def,
      Elasticity.shearModulus_def, Matrix.trace, Fin.sum_univ_two]
  · field_simp [hE, hν1, hν2]; ring
  · field_simp [hE, hν1]
  · field_simp [hE, hν1]
  · field_simp [hE, hν1, hν2]; ring

/-- $2 \times 2$ spatial Jacobian matrix $(\partial u_i / \partial x_j)_{i,j \in \{1,2\}}$ of a
planar displacement field $u : \mathbb{C} \to \mathbb{C}$ at $z = x_1 + i x_2$. -/
def planarJacobian (u : ℂ → ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![deriv (fun x : ℝ ↦ (u ⟨x, z.im⟩).re) z.re, deriv (fun y : ℝ ↦ (u ⟨z.re, y⟩).re) z.im;
     deriv (fun x : ℝ ↦ (u ⟨x, z.im⟩).im) z.re, deriv (fun y : ℝ ↦ (u ⟨z.re, y⟩).im) z.im]

theorem planarJacobian_def (u : ℂ → ℂ) (z : ℂ) :
    planarJacobian u z =
      !![deriv (fun x : ℝ ↦ (u ⟨x, z.im⟩).re) z.re, deriv (fun y : ℝ ↦ (u ⟨z.re, y⟩).re) z.im;
         deriv (fun x : ℝ ↦ (u ⟨x, z.im⟩).im) z.re, deriv (fun y : ℝ ↦ (u ⟨z.re, y⟩).im) z.im] :=
  by rfl

@[simp, grind =]
theorem planarJacobian_apply_zero_zero (u : ℂ → ℂ) (z : ℂ) :
    planarJacobian u z 0 0 = deriv (fun x : ℝ ↦ (u ⟨x, z.im⟩).re) z.re := by rfl

@[simp, grind =]
theorem planarJacobian_apply_zero_one (u : ℂ → ℂ) (z : ℂ) :
    planarJacobian u z 0 1 = deriv (fun y : ℝ ↦ (u ⟨z.re, y⟩).re) z.im := by rfl

@[simp, grind =]
theorem planarJacobian_apply_one_zero (u : ℂ → ℂ) (z : ℂ) :
    planarJacobian u z 1 0 = deriv (fun x : ℝ ↦ (u ⟨x, z.im⟩).im) z.re := by rfl

@[simp, grind =]
theorem planarJacobian_apply_one_one (u : ℂ → ℂ) (z : ℂ) :
    planarJacobian u z 1 1 = deriv (fun y : ℝ ↦ (u ⟨z.re, y⟩).im) z.im := by rfl

/-- Exact Mode-I Westergaard plane-strain displacement field $u = (u_1, u_2)$ (encoded as
$u_1 + i u_2 \in \mathbb{C}$) obtained by integrating the compatibility equations
(`\ref{eq:strains}`):
$u_1(z) = \frac{1+\nu}{E}((1 - 2\nu)\mathrm{Re}\tilde{Z}(z) - x_2\mathrm{Im} Z(z))$,
$u_2(z) = \frac{1+\nu}{E}(2(1 - \nu)\mathrm{Im}\tilde{Z}(z) - x_2\mathrm{Re} Z(z))$,
where $\tilde{Z}(z) = \sigma_0 \sqrt{z^2 - a^2}$ satisfies $\tilde{Z}'(z) = Z(z)$. -/
def westergaardDisp (E ν a σ₀ : ℝ) (z : ℂ) : ℂ :=
  let zTil := (σ₀ : ℂ) * westergaardSqrt a z
  let zPot := westergaardZ a σ₀ z
  ⟨((1 + ν) / E) * ((1 - 2 * ν) * zTil.re - z.im * zPot.im),
   ((1 + ν) / E) * (2 * (1 - ν) * zTil.im - z.im * zPot.re)⟩

theorem westergaardDisp_def (E ν a σ₀ : ℝ) (z : ℂ) :
    westergaardDisp E ν a σ₀ z =
      ⟨((1 + ν) / E) *
          ((1 - 2 * ν) * ((σ₀ : ℂ) * westergaardSqrt a z).re -
            z.im * (westergaardZ a σ₀ z).im),
       ((1 + ν) / E) *
          (2 * (1 - ν) * ((σ₀ : ℂ) * westergaardSqrt a z).im -
            z.im * (westergaardZ a σ₀ z).re)⟩ := by rfl

theorem westergaardDisp_re (E ν a σ₀ : ℝ) (z : ℂ) :
    (westergaardDisp E ν a σ₀ z).re =
      ((1 + ν) / E) *
        ((1 - 2 * ν) * ((σ₀ : ℂ) * westergaardSqrt a z).re -
          z.im * (westergaardZ a σ₀ z).im) := by rfl

theorem westergaardDisp_im (E ν a σ₀ : ℝ) (z : ℂ) :
    (westergaardDisp E ν a σ₀ z).im =
      ((1 + ν) / E) *
        (2 * (1 - ν) * ((σ₀ : ℂ) * westergaardSqrt a z).im -
          z.im * (westergaardZ a σ₀ z).re) := by rfl

private lemma hasDerivAt_westergaardDisp_slices (E ν : ℝ) {a : ℝ} (ha : 0 ≤ a) (σ₀ : ℝ)
    {z : ℂ} (hz : z ∉ crackSlit a) :
    let Z := westergaardZ a σ₀ z
    let Z' := westergaardZDeriv a σ₀ z
    HasDerivAt (fun x : ℝ ↦ (westergaardDisp E ν a σ₀ ⟨x, z.im⟩).re)
      (((1 + ν) / E) * ((1 - 2 * ν) * Z.re - z.im * Z'.im)) z.re ∧
    HasDerivAt (fun x : ℝ ↦ (westergaardDisp E ν a σ₀ ⟨x, z.im⟩).im)
      (((1 + ν) / E) * (2 * (1 - ν) * Z.im - z.im * Z'.re)) z.re ∧
    HasDerivAt (fun y : ℝ ↦ (westergaardDisp E ν a σ₀ ⟨z.re, y⟩).re)
      (((1 + ν) / E) * ((1 - 2 * ν) * (-Z.im) - (1 * Z.im + z.im * Z'.re))) z.im ∧
    HasDerivAt (fun y : ℝ ↦ (westergaardDisp E ν a σ₀ ⟨z.re, y⟩).im)
      (((1 + ν) / E) * (2 * (1 - ν) * Z.re - (1 * Z.re + z.im * (-Z'.im)))) z.im := by
  have hZTil : HasDerivAt (fun w : ℂ ↦ (σ₀ : ℂ) * westergaardSqrt a w)
      (westergaardZ a σ₀ z) z :=
    ((hasDerivAt_westergaardSqrt ha hz).const_mul (σ₀ : ℂ)).congr_deriv
      (by rw [westergaardZ_def, mul_div_assoc])
  have hZ := hasDerivAt_westergaardZ ha σ₀ hz
  set Z := westergaardZ a σ₀ z; set Z' := westergaardZDeriv a σ₀ z
  obtain ⟨hZTil_x1_re, hZTil_x1_im⟩ := holomorphic_partial_x1 hZTil
  obtain ⟨hZTil_x2_re, hZTil_x2_im⟩ := holomorphic_partial_x2 hZTil
  obtain ⟨hZ_x1_re, hZ_x1_im⟩ := holomorphic_partial_x1 hZ
  obtain ⟨hZ_x2_re, hZ_x2_im⟩ := holomorphic_partial_x2 hZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [westergaardDisp_re] using
      ((hZTil_x1_re.const_mul (1 - 2 * ν)).sub (hZ_x1_im.const_mul z.im)).const_mul ((1 + ν) / E)
  · simpa [westergaardDisp_im] using
      ((hZTil_x1_im.const_mul (2 * (1 - ν))).sub (hZ_x1_re.const_mul z.im)).const_mul ((1 + ν) / E)
  · simpa [westergaardDisp_re] using
      ((hZTil_x2_re.const_mul (1 - 2 * ν)).sub
        ((hasDerivAt_id z.im).mul hZ_x2_im)).const_mul ((1 + ν) / E)
  · simpa [westergaardDisp_im] using
      ((hZTil_x2_im.const_mul (2 * (1 - ν))).sub
        ((hasDerivAt_id z.im).mul hZ_x2_re)).const_mul ((1 + ν) / E)

/-- Explicit formulas for the first column $\partial_1 u = (\partial_1 u_1, \partial_1 u_2)$
of the planar Jacobian of `westergaardDisp` off `crackSlit a` ($a \ge 0$). -/
theorem planarJacobian_westergaardDisp_col0 (E ν : ℝ) {a : ℝ} (ha : 0 ≤ a) (σ₀ : ℝ)
    {z : ℂ} (hz : z ∉ crackSlit a) :
    planarJacobian (westergaardDisp E ν a σ₀) z 0 0 =
      ((1 + ν) / E) *
        ((1 - 2 * ν) * (westergaardZ a σ₀ z).re - z.im * (westergaardZDeriv a σ₀ z).im) ∧
    planarJacobian (westergaardDisp E ν a σ₀) z 1 0 =
      ((1 + ν) / E) *
        (2 * (1 - ν) * (westergaardZ a σ₀ z).im - z.im * (westergaardZDeriv a σ₀ z).re) := by
  obtain ⟨hu1_x1, hu2_x1, _, _⟩ := hasDerivAt_westergaardDisp_slices E ν ha σ₀ hz
  exact ⟨by rw [planarJacobian_apply_zero_zero, hu1_x1.deriv],
    by rw [planarJacobian_apply_one_zero, hu2_x1.deriv]⟩

/-- Mode-I $x_1$-reflection symmetry for the first column of the Jacobian of `westergaardDisp`:
at $z^* = -\overline{z}$, $\partial_1 u_1(z^*) = \partial_1 u_1(z)$ and
$\partial_1 u_2(z^*) = -\partial_1 u_2(z)$. -/
theorem planarJacobian_westergaardDisp_reflect_re (E ν : ℝ) {a : ℝ} (ha : 0 ≤ a) (σ₀ : ℝ)
    {z : ℂ} (hz : z ∉ crackSlit a) :
    planarJacobian (westergaardDisp E ν a σ₀) (-starRingEnd ℂ z) 0 0 =
      planarJacobian (westergaardDisp E ν a σ₀) z 0 0 ∧
    planarJacobian (westergaardDisp E ν a σ₀) (-starRingEnd ℂ z) 1 0 =
      -planarJacobian (westergaardDisp E ν a σ₀) z 1 0 := by
  have hz_refl : -starRingEnd ℂ z ∉ crackSlit a := fun h ↦ by
    rw [mem_crackSlit_iff, Complex.neg_im, Complex.conj_im, neg_neg, Complex.neg_re,
      Complex.conj_re, abs_neg] at h
    exact hz ((mem_crackSlit_iff a z).mpr h)
  have hg := westergaardSqrt_reflect_re ha hz
  have hZ : westergaardZ a σ₀ (-starRingEnd ℂ z) = starRingEnd ℂ (westergaardZ a σ₀ z) := by
    simp only [westergaardZ_def, hg, map_div₀, map_mul, Complex.conj_ofReal]; ring
  have hZ' : westergaardZDeriv a σ₀ (-starRingEnd ℂ z) =
      -starRingEnd ℂ (westergaardZDeriv a σ₀ z) := by
    simp only [westergaardZDeriv_def, hg, map_div₀, map_neg, map_mul, map_pow,
      Complex.conj_ofReal]; ring
  obtain ⟨h00, h10⟩ := planarJacobian_westergaardDisp_col0 E ν ha σ₀ hz
  obtain ⟨h00_refl, h10_refl⟩ := planarJacobian_westergaardDisp_col0 E ν ha σ₀ hz_refl
  refine ⟨?_, ?_⟩
  · rw [h00_refl, h00, hZ, hZ']
    simp only [Complex.neg_im, Complex.conj_im, Complex.conj_re, neg_neg]
  · rw [h10_refl, h10, hZ, hZ']
    simp only [Complex.neg_im, Complex.conj_im, Complex.neg_re, Complex.conj_re, neg_neg]
    ring

/-- Continuity of the first column $\partial_1 u$ of `planarJacobian (westergaardDisp E ν a σ₀)`
on $\mathbb{C} \setminus [-a, a]$ for $a \ge 0$. -/
theorem continuousOn_planarJacobian_westergaardDisp_col0 (E ν : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (σ₀ : ℝ) :
    ContinuousOn (fun z : ℂ ↦ planarJacobian (westergaardDisp E ν a σ₀) z 0 0) (crackSlit a)ᶜ ∧
    ContinuousOn (fun z : ℂ ↦ planarJacobian (westergaardDisp E ν a σ₀) z 1 0) (crackSlit a)ᶜ := by
  have hZ := continuousOn_westergaardZ ha σ₀
  have hZ' := continuousOn_westergaardZDeriv ha σ₀
  have hc00 : ContinuousOn (fun z : ℂ ↦ ((1 + ν) / E) *
      ((1 - 2 * ν) * (westergaardZ a σ₀ z).re - z.im * (westergaardZDeriv a σ₀ z).im))
      (crackSlit a)ᶜ :=
    continuousOn_const.mul
      ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hZ)).sub
        (Complex.continuous_im.continuousOn.mul (Complex.continuous_im.comp_continuousOn hZ')))
  have hc10 : ContinuousOn (fun z : ℂ ↦ ((1 + ν) / E) *
      (2 * (1 - ν) * (westergaardZ a σ₀ z).im - z.im * (westergaardZDeriv a σ₀ z).re))
      (crackSlit a)ᶜ :=
    continuousOn_const.mul
      ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hZ)).sub
        (Complex.continuous_im.continuousOn.mul (Complex.continuous_re.comp_continuousOn hZ')))
  refine ⟨hc00.congr fun z hz ↦ (planarJacobian_westergaardDisp_col0 E ν ha σ₀ hz).1,
    hc10.congr fun z hz ↦ (planarJacobian_westergaardDisp_col0 E ν ha σ₀ hz).2⟩

/-- Exact strain-compatibility verification (`\ref{eq:strains}`, `\ref{eq:constitutive}`):
for every $z \notin [-a, a]$, the symmetric gradient `TauCeti.PDE.symmStrainMat` of the Jacobian
of `westergaardDisp` equals `planeStrainCompliance E ν (westergaardStress a σ₀ z)` identically. -/
theorem symmStrainMat_planarJacobian_westergaardDisp (E ν : ℝ) {a : ℝ} (ha : 0 ≤ a) (σ₀ : ℝ)
    {z : ℂ} (hz : z ∉ crackSlit a) :
    TauCeti.PDE.symmStrainMat (planarJacobian (westergaardDisp E ν a σ₀) z) =
      planeStrainCompliance E ν (westergaardStress a σ₀ z) := by
  obtain ⟨hu1_x1, hu2_x1, hu1_x2, hu2_x2⟩ := hasDerivAt_westergaardDisp_slices E ν ha σ₀ hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.PDE.symmStrainMat_apply, hu1_x1.deriv, hu2_x1.deriv,
      hu1_x2.deriv, hu2_x2.deriv] <;>
    ring

/-- Plane-strain far-field strain tensor $\varepsilon^0$ (`\ref{eq:farFieldStrains}`) under
equibiaxial tension $\sigma_0 I_2$. -/
def farFieldStrain (E ν σ₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  planeStrainCompliance E ν (σ₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ))

theorem farFieldStrain_def (E ν σ₀ : ℝ) :
    farFieldStrain E ν σ₀ =
      planeStrainCompliance E ν (σ₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by rfl

/-- Explicit diagonal entries $\varepsilon^0_{11} = \varepsilon^0_{22} =
\frac{(1 - 2\nu)(1 + \nu)}{E}\sigma_0$, $\varepsilon^0_{12} = 0$ (`\ref{eq:farFieldStrains}`). -/
theorem farFieldStrain_eq_smul_one (E ν σ₀ : ℝ) :
    farFieldStrain E ν σ₀ =
      (((1 - 2 * ν) * (1 + ν) / E) * σ₀) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [farFieldStrain_def] <;>
    ring

/-- Crack-free displacement reduction ($a = 0$, $z \ne 0$): $u^0(x) = \varepsilon^0 x$. -/
theorem westergaardDisp_zero_crack (E ν σ₀ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    westergaardDisp E ν 0 σ₀ z =
      ⟨farFieldStrain E ν σ₀ 0 0 * z.re, farFieldStrain E ν σ₀ 1 1 * z.im⟩ := by
  refine Complex.ext ?_ ?_
  · simp [westergaardDisp_re, hz, farFieldStrain_eq_smul_one]; ring
  · simp [westergaardDisp_im, hz, farFieldStrain_eq_smul_one]; ring

/-- Canonical plane-strain linear elastic strain-energy density
$W_{\mathrm{plane}}(\varepsilon) = \frac{1}{2}\langle \sigma_{\mathrm{el}}(\varepsilon),
\varepsilon \rangle_{\mathrm{F}} = \mu(\varepsilon_{11}^2 + \varepsilon_{22}^2 +
2\varepsilon_{12}^2) + \frac{\lambda}{2}(\varepsilon_{11} + \varepsilon_{22})^2$. -/
def planeStrainEnergyDensity (E ν : ℝ) (ε : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ⟪Elasticity.hookeStress (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν) ε, ε⟫_ℝ

theorem planeStrainEnergyDensity_def (E ν : ℝ) (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEnergyDensity E ν ε =
      (1 / 2 : ℝ) *
        ⟪Elasticity.hookeStress (Elasticity.lameFirstParam E ν)
          (Elasticity.shearModulus E ν) ε, ε⟫_ℝ := by rfl

/-- Exact identification of `planeStrainEnergyDensity` with `isotropicStrainEnergy` on $2 \times 2$
strain tensors via `Elasticity.lameFirstParam` and `Elasticity.shearModulus`. -/
theorem planeStrainEnergyDensity_eq_isotropicStrainEnergy (E ν : ℝ)
    (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEnergyDensity E ν ε =
      isotropicStrainEnergy (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν) ε := by
  rw [planeStrainEnergyDensity_def, isotropicStrainEnergy_def]

/-- Component expansion of `planeStrainEnergyDensity` on symmetric strains. -/
theorem planeStrainEnergyDensity_eq (E ν : ℝ) {ε : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε.IsSymm) :
    planeStrainEnergyDensity E ν ε =
      Elasticity.shearModulus E ν * (ε 0 0 ^ 2 + ε 1 1 ^ 2 + 2 * ε 0 1 ^ 2) +
        (Elasticity.lameFirstParam E ν / 2) * (ε 0 0 + ε 1 1) ^ 2 := by
  rw [planeStrainEnergyDensity_def, Elasticity.frobenius_inner_hookeStress_self,
    ← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_self_fin_two, Matrix.trace,
    Fin.sum_univ_two, hε.apply 1 0]
  simp [Matrix.diag]
  ring

/-- Far-field plane-strain strain-energy density $W_0 = \frac{(1 - 2\nu)(1 + \nu)}{E}\sigma_0^2$
(`\ref{jdMnF7}`). -/
def farFieldStrainEnergyDensity (E ν σ₀ : ℝ) : ℝ :=
  ((1 - 2 * ν) * (1 + ν) / E) * σ₀ ^ 2

theorem farFieldStrainEnergyDensity_def (E ν σ₀ : ℝ) :
    farFieldStrainEnergyDensity E ν σ₀ = ((1 - 2 * ν) * (1 + ν) / E) * σ₀ ^ 2 := by rfl

/-- Canonical plane-strain energy density evaluated on the far-field strain
`\ref{eq:farFieldStrains}` recovers $W_0$ (`\ref{jdMnF7}`) identically. -/
theorem planeStrainEnergyDensity_farFieldStrain {E ν : ℝ} (hE : E ≠ 0) (hν1 : 1 + ν ≠ 0)
    (σ₀ : ℝ) :
    planeStrainEnergyDensity E ν (farFieldStrain E ν σ₀) =
      farFieldStrainEnergyDensity E ν σ₀ := by
  have hsymm : (farFieldStrain E ν σ₀).IsSymm := by
    rw [farFieldStrain_eq_smul_one]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [planeStrainEnergyDensity_eq E ν hsymm, farFieldStrain_eq_smul_one,
    Elasticity.shearModulus_def, Elasticity.lameFirstParam_def, farFieldStrainEnergyDensity_def]
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, smul_eq_mul,
    mul_one, mul_zero]
  field_simp [hE, hν1]
  ring

/-- Compiled Eq. (366) expression $\frac{\lambda}{2}(\varepsilon_{11} + \varepsilon_{22})^2 +
2\mu\varepsilon_{12}^2$ (missing the diagonal shear terms $\mu(\varepsilon_{11}^2 +
\varepsilon_{22}^2)$). -/
def compiledEq366EnergyDensity (E ν : ℝ) (ε : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (Elasticity.lameFirstParam E ν / 2) * (ε 0 0 + ε 1 1) ^ 2 +
    2 * Elasticity.shearModulus E ν * (ε 0 1) ^ 2

theorem compiledEq366EnergyDensity_def (E ν : ℝ) (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    compiledEq366EnergyDensity E ν ε =
      (Elasticity.lameFirstParam E ν / 2) * (ε 0 0 + ε 1 1) ^ 2 +
        2 * Elasticity.shearModulus E ν * (ε 0 1) ^ 2 := by rfl

/-- Compiled Eq. (366) evaluates on $\varepsilon^0$ to $2\nu W_0$ rather than $W_0$. -/
theorem compiledEq366EnergyDensity_farFieldStrain {E ν : ℝ} (hE : E ≠ 0) (hν1 : 1 + ν ≠ 0)
    (σ₀ : ℝ) :
    compiledEq366EnergyDensity E ν (farFieldStrain E ν σ₀) =
      2 * ν * farFieldStrainEnergyDensity E ν σ₀ := by
  rw [compiledEq366EnergyDensity_def, farFieldStrain_eq_smul_one,
    Elasticity.shearModulus_def, Elasticity.lameFirstParam_def, farFieldStrainEnergyDensity_def]
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, smul_eq_mul,
    mul_one, mul_zero]
  field_simp [hE, hν1]
  ring

/-- Erratum theorem for compiled Eq. (366): for every physical linear-elastic parameter pair
($E > 0$, $-1 < \nu < 1/2$) and $\sigma_0 \ne 0$, compiled Eq. (366) strictly disagrees with the
true far-field strain-energy density $W_0$ (`\ref{jdMnF7}`). -/
theorem compiledEq366EnergyDensity_ne_farFieldStrainEnergyDensity {E ν σ₀ : ℝ}
    (hE : 0 < E) (hν1 : -1 < ν) (hν2 : ν < 1 / 2) (hσ : σ₀ ≠ 0) :
    compiledEq366EnergyDensity E ν (farFieldStrain E ν σ₀) ≠
      farFieldStrainEnergyDensity E ν σ₀ := by
  rw [compiledEq366EnergyDensity_farFieldStrain hE.ne' (by linarith) σ₀,
    farFieldStrainEnergyDensity_def]
  intro h
  have hW0 : 0 < ((1 - 2 * ν) * (1 + ν) / E) * σ₀ ^ 2 :=
    mul_pos (div_pos (mul_pos (by linarith) (by linarith)) hE) (sq_pos_of_ne_zero hσ)
  nlinarith

/-- Concrete counterexample at $\nu = 1/4$ (Table 1 of `arXiv:2101.12520`), $E = 1$, $\sigma_0 = 1$:
true $W_0 = 5/8$ whereas compiled Eq. (366) evaluates to $5/16 = W_0 / 2$. -/
theorem compiledEq366EnergyDensity_quarter_counterexample :
    farFieldStrainEnergyDensity 1 (1 / 4) 1 = 5 / 8 ∧
    compiledEq366EnergyDensity 1 (1 / 4) (farFieldStrain 1 (1 / 4) 1) = 5 / 16 := by
  refine ⟨by simp [farFieldStrainEnergyDensity_def]; norm_num, ?_⟩
  rw [compiledEq366EnergyDensity_farFieldStrain one_ne_zero (by norm_num)]
  simp [farFieldStrainEnergyDensity_def]; norm_num

end PlaneStrainConstitutive

/-! ### 2. First-Order Far-Field Displacement and Traction Approximations on $|z| = R$ -/

section CircleAsymptotics

/-- First-order ($O(a^2 / R)$) Westergaard Mode-I displacement correction on the circle
$z = R e^{i\theta}$ (`\ref{eq:strains}`). -/
def westergaardFirstOrderDisp (E ν σ₀ R a θ : ℝ) : ℝ × ℝ :=
  (((1 + ν) / E) * (σ₀ * a ^ 2 / (2 * R)) *
      (-(1 - 2 * ν) * Real.cos θ + Real.sin θ * Real.sin (2 * θ)),
   ((1 + ν) / E) * (σ₀ * a ^ 2 / (2 * R)) *
      (2 * (1 - ν) * Real.sin θ - Real.sin θ * Real.cos (2 * θ)))

theorem westergaardFirstOrderDisp_def (E ν σ₀ R a θ : ℝ) :
    westergaardFirstOrderDisp E ν σ₀ R a θ =
      (((1 + ν) / E) * (σ₀ * a ^ 2 / (2 * R)) *
          (-(1 - 2 * ν) * Real.cos θ + Real.sin θ * Real.sin (2 * θ)),
       ((1 + ν) / E) * (σ₀ * a ^ 2 / (2 * R)) *
          (2 * (1 - ν) * Real.sin θ - Real.sin θ * Real.cos (2 * θ))) := by rfl

/-- First-order ($O(a^2 / R^2)$) Westergaard Cauchy traction correction $\sigma^{(1)} n$ on the
circle $z = R e^{i\theta}$ with outward unit normal $n(\theta) = (\cos \theta, \sin \theta)$. -/
def westergaardFirstOrderTraction (σ₀ R a θ : ℝ) : ℝ × ℝ :=
  ((σ₀ * a ^ 2 / (2 * R ^ 2)) *
      ((Real.cos (2 * θ) - 2 * Real.sin θ * Real.sin (3 * θ)) * Real.cos θ +
        (2 * Real.sin θ * Real.cos (3 * θ)) * Real.sin θ),
   (σ₀ * a ^ 2 / (2 * R ^ 2)) *
      ((2 * Real.sin θ * Real.cos (3 * θ)) * Real.cos θ +
        (Real.cos (2 * θ) + 2 * Real.sin θ * Real.sin (3 * θ)) * Real.sin θ))

theorem westergaardFirstOrderTraction_def (σ₀ R a θ : ℝ) :
    westergaardFirstOrderTraction σ₀ R a θ =
      ((σ₀ * a ^ 2 / (2 * R ^ 2)) *
          ((Real.cos (2 * θ) - 2 * Real.sin θ * Real.sin (3 * θ)) * Real.cos θ +
            (2 * Real.sin θ * Real.cos (3 * θ)) * Real.sin θ),
       (σ₀ * a ^ 2 / (2 * R ^ 2)) *
          ((2 * Real.sin θ * Real.cos (3 * θ)) * Real.cos θ +
            (Real.cos (2 * θ) + 2 * Real.sin θ * Real.sin (3 * θ)) * Real.sin θ)) := by rfl

private lemma norm_circle_pt {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = R := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma inv_circle_pow_re_im (k : ℕ) (R θ : ℝ) :
    let z : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ((1 : ℂ) / z ^ k).re = Real.cos ((k : ℝ) * θ) / R ^ k ∧
    ((1 : ℂ) / z ^ k).im = -Real.sin ((k : ℝ) * θ) / R ^ k := by
  dsimp only
  have hpow : (1 : ℂ) / ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ k =
      ((1 / R ^ k : ℝ) : ℂ) * Complex.exp (((-((k : ℝ) * θ) : ℝ) : ℂ) * I) := by
    rw [mul_pow, ← Complex.exp_nat_mul, one_div, mul_inv, ← Complex.exp_neg, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, one_div]
    congr 2; push_cast; ring
  rw [hpow]
  refine ⟨?_, ?_⟩
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring

/-- Quantitative $O(a^4 / R^3)$ error bound between the exact Westergaard displacement
`westergaardDisp` and its two-term far-field expansion $u^0 + u^{(1)}$ on the circle
$z = R e^{i\theta}$ for $0 < R$ and $2|a| \le R$. -/
theorem westergaardDisp_circle_approx_bound (E ν σ₀ : ℝ) {R a : ℝ} (hR : 0 < R)
    (hRa : 2 * |a| ≤ R) (θ : ℝ) :
    let z : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let u₀ : ℂ :=
      ⟨farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ),
       farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ)⟩
    let u₁ := westergaardFirstOrderDisp E ν σ₀ R a θ
    |(westergaardDisp E ν a σ₀ z).re - (u₀.re + u₁.1)| ≤
      |(1 + ν) / E| * (|1 - 2 * ν| + 4) * |σ₀| * a ^ 4 / R ^ 3 ∧
    |(westergaardDisp E ν a σ₀ z).im - (u₀.im + u₁.2)| ≤
      |(1 + ν) / E| * (2 * |1 - ν| + 4) * |σ₀| * a ^ 4 / R ^ 3 := by
  dsimp only
  set z : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hzn : ‖z‖ = R := norm_circle_pt hR θ
  have hz0 : 0 < ‖z‖ := hzn ▸ hR
  have hza : 2 * |a| ≤ ‖z‖ := hzn ▸ hRa
  have hz_im : z.im = R * Real.sin θ := by simp [z, Complex.exp_ofReal_mul_I_im]
  obtain ⟨hinv1_re, hinv1_im⟩ := inv_circle_pow_re_im 1 R θ
  obtain ⟨hinv2_re, hinv2_im⟩ := inv_circle_pow_re_im 2 R θ
  simp only [pow_one, Nat.cast_one, one_mul, Nat.cast_ofNat] at hinv1_re hinv1_im hinv2_re hinv2_im
  set zTil : ℂ := (σ₀ : ℂ) * westergaardSqrt a z
  set zTil₀ : ℂ := (σ₀ : ℂ) * (z - (a : ℂ) ^ 2 / (2 * z))
  set zPot : ℂ := westergaardZ a σ₀ z
  set zPot₀ : ℂ := (σ₀ : ℂ) + (σ₀ : ℂ) * (a : ℂ) ^ 2 / (2 * z ^ 2)
  have hzTil₀_eq : zTil₀ = (σ₀ : ℂ) * z - ((σ₀ * a ^ 2 / 2 : ℝ) : ℂ) * ((1 : ℂ) / z) := by
    simp only [zTil₀]; push_cast; ring
  have hzPot₀_eq : zPot₀ = (σ₀ : ℂ) + ((σ₀ * a ^ 2 / 2 : ℝ) : ℂ) * ((1 : ℂ) / z ^ 2) := by
    simp only [zPot₀]; push_cast; ring
  have hzTil₀_re : zTil₀.re = σ₀ * (R * Real.cos θ) - (σ₀ * a ^ 2 / (2 * R)) * Real.cos θ := by
    simp only [hzTil₀_eq, z, Complex.sub_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [hinv1_re]; ring
  have hzTil₀_im : zTil₀.im = σ₀ * (R * Real.sin θ) + (σ₀ * a ^ 2 / (2 * R)) * Real.sin θ := by
    simp only [hzTil₀_eq, z, Complex.sub_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rw [hinv1_im]; ring
  have hzPot₀_re : zPot₀.re = σ₀ + (σ₀ * a ^ 2 / (2 * R ^ 2)) * Real.cos (2 * θ) := by
    rw [hzPot₀_eq, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, hinv2_re]; ring
  have hzPot₀_im : zPot₀.im = -(σ₀ * a ^ 2 / (2 * R ^ 2)) * Real.sin (2 * θ) := by
    rw [hzPot₀_eq, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, hinv2_im]
    ring
  have hnorm_Til : ‖zTil - zTil₀‖ ≤ |σ₀| * a ^ 4 / R ^ 3 := by
    rw [show zTil - zTil₀ = (σ₀ : ℂ) * (westergaardSqrt a z - (z - (a : ℂ) ^ 2 / (2 * z))) by
        simp only [zTil, zTil₀]; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsqrt := (norm_westergaardSqrt_sub_approx_le hz0 hza).trans_eq (by rw [hzn])
    exact (mul_le_mul_of_nonneg_left hsqrt (abs_nonneg σ₀)).trans_eq (by ring)
  have hnorm_Pot : ‖zPot - zPot₀‖ ≤ 4 * |σ₀| * a ^ 4 / R ^ 4 :=
    (norm_westergaardZ_sub_approx_le σ₀ hz0 hza).trans_eq (by rw [hzn])
  have hre_match : farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ) +
      (westergaardFirstOrderDisp E ν σ₀ R a θ).1 =
      ((1 + ν) / E) * ((1 - 2 * ν) * zTil₀.re - z.im * zPot₀.im) := by
    rw [farFieldStrain_eq_smul_one, westergaardFirstOrderDisp_def, hzTil₀_re, hz_im, hzPot₀_im]
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
    field_simp [hR.ne']; ring
  have him_match : farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ) +
      (westergaardFirstOrderDisp E ν σ₀ R a θ).2 =
      ((1 + ν) / E) * (2 * (1 - ν) * zTil₀.im - z.im * zPot₀.re) := by
    rw [farFieldStrain_eq_smul_one, westergaardFirstOrderDisp_def, hzTil₀_im, hz_im, hzPot₀_re]
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
    field_simp [hR.ne']; ring
  have hzim_le : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans_eq hzn
  have hbound_pair (c x y : ℝ) (hx : |x| ≤ |σ₀| * a ^ 4 / R ^ 3)
      (hy : |y| ≤ 4 * |σ₀| * a ^ 4 / R ^ 4) :
      |((1 + ν) / E) * (c * x - z.im * y)| ≤
        |(1 + ν) / E| * (|c| + 4) * |σ₀| * a ^ 4 / R ^ 3 := by
    rw [abs_mul]
    have htri : |c * x - z.im * y| ≤ |c| * |x| + |z.im| * |y| := by
      simpa [abs_mul] using abs_sub (c * x) (z.im * y)
    have h1 := mul_le_mul_of_nonneg_left hx (abs_nonneg c)
    have h2 := mul_le_mul hzim_le hy (abs_nonneg y) hR.le
    calc |(1 + ν) / E| * |c * x - z.im * y|
        ≤ |(1 + ν) / E| * (|c| * (|σ₀| * a ^ 4 / R ^ 3) + R * (4 * |σ₀| * a ^ 4 / R ^ 4)) :=
          mul_le_mul_of_nonneg_left (htri.trans (add_le_add h1 h2)) (abs_nonneg _)
      _ = |(1 + ν) / E| * (|c| + 4) * |σ₀| * a ^ 4 / R ^ 3 := by field_simp [hR.ne']
  refine ⟨?_, ?_⟩
  · rw [westergaardDisp_re, hre_match,
      show ((1 + ν) / E) * ((1 - 2 * ν) * zTil.re - z.im * zPot.im) -
          ((1 + ν) / E) * ((1 - 2 * ν) * zTil₀.re - z.im * zPot₀.im) =
          ((1 + ν) / E) * ((1 - 2 * ν) * (zTil - zTil₀).re - z.im * (zPot - zPot₀).im) by
        simp only [Complex.sub_re, Complex.sub_im]; ring]
    exact hbound_pair (1 - 2 * ν) _ _ ((Complex.abs_re_le_norm _).trans hnorm_Til)
      ((Complex.abs_im_le_norm _).trans hnorm_Pot)
  · rw [westergaardDisp_im, him_match,
      show ((1 + ν) / E) * (2 * (1 - ν) * zTil.im - z.im * zPot.re) -
          ((1 + ν) / E) * (2 * (1 - ν) * zTil₀.im - z.im * zPot₀.re) =
          ((1 + ν) / E) * (2 * (1 - ν) * (zTil - zTil₀).im - z.im * (zPot - zPot₀).re) by
        simp only [Complex.sub_re, Complex.sub_im]; ring]
    refine (hbound_pair (2 * (1 - ν)) _ _ ((Complex.abs_im_le_norm _).trans hnorm_Til)
      ((Complex.abs_re_le_norm _).trans hnorm_Pot)).trans_eq ?_
    rw [abs_mul, abs_two]

/-- Quantitative $O(a^4 / R^4)$ error bound between the exact Westergaard boundary traction
`westergaardStress a σ₀ z *ᵥ n` and its two-term far-field expansion $\sigma_0 n + t^{(1)}$ on the
circle $z = R e^{i\theta}$ for $0 < R$ and $2|a| \le R$. -/
theorem westergaardStress_circle_mulVec_approx_bound (σ₀ : ℝ) {R a : ℝ} (hR : 0 < R)
    (hRa : 2 * |a| ≤ R) (θ : ℝ) (i : Fin 2) :
    let z : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let n : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]
    let t₁ := westergaardFirstOrderTraction σ₀ R a θ
    |(westergaardStress a σ₀ z *ᵥ n) i -
      ((σ₀ • n) i + if i = 0 then t₁.1 else t₁.2)| ≤
      24 * |σ₀| * a ^ 4 / R ^ 4 := by
  dsimp only
  set z : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  set n : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]
  have hzn : ‖z‖ = R := norm_circle_pt hR θ
  have hz0 : 0 < ‖z‖ := hzn ▸ hR
  have hza : 2 * |a| ≤ ‖z‖ := hzn ▸ hRa
  have hz_im : z.im = R * Real.sin θ := by simp [z, Complex.exp_ofReal_mul_I_im]
  obtain ⟨hinv2_re, hinv2_im⟩ := inv_circle_pow_re_im 2 R θ
  obtain ⟨hinv3_re, hinv3_im⟩ := inv_circle_pow_re_im 3 R θ
  simp only [Nat.cast_ofNat] at hinv2_re hinv2_im hinv3_re hinv3_im
  set zPot : ℂ := westergaardZ a σ₀ z
  set zPot₀ : ℂ := (σ₀ : ℂ) + (σ₀ : ℂ) * (a : ℂ) ^ 2 / (2 * z ^ 2)
  set zDeriv : ℂ := westergaardZDeriv a σ₀ z
  set zDeriv₀ : ℂ := -(σ₀ : ℂ) * (a : ℂ) ^ 2 / z ^ 3
  have hzPot₀_eq : zPot₀ = (σ₀ : ℂ) + ((σ₀ * a ^ 2 / 2 : ℝ) : ℂ) * ((1 : ℂ) / z ^ 2) := by
    simp only [zPot₀]; push_cast; ring
  have hzDeriv₀_eq : zDeriv₀ = ((-σ₀ * a ^ 2 : ℝ) : ℂ) * ((1 : ℂ) / z ^ 3) := by
    simp only [zDeriv₀]; push_cast; ring
  have hzPot₀_re : zPot₀.re = σ₀ + (σ₀ * a ^ 2 / (2 * R ^ 2)) * Real.cos (2 * θ) := by
    rw [hzPot₀_eq, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, hinv2_re]; ring
  have hzDeriv₀_re : zDeriv₀.re = -(σ₀ * a ^ 2 / R ^ 3) * Real.cos (3 * θ) := by
    rw [hzDeriv₀_eq, Complex.re_ofReal_mul, hinv3_re]; ring
  have hzDeriv₀_im : zDeriv₀.im = (σ₀ * a ^ 2 / R ^ 3) * Real.sin (3 * θ) := by
    rw [hzDeriv₀_eq, Complex.im_ofReal_mul, hinv3_im]; ring
  let σApprox : Matrix (Fin 2) (Fin 2) ℝ :=
    !![zPot₀.re - z.im * zDeriv₀.im, -z.im * zDeriv₀.re;
       -z.im * zDeriv₀.re, zPot₀.re + z.im * zDeriv₀.im]
  have hmul_approx :
      (σApprox *ᵥ n) i = (σ₀ • n) i +
        if i = 0 then (westergaardFirstOrderTraction σ₀ R a θ).1
        else (westergaardFirstOrderTraction σ₀ R a θ).2 := by
    fin_cases i <;>
      simp [σApprox, n, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        westergaardFirstOrderTraction_def, hzPot₀_re, hzDeriv₀_re, hzDeriv₀_im, hz_im] <;>
      field_simp [hR.ne'] <;>
      ring
  have hnorm_Pot : ‖zPot - zPot₀‖ ≤ 4 * |σ₀| * a ^ 4 / R ^ 4 :=
    (norm_westergaardZ_sub_approx_le σ₀ hz0 hza).trans_eq (by rw [hzn])
  have hnorm_Deriv : ‖zDeriv - zDeriv₀‖ ≤ 8 * |σ₀| * a ^ 4 / R ^ 5 :=
    (norm_westergaardZDeriv_sub_approx_le σ₀ hz0 hza).trans_eq (by rw [hzn])
  have hzim_le : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans_eq hzn
  have hdiag (s t : ℝ) (hs : |s| ≤ 4 * |σ₀| * a ^ 4 / R ^ 4)
      (ht : |t| ≤ 8 * |σ₀| * a ^ 4 / R ^ 5) :
      |s + z.im * t| ≤ 12 * |σ₀| * a ^ 4 / R ^ 4 := by
    have hzt : |z.im * t| ≤ 8 * |σ₀| * a ^ 4 / R ^ 4 := by
      rw [abs_mul]
      calc |z.im| * |t| ≤ R * (8 * |σ₀| * a ^ 4 / R ^ 5) :=
            mul_le_mul hzim_le ht (abs_nonneg _) hR.le
        _ = 8 * |σ₀| * a ^ 4 / R ^ 4 := by field_simp [hR.ne']
    calc |s + z.im * t| ≤ |s| + |z.im * t| := abs_add_le _ _
      _ ≤ 4 * |σ₀| * a ^ 4 / R ^ 4 + 8 * |σ₀| * a ^ 4 / R ^ 4 := add_le_add hs hzt
      _ = 12 * |σ₀| * a ^ 4 / R ^ 4 := by ring
  have hoff : |-z.im * zDeriv.re - (-z.im * zDeriv₀.re)| ≤ 12 * |σ₀| * a ^ 4 / R ^ 4 := by
    rw [show -z.im * zDeriv.re - (-z.im * zDeriv₀.re) = -(z.im * (zDeriv - zDeriv₀).re) by
        simp only [Complex.sub_re]; ring,
      abs_neg, abs_mul]
    have h8 : |z.im| * |(zDeriv - zDeriv₀).re| ≤ 8 * |σ₀| * a ^ 4 / R ^ 4 :=
      (mul_le_mul hzim_le ((Complex.abs_re_le_norm _).trans hnorm_Deriv)
        (abs_nonneg _) hR.le).trans_eq (by field_simp [hR.ne'])
    have h12 : 8 * |σ₀| * a ^ 4 / R ^ 4 ≤ 12 * |σ₀| * a ^ 4 / R ^ 4 := by
      rw [show 8 * |σ₀| * a ^ 4 / R ^ 4 = 8 * (|σ₀| * a ^ 4 / R ^ 4) by ring,
        show 12 * |σ₀| * a ^ 4 / R ^ 4 = 12 * (|σ₀| * a ^ 4 / R ^ 4) by ring]
      linarith [show (0 : ℝ) ≤ |σ₀| * a ^ 4 / R ^ 4 by positivity]
    exact h8.trans h12
  have hentry : ∀ r c : Fin 2,
      |westergaardStress a σ₀ z r c - σApprox r c| ≤ 12 * |σ₀| * a ^ 4 / R ^ 4 := by
    intro r c
    fin_cases r <;> fin_cases c
    · change |westergaardStress a σ₀ z 0 0 - (zPot₀.re - z.im * zDeriv₀.im)| ≤ _
      rw [westergaardStress_apply_zero_zero,
        show zPot.re - z.im * zDeriv.im - (zPot₀.re - z.im * zDeriv₀.im) =
            (zPot - zPot₀).re + z.im * (-(zDeriv - zDeriv₀).im) by
          simp only [Complex.sub_re, Complex.sub_im]; ring]
      exact hdiag _ _ ((Complex.abs_re_le_norm _).trans hnorm_Pot)
        (by rw [abs_neg]; exact (Complex.abs_im_le_norm _).trans hnorm_Deriv)
    · change |westergaardStress a σ₀ z 0 1 - (-z.im * zDeriv₀.re)| ≤ _
      rw [westergaardStress_apply_zero_one]; exact hoff
    · change |westergaardStress a σ₀ z 1 0 - (-z.im * zDeriv₀.re)| ≤ _
      rw [westergaardStress_apply_one_zero]; exact hoff
    · change |westergaardStress a σ₀ z 1 1 - (zPot₀.re + z.im * zDeriv₀.im)| ≤ _
      rw [westergaardStress_apply_one_one,
        show zPot.re + z.im * zDeriv.im - (zPot₀.re + z.im * zDeriv₀.im) =
            (zPot - zPot₀).re + z.im * (zDeriv - zDeriv₀).im by
          simp only [Complex.sub_re, Complex.sub_im]; ring]
      exact hdiag _ _ ((Complex.abs_re_le_norm _).trans hnorm_Pot)
        ((Complex.abs_im_le_norm _).trans hnorm_Deriv)
  rw [← hmul_approx]
  have hdiff : (westergaardStress a σ₀ z *ᵥ n) i - (σApprox *ᵥ n) i =
      (westergaardStress a σ₀ z i 0 - σApprox i 0) * Real.cos θ +
        (westergaardStress a σ₀ z i 1 - σApprox i 1) * Real.sin θ := by
    simp only [n, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  rw [hdiff]
  calc |(westergaardStress a σ₀ z i 0 - σApprox i 0) * Real.cos θ +
          (westergaardStress a σ₀ z i 1 - σApprox i 1) * Real.sin θ|
      ≤ |(westergaardStress a σ₀ z i 0 - σApprox i 0) * Real.cos θ| +
          |(westergaardStress a σ₀ z i 1 - σApprox i 1) * Real.sin θ| := abs_add_le _ _
    _ = |westergaardStress a σ₀ z i 0 - σApprox i 0| * |Real.cos θ| +
          |westergaardStress a σ₀ z i 1 - σApprox i 1| * |Real.sin θ| := by rw [abs_mul, abs_mul]
    _ ≤ (12 * |σ₀| * a ^ 4 / R ^ 4) * 1 + (12 * |σ₀| * a ^ 4 / R ^ 4) * 1 :=
        add_le_add
          (mul_le_mul (hentry i 0) (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity))
          (mul_le_mul (hentry i 1) (Real.abs_sin_le_one θ) (abs_nonneg _) (by positivity))
    _ = 24 * |σ₀| * a ^ 4 / R ^ 4 := by ring

end CircleAsymptotics

end Papers.arxiv_2101_12520
