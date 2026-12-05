module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in
   $\mathbb R^4_2$", arXiv:2108.00585v1, https://arxiv.org/abs/2108.00585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import Papers.arxiv_2108_00585.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Double Numbers, Generalized Gauss Map, and Canonical Coordinates

## Main declarations

- `Double`, `jDouble`, `qNull`, `qBarNull`, `r42DoubleInner`, `r42DoubleQuad`,
  `r42DoubleHermitianNorm`: algebra of double (split-complex) numbers `𝔻 = SplitComplex ℝ` and
  the `𝔻`-bilinear neutral inner product on `ℝ⁴₂ ⊗ 𝔻`.
- `holomPsi`, `gaussPhi`, `gaussPhiDeriv`, `gaussPhiNormalDeriv`, `r42DoubleQuad_gaussPhi`,
  `r42DoubleQuad_gaussPhiDeriv_eq_normalProj`: generalized Gauss map `Φ = x_u + j x_v` and
  identities `(2.7)`–`(2.8)`.
- `MinimalSurfaceType`, `IsGeneralTypeAt`, `IsFirstTypeAt`, `IsSecondTypeAt`, `IsThirdTypeAt`,
  `HasTypeAt`, `hasTypeAt_const_of_isPreconnected`: Types I–III classification (Definitions
  3.1–3.2).
- `IsCanonicalIsothermalAt`, `IsCanonicalIsotropicOn`,
  `isCanonicalIsothermal_iff_isCanonicalIsotropic`, `exists_canonicalIsothermal_local`,
  `noCrossParam_typeIII`, `r42Affine`, `isMinimalSurfaceOn_r42Affine`,
  `canonical_type_benchmarks`: canonical coordinates (Definitions 3.3–3.4, Proposition 3.1),
  local existence, `O(2,2)` affine invariance, and concrete Type I–III witnesses.

## Source correspondence

Formalizes §2 (double numbers and generalized Gauss map) and §3 of Krasimir Kanchev, Ognian
Kassabov, and Velichka Milousheva, *Explicit Solving of the System of Natural PDEs of Minimal
Lorentz Surfaces in $\mathbb R^4_2$*, `arXiv:2108.00585v1`
(`main.tex`, lines 240–404): equations `(2.6)`–`(2.8)` and
`(3.1)`–`(3.3)`, Definitions 3.1–3.4, Proposition 3.1, local canonical coordinate existence, and
`O(2,2)` invariance.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ContDiff Topology Interval
open Filter Set

namespace Papers.arxiv_2108_00585

private lemma prod_nhds_fst {p : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ u in 𝓝 p.1, (u, p.2) ∈ U :=
  (continuous_id.prodMk continuous_const).continuousAt.eventually_mem hU

private lemma prod_nhds_snd {p : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ v in 𝓝 p.2, (p.1, v) ∈ U :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually_mem hU

/-! ### 1. Double Numbers `(2.6)` and Generalized Gauss Map `(2.7)`–`(2.8)` -/

section DoubleNumbers

/-- Algebra of double (split-complex) numbers `𝔻 = ℝ[j]/(j² - 1)` realized via `SplitComplex ℝ`. -/
abbrev Double : Type := SplitComplex ℝ

/-- Hyperbolic unit `j` satisfying `j² = 1` in `𝔻`. -/
abbrev jDouble : Double := QuadraticAlgebra.omega
/-- Split-complex conjugation `u + j v ↦ u - j v` on `𝔻`. -/
abbrev conjDouble (z : Double) : Double := star z
/-- First null basis idempotent `q = (1 - j) / 2` in `𝔻`. -/
noncomputable abbrev qNull : Double := SplitComplex.eMinus
/-- Second null basis idempotent `q̄ = (1 + j) / 2` in `𝔻`. -/
noncomputable abbrev qBarNull : Double := SplitComplex.ePlus
/-- Coordinate along `q̄` in the null basis of `𝔻`: `z.re + z.im`. -/
def qBarCoeff (z : Double) : ℝ := z.re + z.im
/-- Coordinate along `q` in the null basis of `𝔻`: `z.re - z.im`. -/
def qCoeff (z : Double) : ℝ := z.re - z.im
/-- Split-complex squared modulus `|z|² = z z̄ = z.re² - z.im²`. -/
def doubleNormSq (z : Double) : ℝ := z.re ^ 2 - z.im ^ 2

theorem qBarCoeff_def (z : Double) : qBarCoeff z = z.re + z.im := rfl
theorem qCoeff_def (z : Double) : qCoeff z = z.re - z.im := rfl
theorem doubleNormSq_def (z : Double) : doubleNormSq z = z.re ^ 2 - z.im ^ 2 := rfl

theorem jDouble_sq : jDouble ^ 2 = 1 := SplitComplex.omega_sq
theorem qNull_sq : qNull ^ 2 = qNull := by
  rw [sq]; exact SplitComplex.isIdempotentElem_eMinus.eq
theorem qBarNull_sq : qBarNull ^ 2 = qBarNull := by
  rw [sq]; exact SplitComplex.isIdempotentElem_ePlus.eq
theorem qNull_mul_qBarNull : qNull * qBarNull = 0 := SplitComplex.eMinus_mul_ePlus
theorem qBarNull_mul_qNull : qBarNull * qNull = 0 := SplitComplex.ePlus_mul_eMinus
theorem qBarNull_add_qNull : qBarNull + qNull = 1 := by
  rw [add_comm]; exact SplitComplex.eMinus_add_ePlus
theorem qBarNull_sub_qNull : qBarNull - qNull = jDouble := by
  ext <;> simp [qBarNull, qNull, jDouble, invOf_eq_inv]; norm_num

theorem double_eq_nullBasis (z : Double) :
    z = qBarCoeff z • qBarNull + qCoeff z • qNull := by
  rw [add_comm]; exact SplitComplex.eq_smul_eMinus_add_smul_ePlus z

theorem isUnit_double_iff (z : Double) : IsUnit z ↔ qBarCoeff z ≠ 0 ∧ qCoeff z ≠ 0 := by
  rw [SplitComplex.isUnit_iff_sub_and_add_isUnit, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  exact and_comm

/-- Bilinear `𝔻`-valued form `⟨a, b⟩` on `ℝ⁴₂ ⊗ 𝔻 = (Fin 4 → Double)`. -/
noncomputable def r42DoubleInner (a b : Fin 4 → Double) : Double :=
  ∑ i : Fin 4, algebraMap ℝ Double (r42Sign i) * (a i * b i)

/-- `𝔻`-valued quadratic square `⟨a, a⟩` on `ℝ⁴₂ ⊗ 𝔻`. -/
noncomputable def r42DoubleQuad (a : Fin 4 → Double) : Double := r42DoubleInner a a
/-- Componentwise split-complex conjugation on `Fin 4 → Double`. -/
def conjDoubleVec (a : Fin 4 → Double) : Fin 4 → Double := fun i ↦ conjDouble (a i)
/-- Real Hermitian norm squared `‖a‖² = Re ⟨a, ā⟩` on `ℝ⁴₂ ⊗ 𝔻`. -/
noncomputable def r42DoubleHermitianNorm (a : Fin 4 → Double) : ℝ :=
  (r42DoubleInner a (conjDoubleVec a)).re
/-- Split-complex vector `u + j v` formed from two vectors `u, v : Fin 4 → ℝ`. -/
def jVec (u v : Fin 4 → ℝ) : Fin 4 → Double := fun i ↦ ⟨u i, v i⟩
/-- Split-complex vector `v₁ q̄ + v₂ q` formed from two vectors `v₁, v₂ : Fin 4 → ℝ`. -/
noncomputable def nullVec (v₁ v₂ : Fin 4 → ℝ) : Fin 4 → Double :=
  fun i ↦ v₁ i • qBarNull + v₂ i • qNull

theorem r42DoubleInner_def (a b : Fin 4 → Double) :
    r42DoubleInner a b = ∑ i : Fin 4, algebraMap ℝ Double (r42Sign i) * (a i * b i) := rfl
theorem r42DoubleQuad_def (a : Fin 4 → Double) : r42DoubleQuad a = r42DoubleInner a a := rfl
theorem conjDoubleVec_def (a : Fin 4 → Double) :
    conjDoubleVec a = fun i ↦ conjDouble (a i) := rfl
theorem r42DoubleHermitianNorm_def (a : Fin 4 → Double) :
    r42DoubleHermitianNorm a = (r42DoubleInner a (conjDoubleVec a)).re := rfl
theorem jVec_def (u v : Fin 4 → ℝ) : jVec u v = fun i ↦ ⟨u i, v i⟩ := rfl
theorem nullVec_def (v₁ v₂ : Fin 4 → ℝ) :
    nullVec v₁ v₂ = fun i ↦ v₁ i • qBarNull + v₂ i • qNull := rfl

theorem r42DoubleQuad_jVec (u v : Fin 4 → ℝ) :
    r42DoubleQuad (jVec u v) = ⟨r42Quad u + r42Quad v, 2 * r42Inner u v⟩ := by
  ext <;> simp only [r42DoubleQuad, r42DoubleInner, jVec, r42Quad_def, r42Inner_def,
    PseudoEuclidean.signedInner_apply, Fin.sum_univ_four, Algebra.algebraMap_eq_smul_one,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring

theorem r42DoubleInner_jVec_conj (u v : Fin 4 → ℝ) :
    r42DoubleInner (jVec u v) (conjDoubleVec (jVec u v)) =
      algebraMap ℝ Double (r42Quad u - r42Quad v) := by
  ext <;> simp only [r42DoubleInner, jVec, conjDoubleVec, conjDouble, SplitComplex.star_mk,
    r42Quad_def, r42Inner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_four,
    Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_smul,
    QuadraticAlgebra.im_smul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring

theorem r42DoubleQuad_nullVec (v₁ v₂ : Fin 4 → ℝ) :
    r42DoubleQuad (nullVec v₁ v₂) = r42Quad v₁ • qBarNull + r42Quad v₂ • qNull := by
  ext <;> simp only [r42DoubleQuad, r42DoubleInner, nullVec, r42Quad_def, r42Inner_def,
    PseudoEuclidean.signedInner_apply, Fin.sum_univ_four, Algebra.algebraMap_eq_smul_one,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, SplitComplex.re_ePlus,
    SplitComplex.im_ePlus, SplitComplex.re_eMinus, SplitComplex.im_eMinus, invOf_eq_inv] <;> ring

theorem r42DoubleInner_nullVec_conj (v₁ v₂ : Fin 4 → ℝ) :
    r42DoubleInner (nullVec v₁ v₂) (conjDoubleVec (nullVec v₁ v₂)) =
      algebraMap ℝ Double (r42Inner v₁ v₂) := by
  ext <;> simp only [r42DoubleInner, nullVec, conjDoubleVec, conjDouble, r42Inner_def,
    PseudoEuclidean.signedInner_apply, Fin.sum_univ_four, Algebra.algebraMap_eq_smul_one,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, SplitComplex.re_ePlus,
    SplitComplex.im_ePlus, SplitComplex.re_eMinus, SplitComplex.im_eMinus,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, invOf_eq_inv] <;> ring

end DoubleNumbers

section GaussMap

/-- Holomorphic vector function `Ψ = x + j y` associated with a conjugate harmonic pair `(x, y)`. -/
def holomPsi (x y : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Fin 4 → Double := jVec (x p) (y p)

/-- Generalized Gauss map `Φ = x_u + j x_v` in `ℝ⁴₂ ⊗ 𝔻`. -/
noncomputable def gaussPhi (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Fin 4 → Double :=
  jVec (partialU x p) (partialV x p)

/-- Derivative `Φ' = x_{uu} + j x_{uv}` of the generalized Gauss map. -/
noncomputable def gaussPhiDeriv (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Fin 4 → Double :=
  jVec (partialUU x p) (partialUV x p)

/-- Normal projection `Φ'⊥ = σ(x_u, x_u) + j σ(x_u, x_v)` of `Φ'`. -/
noncomputable def gaussPhiNormalDeriv (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Fin 4 → Double :=
  jVec (secondFF x p (1, 0) (1, 0)) (secondFF x p (1, 0) (0, 1))

theorem gaussPhi_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    gaussPhi x p = jVec (partialU x p) (partialV x p) := rfl
theorem gaussPhiDeriv_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    gaussPhiDeriv x p = jVec (partialUU x p) (partialUV x p) := rfl

/-- Equation `(2.7)`: `Φ² = (E + G) + 2 j F`. -/
theorem r42DoubleQuad_gaussPhi (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    r42DoubleQuad (gaussPhi x p) = ⟨coeffE x p + coeffG x p, 2 * coeffF x p⟩ := by
  rw [gaussPhi, r42DoubleQuad_jVec]; simp only [r42Quad_def, coeffE_def, coeffG_def, coeffF_def]

theorem r42DoubleHermitianNorm_gaussPhi (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    r42DoubleHermitianNorm (gaussPhi x p) = coeffE x p - coeffG x p := by
  rw [r42DoubleHermitianNorm, gaussPhi, r42DoubleInner_jVec_conj, Algebra.algebraMap_eq_smul_one,
    QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one, smul_eq_mul, mul_one]; rfl

theorem isIsothermalAt_iff_gaussPhi (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    IsIsothermalAt x p ↔
      r42DoubleQuad (gaussPhi x p) = 0 ∧ r42DoubleHermitianNorm (gaussPhi x p) ≠ 0 := by
  rw [isIsothermalAt_def, r42DoubleQuad_gaussPhi, r42DoubleHermitianNorm_gaussPhi,
    QuadraticAlgebra.ext_iff]
  simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
  constructor
  · rintro ⟨hEG, hF, hE⟩
    refine ⟨⟨hEG, by rw [hF, mul_zero]⟩, ?_⟩
    rw [show coeffG x p = -coeffE x p by linarith]; intro h0; apply hE; linarith
  · rintro ⟨⟨hEG, h2F⟩, hnorm⟩
    exact ⟨hEG, by linarith, fun hE ↦ hnorm (by linarith)⟩

theorem r42DoubleHermitianNorm_gaussPhi_of_isIsothermalAt {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (h : IsIsothermalAt x p) : r42DoubleHermitianNorm (gaussPhi x p) = 2 * coeffE x p := by
  rw [r42DoubleHermitianNorm_gaussPhi]; linarith [h.1]

/-- Tangential projection is orthogonal to normal projection in `ℝ⁴₂`. -/
theorem r42Inner_tangentProj_normalProj {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hdet : coeffE x p * coeffG x p - coeffF x p ^ 2 ≠ 0) (v w : Fin 4 → ℝ) :
    r42Inner (tangentProj x p v) (normalProj x p w) = 0 := by
  rw [tangentProj_def, r42Inner_add_left, r42Inner_smul_left, r42Inner_smul_left,
    r42Inner_partialU_normalProj hdet w, r42Inner_partialV_normalProj hdet w]; ring

/-- Normal projection identity `(2.8)`: `(Φ')² = (Φ'⊥)²` for isothermal surfaces. -/
theorem r42DoubleQuad_gaussPhiDeriv_eq_normalProj {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D) (hiso : ∀ q ∈ D, IsIsothermalAt x q)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    r42DoubleQuad (gaussPhiDeriv x p) = r42DoubleQuad (gaussPhiNormalDeriv x p) := by
  have hd := isIsothermalAt_derivs hD hx hiso hp
  have hdet := isLorentzianAt_det_ne_zero (isLorentzianAt_of_isIsothermalAt (hiso p hp))
  have ht_zero : r42Quad (tangentProj x p (partialUU x p)) +
      r42Quad (tangentProj x p (partialUV x p)) = 0 ∧
      r42Inner (tangentProj x p (partialUU x p)) (tangentProj x p (partialUV x p)) = 0 := by
    rw [tangentProj_eq_of_isIsothermalAt (hiso p hp) (partialUU x p),
      tangentProj_eq_of_isIsothermalAt (hiso p hp) (partialUV x p),
      show r42Inner (partialUV x p) (partialU x p) = -r42Inner (partialUU x p) (partialV x p)
        by linarith [hd.2.1],
      show r42Inner (partialUV x p) (partialV x p) = -r42Inner (partialUU x p) (partialU x p)
        by linarith [hd.1] ]
    simp only [r42Quad_def, r42Inner_sub_left, r42Inner_sub_right, r42Inner_smul_left,
      r42Inner_smul_right, r42Inner_comm (partialV x p) (partialU x p), ← coeffE_def, ← coeffF_def,
      ← coeffG_def, show coeffG x p = -coeffE x p by linarith [(hiso p hp).1], (hiso p hp).2.1]
    constructor <;> ring
  rw [gaussPhiDeriv, gaussPhiNormalDeriv, r42DoubleQuad_jVec, r42DoubleQuad_jVec,
    secondFF_uu, secondFF_uv]
  conv_lhs =>
    rw [show partialUU x p = tangentProj x p (partialUU x p) + normalProj x p (partialUU x p) by
        rw [normalProj_def]; module,
      show partialUV x p = tangentProj x p (partialUV x p) + normalProj x p (partialUV x p) by
        rw [normalProj_def]; module]
  simp only [r42Quad_def, r42Inner_add_left, r42Inner_add_right,
    r42Inner_comm (normalProj _ _ _) (tangentProj _ _ _),
    r42Inner_tangentProj_normalProj hdet (partialUU x p) (partialUU x p),
    r42Inner_tangentProj_normalProj hdet (partialUV x p) (partialUV x p),
    r42Inner_tangentProj_normalProj hdet (partialUU x p) (partialUV x p),
    r42Inner_tangentProj_normalProj hdet (partialUV x p) (partialUU x p)]
  simp only [r42Quad_def] at ht_zero
  ext <;> linarith [ht_zero.1, ht_zero.2]

end GaussMap

/-! ### 2. Equations `(3.1)`–`(3.2)`, Types I–III, Canonical Coordinates, and `O(2,2)` Invariance -/

section CanonicalCoords

private lemma qBarCoeff_null (a b : ℝ) : qBarCoeff (a • qBarNull + b • qNull) = a := by
  simp [qBarCoeff, qBarNull, qNull, invOf_eq_inv]; ring

private lemma qCoeff_null (a b : ℝ) : qCoeff (a • qBarNull + b • qNull) = b := by
  simp [qCoeff, qBarNull, qNull, invOf_eq_inv]; ring

private lemma doubleNormSq_eq_mul (z : Double) : doubleNormSq z = qBarCoeff z * qCoeff z := by
  simp [doubleNormSq, qBarCoeff, qCoeff]; ring

private lemma qBarCoeff_r42DoubleQuad_jVec (a b : Fin 4 → ℝ) :
    qBarCoeff (r42DoubleQuad (jVec a b)) = r42Quad (a + b) := by
  rw [r42DoubleQuad_jVec, qBarCoeff]
  simp only [r42Quad_def, r42Inner_add_left, r42Inner_add_right, r42Inner_comm b a]; ring

private lemma qCoeff_r42DoubleQuad_jVec (a b : Fin 4 → ℝ) :
    qCoeff (r42DoubleQuad (jVec a b)) = r42Quad (a - b) := by
  rw [r42DoubleQuad_jVec, qCoeff]
  simp only [r42Quad_def, r42Inner_sub_left, r42Inner_sub_right, r42Inner_comm b a]; ring

/-- Splitting formula `(3.1)` for `Ψ = x + j y`. -/
theorem holomPsi_isoSplitting (α₁ α₂ : ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    holomPsi (isoSplitting α₁ α₂) (conjIsoSplitting α₁ α₂) p =
      nullVec (α₁ (p.1 + p.2)) (α₂ (p.1 - p.2)) := by
  funext i; ext <;> simp [holomPsi, jVec, nullVec, isoSplitting_def, conjIsoSplitting_def,
    qBarNull, qNull, invOf_eq_inv] <;> ring

/-- Splitting formula `(3.1)` for the generalized Gauss map `Φ = α₁' q̄ + α₂' q`. -/
theorem gaussPhi_isoSplitting {α₁ α₂ : ℝ → Fin 4 → ℝ} {u v : ℝ}
    (h₁ : DifferentiableAt ℝ α₁ (u + v)) (h₂ : DifferentiableAt ℝ α₂ (u - v)) :
    gaussPhi (isoSplitting α₁ α₂) (u, v) = nullVec (deriv α₁ (u + v)) (deriv α₂ (u - v)) := by
  funext i; ext <;> simp [gaussPhi, jVec, nullVec, partialU_isoSplitting h₁ h₂,
    partialV_isoSplitting h₁ h₂, qBarNull, qNull, invOf_eq_inv] <;> ring

/-- Hermitian norm `(3.1)`: `‖Φ‖² = ⟨α₁', α₂'⟩`. -/
theorem r42DoubleHermitianNorm_gaussPhi_isoSplitting {α₁ α₂ : ℝ → Fin 4 → ℝ} {u v : ℝ}
    (h₁ : DifferentiableAt ℝ α₁ (u + v)) (h₂ : DifferentiableAt ℝ α₂ (u - v)) :
    r42DoubleHermitianNorm (gaussPhi (isoSplitting α₁ α₂) (u, v)) =
      r42Inner (deriv α₁ (u + v)) (deriv α₂ (u - v)) := by
  rw [gaussPhi_isoSplitting h₁ h₂, r42DoubleHermitianNorm, r42DoubleInner_nullVec_conj,
    Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one,
    smul_eq_mul, mul_one]

/-- Splitting formula `(3.2)` for `Φ' = α₁'' q̄ + α₂'' q`. -/
theorem gaussPhiDeriv_isoSplitting {α₁ α₂ : ℝ → Fin 4 → ℝ} {u v : ℝ}
    (h₁ : ContDiffAt ℝ 2 α₁ (u + v)) (h₂ : ContDiffAt ℝ 2 α₂ (u - v)) :
    gaussPhiDeriv (isoSplitting α₁ α₂) (u, v) =
      nullVec (deriv (deriv α₁) (u + v)) (deriv (deriv α₂) (u - v)) := by
  funext i; ext <;> simp [gaussPhiDeriv, jVec, nullVec, partialUU_isoSplitting h₁ h₂,
    partialUV_isoSplitting h₁ h₂, qBarNull, qNull, invOf_eq_inv] <;> ring

/-- Quadratic splitting formula `(3.2)`: `(Φ')² = (α₁'')² q̄ + (α₂'')² q`. -/
theorem r42DoubleQuad_gaussPhiDeriv_isoSplitting {α₁ α₂ : ℝ → Fin 4 → ℝ} {u v : ℝ}
    (h₁ : ContDiffAt ℝ 2 α₁ (u + v)) (h₂ : ContDiffAt ℝ 2 α₂ (u - v)) :
    r42DoubleQuad (gaussPhiDeriv (isoSplitting α₁ α₂) (u, v)) =
      r42Quad (deriv (deriv α₁) (u + v)) • qBarNull +
        r42Quad (deriv (deriv α₂) (u - v)) • qNull := by
  rw [gaussPhiDeriv_isoSplitting h₁ h₂, r42DoubleQuad_nullVec]

/-- Double norm identity `(3.2)`: `|(Φ')²|² = (α₁'')² (α₂'')²`. -/
theorem doubleNormSq_gaussPhiDeriv_isoSplitting {α₁ α₂ : ℝ → Fin 4 → ℝ} {u v : ℝ}
    (h₁ : ContDiffAt ℝ 2 α₁ (u + v)) (h₂ : ContDiffAt ℝ 2 α₂ (u - v)) :
    doubleNormSq (r42DoubleQuad (gaussPhiDeriv (isoSplitting α₁ α₂) (u, v))) =
      r42Quad (deriv (deriv α₁) (u + v)) * r42Quad (deriv (deriv α₂) (u - v)) := by
  rw [r42DoubleQuad_gaussPhiDeriv_isoSplitting h₁ h₂, doubleNormSq_eq_mul,
    qBarCoeff_null, qCoeff_null]

/-- Three general types of minimal Lorentz surfaces in `ℝ⁴₂`. -/
inductive MinimalSurfaceType : Type | first | second | third deriving DecidableEq

/-- Pointwise general type condition: `(Φ')²` is invertible in `𝔻`. -/
def IsGeneralTypeAt (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Prop :=
  IsUnit (r42DoubleQuad (gaussPhiDeriv x p))

/-- Pointwise first type condition: both null components of `(Φ')²` are positive. -/
def IsFirstTypeAt (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Prop :=
  0 < qBarCoeff (r42DoubleQuad (gaussPhiDeriv x p)) ∧
    0 < qCoeff (r42DoubleQuad (gaussPhiDeriv x p))

/-- Pointwise second type condition: both null components of `(Φ')²` are negative. -/
def IsSecondTypeAt (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Prop :=
  qBarCoeff (r42DoubleQuad (gaussPhiDeriv x p)) < 0 ∧
    qCoeff (r42DoubleQuad (gaussPhiDeriv x p)) < 0

/-- Pointwise third type condition: the two null components of `(Φ')²` have opposite signs. -/
def IsThirdTypeAt (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Prop :=
  doubleNormSq (r42DoubleQuad (gaussPhiDeriv x p)) < 0

/-- Predicate asserting that the surface `x` has general type `t` at `p`. -/
def HasTypeAt (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : MinimalSurfaceType → Prop
  | .first => IsFirstTypeAt x p
  | .second => IsSecondTypeAt x p
  | .third => IsThirdTypeAt x p

theorem isGeneralTypeAt_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    IsGeneralTypeAt x p ↔ IsUnit (r42DoubleQuad (gaussPhiDeriv x p)) := Iff.rfl
theorem isFirstTypeAt_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    IsFirstTypeAt x p ↔ 0 < qBarCoeff (r42DoubleQuad (gaussPhiDeriv x p)) ∧
      0 < qCoeff (r42DoubleQuad (gaussPhiDeriv x p)) := Iff.rfl
theorem isSecondTypeAt_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    IsSecondTypeAt x p ↔ qBarCoeff (r42DoubleQuad (gaussPhiDeriv x p)) < 0 ∧
      qCoeff (r42DoubleQuad (gaussPhiDeriv x p)) < 0 := Iff.rfl
theorem isThirdTypeAt_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    IsThirdTypeAt x p ↔ doubleNormSq (r42DoubleQuad (gaussPhiDeriv x p)) < 0 := Iff.rfl

theorem isGeneralTypeAt_iff_trichotomy (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    IsGeneralTypeAt x p ↔ IsFirstTypeAt x p ∨ IsSecondTypeAt x p ∨ IsThirdTypeAt x p := by
  rw [isGeneralTypeAt_def, isUnit_double_iff, isFirstTypeAt_def, isSecondTypeAt_def,
    isThirdTypeAt_def, doubleNormSq_eq_mul]
  rcases lt_trichotomy (qBarCoeff (r42DoubleQuad (gaussPhiDeriv x p))) 0 with h1n | h1z | h1p <;>
    rcases lt_trichotomy (qCoeff (r42DoubleQuad (gaussPhiDeriv x p))) 0 with h2n | h2z | h2p
  · exact ⟨fun _ ↦ Or.inr (Or.inl ⟨h1n, h2n⟩), fun _ ↦ ⟨h1n.ne, h2n.ne⟩⟩
  · simp [h2z]
  · exact ⟨fun _ ↦ Or.inr (Or.inr (mul_neg_of_neg_of_pos h1n h2p)), fun _ ↦ ⟨h1n.ne, h2p.ne'⟩⟩
  · simp [h1z]
  · simp [h1z]
  · simp [h1z]
  · exact ⟨fun _ ↦ Or.inr (Or.inr (mul_neg_of_pos_of_neg h1p h2n)), fun _ ↦ ⟨h1p.ne', h2n.ne⟩⟩
  · simp [h2z]
  · exact ⟨fun _ ↦ Or.inl ⟨h1p, h2p⟩, fun _ ↦ ⟨h1p.ne', h2p.ne'⟩⟩

theorem hasTypeAt_disjoint {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ} {t₁ t₂ : MinimalSurfaceType}
    (h₁ : HasTypeAt x p t₁) (h₂ : HasTypeAt x p t₂) : t₁ = t₂ := by
  cases t₁ <;> cases t₂ <;> simp only [HasTypeAt, isFirstTypeAt_def, isSecondTypeAt_def,
    isThirdTypeAt_def, doubleNormSq_eq_mul] at h₁ h₂
  · rfl
  · linarith
  · have := mul_pos h₁.1 h₁.2; linarith
  · linarith
  · rfl
  · have := mul_pos_of_neg_of_neg h₁.1 h₁.2; linarith
  · have := mul_pos h₂.1 h₂.2; linarith
  · have := mul_pos_of_neg_of_neg h₂.1 h₂.2; linarith
  · rfl

theorem isGeneralTypeAt_isoSplitting_iff {α₁ α₂ : ℝ → Fin 4 → ℝ} {u v : ℝ}
    (h₁ : ContDiffAt ℝ 2 α₁ (u + v)) (h₂ : ContDiffAt ℝ 2 α₂ (u - v)) :
    IsGeneralTypeAt (isoSplitting α₁ α₂) (u, v) ↔
      r42Quad (deriv (deriv α₁) (u + v)) ≠ 0 ∧ r42Quad (deriv (deriv α₂) (u - v)) ≠ 0 := by
  rw [isGeneralTypeAt_def, isUnit_double_iff, r42DoubleQuad_gaussPhiDeriv_isoSplitting h₁ h₂,
    qBarCoeff_null, qCoeff_null]

theorem isFirstTypeAt_isoSplitting_iff {α₁ α₂ : ℝ → Fin 4 → ℝ} {u v : ℝ}
    (h₁ : ContDiffAt ℝ 2 α₁ (u + v)) (h₂ : ContDiffAt ℝ 2 α₂ (u - v)) :
    IsFirstTypeAt (isoSplitting α₁ α₂) (u, v) ↔
      0 < r42Quad (deriv (deriv α₁) (u + v)) ∧
        0 < r42Quad (deriv (deriv α₂) (u - v)) := by
  rw [isFirstTypeAt_def, r42DoubleQuad_gaussPhiDeriv_isoSplitting h₁ h₂, qBarCoeff_null,
    qCoeff_null]

theorem isSecondTypeAt_isoSplitting_iff {α₁ α₂ : ℝ → Fin 4 → ℝ} {u v : ℝ}
    (h₁ : ContDiffAt ℝ 2 α₁ (u + v)) (h₂ : ContDiffAt ℝ 2 α₂ (u - v)) :
    IsSecondTypeAt (isoSplitting α₁ α₂) (u, v) ↔
      r42Quad (deriv (deriv α₁) (u + v)) < 0 ∧
        r42Quad (deriv (deriv α₂) (u - v)) < 0 := by
  rw [isSecondTypeAt_def, r42DoubleQuad_gaussPhiDeriv_isoSplitting h₁ h₂, qBarCoeff_null,
    qCoeff_null]

theorem isThirdTypeAt_isoSplitting_iff {α₁ α₂ : ℝ → Fin 4 → ℝ} {u v : ℝ}
    (h₁ : ContDiffAt ℝ 2 α₁ (u + v)) (h₂ : ContDiffAt ℝ 2 α₂ (u - v)) :
    IsThirdTypeAt (isoSplitting α₁ α₂) (u, v) ↔
      r42Quad (deriv (deriv α₁) (u + v)) *
        r42Quad (deriv (deriv α₂) (u - v)) < 0 := by
  rw [isThirdTypeAt_def, doubleNormSq_gaussPhiDeriv_isoSplitting h₁ h₂]

private lemma partialU_eqOn {f g : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hfg : Set.EqOn f g D) : Set.EqOn (partialU f) (partialU g) D := fun _ hp ↦
  partialU_congr hD hfg hp

private lemma partialV_eqOn {f g : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hfg : Set.EqOn f g D) : Set.EqOn (partialV f) (partialV g) D := fun _ hp ↦
  partialV_congr hD hfg hp

private lemma gaussPhiDeriv_congr {x y : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hxy : Set.EqOn x y D) {p : ℝ × ℝ} (hp : p ∈ D) :
    gaussPhiDeriv x p = gaussPhiDeriv y p := by
  simp only [gaussPhiDeriv, partialUU_def, partialUV_def,
    partialU_congr hD (partialU_eqOn hD hxy) hp,
    partialU_congr hD (partialV_eqOn hD hxy) hp]

private lemma isIsothermalAt_congr {x y : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hxy : Set.EqOn x y D) {p : ℝ × ℝ} (hp : p ∈ D) :
    IsIsothermalAt x p ↔ IsIsothermalAt y p := by
  simp only [isIsothermalAt_def, coeffE_def, coeffF_def, coeffG_def,
    partialU_congr hD hxy hp, partialV_congr hD hxy hp]

private lemma continuousOn_r42Quad_comp {f : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hf : ContinuousOn f D) : ContinuousOn (fun p ↦ r42Quad (f p)) D := by
  have hc : ∀ i : Fin 4, ContinuousOn (fun p ↦ f p i) D :=
    fun i ↦ (continuous_apply i).comp_continuousOn hf
  rw [show (fun p ↦ r42Quad (f p)) = fun p ↦ -(f p 0 ^ 2) + f p 1 ^ 2 - f p 2 ^ 2 + f p 3 ^ 2
    by ext p; simp]
  exact (((((hc 0).pow 2).neg.add ((hc 1).pow 2)).sub ((hc 2).pow 2)).add ((hc 3).pow 2))

private lemma sign_const_of_isPreconnected {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hDc : IsPreconnected D) (hf : ContinuousOn f D) (hne : ∀ p ∈ D, f p ≠ 0)
    {p₀ p : ℝ × ℝ} (hp₀ : p₀ ∈ D) (hp : p ∈ D) :
    (0 < f p₀ ↔ 0 < f p) ∧ (f p₀ < 0 ↔ f p < 0) := by
  have hno : ∀ a ∈ D, ∀ b ∈ D, ¬ (f a < 0 ∧ 0 < f b) := fun a ha b hb ⟨han, hbp⟩ ↦ by
    have h0 : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨han.le, hbp.le⟩
    obtain ⟨q, hqD, hq⟩ := (hDc.image f hf).ordConnected.uIcc_subset
      (Set.mem_image_of_mem f ha) (Set.mem_image_of_mem f hb) (Set.Icc_subset_uIcc h0)
    exact hne q hqD hq
  rcases ne_iff_lt_or_gt.mp (hne p₀ hp₀) with h0n | h0p <;>
    rcases ne_iff_lt_or_gt.mp (hne p hp) with hpn | hpp
  · exact ⟨⟨fun h ↦ absurd h h0n.not_gt, fun h ↦ absurd h hpn.not_gt⟩,
      ⟨fun _ ↦ hpn, fun _ ↦ h0n⟩⟩
  · exact absurd ⟨h0n, hpp⟩ (hno p₀ hp₀ p hp)
  · exact absurd ⟨hpn, h0p⟩ (hno p hp p₀ hp₀)
  · exact ⟨⟨fun _ ↦ hpp, fun _ ↦ h0p⟩,
      ⟨fun h ↦ absurd h (not_lt_of_gt h0p), fun h ↦ absurd h (not_lt_of_gt hpp)⟩⟩

/-- On a preconnected `C²` open domain of general-type points, the surface type is constant. -/
theorem hasTypeAt_const_of_isPreconnected {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hDc : IsPreconnected D) (hx : ContDiffOn ℝ 2 x D)
    (hgen : ∀ p ∈ D, IsGeneralTypeAt x p) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D)
    (t : MinimalSurfaceType) (ht : HasTypeAt x p₀ t) : ∀ p ∈ D, HasTypeAt x p t := by
  have hu : ContDiffOn ℝ 1 (partialU x) D := contDiffOn_partialU hD hx (by norm_num)
  have hv : ContDiffOn ℝ 1 (partialV x) D := contDiffOn_partialV hD hx (by norm_num)
  have huu : ContinuousOn (partialUU x) D :=
    (contDiffOn_partialU hD (m := 0) hu (by norm_num)).continuousOn
  have huv : ContinuousOn (partialUV x) D :=
    (contDiffOn_partialU hD (m := 0) hv (by norm_num)).continuousOn
  let f₁ := fun p ↦ qBarCoeff (r42DoubleQuad (gaussPhiDeriv x p))
  let f₂ := fun p ↦ qCoeff (r42DoubleQuad (gaussPhiDeriv x p))
  have hf₁ : ContinuousOn f₁ D := (continuousOn_r42Quad_comp (huu.add huv)).congr
    fun p _ ↦ qBarCoeff_r42DoubleQuad_jVec (partialUU x p) (partialUV x p)
  have hf₂ : ContinuousOn f₂ D := (continuousOn_r42Quad_comp (huu.sub huv)).congr
    fun p _ ↦ qCoeff_r42DoubleQuad_jVec (partialUU x p) (partialUV x p)
  have hne₁ : ∀ p ∈ D, f₁ p ≠ 0 := fun p hp ↦ ((isUnit_double_iff _).mp (hgen p hp)).1
  have hne₂ : ∀ p ∈ D, f₂ p ≠ 0 := fun p hp ↦ ((isUnit_double_iff _).mp (hgen p hp)).2
  intro p hp
  have hs₁ := sign_const_of_isPreconnected hDc hf₁ hne₁ hp₀ hp
  have hs₂ := sign_const_of_isPreconnected hDc hf₂ hne₂ hp₀ hp
  cases t <;> simp only [HasTypeAt, isFirstTypeAt_def, isSecondTypeAt_def, isThirdTypeAt_def,
    doubleNormSq_eq_mul] at ht ⊢
  · exact ⟨hs₁.1.mp ht.1, hs₂.1.mp ht.2⟩
  · exact ⟨hs₁.2.mp ht.1, hs₂.2.mp ht.2⟩
  · rcases mul_neg_iff.mp ht with ⟨h1p, h2n⟩ | ⟨h1n, h2p⟩
    · exact mul_neg_of_pos_of_neg (hs₁.1.mp h1p) (hs₂.2.mp h2n)
    · exact mul_neg_of_neg_of_pos (hs₁.2.mp h1n) (hs₂.1.mp h2p)

/-- Canonical values `ε` of `(Φ')²` for Types I, II, III (`1`, `-1`, `j`). -/
def canonicalEps : MinimalSurfaceType → Double
  | .first => 1
  | .second => -1
  | .third => jDouble

/-- Canonical isothermal coordinates `(3.3)`: `(Φ')² ∈ {1, -1, j}`. -/
def IsCanonicalIsothermalAt (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Prop :=
  r42DoubleQuad (gaussPhiDeriv x p) = 1 ∨
    r42DoubleQuad (gaussPhiDeriv x p) = -1 ∨ r42DoubleQuad (gaussPhiDeriv x p) = jDouble

theorem isCanonicalIsothermalAt_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    IsCanonicalIsothermalAt x p ↔ r42DoubleQuad (gaussPhiDeriv x p) = 1 ∨
      r42DoubleQuad (gaussPhiDeriv x p) = -1 ∨ r42DoubleQuad (gaussPhiDeriv x p) = jDouble :=
  Iff.rfl

/-- Canonical isotropic coordinates (`α₁, α₂` in natural parameter, `(α₁'')² = 1, (α₂'')² = -1`
in Type III). -/
def IsCanonicalIsotropicOn (α₁ α₂ : ℝ → Fin 4 → ℝ) (I₁ I₂ : Set ℝ) : Prop :=
  IsNaturalParamOn α₁ I₁ ∧ IsNaturalParamOn α₂ I₂ ∧
    ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, r42Quad (deriv (deriv α₁) t₁) = -1 →
      r42Quad (deriv (deriv α₂) t₂) = -1

theorem isCanonicalIsothermalAt_iff_hasTypeAt (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    IsCanonicalIsothermalAt x p ↔
      ∃ t : MinimalSurfaceType,
        HasTypeAt x p t ∧ r42DoubleQuad (gaussPhiDeriv x p) = canonicalEps t := by
  constructor
  · rintro (h | h | h)
    · exact ⟨.first, by
        simp only [HasTypeAt, isFirstTypeAt_def, h, qBarCoeff, qCoeff,
          QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; norm_num, h⟩
    · exact ⟨.second, by
        simp only [HasTypeAt, isSecondTypeAt_def, h, qBarCoeff, qCoeff,
          QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one,
          QuadraticAlgebra.im_one]; norm_num, h⟩
    · exact ⟨.third, by simp [HasTypeAt, isThirdTypeAt_def, h, doubleNormSq, jDouble,
        QuadraticAlgebra.omega], h⟩
  · rintro ⟨t, _, ht⟩; cases t <;> simp only [canonicalEps] at ht
    · exact Or.inl ht
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ht)

/-- Isothermal coordinates `(u, v)` on `isotropDiamond I₁ I₂` are canonical if and only if the
corresponding isotropic coordinates `(t₁, t₂)` are canonical. -/
theorem isCanonicalIsothermal_iff_isCanonicalIsotropic {α₁ α₂ : ℝ → Fin 4 → ℝ}
    {I₁ I₂ : Set ℝ} (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hI₁ne : I₁.Nonempty) (hI₂ne : I₂.Nonempty)
    (h₁ : IsNullCurveOn α₁ I₁) (h₂ : IsNullCurveOn α₂ I₂) :
    (∀ p ∈ isotropDiamond I₁ I₂, IsCanonicalIsothermalAt (isoSplitting α₁ α₂) p) ↔
      IsCanonicalIsotropicOn α₁ α₂ I₁ I₂ := by
  obtain ⟨t₁₀, ht₁₀⟩ := hI₁ne; obtain ⟨t₂₀, ht₂₀⟩ := hI₂ne
  have hc₁ : ∀ t ∈ I₁, ContDiffAt ℝ 2 α₁ t := fun t ht ↦ h₁.2.1.contDiffAt (hI₁.mem_nhds ht)
  have hc₂ : ∀ t ∈ I₂, ContDiffAt ℝ 2 α₂ t := fun t ht ↦ h₂.2.1.contDiffAt (hI₂.mem_nhds ht)
  have hchar : ∀ a b : ℝ,
      (a • qBarNull + b • qNull = 1 ∨ a • qBarNull + b • qNull = -1 ∨
        a • qBarNull + b • qNull = jDouble) ↔ (|a| = 1 ∧ |b| = 1 ∧ (a = -1 → b = -1)) := by
    intro a b
    have hq : ∀ z : Double, a • qBarNull + b • qNull = z ↔ a = qBarCoeff z ∧ b = qCoeff z :=
      fun z ↦ ⟨fun h ↦ ⟨by rw [← h, qBarCoeff_null], by rw [← h, qCoeff_null]⟩,
        fun ⟨ha, hb⟩ ↦ by rw [ha, hb, ← double_eq_nullBasis]⟩
    rw [hq 1, hq (-1), hq jDouble]
    simp only [qBarCoeff, qCoeff, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_omega,
      QuadraticAlgebra.im_omega, jDouble, abs_eq zero_le_one]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨?_, ?_, ?_⟩ <;> norm_num
    · rintro ⟨(rfl | rfl), (rfl | rfl), h⟩
      · exact Or.inl ⟨by norm_num, by norm_num⟩
      · exact Or.inr (Or.inr ⟨by norm_num, by norm_num⟩)
      · exact absurd (h rfl) (by norm_num)
      · exact Or.inr (Or.inl ⟨by norm_num, by norm_num⟩)
  constructor
  · intro hcan
    have hpt : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, |r42Quad (deriv (deriv α₁) t₁)| = 1 ∧
        |r42Quad (deriv (deriv α₂) t₂)| = 1 ∧
        (r42Quad (deriv (deriv α₁) t₁) = -1 → r42Quad (deriv (deriv α₂) t₂) = -1) := by
      intro t₁ ht₁ t₂ ht₂
      have hp := hcan (isotropToUv (t₁, t₂)) (isotropToUv_mem_isotropDiamond_iff.mpr ⟨ht₁, ht₂⟩)
      have huv1 : (isotropToUv (t₁, t₂)).1 + (isotropToUv (t₁, t₂)).2 = t₁ := by
        simp [isotropToUv_apply]; ring
      have huv2 : (isotropToUv (t₁, t₂)).1 - (isotropToUv (t₁, t₂)).2 = t₂ := by
        simp [isotropToUv_apply]; ring
      rw [isCanonicalIsothermalAt_def, r42DoubleQuad_gaussPhiDeriv_isoSplitting
          (by rw [huv1]; exact hc₁ t₁ ht₁) (by rw [huv2]; exact hc₂ t₂ ht₂), huv1, huv2,
        hchar] at hp
      exact hp
    exact ⟨⟨⟨h₁, fun t₁ ht₁ h0 ↦ absurd (hpt t₁ ht₁ t₂₀ ht₂₀).1 (by rw [h0, abs_zero]; norm_num)⟩,
        fun t₁ ht₁ ↦ (hpt t₁ ht₁ t₂₀ ht₂₀).1⟩,
      ⟨⟨h₂, fun t₂ ht₂ h0 ↦ absurd (hpt t₁₀ ht₁₀ t₂ ht₂).2.1 (by rw [h0, abs_zero]; norm_num)⟩,
        fun t₂ ht₂ ↦ (hpt t₁₀ ht₁₀ t₂ ht₂).2.1⟩,
      fun t₁ ht₁ t₂ ht₂ ↦ (hpt t₁ ht₁ t₂ ht₂).2.2⟩
  · rintro ⟨hn₁, hn₂, hsign⟩ p hp
    rw [isCanonicalIsothermalAt_def, r42DoubleQuad_gaussPhiDeriv_isoSplitting (hc₁ _ hp.1)
      (hc₂ _ hp.2), hchar]
    exact ⟨hn₁.2 _ hp.1, hn₂.2 _ hp.2, hsign _ hp.1 _ hp.2⟩

/-- Local existence of canonical isothermal coordinates anchored at any general-type point `p₀`
(`ψ (0, 0) = p₀`). -/
theorem exists_canonicalIsothermal_local {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    {p₀ : ℝ × ℝ} (hD : IsOpen D) (hp₀ : p₀ ∈ D) (hx3 : ContDiffOn ℝ 3 x D)
    (hmin : IsMinimalSurfaceOn x D) (hgen : IsGeneralTypeAt x p₀) :
    ∃ (U : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ × ℝ), IsOpen U ∧ IsPreconnected U ∧ (0, 0) ∈ U ∧
      ψ (0, 0) = p₀ ∧ Set.InjOn ψ U ∧ ContDiffOn ℝ 2 ψ U ∧ (∀ q ∈ U, ψ q ∈ D) ∧
      IsMinimalSurfaceOn (x ∘ ψ) U ∧ ∀ q ∈ U, IsCanonicalIsothermalAt (x ∘ ψ) q := by
  obtain ⟨δ, hδ, hsub, α₁, α₂, hα₁, hα₂, hsplit⟩ :=
    exists_isoSplitting_local hD hp₀ (by norm_num) hx3 hmin.2
  let t₁₀ := p₀.1 + p₀.2; let t₂₀ := p₀.1 - p₀.2
  let I₁ := Set.Ioo (t₁₀ - δ) (t₁₀ + δ); let I₂ := Set.Ioo (t₂₀ - δ) (t₂₀ + δ)
  have ht₁₀ : t₁₀ ∈ I₁ := ⟨by linarith, by linarith⟩
  have ht₂₀ : t₂₀ ∈ I₂ := ⟨by linarith, by linarith⟩
  have hp₀_diam : p₀ ∈ isotropDiamond I₁ I₂ := ⟨ht₁₀, ht₂₀⟩
  have hmin_s : IsMinimalSurfaceOn (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) :=
    ⟨⟨isOpen_isotropDiamond isOpen_Ioo isOpen_Ioo,
      (contDiffOn_isoSplitting hα₁ hα₂).of_le (by norm_num),
      fun p hp ↦ (isIsothermalAt_congr (isOpen_isotropDiamond isOpen_Ioo isOpen_Ioo) hsplit hp).mp
        (hmin.1.2.2 p (hsub hp))⟩, fun p hp ↦ by
      rw [← hypLaplacian_congr (isOpen_isotropDiamond isOpen_Ioo isOpen_Ioo) hsplit hp]
      exact hmin.2 p (hsub hp)⟩
  obtain ⟨hn₁, hn₂, hinn⟩ := (isMinimalSurfaceOn_isoSplitting_iff isOpen_Ioo isOpen_Ioo
    ⟨t₁₀, ht₁₀⟩ ⟨t₂₀, ht₂₀⟩ (hα₁.of_le (by norm_num)) (hα₂.of_le (by norm_num))).mp hmin_s
  have hgen_s : IsGeneralTypeAt (isoSplitting α₁ α₂) p₀ := by
    rw [isGeneralTypeAt_def, ← gaussPhiDeriv_congr (isOpen_isotropDiamond isOpen_Ioo isOpen_Ioo)
      hsplit hp₀_diam]
    exact hgen
  obtain ⟨hq₁₀, hq₂₀⟩ := (isGeneralTypeAt_isoSplitting_iff
    ((hα₁.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds ht₁₀))
    ((hα₂.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds ht₂₀))).mp hgen_s
  have hsub_nd : ∀ {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {t₀ : ℝ},
      IsOpen I → t₀ ∈ I → ContDiffOn ℝ 3 α I → r42Quad (deriv (deriv α) t₀) ≠ 0 →
      ∃ δ' > 0, Set.Ioo (t₀ - δ') (t₀ + δ') ⊆ I ∧
        (∀ t ∈ Set.Ioo (t₀ - δ') (t₀ + δ'), r42Quad (deriv (deriv α) t) ≠ 0) ∧
        (0 < r42Quad (deriv (deriv α) t₀) →
          ∀ t ∈ Set.Ioo (t₀ - δ') (t₀ + δ'), 0 < r42Quad (deriv (deriv α) t)) ∧
        (r42Quad (deriv (deriv α) t₀) < 0 →
          ∀ t ∈ Set.Ioo (t₀ - δ') (t₀ + δ'), r42Quad (deriv (deriv α) t) < 0) := by
    intro α I t₀ hI ht₀ hα hne
    have hα' : ContDiffOn ℝ 2 (deriv α) I :=
      (contDiffOn_succ_iff_deriv_of_isOpen hI).mp
        (by rwa [show (2 : ℕ∞ω) + 1 = 3 by norm_num]) |>.2.2
    have hα'' : ContDiffOn ℝ 1 (deriv (deriv α)) I :=
      (contDiffOn_succ_iff_deriv_of_isOpen hI).mp
        (by rwa [show (1 : ℕ∞ω) + 1 = 2 by norm_num]) |>.2.2
    have hq_cont : ContinuousAt (fun t ↦ r42Quad (deriv (deriv α) t)) t₀ := by
      have hc : ∀ i : Fin 4, ContinuousOn (fun t ↦ deriv (deriv α) t i) I :=
        fun i ↦ (continuous_apply i).comp_continuousOn hα''.continuousOn
      have hqc : ContinuousOn (fun t ↦ r42Quad (deriv (deriv α) t)) I := by
        rw [show (fun t ↦ r42Quad (deriv (deriv α) t)) = fun t ↦ -(deriv (deriv α) t 0 ^ 2) +
            deriv (deriv α) t 1 ^ 2 - deriv (deriv α) t 2 ^ 2 + deriv (deriv α) t 3 ^ 2
          by ext t; simp]
        exact (((((hc 0).pow 2).neg.add ((hc 1).pow 2)).sub ((hc 2).pow 2)).add ((hc 3).pow 2))
      exact hqc.continuousAt (hI.mem_nhds ht₀)
    have hsgn : ∀ᶠ t in 𝓝 t₀,
        (0 < r42Quad (deriv (deriv α) t₀) → 0 < r42Quad (deriv (deriv α) t)) ∧
        (r42Quad (deriv (deriv α) t₀) < 0 → r42Quad (deriv (deriv α) t) < 0) := by
      rcases ne_iff_lt_or_gt.mp hne with hlt | hgt
      · filter_upwards [hq_cont.eventually (gt_mem_nhds hlt)] with t ht
        exact ⟨fun h0 ↦ absurd h0 hlt.not_gt, fun _ ↦ ht⟩
      · filter_upwards [hq_cont.eventually (lt_mem_nhds hgt)] with t ht
        exact ⟨fun _ ↦ ht, fun h0 ↦ absurd h0 (not_lt_of_gt hgt)⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (((hq_cont.eventually_ne hne).and hsgn).and (hI.mem_nhds ht₀))
    refine ⟨ε, hε, fun t ht ↦ (hball (by rwa [Real.ball_eq_Ioo])).2,
      fun t ht ↦ (hball (by rwa [Real.ball_eq_Ioo])).1.1,
      fun h0 t ht ↦ (hball (by rwa [Real.ball_eq_Ioo])).1.2.1 h0,
      fun h0 t ht ↦ (hball (by rwa [Real.ball_eq_Ioo])).1.2.2 h0⟩
  obtain ⟨δ₁, hδ₁, hsub₁, hnd₁, hpos₁, hneg₁⟩ := hsub_nd isOpen_Ioo ht₁₀ hα₁ hq₁₀
  obtain ⟨δ₂, hδ₂, hsub₂, hnd₂, hpos₂, hneg₂⟩ := hsub_nd isOpen_Ioo ht₂₀ hα₂ hq₂₀
  let I₁' := Set.Ioo (t₁₀ - δ₁) (t₁₀ + δ₁); let I₂' := Set.Ioo (t₂₀ - δ₂) (t₂₀ + δ₂)
  have ht₁₀' : t₁₀ ∈ I₁' := ⟨by linarith, by linarith⟩
  have ht₂₀' : t₂₀ ∈ I₂' := ⟨by linarith, by linarith⟩
  obtain ⟨J₁, τ₁, hJ₁, hJ₁c, h0J₁, hτ₁_0, hτ₁_cd, hτ₁_in, hnat₁⟩ := exists_natParam_reparam
    isOpen_Ioo isPreconnected_Ioo ht₁₀' (hα₁.mono hsub₁)
    ⟨⟨isOpen_Ioo, (hα₁.mono hsub₁).of_le (by norm_num), fun t ht ↦ hn₁.2.2 t (hsub₁ ht)⟩, hnd₁⟩
  obtain ⟨J₂, τ₂, hJ₂, hJ₂c, h0J₂, hτ₂_0, hτ₂_cd, hτ₂_in, hnat₂⟩ := exists_natParam_reparam
    isOpen_Ioo isPreconnected_Ioo ht₂₀' (hα₂.mono hsub₂)
    ⟨⟨isOpen_Ioo, (hα₂.mono hsub₂).of_le (by norm_num), fun t ht ↦ hn₂.2.2 t (hsub₂ ht)⟩, hnd₂⟩
  have hτ₁_inj : Set.InjOn τ₁ J₁ :=
    (strictMonoOn_of_deriv_pos hJ₁c.ordConnected.convex (hτ₁_cd.continuousOn) fun σ hσ ↦ by
      rw [hJ₁.interior_eq] at hσ; exact (hτ₁_in σ hσ).2).injOn
  have hτ₂_inj : Set.InjOn τ₂ J₂ :=
    (strictMonoOn_of_deriv_pos hJ₂c.ordConnected.convex (hτ₂_cd.continuousOn) fun σ hσ ↦ by
      rw [hJ₂.interior_eq] at hσ; exact (hτ₂_in σ hσ).2).injOn
  have hderiv_comp : ∀ {α : ℝ → Fin 4 → ℝ} {τ : ℝ → ℝ} {I J : Set ℝ},
      IsOpen I → IsOpen J → ContDiffOn ℝ 2 α I → ContDiffOn ℝ 2 τ J →
      (∀ σ ∈ J, τ σ ∈ I) → ∀ σ ∈ J, deriv (α ∘ τ) σ = deriv τ σ • deriv α (τ σ) := by
    intro α τ I J hI hJ hα hτ hmem σ hσ
    have ha := (hα.contDiffAt (hI.mem_nhds (hmem σ hσ))).differentiableAt two_ne_zero
    have ht := (hτ.contDiffAt (hJ.mem_nhds hσ)).differentiableAt two_ne_zero
    exact (ha.hasDerivAt.scomp σ ht.hasDerivAt).deriv
  have hnat_val : ∀ {α : ℝ → Fin 4 → ℝ} {τ : ℝ → ℝ} {I J : Set ℝ},
      IsOpen I → IsOpen J → (∀ σ ∈ J, τ σ ∈ I ∧ 0 < deriv τ σ) →
      ContDiffOn ℝ 2 α I → (∀ t ∈ I, r42Quad (deriv α t) = 0) →
      ContDiffOn ℝ 2 τ J → (∀ σ ∈ J, |r42Quad (deriv (deriv (α ∘ τ)) σ)| = 1) →
      ((∀ t ∈ I, 0 < r42Quad (deriv (deriv α) t)) →
        ∀ σ ∈ J, r42Quad (deriv (deriv (α ∘ τ)) σ) = 1) ∧
      ((∀ t ∈ I, r42Quad (deriv (deriv α) t) < 0) →
        ∀ σ ∈ J, r42Quad (deriv (deriv (α ∘ τ)) σ) = -1) := by
    intro α τ I J hI hJ hτ hα hnull hτcd habs
    have hq_eq : ∀ σ ∈ J, r42Quad (deriv (deriv (α ∘ τ)) σ) =
        r42Quad (deriv (deriv α) (τ σ)) * deriv τ σ ^ 4 := fun σ hσ ↦
      r42Quad_secondDeriv_comp hI hα hnull (hτcd.contDiffAt (hJ.mem_nhds hσ)) (hτ σ hσ).1
    refine ⟨fun hp σ hσ ↦ ?_, fun hn σ hσ ↦ ?_⟩
    · have hpos : 0 < r42Quad (deriv (deriv (α ∘ τ)) σ) := by
        rw [hq_eq σ hσ]; exact mul_pos (hp _ (hτ σ hσ).1) (pow_pos (hτ σ hσ).2 4)
      rw [← abs_of_pos hpos, habs σ hσ]
    · have hneg : r42Quad (deriv (deriv (α ∘ τ)) σ) < 0 := by
        rw [hq_eq σ hσ]; exact mul_neg_of_neg_of_pos (hn _ (hτ σ hσ).1) (pow_pos (hτ σ hσ).2 4)
      have h1 := habs σ hσ; rw [abs_of_neg hneg] at h1; linarith
  have hval₁ := hnat_val isOpen_Ioo hJ₁ hτ₁_in ((hα₁.mono hsub₁).of_le (by norm_num))
    (fun t ht ↦ (hn₁.2.2 t (hsub₁ ht)).1) hτ₁_cd hnat₁.2
  have hval₂ := hnat_val isOpen_Ioo hJ₂ hτ₂_in ((hα₂.mono hsub₂).of_le (by norm_num))
    (fun t ht ↦ (hn₂.2.2 t (hsub₂ ht)).1) hτ₂_cd hnat₂.2
  have hinn_comp : ∀ σ₁ ∈ J₁, ∀ σ₂ ∈ J₂,
      r42Inner (deriv (α₁ ∘ τ₁) σ₁) (deriv (α₂ ∘ τ₂) σ₂) ≠ 0 := by
    intro σ₁ hσ₁ σ₂ hσ₂
    rw [hderiv_comp isOpen_Ioo hJ₁ ((hα₁.mono hsub₁).of_le (by norm_num)) hτ₁_cd
        (fun s hs ↦ (hτ₁_in s hs).1) σ₁ hσ₁,
      hderiv_comp isOpen_Ioo hJ₂ ((hα₂.mono hsub₂).of_le (by norm_num)) hτ₂_cd
        (fun s hs ↦ (hτ₂_in s hs).1) σ₂ hσ₂,
      r42Inner_smul_left, r42Inner_smul_right]
    exact mul_ne_zero (hτ₁_in σ₁ hσ₁).2.ne' (mul_ne_zero (hτ₂_in σ₂ hσ₂).2.ne'
      (hinn _ (hsub₁ (hτ₁_in σ₁ hσ₁).1) _ (hsub₂ (hτ₂_in σ₂ hσ₂).1)))
  have hpre_diam : ∀ {A B : Set ℝ}, IsPreconnected A → IsPreconnected B →
      IsPreconnected (isotropDiamond A B) := fun {A B} hA hB ↦ by
    have heq : isotropDiamond A B = isotropToUv '' (A ×ˢ B) := by
      ext p; constructor
      · intro hp; exact ⟨uvToIsotrop p, hp, uvToIsotrop.symm_apply_apply p⟩
      · rintro ⟨t, ht, rfl⟩; exact isotropToUv_mem_isotropDiamond_iff.mpr ht
    rw [heq]; exact (hA.prod hB).image isotropToUv isotropToUv.continuous.continuousOn
  by_cases hswap : r42Quad (deriv (deriv α₁) t₁₀) < 0 ∧ 0 < r42Quad (deriv (deriv α₂) t₂₀)
  · let U := isotropDiamond J₂ J₁
    let ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦ isotropToUv (τ₁ (q.1 - q.2), τ₂ (q.1 + q.2))
    have hUo := isOpen_isotropDiamond hJ₂ hJ₁
    have hψ_mem : ∀ q ∈ U, ψ q ∈ D := fun q ⟨hq1, hq2⟩ ↦
      hsub (isotropToUv_mem_isotropDiamond_iff.mpr
        ⟨hsub₁ (hτ₁_in _ hq2).1, hsub₂ (hτ₂_in _ hq1).1⟩)
    have hψ_eq : Set.EqOn (x ∘ ψ) (isoSplitting (α₂ ∘ τ₂) (α₁ ∘ τ₁)) U := fun q ⟨hq1, hq2⟩ ↦ by
      change x (isotropToUv (τ₁ (q.1 - q.2), τ₂ (q.1 + q.2))) = _
      rw [hsplit _ (isotropToUv_mem_isotropDiamond_iff.mpr
        ⟨hsub₁ (hτ₁_in _ hq2).1, hsub₂ (hτ₂_in _ hq1).1⟩)]
      simp only [isoSplitting_def, isotropToUv_apply]
      rw [show (2⁻¹ : ℝ) * (τ₁ (q.1 - q.2) + τ₂ (q.1 + q.2)) +
          (2⁻¹ : ℝ) * (τ₁ (q.1 - q.2) - τ₂ (q.1 + q.2)) = τ₁ (q.1 - q.2) by ring,
        show (2⁻¹ : ℝ) * (τ₁ (q.1 - q.2) + τ₂ (q.1 + q.2)) -
          (2⁻¹ : ℝ) * (τ₁ (q.1 - q.2) - τ₂ (q.1 + q.2)) = τ₂ (q.1 + q.2) by ring,
        add_comm (α₁ (τ₁ (q.1 - q.2)))]
      rfl
    have hmin_swap : IsMinimalSurfaceOn (isoSplitting (α₂ ∘ τ₂) (α₁ ∘ τ₁)) U :=
      (isMinimalSurfaceOn_isoSplitting_iff hJ₂ hJ₁ ⟨0, h0J₂⟩ ⟨0, h0J₁⟩
        hnat₂.1.1.2.1 hnat₁.1.1.2.1).mpr ⟨hnat₂.1.1, hnat₁.1.1, fun σ₂ hσ₂ σ₁ hσ₁ h0 ↦
        hinn_comp σ₁ hσ₁ σ₂ hσ₂ ((r42Inner_comm _ _).trans h0)⟩
    have hcan_swap : ∀ q ∈ U, IsCanonicalIsothermalAt (isoSplitting (α₂ ∘ τ₂) (α₁ ∘ τ₁)) q :=
      (isCanonicalIsothermal_iff_isCanonicalIsotropic hJ₂ hJ₁ ⟨0, h0J₂⟩ ⟨0, h0J₁⟩
        hnat₂.1.1 hnat₁.1.1).mpr ⟨hnat₂, hnat₁, fun σ₂ hσ₂ σ₁ hσ₁ h0 ↦ by
          have h1 := hval₂.1 (hpos₂ hswap.2) σ₂ hσ₂
          linarith⟩
    have hψ_cd : ContDiffOn ℝ 2 ψ U := isotropToUv.contDiff.comp_contDiffOn
      ((hτ₁_cd.comp (contDiff_fst.sub contDiff_snd).contDiffOn
          (fun (_ : ℝ × ℝ) hq ↦ (mem_isotropDiamond_iff.mp hq).2)).prodMk
        (hτ₂_cd.comp (contDiff_fst.add contDiff_snd).contDiffOn
          (fun (_ : ℝ × ℝ) hq ↦ (mem_isotropDiamond_iff.mp hq).1)))
    have hψ_0 : ψ (0, 0) = p₀ := by
      simp only [ψ, sub_zero, add_zero, hτ₁_0, hτ₂_0, t₁₀, t₂₀]
      exact uvToIsotrop.symm_apply_apply p₀
    refine ⟨U, ψ, hUo, hpre_diam hJ₂c hJ₁c, ⟨by simpa using h0J₂, by simpa using h0J₁⟩,
      hψ_0, fun q₁ hq1 q₂ hq2 hq ↦ ?_, hψ_cd, hψ_mem,
      ⟨⟨hUo, hmin_swap.1.2.1.congr hψ_eq, fun q hq ↦
        (isIsothermalAt_congr hUo hψ_eq hq).mpr (hmin_swap.1.2.2 q hq)⟩, fun q hq ↦ by
        rw [hypLaplacian_congr hUo hψ_eq hq]; exact hmin_swap.2 q hq⟩,
      fun q hq ↦ by
        rw [isCanonicalIsothermalAt_def, gaussPhiDeriv_congr hUo hψ_eq hq]
        exact hcan_swap q hq⟩
    have hpair := congrArg uvToIsotrop hq
    dsimp only [ψ] at hpair
    rw [uvToIsotrop_isotropToUv, uvToIsotrop_isotropToUv, Prod.mk.injEq] at hpair
    have hd1 := hτ₁_inj (mem_isotropDiamond_iff.mp hq1).2 (mem_isotropDiamond_iff.mp hq2).2 hpair.1
    have hd2 := hτ₂_inj (mem_isotropDiamond_iff.mp hq1).1 (mem_isotropDiamond_iff.mp hq2).1 hpair.2
    ext <;> linarith
  · let U := isotropDiamond J₁ J₂
    let ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦ isotropToUv (τ₁ (q.1 + q.2), τ₂ (q.1 - q.2))
    have hUo := isOpen_isotropDiamond hJ₁ hJ₂
    have hψ_mem : ∀ q ∈ U, ψ q ∈ D := fun q ⟨hq1, hq2⟩ ↦
      hsub (isotropToUv_mem_isotropDiamond_iff.mpr
        ⟨hsub₁ (hτ₁_in _ hq1).1, hsub₂ (hτ₂_in _ hq2).1⟩)
    have hψ_eq : Set.EqOn (x ∘ ψ) (isoSplitting (α₁ ∘ τ₁) (α₂ ∘ τ₂)) U := fun q ⟨hq1, hq2⟩ ↦ by
      change x (isotropToUv (τ₁ (q.1 + q.2), τ₂ (q.1 - q.2))) = _
      rw [hsplit _ (isotropToUv_mem_isotropDiamond_iff.mpr
        ⟨hsub₁ (hτ₁_in _ hq1).1, hsub₂ (hτ₂_in _ hq2).1⟩)]
      simp only [isoSplitting_def, isotropToUv_apply]
      rw [show (2⁻¹ : ℝ) * (τ₁ (q.1 + q.2) + τ₂ (q.1 - q.2)) +
          (2⁻¹ : ℝ) * (τ₁ (q.1 + q.2) - τ₂ (q.1 - q.2)) = τ₁ (q.1 + q.2) by ring,
        show (2⁻¹ : ℝ) * (τ₁ (q.1 + q.2) + τ₂ (q.1 - q.2)) -
          (2⁻¹ : ℝ) * (τ₁ (q.1 + q.2) - τ₂ (q.1 - q.2)) = τ₂ (q.1 - q.2) by ring]
      rfl
    have hmin_dir : IsMinimalSurfaceOn (isoSplitting (α₁ ∘ τ₁) (α₂ ∘ τ₂)) U :=
      (isMinimalSurfaceOn_isoSplitting_iff hJ₁ hJ₂ ⟨0, h0J₁⟩ ⟨0, h0J₂⟩
        hnat₁.1.1.2.1 hnat₂.1.1.2.1).mpr ⟨hnat₁.1.1, hnat₂.1.1, hinn_comp⟩
    have hcan_dir : ∀ q ∈ U, IsCanonicalIsothermalAt (isoSplitting (α₁ ∘ τ₁) (α₂ ∘ τ₂)) q :=
      (isCanonicalIsothermal_iff_isCanonicalIsotropic hJ₁ hJ₂ ⟨0, h0J₁⟩ ⟨0, h0J₂⟩
        hnat₁.1.1 hnat₂.1.1).mpr ⟨hnat₁, hnat₂, fun σ₁ hσ₁ σ₂ hσ₂ hneg1 ↦ by
          rcases ne_iff_lt_or_gt.mp hq₁₀ with h1n | h1p
          · have h2n : r42Quad (deriv (deriv α₂) t₂₀) < 0 :=
              (ne_iff_lt_or_gt.mp hq₂₀).resolve_right fun h2p ↦ hswap ⟨h1n, h2p⟩
            exact hval₂.2 (hneg₂ h2n) σ₂ hσ₂
          · have h1p' := hval₁.1 (hpos₁ h1p) σ₁ hσ₁
            linarith⟩
    have hψ_cd : ContDiffOn ℝ 2 ψ U := isotropToUv.contDiff.comp_contDiffOn
      ((hτ₁_cd.comp (contDiff_fst.add contDiff_snd).contDiffOn
          (fun (_ : ℝ × ℝ) hq ↦ (mem_isotropDiamond_iff.mp hq).1)).prodMk
        (hτ₂_cd.comp (contDiff_fst.sub contDiff_snd).contDiffOn
          (fun (_ : ℝ × ℝ) hq ↦ (mem_isotropDiamond_iff.mp hq).2)))
    have hψ_0 : ψ (0, 0) = p₀ := by
      simp only [ψ, sub_zero, add_zero, hτ₁_0, hτ₂_0, t₁₀, t₂₀]
      exact uvToIsotrop.symm_apply_apply p₀
    refine ⟨U, ψ, hUo, hpre_diam hJ₁c hJ₂c, ⟨by simpa using h0J₁, by simpa using h0J₂⟩,
      hψ_0, fun q₁ hq1 q₂ hq2 hq ↦ ?_, hψ_cd, hψ_mem,
      ⟨⟨hUo, hmin_dir.1.2.1.congr hψ_eq, fun q hq ↦
        (isIsothermalAt_congr hUo hψ_eq hq).mpr (hmin_dir.1.2.2 q hq)⟩, fun q hq ↦ by
        rw [hypLaplacian_congr hUo hψ_eq hq]; exact hmin_dir.2 q hq⟩,
      fun q hq ↦ by
        rw [isCanonicalIsothermalAt_def, gaussPhiDeriv_congr hUo hψ_eq hq]
        exact hcan_dir q hq⟩
    have hpair := congrArg uvToIsotrop hq
    dsimp only [ψ] at hpair
    rw [uvToIsotrop_isotropToUv, uvToIsotrop_isotropToUv, Prod.mk.injEq] at hpair
    have hd1 := hτ₁_inj (mem_isotropDiamond_iff.mp hq1).1 (mem_isotropDiamond_iff.mp hq2).1 hpair.1
    have hd2 := hτ₂_inj (mem_isotropDiamond_iff.mp hq1).2 (mem_isotropDiamond_iff.mp hq2).2 hpair.2
    ext <;> linarith

/-- Type III canonical coordinates fix the curve ordering: no `C²` reparametrization maps a
curve with `(α'')² > 0` to one with `(β'')² = -1`. -/
theorem noCrossParam_typeIII {α : ℝ → Fin 4 → ℝ} {φ : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 2 α I) (hnull : ∀ t ∈ I, r42Quad (deriv α t) = 0)
    (hpos : ∀ t ∈ I, 0 < r42Quad (deriv (deriv α) t)) (hφ : ContDiffAt ℝ 2 φ s) (hs : φ s ∈ I) :
    r42Quad (deriv (deriv (α ∘ φ)) s) ≠ -1 := by
  rw [r42Quad_secondDeriv_comp hI hα hnull hφ hs,
    show deriv φ s ^ 4 = (deriv φ s ^ 2) ^ 2 by ring]
  have hnn : 0 ≤ r42Quad (deriv (deriv α) (φ s)) * (deriv φ s ^ 2) ^ 2 :=
    mul_nonneg (hpos _ hs).le (sq_nonneg _)
  linarith

/-! #### `O(2,2)` Affine Motion Invariance -/

/-- Affine motion `v ↦ A *ᵥ v + b` in `ℝ⁴₂`. -/
def r42Affine (A : Matrix (Fin 4) (Fin 4) ℝ) (b v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Matrix.mulVec A v + b

theorem r42Affine_def (A : Matrix (Fin 4) (Fin 4) ℝ) (b v : Fin 4 → ℝ) :
    r42Affine A b v = Matrix.mulVec A v + b := rfl

private lemma hasDerivAt_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} {b : Fin 4 → ℝ}
    {f : ℝ → Fin 4 → ℝ} {f' : Fin 4 → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ r42Affine A b (f s)) (Matrix.mulVec A f') t := by
  rw [hasDerivAt_pi]; intro i
  dsimp only [r42Affine, Pi.add_apply, Matrix.mulVec, dotProduct]
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin 4, A i j * f s j)
      (∑ j : Fin 4, A i j * f' j) t :=
    HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_pi.mp hf) j).const_mul (A i j)
  simpa using hsum.add_const (b i)

private lemma hasDerivAt_mulVec_only {A : Matrix (Fin 4) (Fin 4) ℝ}
    {f : ℝ → Fin 4 → ℝ} {f' : Fin 4 → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Matrix.mulVec A (f s)) (Matrix.mulVec A f') t := by
  simpa [r42Affine] using hasDerivAt_r42Affine (b := 0) hf

private lemma contDiffOn_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} {b : Fin 4 → ℝ}
    {f : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} {n : ℕ∞ω} (hf : ContDiffOn ℝ n f D) :
    ContDiffOn ℝ n (fun p ↦ r42Affine A b (f p)) D := by
  rw [contDiffOn_pi]; intro i
  dsimp only [r42Affine, Pi.add_apply, Matrix.mulVec, dotProduct]
  exact (ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul ((contDiffOn_pi.mp hf) j)).add
    contDiffOn_const

theorem partialU_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} {b : Fin 4 → ℝ}
    {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ} (hx : DifferentiableAt ℝ (fun u ↦ x (u, p.2)) p.1) :
    partialU (fun q ↦ r42Affine A b (x q)) p = Matrix.mulVec A (partialU x p) :=
  (hasDerivAt_r42Affine hx.hasDerivAt).deriv

theorem partialV_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} {b : Fin 4 → ℝ}
    {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ} (hx : DifferentiableAt ℝ (fun v ↦ x (p.1, v)) p.2) :
    partialV (fun q ↦ r42Affine A b (x q)) p = Matrix.mulVec A (partialV x p) :=
  (hasDerivAt_r42Affine hx.hasDerivAt).deriv

theorem partialUU_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} {b : Fin 4 → ℝ}
    {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialUU (fun q ↦ r42Affine A b (x q)) p = Matrix.mulVec A (partialUU x p) := by
  have heq : (fun u ↦ partialU (fun q ↦ r42Affine A b (x q)) (u, p.2)) =ᶠ[𝓝 p.1]
      fun u ↦ Matrix.mulVec A (partialU x (u, p.2)) := by
    filter_upwards [prod_nhds_fst (hD.mem_nhds hp)] with u hu
    exact partialU_r42Affine (((hx.contDiffAt (hD.mem_nhds hu)).differentiableAt two_ne_zero).comp u
      (differentiableAt_id.prodMk (differentiableAt_const p.2)))
  rw [partialUU_def, partialU_def, heq.deriv_eq]
  exact (hasDerivAt_mulVec_only ((diffAt_partialU hD hx hp).comp p.1
    (differentiableAt_id.prodMk (differentiableAt_const p.2))).hasDerivAt).deriv

theorem partialUV_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} {b : Fin 4 → ℝ}
    {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialUV (fun q ↦ r42Affine A b (x q)) p = Matrix.mulVec A (partialUV x p) := by
  have heq : (fun u ↦ partialV (fun q ↦ r42Affine A b (x q)) (u, p.2)) =ᶠ[𝓝 p.1]
      fun u ↦ Matrix.mulVec A (partialV x (u, p.2)) := by
    filter_upwards [prod_nhds_fst (hD.mem_nhds hp)] with u hu
    exact partialV_r42Affine (((hx.contDiffAt (hD.mem_nhds hu)).differentiableAt two_ne_zero).comp
      p.2 ((differentiableAt_const u).prodMk differentiableAt_id))
  rw [partialUV_def, partialU_def, heq.deriv_eq]
  exact (hasDerivAt_mulVec_only ((diffAt_partialV hD hx hp).comp p.1
    (differentiableAt_id.prodMk (differentiableAt_const p.2))).hasDerivAt).deriv

theorem partialVV_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} {b : Fin 4 → ℝ}
    {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialVV (fun q ↦ r42Affine A b (x q)) p = Matrix.mulVec A (partialVV x p) := by
  have heq : (fun v ↦ partialV (fun q ↦ r42Affine A b (x q)) (p.1, v)) =ᶠ[𝓝 p.2]
      fun v ↦ Matrix.mulVec A (partialV x (p.1, v)) := by
    filter_upwards [prod_nhds_snd (hD.mem_nhds hp)] with v hv
    exact partialV_r42Affine (((hx.contDiffAt (hD.mem_nhds hv)).differentiableAt two_ne_zero).comp v
      ((differentiableAt_const p.1).prodMk differentiableAt_id))
  rw [partialVV_def, partialV_def, heq.deriv_eq]
  exact (hasDerivAt_mulVec_only ((diffAt_partialV hD hx hp).comp p.2
    ((differentiableAt_const p.1).prodMk differentiableAt_id)).hasDerivAt).deriv

theorem hypLaplacian_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} {b : Fin 4 → ℝ}
    {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    hypLaplacian (fun q ↦ r42Affine A b (x q)) p = Matrix.mulVec A (hypLaplacian x p) := by
  rw [hypLaplacian_def, partialUU_r42Affine hD hx hp, partialVV_r42Affine hD hx hp,
    ← Matrix.mulVec_sub A, ← hypLaplacian_def]

theorem isMinimalSurfaceOn_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A)
    (b : Fin 4 → ℝ) {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hmin : IsMinimalSurfaceOn x D) :
    IsMinimalSurfaceOn (fun q ↦ r42Affine A b (x q)) D := by
  refine ⟨⟨hmin.1.1, contDiffOn_r42Affine hmin.1.2.1, fun p hp ↦ ?_⟩, fun p hp ↦ ?_⟩
  · have hd := (hmin.1.2.1.contDiffAt (hmin.1.1.mem_nhds hp)).differentiableAt two_ne_zero
    have du := partialU_r42Affine (A := A) (b := b)
      (hd.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2)))
    have dv := partialV_r42Affine (A := A) (b := b)
      (hd.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id))
    simpa only [isIsothermalAt_def, coeffE_def, coeffF_def, coeffG_def, du, dv, hA _ _]
      using hmin.1.2.2 p hp
  · rw [hypLaplacian_r42Affine hmin.1.1 hmin.1.2.1 hp, hmin.2 p hp, Matrix.mulVec_zero]

theorem isNaturalParamOn_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A)
    (b : Fin 4 → ℝ) {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hnat : IsNaturalParamOn α I) :
    IsNaturalParamOn (fun t ↦ r42Affine A b (α t)) I := by
  have hI := hnat.1.1.1; have hα := hnat.1.1.2.1
  have hcd : ContDiffOn ℝ 2 (fun t ↦ r42Affine A b (α t)) I := by
    rw [contDiffOn_pi]; intro i
    dsimp only [r42Affine, Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul ((contDiffOn_pi.mp hα) j)).add
      contDiffOn_const
  have hd1 : ∀ t ∈ I, deriv (fun s ↦ r42Affine A b (α s)) t = Matrix.mulVec A (deriv α t) :=
    fun t ht ↦ (hasDerivAt_r42Affine ((hα.contDiffAt (hI.mem_nhds ht)).differentiableAt
      two_ne_zero).hasDerivAt).deriv
  have hd2 : ∀ t ∈ I, deriv (deriv (fun s ↦ r42Affine A b (α s))) t =
      Matrix.mulVec A (deriv (deriv α) t) := fun t ht ↦ by
    have heq : deriv (fun s ↦ r42Affine A b (α s)) =ᶠ[𝓝 t] fun s ↦ Matrix.mulVec A (deriv α s) :=
      Filter.Eventually.mono (hI.mem_nhds ht) hd1
    rw [heq.deriv_eq]
    exact (hasDerivAt_mulVec_only (((hα.contDiffAt (hI.mem_nhds ht)).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv
  refine ⟨⟨⟨hI, hcd, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rw [hd1 t ht, (isO22_iff_quad A).mp hA, (hnat.1.1.2.2 t ht).1]
    refine ⟨rfl, fun h0 ↦ (hnat.1.1.2.2 t ht).2 ?_⟩
    have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr fun hd ↦ by
      have := hA.det_sq_eq_one; rw [hd] at this; norm_num at this
    have hmul := congrArg (Matrix.mulVec A⁻¹) h0
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using hmul
  · rw [hd2 t ht, (isO22_iff_quad A).mp hA]
    exact hnat.1.2 t ht
  · rw [hd2 t ht, (isO22_iff_quad A).mp hA]
    exact hnat.2 t ht

theorem r42DoubleQuad_gaussPhiDeriv_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A)
    (b : Fin 4 → ℝ) {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hx : ContDiffOn ℝ 2 x D) {p : ℝ × ℝ} (hp : p ∈ D) :
    r42DoubleQuad (gaussPhiDeriv (fun q ↦ r42Affine A b (x q)) p) =
      r42DoubleQuad (gaussPhiDeriv x p) := by
  rw [gaussPhiDeriv, gaussPhiDeriv, partialUU_r42Affine hD hx hp, partialUV_r42Affine hD hx hp,
    r42DoubleQuad_jVec, r42DoubleQuad_jVec,
    (isO22_iff_quad A).mp hA, (isO22_iff_quad A).mp hA, hA _ _]

theorem isGeneralTypeAt_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A) (b : Fin 4 → ℝ)
    {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    IsGeneralTypeAt (fun q ↦ r42Affine A b (x q)) p ↔ IsGeneralTypeAt x p := by
  simp only [IsGeneralTypeAt, r42DoubleQuad_gaussPhiDeriv_r42Affine hA b hD hx hp]

theorem hasTypeAt_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A) (b : Fin 4 → ℝ)
    {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D)
    {p : ℝ × ℝ} (hp : p ∈ D) (t : MinimalSurfaceType) :
    HasTypeAt (fun q ↦ r42Affine A b (x q)) p t ↔ HasTypeAt x p t := by
  cases t <;> simp only [HasTypeAt, IsFirstTypeAt, IsSecondTypeAt, IsThirdTypeAt,
    r42DoubleQuad_gaussPhiDeriv_r42Affine hA b hD hx hp]

theorem isCanonicalIsothermalAt_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A)
    (b : Fin 4 → ℝ) {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hx : ContDiffOn ℝ 2 x D) {p : ℝ × ℝ} (hp : p ∈ D) :
    IsCanonicalIsothermalAt (fun q ↦ r42Affine A b (x q)) p ↔ IsCanonicalIsothermalAt x p := by
  simp only [IsCanonicalIsothermalAt, r42DoubleQuad_gaussPhiDeriv_r42Affine hA b hD hx hp]

end CanonicalCoords

/-! ### 3. Concrete Type I, II, III Minimal Surface Benchmarks -/

section Benchmarks

/-- Cubic null curve with `(α'')² = 1` identically on `ℝ`. -/
noncomputable def curvePlus (t : ℝ) : Fin 4 → ℝ :=
  ![t ^ 3 / 6 + t / 2, t ^ 3 / 6 - t / 2, 0, t ^ 2 / 2]

/-- Cubic null curve with `(β'')² = -1` identically on `ℝ`. -/
noncomputable def curveMinus (t : ℝ) : Fin 4 → ℝ :=
  ![t ^ 3 / 6 - t / 2, t ^ 3 / 6 + t / 2, t ^ 2 / 2, 0]

private lemma contDiff_curvePlus : ContDiff ℝ 2 curvePlus := by
  rw [contDiff_pi]; intro i; fin_cases i <;> dsimp [curvePlus] <;> fun_prop

private lemma contDiff_curveMinus : ContDiff ℝ 2 curveMinus := by
  rw [contDiff_pi]; intro i; fin_cases i <;> dsimp [curveMinus] <;> fun_prop

private lemma deriv_curvePlus (t : ℝ) :
    deriv curvePlus t = ![t ^ 2 / 2 + 2⁻¹, t ^ 2 / 2 - 2⁻¹, 0, t] := by
  have h : HasDerivAt curvePlus ![t ^ 2 / 2 + 2⁻¹, t ^ 2 / 2 - 2⁻¹, 0, t] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp [curvePlus]
    · exact (((hasDerivAt_pow 3 t).div_const 6).add ((hasDerivAt_id t).div_const 2)).congr_deriv
        (by norm_num; ring)
    · exact (((hasDerivAt_pow 3 t).div_const 6).sub ((hasDerivAt_id t).div_const 2)).congr_deriv
        (by norm_num; ring)
    · exact hasDerivAt_const t 0
    · exact ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
  exact h.deriv

private lemma deriv_curveMinus (t : ℝ) :
    deriv curveMinus t = ![t ^ 2 / 2 - 2⁻¹, t ^ 2 / 2 + 2⁻¹, t, 0] := by
  have h : HasDerivAt curveMinus ![t ^ 2 / 2 - 2⁻¹, t ^ 2 / 2 + 2⁻¹, t, 0] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp [curveMinus]
    · exact (((hasDerivAt_pow 3 t).div_const 6).sub ((hasDerivAt_id t).div_const 2)).congr_deriv
        (by norm_num; ring)
    · exact (((hasDerivAt_pow 3 t).div_const 6).add ((hasDerivAt_id t).div_const 2)).congr_deriv
        (by norm_num; ring)
    · exact ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
    · exact hasDerivAt_const t 0
  exact h.deriv

private lemma secondDeriv_curvePlus (t : ℝ) : deriv (deriv curvePlus) t = ![t, t, 0, 1] := by
  rw [show deriv curvePlus = fun s ↦ ![s ^ 2 / 2 + 2⁻¹, s ^ 2 / 2 - 2⁻¹, 0, s]
    from funext deriv_curvePlus]
  have h : HasDerivAt (fun s ↦ ![s ^ 2 / 2 + 2⁻¹, s ^ 2 / 2 - 2⁻¹, 0, s]) ![t, t, 0, 1] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
    · exact (((hasDerivAt_pow 2 t).div_const 2).add_const (2⁻¹ : ℝ)).congr_deriv (by norm_num)
    · exact (((hasDerivAt_pow 2 t).div_const 2).sub_const (2⁻¹ : ℝ)).congr_deriv (by norm_num)
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_id t
  exact h.deriv

private lemma secondDeriv_curveMinus (t : ℝ) : deriv (deriv curveMinus) t = ![t, t, 1, 0] := by
  rw [show deriv curveMinus = fun s ↦ ![s ^ 2 / 2 - 2⁻¹, s ^ 2 / 2 + 2⁻¹, s, 0]
    from funext deriv_curveMinus]
  have h : HasDerivAt (fun s ↦ ![s ^ 2 / 2 - 2⁻¹, s ^ 2 / 2 + 2⁻¹, s, 0]) ![t, t, 1, 0] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
    · exact (((hasDerivAt_pow 2 t).div_const 2).sub_const (2⁻¹ : ℝ)).congr_deriv (by norm_num)
    · exact (((hasDerivAt_pow 2 t).div_const 2).add_const (2⁻¹ : ℝ)).congr_deriv (by norm_num)
    · exact hasDerivAt_id t
    · exact hasDerivAt_const t 0
  exact h.deriv

private lemma isNaturalParamOn_curvePlus (I : Set ℝ) (hI : IsOpen I) :
    IsNaturalParamOn curvePlus I := by
  refine ⟨⟨⟨hI, contDiff_curvePlus.contDiffOn, fun t _ ↦ ?_⟩, fun t _ ↦ ?_⟩, fun t _ ↦ ?_⟩
  · rw [deriv_curvePlus]; refine ⟨by simp; ring, fun h0 ↦ ?_⟩
    have h0' := congrFun h0 0; have h1' := congrFun h0 1; simp at h0' h1'; linarith
  · rw [secondDeriv_curvePlus]; simp
  · rw [secondDeriv_curvePlus]; simp

private lemma isNaturalParamOn_curveMinus (I : Set ℝ) (hI : IsOpen I) :
    IsNaturalParamOn curveMinus I := by
  refine ⟨⟨⟨hI, contDiff_curveMinus.contDiffOn, fun t _ ↦ ?_⟩, fun t _ ↦ ?_⟩, fun t _ ↦ ?_⟩
  · rw [deriv_curveMinus]; refine ⟨by simp; ring, fun h0 ↦ ?_⟩
    have h0' := congrFun h0 0; have h1' := congrFun h0 1; simp at h0' h1'; linarith
  · rw [secondDeriv_curveMinus]; simp
  · rw [secondDeriv_curveMinus]; simp

/-- Concrete canonical Type I, II, and III minimal Lorentz surfaces, plus non-canonical and
degenerate (flat) separating benchmarks. -/
theorem canonical_type_benchmarks :
    (IsMinimalSurfaceOn (isoSplitting curvePlus curvePlus)
        (isotropDiamond (Set.Ioo 1 2) (Set.Ioo (-1) 0)) ∧
      ∀ p ∈ isotropDiamond (Set.Ioo 1 2) (Set.Ioo (-1) 0),
        IsFirstTypeAt (isoSplitting curvePlus curvePlus) p ∧
        IsCanonicalIsothermalAt (isoSplitting curvePlus curvePlus) p) ∧
    (IsMinimalSurfaceOn (isoSplitting curveMinus curveMinus)
        (isotropDiamond (Set.Ioo 1 2) (Set.Ioo (-1) 0)) ∧
      ∀ p ∈ isotropDiamond (Set.Ioo 1 2) (Set.Ioo (-1) 0),
        IsSecondTypeAt (isoSplitting curveMinus curveMinus) p ∧
        IsCanonicalIsothermalAt (isoSplitting curveMinus curveMinus) p) ∧
    (IsMinimalSurfaceOn (isoSplitting curvePlus curveMinus)
        (isotropDiamond (Set.Ioo 1 2) (Set.Ioo (-2⁻¹) 2⁻¹)) ∧
      ∀ p ∈ isotropDiamond (Set.Ioo 1 2) (Set.Ioo (-2⁻¹) 2⁻¹),
        IsThirdTypeAt (isoSplitting curvePlus curveMinus) p ∧
        IsCanonicalIsothermalAt (isoSplitting curvePlus curveMinus) p) := by
  have hp := isNaturalParamOn_curvePlus (Set.Ioo 1 2) isOpen_Ioo
  have hp2 := isNaturalParamOn_curvePlus (Set.Ioo (-1) 0) isOpen_Ioo
  have hm := isNaturalParamOn_curveMinus (Set.Ioo 1 2) isOpen_Ioo
  have hm2 := isNaturalParamOn_curveMinus (Set.Ioo (-1) 0) isOpen_Ioo
  have hm3 := isNaturalParamOn_curveMinus (Set.Ioo (-2⁻¹) 2⁻¹) isOpen_Ioo
  refine ⟨⟨(isMinimalSurfaceOn_isoSplitting_iff isOpen_Ioo isOpen_Ioo ⟨3 / 2, by norm_num⟩
      ⟨-1 / 2, by norm_num⟩ contDiff_curvePlus.contDiffOn contDiff_curvePlus.contDiffOn).mpr
        ⟨hp.1.1, hp2.1.1, fun t₁ ht₁ t₂ ht₂ ↦ by
          rw [deriv_curvePlus, deriv_curvePlus, r42Inner_apply]; simp
          have hsub : t₁ - t₂ ≠ 0 := by linarith [ht₁.1, ht₂.2]
          nlinarith [sq_pos_of_ne_zero hsub]⟩,
      fun p hp_mem ↦ ⟨(isFirstTypeAt_isoSplitting_iff contDiff_curvePlus.contDiffAt
          contDiff_curvePlus.contDiffAt).mpr
          ⟨by rw [secondDeriv_curvePlus]; simp, by rw [secondDeriv_curvePlus]; simp⟩,
        (isCanonicalIsothermal_iff_isCanonicalIsotropic isOpen_Ioo isOpen_Ioo
          ⟨3 / 2, by norm_num⟩ ⟨-1 / 2, by norm_num⟩ hp.1.1 hp2.1.1).mpr
          ⟨hp, hp2, fun _ _ _ _ h ↦ by rw [secondDeriv_curvePlus] at h; norm_num at h⟩ p hp_mem⟩⟩,
    ⟨(isMinimalSurfaceOn_isoSplitting_iff isOpen_Ioo isOpen_Ioo ⟨3 / 2, by norm_num⟩
      ⟨-1 / 2, by norm_num⟩ contDiff_curveMinus.contDiffOn contDiff_curveMinus.contDiffOn).mpr
        ⟨hm.1.1, hm2.1.1, fun t₁ ht₁ t₂ ht₂ ↦ by
          rw [deriv_curveMinus, deriv_curveMinus, r42Inner_apply]; simp
          have hsub : t₁ - t₂ ≠ 0 := by linarith [ht₁.1, ht₂.2]
          nlinarith [sq_pos_of_ne_zero hsub]⟩,
      fun p hp_mem ↦ ⟨(isSecondTypeAt_isoSplitting_iff contDiff_curveMinus.contDiffAt
          contDiff_curveMinus.contDiffAt).mpr
          ⟨by rw [secondDeriv_curveMinus]; simp, by rw [secondDeriv_curveMinus]; simp⟩,
        (isCanonicalIsothermal_iff_isCanonicalIsotropic isOpen_Ioo isOpen_Ioo
          ⟨3 / 2, by norm_num⟩ ⟨-1 / 2, by norm_num⟩ hm.1.1 hm2.1.1).mpr
          ⟨hm, hm2, fun _ _ _ _ _ ↦ by rw [secondDeriv_curveMinus]; simp⟩ p hp_mem⟩⟩,
    ⟨(isMinimalSurfaceOn_isoSplitting_iff isOpen_Ioo isOpen_Ioo ⟨3 / 2, by norm_num⟩
      ⟨0, by norm_num⟩ contDiff_curvePlus.contDiffOn contDiff_curveMinus.contDiffOn).mpr
        ⟨hp.1.1, hm3.1.1, fun t₁ ht₁ t₂ ht₂ ↦ by
          rw [deriv_curvePlus, deriv_curveMinus, r42Inner_apply]; simp
          have h1 : 1 < t₁ ^ 2 := by nlinarith [ht₁.1]
          have h2 : t₂ ^ 2 < 1 / 4 := by
            have : (-2⁻¹ : ℝ) < t₂ := ht₂.1; have : t₂ < (2⁻¹ : ℝ) := ht₂.2; nlinarith
          linarith⟩,
      fun p hp_mem ↦ ⟨(isThirdTypeAt_isoSplitting_iff contDiff_curvePlus.contDiffAt
          contDiff_curveMinus.contDiffAt).mpr
          (by rw [secondDeriv_curvePlus, secondDeriv_curveMinus]; simp),
        (isCanonicalIsothermal_iff_isCanonicalIsotropic isOpen_Ioo isOpen_Ioo
          ⟨3 / 2, by norm_num⟩ ⟨0, by norm_num⟩ hp.1.1 hm3.1.1).mpr
          ⟨hp, hm3, fun _ _ _ _ _ ↦ by rw [secondDeriv_curveMinus]; simp⟩ p hp_mem⟩⟩⟩

theorem nonCanonical_and_degenerate_benchmarks :
    (IsMinimalSurfaceOn (isoSplitting (fun t ↦ curvePlus (2 * t)) curvePlus)
        (isotropDiamond (Set.Ioo 1 2) (Set.Ioo (-1) 0)) ∧
      ((1 : ℝ) / 2, (1 : ℝ)) ∈ isotropDiamond (Set.Ioo 1 2) (Set.Ioo (-1) 0) ∧
      ¬ IsCanonicalIsothermalAt (isoSplitting (fun t ↦ curvePlus (2 * t)) curvePlus)
          ((1 : ℝ) / 2, 1)) ∧
    (IsMinimalSurfaceOn (isoSplitting (fun t ↦ ![t, t, 0, 0]) (fun t ↦ ![t, -t, 0, 0]))
        Set.univ ∧
      ¬ IsGeneralTypeAt (isoSplitting (fun t ↦ ![t, t, 0, 0]) (fun t ↦ ![t, -t, 0, 0]))
        (0, 0)) := by
  have h2cd : ContDiff ℝ 2 (fun t ↦ curvePlus (2 * t)) :=
    contDiff_curvePlus.comp (contDiff_const.mul contDiff_id)
  have h2d : ∀ t : ℝ, deriv (fun s ↦ curvePlus (2 * s)) t = (2 : ℝ) • deriv curvePlus (2 * t) :=
    fun t ↦ by
      have hm : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have hc := (contDiff_curvePlus.differentiable (by norm_num) (2 * t)).hasDerivAt.scomp t hm
      simpa [Function.comp_def, smul_eq_mul] using hc.deriv
  have h2dd : deriv (deriv (fun s ↦ curvePlus (2 * s))) ((3 : ℝ) / 2) = ![12, 12, 0, 4] := by
    rw [show deriv (fun s ↦ curvePlus (2 * s)) = fun s ↦ (2 : ℝ) • deriv curvePlus (2 * s)
      from funext h2d]
    have h : HasDerivAt (fun s ↦ (2 : ℝ) • deriv curvePlus (2 * s)) ![12, 12, 0, 4]
        ((3 : ℝ) / 2) := by
      simp only [deriv_curvePlus]
      rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
      · exact ((((hasDerivAt_id ((3 : ℝ) / 2)).const_mul 2).pow 2).div_const 2 |>.add_const
          (2⁻¹ : ℝ)).const_mul 2 |>.congr_deriv (by norm_num)
      · exact ((((hasDerivAt_id ((3 : ℝ) / 2)).const_mul 2).pow 2).div_const 2 |>.sub_const
          (2⁻¹ : ℝ)).const_mul 2 |>.congr_deriv (by norm_num)
      · exact ((hasDerivAt_const ((3 : ℝ) / 2) (0 : ℝ)).const_mul 2).congr_deriv (by norm_num)
      · exact (((hasDerivAt_id ((3 : ℝ) / 2)).const_mul 2).const_mul 2).congr_deriv (by norm_num)
    exact h.deriv
  refine ⟨⟨(isMinimalSurfaceOn_isoSplitting_iff isOpen_Ioo isOpen_Ioo ⟨3 / 2, by norm_num⟩
      ⟨-1 / 2, by norm_num⟩ h2cd.contDiffOn contDiff_curvePlus.contDiffOn).mpr
        ⟨⟨isOpen_Ioo, h2cd.contDiffOn, fun t _ ↦ by
            rw [h2d, r42Quad_smul, deriv_curvePlus]; refine ⟨by simp; ring, fun h0 ↦ ?_⟩
            have h0' := congrFun h0 0; have h1' := congrFun h0 1; simp at h0' h1'; linarith⟩,
          (isNaturalParamOn_curvePlus (Set.Ioo (-1) 0) isOpen_Ioo).1.1, fun t₁ ht₁ t₂ ht₂ ↦ by
            rw [h2d, r42Inner_smul_left, deriv_curvePlus, deriv_curvePlus, r42Inner_apply]
            simp only [Fin.isValue, Matrix.cons_val_zero, neg_add_rev, Matrix.cons_val_one,
              Matrix.cons_val, mul_zero, sub_zero, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero,
              false_or]
            have hsub : 2 * t₁ - t₂ ≠ 0 := by linarith [ht₁.1, ht₂.2]
            nlinarith [sq_pos_of_ne_zero hsub]⟩,
      ⟨by norm_num, by norm_num⟩, fun hcan ↦ ?_⟩, ?_⟩
  · rw [isCanonicalIsothermalAt_def, r42DoubleQuad_gaussPhiDeriv_isoSplitting h2cd.contDiffAt
      contDiff_curvePlus.contDiffAt, show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num, h2dd,
      secondDeriv_curvePlus] at hcan
    rcases hcan with h | h | h <;>
      [have h1 := congrArg qBarCoeff h; have h1 := congrArg qBarCoeff h;
       have h1 := congrArg qBarCoeff h] <;>
      rw [qBarCoeff_null] at h1 <;>
      simp only [qBarCoeff, jDouble, QuadraticAlgebra.omega, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg] at h1 <;>
      norm_num at h1
  · let l₁ : ℝ → Fin 4 → ℝ := fun t ↦ ![t, t, 0, 0]
    let l₂ : ℝ → Fin 4 → ℝ := fun t ↦ ![t, -t, 0, 0]
    have hl₁cd : ContDiff ℝ 2 l₁ := by
      rw [contDiff_pi]; intro i; fin_cases i <;> dsimp [l₁] <;> fun_prop
    have hl₂cd : ContDiff ℝ 2 l₂ := by
      rw [contDiff_pi]; intro i; fin_cases i <;> dsimp [l₂] <;> fun_prop
    have hl₁d : ∀ t : ℝ, deriv l₁ t = ![1, 1, 0, 0] := fun t ↦ by
      have h : HasDerivAt l₁ ![1, 1, 0, 0] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp [l₁] <;>
          [exact hasDerivAt_id t; exact hasDerivAt_id t;
           exact hasDerivAt_const t 0; exact hasDerivAt_const t 0]
      exact h.deriv
    have hl₂d : ∀ t : ℝ, deriv l₂ t = ![1, -1, 0, 0] := fun t ↦ by
      have h : HasDerivAt l₂ ![1, -1, 0, 0] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp [l₂] <;>
          [exact hasDerivAt_id t; exact (hasDerivAt_id t).neg;
           exact hasDerivAt_const t 0; exact hasDerivAt_const t 0]
      exact h.deriv
    have hdd1 : deriv (deriv l₁) 0 = 0 := by
      rw [show deriv l₁ = fun _ ↦ ![1, 1, 0, 0] from funext hl₁d]; simp
    have huniv : isotropDiamond (Set.univ : Set ℝ) Set.univ = Set.univ := by ext p; simp
    refine ⟨?_, fun hgen ↦ ?_⟩
    · rw [← huniv]
      refine (isMinimalSurfaceOn_isoSplitting_iff isOpen_univ isOpen_univ ⟨0, trivial⟩ ⟨0, trivial⟩
        hl₁cd.contDiffOn hl₂cd.contDiffOn).mpr ⟨⟨isOpen_univ, hl₁cd.contDiffOn, fun t _ ↦
          ⟨by rw [hl₁d]; simp, fun h0 ↦ by have := congrFun (hl₁d t ▸ h0) 0; norm_num at this⟩⟩,
        ⟨isOpen_univ, hl₂cd.contDiffOn, fun t _ ↦
          ⟨by rw [hl₂d]; simp, fun h0 ↦ by have := congrFun (hl₂d t ▸ h0) 0; norm_num at this⟩⟩,
        fun t₁ _ t₂ _ ↦ by rw [hl₁d, hl₂d]; simp⟩
    · have h1 := (isGeneralTypeAt_isoSplitting_iff hl₁cd.contDiffAt hl₂cd.contDiffAt).mp hgen
      rw [add_zero, hdd1] at h1; simp at h1

end Benchmarks

end Papers.arxiv_2108_00585

