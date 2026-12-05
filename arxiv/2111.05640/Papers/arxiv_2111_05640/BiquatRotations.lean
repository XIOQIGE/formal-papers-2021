module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Obojska, "A Quaternionic Map Causing
   Bipartite Entanglement", arXiv:2111.05640 (v1), https://arxiv.org/abs/2111.05640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05640.BiquatConjugationNorm
public import Papers.arxiv_2111_05640.RightHandedFrames
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Biquaternion Spatial Rotations, Lorentz Transformations, and Complex-Angle Rotations

This module formalizes the biquaternionic rotation and Lorentz transformation geometry of
Section 2.3 ("Rotations in terms of Quaternions", Eqs. (31)–(33), lines 301–331) of Lidia Obojska,
*"A Quaternionic Map Causing Bipartite Entanglement"* (`arXiv:2111.05640v1`), on `ℍ[ℂ]`
(`Quaternion ℂ`) under standard Lean axioms:

1. **Biquaternion spatial rotation $\psi(w) = q w \overline{q}$ (Eq. (31), lines 301–309)**:
   `biquatSpatialRot q w = q * w * star q`, real-slice normalization when $q^* = q$ and $N_q = 1$,
   `biquatSpatialRot_toComplex_eq_quatConjRot`, and
   `IsRightHandedPureFrame.biquatSpatialRot_toComplex_planes`.
2. **Lorentz transformation $\phi(x) = q^\dagger x q$, $\mathrm{SL}(2, \mathbb{C})$ bridge, and
   Minkowski norm (Eq. (32), lines 312–318)**:
   `biquatLorentzMap q x = hermitianConj q * x * q`, equivariance under `hermitianConj`,
   preservation of $\overline{x} = x^*$, norm scaling `normSq_biquatLorentzMap`, composition
   `biquatLorentzMap_biquatLorentzMap`, $\mathrm{SL}(2, \mathbb{C})$ determinant bridge
   `normSq_eq_one_iff_det_biquatToPauliMatrix_eq_one`, Minkowski interval formula
   `re_normSq_eq_minkowski_of_star_eq_complexConj`, and Hermitian-norm counterexample
   `exists_hermitianNormSq_eq_one_biquatLorentzMap_normSq_ne`.
3. **Complex-angle plane rotations and $\mu(x) = \overline{q} x q$ (Eq. (33), lines 322–331)**:
   left/right multiplication by $q = \cos z + U \sin z$ on $(x, U x)$, $(1, U)$, and embedded
   right-handed frames $(\hat{v}, \hat{w}, \hat{q})$, `quatInner x (U * x) = 0`,
   `biquatComplexRot q x = star q * x * q` fixing $(1, \hat{q})$ and rotating $(\hat{v}, \hat{w})$
   by $-2z$ (vs. $+2z$ for `biquatSpatialRot`), and `exists_normSq_eq_one_hermitianNormSq_ne_one`.

## Source correspondence & errata

* `OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex`
  (Section 2.3, lines 301–331, `arXiv:2111.05640v1`):
  - Eq. (31) (L301–309): `biquatSpatialRot`, `eq_toComplex_realPart_of_complexConj_eq_self`,
    `normSq_eq_coe_hermitianNormSq_of_complexConj_eq_self`,
    `normSq_eq_one_and_mul_star_of_complexConj_eq_self`,
    `biquatSpatialRot_eq_mul_toComplex_inv_realPart`, `biquatSpatialRot_toComplex`,
    `biquatSpatialRot_toComplex_eq_quatConjRot`,
    `IsRightHandedPureFrame.biquatSpatialRot_toComplex_planes`.
  - Eq. (32) (L312–318): `biquatLorentzMap`, `hermitianConj_biquatLorentzMap`,
    `hermitianConj_biquatLorentzMap_of_eq`, `star_biquatLorentzMap_eq_complexConj`,
    `normSq_biquatLorentzMap`, `normSq_biquatLorentzMap_of_normSq_eq_one`,
    `normSq_biquatLorentzMap_of_eq_or_eq_neg_complexConj`, `biquatLorentzMap_biquatLorentzMap`,
    `normSq_eq_one_iff_det_biquatToPauliMatrix_eq_one`,
    `re_normSq_eq_minkowski_of_star_eq_complexConj`,
    `exists_hermitianNormSq_eq_one_biquatLorentzMap_normSq_ne`.
  - Eq. (33) & complex-angle rotations (L322–331): `cos_add_sin_smul_mul_mul_complex_of_isUnitPure`,
    `cos_add_sin_smul_mul_plane_complex_of_isUnitPure`,
    `cos_add_sin_smul_mul_plane_comb_complex_of_isUnitPure`, `quatInner_mul_left_complex_of_isPure`,
    `cos_add_sin_smul_mul_one_add_smul_complex_of_isUnitPure`,
    `one_add_smul_mul_cos_add_sin_smul_complex_of_isUnitPure`,
    `IsRightHandedPureFrame.toComplex_mul_relations`,
    `IsRightHandedPureFrame.complex_cos_add_sin_smul_mul_v`, `..._mul_w`, `..._mul_vw_comb`,
    `IsRightHandedPureFrame.v_mul_complex_cos_add_sin_smul`, `..._w_mul_complex_cos_add_sin_smul`,
    `..._vw_comb_mul_complex_cos_add_sin_smul`, `biquatComplexRot`, `biquatComplexRot_star`,
    `star_cos_add_sin_smul_complex_of_isUnitPure`, `biquatComplexRot_one_add_smul_of_isUnitPure`,
    `biquatSpatialRot_one_add_smul_of_isUnitPure`,
    `IsRightHandedPureFrame.biquatComplexRot_one_add_smul`,
    `IsRightHandedPureFrame.biquatComplexRot_vw_comb`, `..._v`, `..._w`,
    `IsRightHandedPureFrame.biquatSpatialRot_vw_comb`, `..._v`, `..._w`,
    `exists_normSq_eq_one_hermitianNormSq_ne_one`.
* **Norm convention $N_q = 1$ in Eqs. (32)–(33) (lines 314, 323–326, `arXiv:2111.05640v1`)**:
  In Eqs. (32)–(33), $N_q = 1$ denotes the complex reduced norm $q\overline{q} = 1$
  (`q.normSq = 1`, equivalently `(biquatToPauliMatrix q).det = 1`,
  $q \in \mathrm{SL}(2, \mathbb{C})$) rather than `hermitianNormSq q = 1`
  (`exists_hermitianNormSq_eq_one_biquatLorentzMap_normSq_ne`,
  `exists_normSq_eq_one_hermitianNormSq_ne_one`).
* **Rotation direction in Eq. (33) (lines 323–330, `arXiv:2111.05640v1`)**:
  In a right-handed frame $(\hat{v}, \hat{w}, \hat{q})$, both left multiplication by
  $\overline{q} = \cos(-z) + \hat{q}\sin(-z)$ and right multiplication by
  $q = \cos z + \hat{q}\sin z$ rotate $(\hat{v}, \hat{w})$ by $-z$, so $\mu(x) = \overline{q} x q$
  rotates $(\hat{v}, \hat{w})$ by $-2z$ (`IsRightHandedPureFrame.biquatComplexRot_vw_comb`),
  whereas $\psi(x) = q x \overline{q}$ rotates $(\hat{v}, \hat{w})$ by $+2z$
  (`IsRightHandedPureFrame.biquatSpatialRot_vw_comb`).
-/

public section

namespace Papers.arxiv_2111_05640

open Quaternion
open scoped Matrix Quaternion RealInnerProductSpace

/-! ### 1. Biquaternion spatial rotation $\psi(w) = q w \overline{q}$ -/

section BiquatSpatialRotation

/-- The biquaternion spatial rotation map $\psi(w) = q w \overline{q}$ on `ℍ[ℂ]`. -/
def biquatSpatialRot (q w : ℍ[ℂ]) : ℍ[ℂ] := q * w * star q

/-- Explicit defining formula for `biquatSpatialRot`. -/
theorem biquatSpatialRot_def (q w : ℍ[ℂ]) : biquatSpatialRot q w = q * w * star q := by rfl

/-- Evaluation of `biquatSpatialRot` as `q * w * star q`. -/
@[simp, grind =]
theorem biquatSpatialRot_apply (q w : ℍ[ℂ]) : biquatSpatialRot q w = q * w * star q := by rfl

/-- When $q^* = q$ (`complexConj q = q`), `q` has vanishing imaginary quaternion part and equals
`toComplex q.realPart`. -/
theorem eq_toComplex_realPart_of_complexConj_eq_self {q : ℍ[ℂ]} (hq : complexConj q = q) :
    q = toComplex q.realPart := by
  obtain ⟨p, rfl⟩ := complexConj_eq_self_iff_mem_range_toComplex.mp hq
  rw [realPart_toComplex]

/-- When $q^* = q$ (`complexConj q = q`), the complex reduced norm `q.normSq` coincides with the
coerced real Hermitian norm `(hermitianNormSq q : ℂ)`. -/
theorem normSq_eq_coe_hermitianNormSq_of_complexConj_eq_self {q : ℍ[ℂ]}
    (hq : complexConj q = q) :
    q.normSq = (hermitianNormSq q : ℂ) := by
  rw [eq_toComplex_realPart_of_complexConj_eq_self hq, normSq_toComplex, hermitianNormSq_toComplex]

/-- When $q^* = q$ (`complexConj q = q`) and `hermitianNormSq q = 1`, the complex reduced norm
`q.normSq` is `1` and `star q` is the two-sided multiplicative inverse of `q`. -/
theorem normSq_eq_one_and_mul_star_of_complexConj_eq_self {q : ℍ[ℂ]}
    (hq : complexConj q = q) (hN : hermitianNormSq q = 1) :
    q.normSq = 1 ∧ q * star q = 1 ∧ star q * q = 1 := by
  have hnorm : q.normSq = 1 := by
    rw [normSq_eq_coe_hermitianNormSq_of_complexConj_eq_self hq, hN, Complex.ofReal_one]
  exact ⟨hnorm, by rw [self_mul_star, hnorm, coe_one], by rw [star_mul_self, hnorm, coe_one]⟩

private lemma inv_eq_star_real_of_normSq_eq_one {q : ℍ[ℝ]} (hq : q.normSq = 1) :
    q⁻¹ = star q := by
  rw [inv_def, hq, inv_one, one_smul]

/-- When $q^* = q$ (`complexConj q = q`) and `hermitianNormSq q = 1`, `q.realPart` has reduced norm
`1`, `star q = toComplex (q.realPart⁻¹)`, and `biquatSpatialRot q w` coincides with conjugation by
`q` and `toComplex (q.realPart⁻¹)`. -/
theorem biquatSpatialRot_eq_mul_toComplex_inv_realPart {q : ℍ[ℂ]}
    (hq : complexConj q = q) (hN : hermitianNormSq q = 1) (w : ℍ[ℂ]) :
    q.realPart.normSq = 1 ∧
      star q = toComplex (q.realPart⁻¹) ∧
      biquatSpatialRot q w = q * w * toComplex (q.realPart⁻¹) := by
  have hq_eq : q = toComplex q.realPart := eq_toComplex_realPart_of_complexConj_eq_self hq
  have hreal_norm : q.realPart.normSq = 1 := by rw [← hermitianNormSq_toComplex, ← hq_eq, hN]
  have hstar : star q = toComplex (q.realPart⁻¹) := by
    rw [inv_eq_star_real_of_normSq_eq_one hreal_norm, toComplex_star, ← hq_eq]
  exact ⟨hreal_norm, hstar, by rw [biquatSpatialRot_apply, hstar]⟩

/-- Compatibility of `biquatSpatialRot` with `Quaternion.toComplex`:
`biquatSpatialRot (toComplex q₀) (toComplex x) = toComplex (q₀ * x * star q₀)`. -/
theorem biquatSpatialRot_toComplex (q₀ x : ℍ[ℝ]) :
    biquatSpatialRot (toComplex q₀) (toComplex x) = toComplex (q₀ * x * star q₀) := by
  rw [biquatSpatialRot_apply, ← toComplex_star, ← map_mul, ← map_mul]

/-- Equivalence of `biquatSpatialRot` with `quatConjRot` on real quaternions embedded via
`toComplex` when `q₀.normSq = 1`. -/
theorem biquatSpatialRot_toComplex_eq_quatConjRot {q₀ : ℍ[ℝ]} (hq₀ : q₀.normSq = 1) (x : ℍ[ℝ]) :
    biquatSpatialRot (toComplex q₀) (toComplex x) = toComplex (quatConjRot q₀ x) := by
  rw [biquatSpatialRot_toComplex, quatConjRot_eq_mul_star hq₀]

/-- For `q = toComplex ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)` in a right-handed pure frame
`IsRightHandedPureFrame v w u`, `biquatSpatialRot q` fixes the axis plane `(1, toComplex u)` and
rotates the orthogonal pure plane `(toComplex v, toComplex w)` through angle `2 * θ`. -/
theorem IsRightHandedPureFrame.biquatSpatialRot_toComplex_planes {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (θ a b : ℝ) :
    let q : ℍ[ℂ] := toComplex ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)
    biquatSpatialRot q (toComplex (a • (1 : ℍ[ℝ]) + b • u)) =
        toComplex (a • (1 : ℍ[ℝ]) + b • u) ∧
      biquatSpatialRot q (toComplex (a • v + b • w)) =
        toComplex ((a * Real.cos (2 * θ) - b * Real.sin (2 * θ)) • v +
          (a * Real.sin (2 * θ) + b * Real.cos (2 * θ)) • w) := by
  intro q
  have hq₀ : ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u).normSq = 1 :=
    normSq_cos_add_sin_smul_real_of_isUnitPure h.isUnitPure_u θ
  exact ⟨by rw [biquatSpatialRot_toComplex_eq_quatConjRot hq₀, h.quatConjRot_one_add_smul],
    by rw [biquatSpatialRot_toComplex_eq_quatConjRot hq₀, h.quatConjRot_vw_comb]⟩

end BiquatSpatialRotation

/-! ### 2. Lorentz transformation $\phi(x) = q^\dagger x q$, $\mathrm{SL}(2, \mathbb{C})$, and
Minkowski norm -/

section BiquatLorentzTransformation

/-- The biquaternion Lorentz transformation map $\phi(x) = q^\dagger x q$ on `ℍ[ℂ]`. -/
noncomputable def biquatLorentzMap (q x : ℍ[ℂ]) : ℍ[ℂ] := hermitianConj q * x * q

/-- Explicit defining formula for `biquatLorentzMap`. -/
theorem biquatLorentzMap_def (q x : ℍ[ℂ]) :
    biquatLorentzMap q x = hermitianConj q * x * q := by rfl

/-- Evaluation of `biquatLorentzMap` as `hermitianConj q * x * q`. -/
@[simp, grind =]
theorem biquatLorentzMap_apply (q x : ℍ[ℂ]) :
    biquatLorentzMap q x = hermitianConj q * x * q := by rfl

/-- `biquatLorentzMap q` commutes with Hermitian conjugation `hermitianConj`:
`(q^\dagger x q)^\dagger = q^\dagger x^\dagger q`. -/
@[grind =]
theorem hermitianConj_biquatLorentzMap (q x : ℍ[ℂ]) :
    hermitianConj (biquatLorentzMap q x) = biquatLorentzMap q (hermitianConj x) := by
  rw [biquatLorentzMap_apply, biquatLorentzMap_apply, hermitianConj_mul, hermitianConj_mul,
    hermitianConj_hermitianConj, mul_assoc]

/-- `biquatLorentzMap q` preserves Hermitian self-adjoint biquaternions (`hermitianConj x = x`). -/
theorem hermitianConj_biquatLorentzMap_of_eq {q x : ℍ[ℂ]} (hx : hermitianConj x = x) :
    hermitianConj (biquatLorentzMap q x) = biquatLorentzMap q x := by
  rw [hermitianConj_biquatLorentzMap, hx]

/-- `biquatLorentzMap q` preserves the spacetime reality condition $\overline{x} = x^*$
(`star x = complexConj x`). -/
theorem star_biquatLorentzMap_eq_complexConj {q x : ℍ[ℂ]} (hx : star x = complexConj x) :
    star (biquatLorentzMap q x) = complexConj (biquatLorentzMap q x) := by
  rw [biquatLorentzMap_apply, star_mul, star_mul, star_hermitianConj, hx, map_mul, map_mul,
    complexConj_hermitianConj, mul_assoc]

/-- The Lorentz map `biquatLorentzMap q` scales the complex reduced norm `x.normSq` by
`|q.normSq|² = Complex.normSq q.normSq`. -/
theorem normSq_biquatLorentzMap (q x : ℍ[ℂ]) :
    (biquatLorentzMap q x).normSq = (Complex.normSq q.normSq : ℂ) * x.normSq := by
  have hmul : star q.normSq * q.normSq = (Complex.normSq q.normSq : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  rw [biquatLorentzMap_apply, map_mul, map_mul, normSq_hermitianConj,
    mul_right_comm _ x.normSq q.normSq, hmul]

/-- When `q.normSq = 1`, `biquatLorentzMap q` preserves the complex reduced norm `x.normSq`. -/
theorem normSq_biquatLorentzMap_of_normSq_eq_one {q : ℍ[ℂ]} (hq : q.normSq = 1) (x : ℍ[ℂ]) :
    (biquatLorentzMap q x).normSq = x.normSq := by
  rw [normSq_biquatLorentzMap, hq, map_one, Complex.ofReal_one, one_mul]

/-- When $q = \pm q^*$ (`q = complexConj q ∨ q = -complexConj q`) and `hermitianNormSq q = 1`,
`biquatLorentzMap q` preserves the complex reduced norm `x.normSq`. -/
theorem normSq_biquatLorentzMap_of_eq_or_eq_neg_complexConj {q : ℍ[ℂ]}
    (hq : q = complexConj q ∨ q = -complexConj q) (hN : hermitianNormSq q = 1) (x : ℍ[ℂ]) :
    (biquatLorentzMap q x).normSq = x.normSq := by
  have h1 : q * hermitianConj q = 1 := by
    rw [mul_hermitianConj_of_eq_or_eq_neg_complexConj hq, hN, Complex.ofReal_one, coe_one]
  have hnorm : (Complex.normSq q.normSq : ℂ) = 1 := by
    have hn := congrArg (fun p : ℍ[ℂ] ↦ p.normSq) h1
    simp only [map_mul, normSq_hermitianConj, map_one] at hn
    have hm := (Complex.mul_conj q.normSq).symm
    rw [← Complex.star_def] at hm
    exact hm.trans hn
  rw [normSq_biquatLorentzMap, hnorm, one_mul]

/-- Composition law for `biquatLorentzMap`:
`biquatLorentzMap q₂ (biquatLorentzMap q₁ x) = biquatLorentzMap (q₁ * q₂) x`. -/
theorem biquatLorentzMap_biquatLorentzMap (q₁ q₂ x : ℍ[ℂ]) :
    biquatLorentzMap q₂ (biquatLorentzMap q₁ x) = biquatLorentzMap (q₁ * q₂) x := by
  rw [biquatLorentzMap_apply, biquatLorentzMap_apply, biquatLorentzMap_apply, hermitianConj_mul]
  simp only [mul_assoc]

/-- A biquaternion `q : ℍ[ℂ]` has unit complex reduced norm (`q.normSq = 1`) if and only if its
Pauli matrix image `biquatToPauliMatrix q` has determinant `1` ($\mathrm{SL}(2, \mathbb{C})$). -/
theorem normSq_eq_one_iff_det_biquatToPauliMatrix_eq_one (q : ℍ[ℂ]) :
    q.normSq = 1 ↔ (biquatToPauliMatrix q).det = 1 := by
  rw [det_biquatToPauliMatrix]

/-- On spacetime events satisfying $\overline{x} = x^*$ (`star x = complexConj x`, equivalently
$x^\dagger = x$), the complex reduced norm `x.normSq` equals the real Minkowski quadratic form
`x.re.re ^ 2 - (x.imI.im ^ 2 + x.imJ.im ^ 2 + x.imK.im ^ 2)`. -/
theorem re_normSq_eq_minkowski_of_star_eq_complexConj {x : ℍ[ℂ]}
    (hx : star x = complexConj x) :
    x.normSq = ((x.re.re ^ 2 - (x.imI.im ^ 2 + x.imJ.im ^ 2 + x.imK.im ^ 2) : ℝ) : ℂ) := by
  have hre : x.re.im = 0 := by
    have h0 : x.re.im = -x.re.im := by simpa using congrArg (fun q : ℍ[ℂ] ↦ q.re.im) hx
    linarith
  have hI : x.imI.re = 0 := by
    have h0 : -x.imI.re = x.imI.re := by simpa using congrArg (fun q : ℍ[ℂ] ↦ q.imI.re) hx
    linarith
  have hJ : x.imJ.re = 0 := by
    have h0 : -x.imJ.re = x.imJ.re := by simpa using congrArg (fun q : ℍ[ℂ] ↦ q.imJ.re) hx
    linarith
  have hK : x.imK.re = 0 := by
    have h0 : -x.imK.re = x.imK.re := by simpa using congrArg (fun q : ℍ[ℂ] ↦ q.imK.re) hx
    linarith
  rw [normSq_def']
  apply Complex.ext
  · simp [sq, Complex.mul_re, hre, hI, hJ, hK]; ring
  · simp [sq, Complex.mul_im, hre, hI, hJ, hK]

/-- Normalizing by the Hermitian norm `hermitianNormSq q = 1` alone does not make
`biquatLorentzMap q` preserve the Minkowski reduced norm `normSq`: for
`q = ⟨(1 / √2 : ℂ), Complex.I / √2, 0, 0⟩`, `hermitianNormSq q = 1` whereas
`(biquatLorentzMap q 1).normSq = 0 ≠ (1 : ℍ[ℂ]).normSq`, confirming that the Lorentz condition in
$\phi(x) = q^\dagger x q$ requires `q.normSq = 1` ($\mathrm{SL}(2, \mathbb{C})$). -/
theorem exists_hermitianNormSq_eq_one_biquatLorentzMap_normSq_ne :
    ∃ q : ℍ[ℂ], hermitianNormSq q = 1 ∧ (biquatLorentzMap q 1).normSq ≠ (1 : ℍ[ℂ]).normSq := by
  let s : ℝ := 1 / √2
  have hs2 : s ^ 2 = 1 / 2 := by
    dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨⟨(s : ℂ), Complex.I * (s : ℂ), 0, 0⟩, ?_, ?_⟩
  · rw [hermitianNormSq_eq_normSq_add]
    simp only [Complex.normSq_ofReal, map_mul, Complex.normSq_I, one_mul, map_zero, add_zero]
    linarith [hs2]
  · rw [normSq_biquatLorentzMap, map_one, mul_one]
    have hq0 : Quaternion.normSq (⟨(s : ℂ), Complex.I * (s : ℂ), 0, 0⟩ : ℍ[ℂ]) = 0 := by
      rw [normSq_def']; simp [mul_pow, Complex.I_sq]
    rw [hq0, map_zero, Complex.ofReal_zero]; exact zero_ne_one

end BiquatLorentzTransformation

/-! ### 3. Complex-angle plane rotations and $\mu(x) = \overline{q} x q$ -/

section BiquatComplexAngleRotation

private lemma cos_add_sin_smul_mul_complex (U : ℍ[ℂ]) (z : ℂ) (x : ℍ[ℂ]) :
    ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • U) * x =
      Complex.cos z • x + Complex.sin z • (U * x) := by
  rw [add_mul, coe_mul_eq_smul, Algebra.smul_mul_assoc]

/-- Action of $q = \cos z + U\sin z \in \mathbb{H}[\mathbb{C}]$ on $U x$ for a unit pure
biquaternion `U : ℍ[ℂ]` (`U.IsUnitPure`): $q(U x) = (U x)\cos z - x\sin z$. -/
theorem cos_add_sin_smul_mul_mul_complex_of_isUnitPure {U : ℍ[ℂ]} (hU : U.IsUnitPure) (z : ℂ)
    (x : ℍ[ℂ]) :
    ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • U) * (U * x) =
      Complex.cos z • (U * x) - Complex.sin z • x := by
  have hU_mul : U * (U * x) = -x := by rw [← mul_assoc, ← sq, hU.sq_eq_neg_one, neg_one_mul]
  rw [cos_add_sin_smul_mul_complex, hU_mul, smul_neg, sub_eq_add_neg]

/-- Action of $q = \cos z + U\sin z \in \mathbb{H}[\mathbb{C}]$ on the basis pair `(x, U * x)` for
a unit pure biquaternion `U : ℍ[ℂ]` (`U.IsUnitPure`). -/
theorem cos_add_sin_smul_mul_plane_complex_of_isUnitPure {U : ℍ[ℂ]} (hU : U.IsUnitPure) (z : ℂ)
    (x : ℍ[ℂ]) :
    ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • U) * x =
        Complex.cos z • x + Complex.sin z • (U * x) ∧
      ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • U) * (U * x) =
        Complex.cos z • (U * x) - Complex.sin z • x :=
  ⟨cos_add_sin_smul_mul_complex U z x, cos_add_sin_smul_mul_mul_complex_of_isUnitPure hU z x⟩

/-- Complex-angle plane rotation of `a • x + b • (U * x)` under left multiplication by
$q = \cos z + U\sin z \in \mathbb{H}[\mathbb{C}]$ for unit pure `U`. -/
theorem cos_add_sin_smul_mul_plane_comb_complex_of_isUnitPure {U : ℍ[ℂ]} (hU : U.IsUnitPure)
    (z a b : ℂ) (x : ℍ[ℂ]) :
    ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • U) * (a • x + b • (U * x)) =
      (a * Complex.cos z - b * Complex.sin z) • x +
        (a * Complex.sin z + b * Complex.cos z) • (U * x) := by
  rw [mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, cos_add_sin_smul_mul_complex,
    cos_add_sin_smul_mul_mul_complex_of_isUnitPure hU]
  module

/-- For any pure biquaternion `U : ℍ[ℂ]` (`U.IsPure`) and `x : ℍ[ℂ]`, `x` and `U * x` are
orthogonal with respect to the quaternionic bilinear inner product `quatInner`
(`quatInner x (U * x) = 0`). -/
theorem quatInner_mul_left_complex_of_isPure {U : ℍ[ℂ]} (hU : U.IsPure) (x : ℍ[ℂ]) :
    quatInner x (U * x) = 0 := by
  have hmul : x * star (U * x) = -(x * star x * U) := by
    rw [star_mul, hU.star_eq_neg, mul_neg, mul_neg, ← mul_assoc]
  rw [quatInner_def, hmul, self_mul_star, coe_mul_eq_smul, re_neg, re_smul, hU.re_eq_zero,
    smul_zero, neg_zero]

/-- Complex-angle rotation by `+z` in the `(1, U)` plane under left multiplication by
$q = \cos z + U\sin z \in \mathbb{H}[\mathbb{C}]$ for unit pure `U`. -/
theorem cos_add_sin_smul_mul_one_add_smul_complex_of_isUnitPure {U : ℍ[ℂ]} (hU : U.IsUnitPure)
    (z a b : ℂ) :
    ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • U) * (a • (1 : ℍ[ℂ]) + b • U) =
      (a * Complex.cos z - b * Complex.sin z) • (1 : ℍ[ℂ]) +
        (a * Complex.sin z + b * Complex.cos z) • U := by
  simpa only [mul_one] using cos_add_sin_smul_mul_plane_comb_complex_of_isUnitPure hU z a b 1

/-- Complex-angle rotation by `+z` in the `(1, U)` plane under right multiplication by
$q = \cos z + U\sin z \in \mathbb{H}[\mathbb{C}]$ for unit pure `U`. -/
theorem one_add_smul_mul_cos_add_sin_smul_complex_of_isUnitPure {U : ℍ[ℂ]} (hU : U.IsUnitPure)
    (z a b : ℂ) :
    (a • (1 : ℍ[ℂ]) + b • U) * ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • U) =
      (a * Complex.cos z - b * Complex.sin z) • (1 : ℍ[ℂ]) +
        (a * Complex.sin z + b * Complex.cos z) • U := by
  have h1 : (1 : ℍ[ℂ]) * ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • U) =
      Complex.cos z • (1 : ℍ[ℂ]) + Complex.sin z • U := by ext <;> simp
  have hU_mul : U * ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • U) =
      -Complex.sin z • (1 : ℍ[ℂ]) + Complex.cos z • U := by
    rw [mul_add, mul_coe_eq_smul, Algebra.mul_smul_comm, ← sq, hU.sq_eq_neg_one, smul_neg,
      neg_smul, add_comm]
  rw [add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, h1, hU_mul]
  module

/-- In a right-handed real pure frame `IsRightHandedPureFrame v w u`, the embedded biquaternions
`toComplex v, toComplex w, toComplex u` satisfy the cyclic Hamilton product relations. -/
theorem IsRightHandedPureFrame.toComplex_mul_relations {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) :
    toComplex u * toComplex v = toComplex w ∧
      toComplex v * toComplex u = -toComplex w ∧
      toComplex u * toComplex w = -toComplex v ∧
      toComplex w * toComplex u = toComplex v ∧
      toComplex v * toComplex w = toComplex u ∧
      toComplex w * toComplex v = -toComplex u :=
  ⟨by rw [← map_mul, h.u_mul_v], by rw [← map_mul, h.v_mul_u, map_neg],
   by rw [← map_mul, h.u_mul_w, map_neg], by rw [← map_mul, h.w_mul_u],
   by rw [← map_mul, h.v_mul_w], by rw [← map_mul, h.w_mul_v, map_neg]⟩

/-- Left multiplication by `((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u)` rotates
`toComplex v` to `Complex.cos z • toComplex v + Complex.sin z • toComplex w` through complex angle
`+z`. -/
theorem IsRightHandedPureFrame.complex_cos_add_sin_smul_mul_v {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (z : ℂ) :
    ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u) * toComplex v =
      Complex.cos z • toComplex v + Complex.sin z • toComplex w := by
  rw [cos_add_sin_smul_mul_complex, ← map_mul, h.u_mul_v]

/-- Left multiplication by `((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u)` rotates
`toComplex w` to `-Complex.sin z • toComplex v + Complex.cos z • toComplex w` through complex angle
`+z`. -/
theorem IsRightHandedPureFrame.complex_cos_add_sin_smul_mul_w {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (z : ℂ) :
    ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u) * toComplex w =
      -Complex.sin z • toComplex v + Complex.cos z • toComplex w := by
  rw [cos_add_sin_smul_mul_complex, ← map_mul, h.u_mul_w, map_neg, smul_neg, neg_smul, add_comm]

/-- Left multiplication by `((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u)` rotates
`a • toComplex v + b • toComplex w` in the `(toComplex v, toComplex w)` plane through complex angle
`+z`. -/
theorem IsRightHandedPureFrame.complex_cos_add_sin_smul_mul_vw_comb {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (z a b : ℂ) :
    ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u) *
        (a • toComplex v + b • toComplex w) =
      (a * Complex.cos z - b * Complex.sin z) • toComplex v +
        (a * Complex.sin z + b * Complex.cos z) • toComplex w := by
  rw [mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, h.complex_cos_add_sin_smul_mul_v,
    h.complex_cos_add_sin_smul_mul_w]
  module

/-- Right multiplication by `((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u)` rotates
`toComplex v` to `Complex.cos z • toComplex v - Complex.sin z • toComplex w` through complex angle
`-z`. -/
theorem IsRightHandedPureFrame.v_mul_complex_cos_add_sin_smul {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (z : ℂ) :
    toComplex v * ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u) =
      Complex.cos z • toComplex v - Complex.sin z • toComplex w := by
  rw [mul_add, mul_coe_eq_smul, Algebra.mul_smul_comm, ← map_mul, h.v_mul_u, map_neg, smul_neg,
    sub_eq_add_neg]

/-- Right multiplication by `((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u)` rotates
`toComplex w` to `Complex.sin z • toComplex v + Complex.cos z • toComplex w` through complex angle
`-z`. -/
theorem IsRightHandedPureFrame.w_mul_complex_cos_add_sin_smul {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (z : ℂ) :
    toComplex w * ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u) =
      Complex.sin z • toComplex v + Complex.cos z • toComplex w := by
  rw [mul_add, mul_coe_eq_smul, Algebra.mul_smul_comm, ← map_mul, h.w_mul_u, add_comm]

/-- Right multiplication by `((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u)` rotates
`a • toComplex v + b • toComplex w` in the `(toComplex v, toComplex w)` plane through complex angle
`-z`. -/
theorem IsRightHandedPureFrame.vw_comb_mul_complex_cos_add_sin_smul {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (z a b : ℂ) :
    (a • toComplex v + b • toComplex w) *
        ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u) =
      (a * Complex.cos z + b * Complex.sin z) • toComplex v +
        (-a * Complex.sin z + b * Complex.cos z) • toComplex w := by
  rw [add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, h.v_mul_complex_cos_add_sin_smul,
    h.w_mul_complex_cos_add_sin_smul]
  module

/-- The biquaternion complex-angle rotation map $\mu(x) = \overline{q} x q$ on `ℍ[ℂ]`. -/
def biquatComplexRot (q x : ℍ[ℂ]) : ℍ[ℂ] := star q * x * q

/-- Explicit defining formula for `biquatComplexRot`. -/
theorem biquatComplexRot_def (q x : ℍ[ℂ]) : biquatComplexRot q x = star q * x * q := by rfl

/-- Evaluation of `biquatComplexRot` as `star q * x * q`. -/
@[simp, grind =]
theorem biquatComplexRot_apply (q x : ℍ[ℂ]) : biquatComplexRot q x = star q * x * q := by rfl

/-- Conjugating `q` swaps `biquatComplexRot` (`star q * x * q`) and `biquatSpatialRot`
(`q * x * star q`). -/
@[grind =]
theorem biquatComplexRot_star (q x : ℍ[ℂ]) :
    biquatComplexRot (star q) x = biquatSpatialRot q x := by
  rw [biquatComplexRot_apply, star_star, biquatSpatialRot_apply]

/-- For a unit pure biquaternion `U : ℍ[ℂ]` (`U.IsUnitPure`), the quaternionic conjugate of
`(Complex.cos z : ℍ[ℂ]) + Complex.sin z • U` is
`(Complex.cos (-z) : ℍ[ℂ]) + Complex.sin (-z) • U`. -/
theorem star_cos_add_sin_smul_complex_of_isUnitPure {U : ℍ[ℂ]} (hU : U.IsUnitPure) (z : ℂ) :
    star ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • U) =
      (Complex.cos (-z) : ℍ[ℂ]) + Complex.sin (-z) • U := by
  rw [hU.isPure.star_coe_add_smul, Complex.cos_neg, Complex.sin_neg, neg_smul, sub_eq_add_neg]

/-- The map `biquatComplexRot` fixes every element `a • (1 : ℍ[ℂ]) + b • U` in the `(1, U)` axis
plane pointwise for unit pure `U`. -/
theorem biquatComplexRot_one_add_smul_of_isUnitPure {U : ℍ[ℂ]} (hU : U.IsUnitPure) (z a b : ℂ) :
    biquatComplexRot ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • U) (a • (1 : ℍ[ℂ]) + b • U) =
      a • (1 : ℍ[ℂ]) + b • U := by
  have hcs : Complex.cos z ^ 2 + Complex.sin z ^ 2 = 1 := Complex.cos_sq_add_sin_sq z
  rw [biquatComplexRot_apply, star_cos_add_sin_smul_complex_of_isUnitPure hU,
    cos_add_sin_smul_mul_one_add_smul_complex_of_isUnitPure hU (-z),
    one_add_smul_mul_cos_add_sin_smul_complex_of_isUnitPure hU z, Complex.cos_neg, Complex.sin_neg]
  have h1 : (a * Complex.cos z - b * -Complex.sin z) * Complex.cos z -
      (a * -Complex.sin z + b * Complex.cos z) * Complex.sin z = a := by
    linear_combination a * hcs
  have h2 : (a * Complex.cos z - b * -Complex.sin z) * Complex.sin z +
      (a * -Complex.sin z + b * Complex.cos z) * Complex.cos z = b := by
    linear_combination b * hcs
  rw [h1, h2]

/-- The map `biquatSpatialRot` fixes every element `a • (1 : ℍ[ℂ]) + b • U` in the `(1, U)` axis
plane pointwise for unit pure `U`. -/
theorem biquatSpatialRot_one_add_smul_of_isUnitPure {U : ℍ[ℂ]} (hU : U.IsUnitPure) (z a b : ℂ) :
    biquatSpatialRot ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • U) (a • (1 : ℍ[ℂ]) + b • U) =
      a • (1 : ℍ[ℂ]) + b • U := by
  rw [← biquatComplexRot_star, star_cos_add_sin_smul_complex_of_isUnitPure hU,
    biquatComplexRot_one_add_smul_of_isUnitPure hU (-z)]

/-- In a right-handed pure frame `(v, w, u)`, `biquatComplexRot` fixes every element
`a • (1 : ℍ[ℂ]) + b • toComplex u` in the `(1, toComplex u)` axis plane. -/
theorem IsRightHandedPureFrame.biquatComplexRot_one_add_smul {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (z a b : ℂ) :
    biquatComplexRot ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u)
        (a • (1 : ℍ[ℂ]) + b • toComplex u) =
      a • (1 : ℍ[ℂ]) + b • toComplex u :=
  biquatComplexRot_one_add_smul_of_isUnitPure h.isUnitPure_u.toComplex z a b

/-- In a right-handed pure frame `(v, w, u)`, `biquatComplexRot` rotates elements
`a • toComplex v + b • toComplex w` in the `(toComplex v, toComplex w)` plane through complex angle
`-2 * z` (clockwise by `2 * z`). -/
theorem IsRightHandedPureFrame.biquatComplexRot_vw_comb {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (z a b : ℂ) :
    biquatComplexRot ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u)
        (a • toComplex v + b • toComplex w) =
      (a * Complex.cos (2 * z) + b * Complex.sin (2 * z)) • toComplex v +
        (-a * Complex.sin (2 * z) + b * Complex.cos (2 * z)) • toComplex w := by
  rw [biquatComplexRot_apply, star_cos_add_sin_smul_complex_of_isUnitPure h.isUnitPure_u.toComplex,
    h.complex_cos_add_sin_smul_mul_vw_comb (-z), h.vw_comb_mul_complex_cos_add_sin_smul z,
    Complex.cos_neg, Complex.sin_neg, Complex.cos_two_mul' z, Complex.sin_two_mul z]
  module

/-- Action of `biquatComplexRot` on `toComplex v`:
`biquatComplexRot q (toComplex v) = Complex.cos (2 * z) • toComplex v - Complex.sin (2 * z) •
toComplex w` (rotation by complex angle `-2 * z`). -/
theorem IsRightHandedPureFrame.biquatComplexRot_v {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (z : ℂ) :
    biquatComplexRot ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u) (toComplex v) =
      Complex.cos (2 * z) • toComplex v - Complex.sin (2 * z) • toComplex w := by
  simpa [sub_eq_add_neg] using h.biquatComplexRot_vw_comb z 1 0

/-- Action of `biquatComplexRot` on `toComplex w`:
`biquatComplexRot q (toComplex w) = Complex.sin (2 * z) • toComplex v + Complex.cos (2 * z) •
toComplex w` (rotation by complex angle `-2 * z`). -/
theorem IsRightHandedPureFrame.biquatComplexRot_w {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (z : ℂ) :
    biquatComplexRot ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u) (toComplex w) =
      Complex.sin (2 * z) • toComplex v + Complex.cos (2 * z) • toComplex w := by
  simpa using h.biquatComplexRot_vw_comb z 0 1

/-- In contrast to `biquatComplexRot`, the opposite-order conjugation `biquatSpatialRot` rotates
elements `a • toComplex v + b • toComplex w` in the `(toComplex v, toComplex w)` plane through
complex angle `+2 * z` (counterclockwise by `2 * z`). -/
theorem IsRightHandedPureFrame.biquatSpatialRot_vw_comb {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (z a b : ℂ) :
    biquatSpatialRot ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u)
        (a • toComplex v + b • toComplex w) =
      (a * Complex.cos (2 * z) - b * Complex.sin (2 * z)) • toComplex v +
        (a * Complex.sin (2 * z) + b * Complex.cos (2 * z)) • toComplex w := by
  rw [← biquatComplexRot_star, star_cos_add_sin_smul_complex_of_isUnitPure h.isUnitPure_u.toComplex,
    h.biquatComplexRot_vw_comb (-z), mul_neg, Complex.cos_neg, Complex.sin_neg]
  module

/-- Action of `biquatSpatialRot` on `toComplex v`:
`biquatSpatialRot q (toComplex v) = Complex.cos (2 * z) • toComplex v + Complex.sin (2 * z) •
toComplex w` (rotation by complex angle `+2 * z`). -/
theorem IsRightHandedPureFrame.biquatSpatialRot_v {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (z : ℂ) :
    biquatSpatialRot ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u) (toComplex v) =
      Complex.cos (2 * z) • toComplex v + Complex.sin (2 * z) • toComplex w := by
  simpa using h.biquatSpatialRot_vw_comb z 1 0

/-- Action of `biquatSpatialRot` on `toComplex w`:
`biquatSpatialRot q (toComplex w) = -Complex.sin (2 * z) • toComplex v + Complex.cos (2 * z) •
toComplex w` (rotation by complex angle `+2 * z`). -/
theorem IsRightHandedPureFrame.biquatSpatialRot_w {v w u : ℍ[ℝ]}
    (h : IsRightHandedPureFrame v w u) (z : ℂ) :
    biquatSpatialRot ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u) (toComplex w) =
      -Complex.sin (2 * z) • toComplex v + Complex.cos (2 * z) • toComplex w := by
  simpa using h.biquatSpatialRot_vw_comb z 0 1

/-- Complex-angle rotors `(Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u` satisfy
`normSq = 1` rather than `hermitianNormSq = 1` for nonreal angles: at `u = basisI ℝ` and
`z = Complex.I`, the complex reduced norm is `1` while `hermitianNormSq` exceeds `1`. -/
theorem exists_normSq_eq_one_hermitianNormSq_ne_one :
    ∃ (u : ℍ[ℝ]) (z : ℂ),
      u.IsUnitPure ∧
      ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u).normSq = 1 ∧
      hermitianNormSq ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • toComplex u) ≠ 1 := by
  refine ⟨basisI ℝ, Complex.I, isUnitPure_basisI, ?_, ?_⟩
  · rw [isUnitPure_basisI.toComplex.isPureRootNegOne.normSq_coe_add_smul, Complex.cos_sq_add_sin_sq]
  · have hcos : Complex.cos Complex.I = (Real.cosh 1 : ℂ) := by simpa using Complex.cos_mul_I 1
    have hsin : Complex.sin Complex.I = (Real.sinh 1 : ℂ) * Complex.I := by
      simpa using Complex.sin_mul_I 1
    rw [hermitianNormSq_eq_normSq_add]
    simp only [toComplex_basisI, hcos, hsin, re_add, imI_add, imJ_add, imK_add, re_coe, imI_coe,
      imJ_coe, imK_coe, re_smul, imI_smul, imJ_smul, imK_smul, re_basisI, imI_basisI, imJ_basisI,
      imK_basisI, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Complex.normSq_ofReal,
      map_mul, Complex.normSq_I, map_zero]
    have hsinh : Real.sinh 1 ≠ 0 := by
      rw [Real.sinh_eq]
      have hgt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have hsq_pos : 0 < Real.sinh 1 ^ 2 := sq_pos_of_ne_zero hsinh
    have hcosh_sq : Real.cosh 1 ^ 2 = 1 + Real.sinh 1 ^ 2 := Real.cosh_sq' 1
    nlinarith

end BiquatComplexAngleRotation

end Papers.arxiv_2111_05640

end
