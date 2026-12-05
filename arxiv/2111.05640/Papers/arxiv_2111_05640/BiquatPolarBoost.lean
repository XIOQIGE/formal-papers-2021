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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Complex Polar Form and Boost Parameterization on Biquaternions

This module formalizes Section 2.2 (Eqs. (21)–(23), lines 224–239) of Lidia Obojska, *"A
Quaternionic Map Causing Bipartite Entanglement"* (`arXiv:2111.05640v1`), under standard Lean
axioms:

1. **Complex polar identities (`u.IsUnitPure`)**: scalar part, pure imaginary part, and complex
   reduced norm formulas for $s(\cos z + u \sin z)$ in `ℍ[ℂ]`.
2. **Complex polar decomposition and isotropic-cone obstruction (Eq. (21),
   ``, lines 224–229)**: existence (`exists_polarForm_of_normSq_ne_zero`,
   `exists_polarForm_of_im_eq_zero`), breakdown on `q.im.normSq = 0 ∧ q.im ≠ 0`
   (`not_exists_polarForm_of_normSq_im_eq_zero`, `exists_not_polarForm_biquat`,
   `exists_isUnit_not_polarForm_biquat`), and `exists_polarForm_iff_of_normSq_ne_zero`.
3. **Boost condition $\overline{q} = q^*$ and hyperbolic parameterization (Eqs. (22)–(23),
   lines 231–239)**: characterizations of $\overline{q} = q^*$ (`star_eq_complexConj_iff`,
   `star_eq_complexConj_iff_eq_re_add_I_smul`, `hermitianConj_eq_self_iff_star_eq_complexConj`),
   Lorentz reduced norm (`normSq_of_star_eq_complexConj`), hyperbolic bridges (`cos_I_mul_half`,
   `sin_I_mul_half`), `boostPolar`, converse parameterization
   `exists_boostPolar_of_star_eq_complexConj`, Eqs. (22)–(23) cosine/sine quotient identities, and
   erratum counterexamples.

## Source correspondence & errata

* `OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex` (Section 2.2,
  lines 224–239 of `arXiv:2111.05640v1`): Eq. (21) (`exists_polarForm_of_normSq_ne_zero`,
  `exists_polarForm_iff_of_normSq_ne_zero`, `not_exists_polarForm_of_normSq_im_eq_zero`) and
  Eqs. (22)–(23) (`boostPolar`, `re_div_boostPolar_of_isUnitPure`,
  `sqrt_inner_imagPart_div_boostPolar_of_isUnitPure`,
  `I_mul_sqrt_inner_imagPart_div_boostPolar_of_isUnitPure`,
  `I_mul_sqrt_inner_imagPart_div_boostPolar_neg_of_isUnitPure`,
  `exists_boostPolar_of_star_eq_complexConj`).
* **Isotropic cone exception in Eq. (21) (lines 224–229, `arXiv:2111.05640v1`)**: Nonzero isotropic
  pure parts (`q.im.normSq = 0 ∧ q.im ≠ 0`) admit no unit-pure polar representation, even when
  `q.normSq = 1` (`exists_not_polarForm_biquat`, `exists_isUnit_not_polarForm_biquat`).
* **Missing $i$ factor and sign branch in Eq. (23) (line 237, `arXiv:2111.05640v1`)**: The real
  quotient $\sqrt{\langle\underline{\beta}\mid\underline{\beta}\rangle} / s = |\sinh(\theta / 2)|$
  omits $i$ (`exists_sqrt_inner_imagPart_div_ne_I_mul_sinh`); multiplying by $i$ gives
  $+\sin(i\theta / 2)$ for $\sinh(\theta / 2) \ge 0$ and $-\sin(i\theta / 2)$ for
  $\sinh(\theta / 2) \le 0$ (`exists_I_mul_sqrt_inner_imagPart_div_ne_sin_of_neg`).
-/

public section

namespace Papers.arxiv_2111_05640

open Quaternion
open scoped Matrix Quaternion RealInnerProductSpace TensorProduct

/-! ### 1. Complex polar identities and isotropic-cone obstruction -/

section ComplexPolarForm

/-- Scalar part of $s(\cos z + u \sin z)$ for unit pure $u \in \mathbb{H}[\mathbb{C}]$. -/
theorem re_smul_cos_add_sin_smul_complex_of_isUnitPure {u : ℍ[ℂ]} (hu : u.IsUnitPure) (s z : ℂ) :
    (s • ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • u)).re = s * Complex.cos z := by
  rw [re_smul, hu.isPure.re_coe_add_smul, smul_eq_mul]

/-- Pure imaginary part of $s(\cos z + u \sin z)$ for unit pure $u \in \mathbb{H}[\mathbb{C}]$. -/
theorem im_smul_cos_add_sin_smul_complex_of_isUnitPure {u : ℍ[ℂ]} (hu : u.IsUnitPure) (s z : ℂ) :
    (s • ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • u)).im = (s * Complex.sin z) • u := by
  rw [im_smul, hu.isPure.im_coe_add_smul, smul_smul]

/-- Complex reduced norm of $\cos z + u \sin z$ equals $1$ for unit pure $u$. -/
theorem normSq_cos_add_sin_smul_of_isUnitPure {u : ℍ[ℂ]} (hu : u.IsUnitPure) (z : ℂ) :
    ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • u).normSq = 1 := by
  rw [hu.isPureRootNegOne.normSq_coe_add_smul, Complex.cos_sq_add_sin_sq]

/-- Complex reduced norm of $s(\cos z + u \sin z)$ equals $s^2$ for unit pure $u$. -/
theorem normSq_smul_cos_add_sin_smul_complex_of_isUnitPure {u : ℍ[ℂ]} (hu : u.IsUnitPure)
    (s z : ℂ) :
    (s • ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • u)).normSq = s ^ 2 := by
  rw [normSq_smul, normSq_cos_add_sin_smul_of_isUnitPure hu, mul_one]

/-- Complex reduced norm of the pure imaginary part of $s(\cos z + u \sin z)$ equals
$(s \sin z)^2$ for unit pure $u \in \mathbb{H}[\mathbb{C}]$. -/
theorem normSq_im_smul_cos_add_sin_smul_of_isUnitPure {u : ℍ[ℂ]} (hu : u.IsUnitPure) (s z : ℂ) :
    (s • ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • u)).im.normSq = (s * Complex.sin z) ^ 2 := by
  rw [im_smul_cos_add_sin_smul_complex_of_isUnitPure hu, normSq_smul, hu.normSq_eq_one, mul_one]

/-- Existence of the complex polar form $q = s(\cos z + u \sin z)$ with $s^2 = q.\mathrm{normSq}$,
$u.\mathrm{IsUnitPure}$, and $u^2 = -1$ on the non-isotropic locus (`q.normSq ≠ 0` and
`q.im.normSq ≠ 0`). -/
theorem exists_polarForm_of_normSq_ne_zero {q : ℍ[ℂ]} (hq : q.normSq ≠ 0) (him : q.im.normSq ≠ 0) :
    ∃ (s z : ℂ) (u : ℍ[ℂ]),
      s ^ 2 = q.normSq ∧ u.IsUnitPure ∧ u ^ 2 = -1 ∧
        q = s • ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • u) := by
  let s : ℂ := q.normSq ^ ((2 : ℂ)⁻¹)
  have hs_sq : s ^ 2 = q.normSq := Complex.cpow_nat_inv_pow q.normSq two_ne_zero
  have hs0 : s ≠ 0 := fun h0 ↦ hq (by rw [← hs_sq, h0, zero_pow two_ne_zero])
  let b : ℂ := q.im.normSq ^ ((2 : ℂ)⁻¹)
  have hb_sq : b ^ 2 = q.im.normSq := Complex.cpow_nat_inv_pow q.im.normSq two_ne_zero
  have hb0 : b ≠ 0 := fun h0 ↦ him (by rw [← hb_sq, h0, zero_pow two_ne_zero])
  let u : ℍ[ℂ] := b⁻¹ • q.im
  have hu : u.IsUnitPure := isUnitPure_iff.mpr
    ⟨((isPure_im q).smul b⁻¹).re_eq_zero, by rw [normSq_smul, inv_pow, hb_sq, inv_mul_cancel₀ him]⟩
  have hdecomp : q = (q.re : ℍ[ℂ]) + b • u := by
    rw [smul_smul, mul_inv_cancel₀ hb0, one_smul, re_add_im]
  have hsum_sq : (q.re / s) ^ 2 + (b / s) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hu.isPureRootNegOne.normSq_coe_add_smul, ← hdecomp, hs_sq,
      div_self hq]
  obtain ⟨z₀, hz₀⟩ := Complex.cos_surjective (q.re / s)
  have hsin_sq : Complex.sin z₀ ^ 2 = (b / s) ^ 2 := by
    rw [Complex.sin_sq, hz₀]; linear_combination -hsum_sq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hsin | hsin
  · refine ⟨s, z₀, u, hs_sq, hu, hu.sq_eq_neg_one, ?_⟩
    rw [hz₀, hsin, smul_add, smul_coe, smul_smul, mul_div_cancel₀ _ hs0, mul_div_cancel₀ _ hs0,
      ← hdecomp]
  · refine ⟨s, -z₀, u, hs_sq, hu, hu.sq_eq_neg_one, ?_⟩
    rw [Complex.cos_neg, hz₀, Complex.sin_neg, hsin, neg_neg, smul_add, smul_coe, smul_smul,
      mul_div_cancel₀ _ hs0, mul_div_cancel₀ _ hs0, ← hdecomp]

/-- Every scalar biquaternion (`q.im = 0`) admits a complex polar decomposition with
$s = q.\mathrm{re}$, $z = 0$, and $u = \mathbf{i}$. -/
theorem exists_polarForm_of_im_eq_zero {q : ℍ[ℂ]} (him : q.im = 0) :
    ∃ (s z : ℂ) (u : ℍ[ℂ]),
      s ^ 2 = q.normSq ∧ u.IsUnitPure ∧ u ^ 2 = -1 ∧
        q = s • ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • u) := by
  have hq_eq : q = (q.re : ℍ[ℂ]) := by have h := (re_add_im q).symm; rwa [him, add_zero] at h
  refine ⟨q.re, 0, basisI ℂ, by conv_rhs => rw [hq_eq]; rw [normSq_coe],
    isUnitPure_basisI, isUnitPure_basisI.sq_eq_neg_one, ?_⟩
  rw [Complex.cos_zero, Complex.sin_zero, zero_smul, add_zero, coe_one, ← coe_mul_eq_smul,
    mul_one, ← hq_eq]

/-- Breakdown of the complex polar form $q = s(\cos z + u \sin z)$ on the nonzero isotropic pure
cone (`q.im.normSq = 0` and `q.im ≠ 0`). -/
theorem not_exists_polarForm_of_normSq_im_eq_zero {q : ℍ[ℂ]} (hn : q.im.normSq = 0)
    (hne : q.im ≠ 0) :
    ¬ ∃ (s z : ℂ) (u : ℍ[ℂ]),
      u.IsUnitPure ∧ q = s • ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • u) := by
  rintro ⟨s, z, u, hu, hq⟩
  exact not_exists_isRootNegOne_im_eq_smul_of_normSq_im_eq_zero hn hne
    ⟨s * Complex.sin z, u, hu.isPureRootNegOne.isRootNegOne,
      by rw [hq, im_smul_cos_add_sin_smul_complex_of_isUnitPure hu]⟩

/-- Necessary and sufficient condition for existence of a complex polar form on invertible
biquaternions (`q.normSq ≠ 0`): `q.im` does not lie on the nonzero isotropic cone. -/
theorem exists_polarForm_iff_of_normSq_ne_zero {q : ℍ[ℂ]} (hq : q.normSq ≠ 0) :
    (∃ (s z : ℂ) (u : ℍ[ℂ]),
      s ^ 2 = q.normSq ∧ u.IsUnitPure ∧ u ^ 2 = -1 ∧
        q = s • ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • u)) ↔
      (q.im.normSq = 0 → q.im = 0) := by
  refine ⟨fun ⟨s, z, u, _, hu, _, hq_eq⟩ hn ↦ ?_, fun him_imp ↦ ?_⟩
  · by_contra hne; exact not_exists_polarForm_of_normSq_im_eq_zero hn hne ⟨s, z, u, hu, hq_eq⟩
  · exact if hn : q.im.normSq = 0 then exists_polarForm_of_im_eq_zero (him_imp hn)
      else exists_polarForm_of_normSq_ne_zero hq hn

/-- There exists a biquaternion `q : ℍ[ℂ]` on the nonzero isotropic pure cone that admits no
complex polar decomposition $q = s(\cos z + u \sin z)$ with $u.\mathrm{IsUnitPure}$. -/
theorem exists_not_polarForm_biquat :
    ∃ q : ℍ[ℂ], ¬ ∃ (s z : ℂ) (u : ℍ[ℂ]),
      u.IsUnitPure ∧ q = s • ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • u) :=
  ⟨⟨0, 1, Complex.I, 0⟩, not_exists_polarForm_of_normSq_im_eq_zero (by simp [normSq_def'])
    (fun h ↦ one_ne_zero (congrArg QuaternionAlgebra.imI h))⟩

/-- Even among invertible biquaternions with `q.normSq = 1`, there exists `q : ℍ[ℂ]` whose pure
part is nonzero isotropic and therefore admits no complex polar decomposition. -/
theorem exists_isUnit_not_polarForm_biquat :
    ∃ q : ℍ[ℂ], q.normSq = 1 ∧ IsUnit q ∧ ¬ ∃ (s z : ℂ) (u : ℍ[ℂ]),
      u.IsUnitPure ∧ q = s • ((Complex.cos z : ℍ[ℂ]) + Complex.sin z • u) :=
  ⟨⟨1, 1, Complex.I, 0⟩, by simp [normSq_def'],
    by rw [isUnit_iff_normSq_ne_zero]; simp [normSq_def'],
    not_exists_polarForm_of_normSq_im_eq_zero (by simp [normSq_def'])
      (fun h ↦ one_ne_zero (congrArg QuaternionAlgebra.imI h))⟩

end ComplexPolarForm

/-! ### 2. Boost condition $\overline{q} = q^*$ and hyperbolic parameterization -/

section BoostPolarForm

/-- Characterization of $\overline{q} = q^*$ (`star q = complexConj q`): `q.re` is real and
`q.realPart` has vanishing pure part. -/
theorem star_eq_complexConj_iff (q : ℍ[ℂ]) :
    star q = complexConj q ↔ q.re.im = 0 ∧ q.realPart.im = 0 := by
  constructor
  · intro h
    have hre : q.re.im = -q.re.im := by simpa using congrArg (fun x : ℍ[ℂ] ↦ x.re.im) h
    have hI : -q.imI.re = q.imI.re := by simpa using congrArg (fun x : ℍ[ℂ] ↦ x.imI.re) h
    have hJ : -q.imJ.re = q.imJ.re := by simpa using congrArg (fun x : ℍ[ℂ] ↦ x.imJ.re) h
    have hK : -q.imK.re = q.imK.re := by simpa using congrArg (fun x : ℍ[ℂ] ↦ x.imK.re) h
    refine ⟨by linarith, ?_⟩
    ext <;> simp only [re_im, re_zero, imI_im, imJ_im, imK_im, imI_realPart, imJ_realPart,
      imK_realPart, imI_zero, imJ_zero, imK_zero] <;> linarith
  · rintro ⟨hre, hreal⟩
    have hI : q.imI.re = 0 := by simpa using congrArg QuaternionAlgebra.imI hreal
    have hJ : q.imJ.re = 0 := by simpa using congrArg QuaternionAlgebra.imJ hreal
    have hK : q.imK.re = 0 := by simpa using congrArg QuaternionAlgebra.imK hreal
    ext <;> apply Complex.ext <;> simp [hre, hI, hJ, hK]

/-- A biquaternion `q : ℍ[ℂ]` satisfies $\overline{q} = q^*$ if and only if
$q = \alpha \mathbf{1} + i \underline{\beta}$ with $\alpha = q.\mathrm{re}.\mathrm{re}$ and pure
$\underline{\beta} = q.\mathrm{imagPart}.\mathrm{im} \in \mathbb{H}[\mathbb{R}]$. -/
theorem star_eq_complexConj_iff_eq_re_add_I_smul (q : ℍ[ℂ]) :
    star q = complexConj q ↔
      q = ((q.re.re : ℂ) : ℍ[ℂ]) + Complex.I • toComplex q.imagPart.im := by
  rw [star_eq_complexConj_iff]
  refine ⟨fun ⟨hre, hreal⟩ ↦ ?_, fun h ↦ ⟨by simpa using congrArg (fun x : ℍ[ℂ] ↦ x.re.im) h, ?_⟩⟩
  · have hI : q.imI.re = 0 := by simpa using congrArg QuaternionAlgebra.imI hreal
    have hJ : q.imJ.re = 0 := by simpa using congrArg QuaternionAlgebra.imJ hreal
    have hK : q.imK.re = 0 := by simpa using congrArg QuaternionAlgebra.imK hreal
    ext <;> apply Complex.ext <;> simp [hre, hI, hJ, hK]
  · ext
    · rfl
    · simpa using congrArg (fun x : ℍ[ℂ] ↦ x.imI.re) h
    · simpa using congrArg (fun x : ℍ[ℂ] ↦ x.imJ.re) h
    · simpa using congrArg (fun x : ℍ[ℂ] ↦ x.imK.re) h

/-- A biquaternion is Hermitian self-adjoint (`hermitianConj q = q`) iff $\overline{q} = q^*$. -/
theorem hermitianConj_eq_self_iff_star_eq_complexConj (q : ℍ[ℂ]) :
    hermitianConj q = q ↔ star q = complexConj q := by
  rw [hermitianConj_def]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h, star_star]⟩
  conv_lhs => rw [← h]; rw [star_star]

/-- For any boost biquaternion satisfying $\overline{q} = q^*$, `q.normSq` equals the real Lorentz
quadratic form $\alpha^2 - \langle \underline{\beta} \mid \underline{\beta} \rangle$. -/
theorem normSq_of_star_eq_complexConj {q : ℍ[ℂ]} (hq : star q = complexConj q) :
    q.normSq = ((q.re.re ^ 2 - ⟪q.imagPart.im, q.imagPart.im⟫ : ℝ) : ℂ) := by
  conv_lhs => rw [(star_eq_complexConj_iff_eq_re_add_I_smul q).mp hq]
  rw [Quaternion.inner_self, normSq_def', normSq_def']
  simp only [re_add, imI_add, imJ_add, imK_add, re_coe, imI_coe, imJ_coe, imK_coe, re_smul,
    imI_smul, imJ_smul, imK_smul, re_toComplex, imI_toComplex, imJ_toComplex, imK_toComplex,
    re_im, imI_im, imJ_im, imK_im, smul_eq_mul, zero_add]
  push_cast; ring_nf; simp [Complex.I_sq]; ring

/-- For $\theta \in \mathbb{R}$, $\cos(i\theta / 2) = \cosh(\theta / 2)$. -/
theorem cos_I_mul_half (θ : ℝ) :
    Complex.cos (Complex.I * ((θ / 2 : ℝ) : ℂ)) = (Real.cosh (θ / 2) : ℂ) := by
  rw [mul_comm, Complex.cos_mul_I, Complex.ofReal_cosh]

/-- For $\theta \in \mathbb{R}$, $\sin(i\theta / 2) = i \sinh(\theta / 2)$. -/
theorem sin_I_mul_half (θ : ℝ) :
    Complex.sin (Complex.I * ((θ / 2 : ℝ) : ℂ)) = Complex.I * (Real.sinh (θ / 2) : ℂ) := by
  rw [mul_comm, Complex.sin_mul_I, Complex.ofReal_sinh, mul_comm]

/-- Boost biquaternion $q = s(\cos(i\theta / 2) + u\sin(i\theta / 2))$ associated to a real scale
$s \in \mathbb{R}$, rapidity $\theta \in \mathbb{R}$, and axis $u \in \mathbb{H}[\mathbb{R}]$. -/
noncomputable def boostPolar (s θ : ℝ) (u : ℍ[ℝ]) : ℍ[ℂ] :=
  (s : ℂ) • ((Complex.cos (Complex.I * ((θ / 2 : ℝ) : ℂ)) : ℍ[ℂ]) +
    Complex.sin (Complex.I * ((θ / 2 : ℝ) : ℂ)) • toComplex u)

/-- Defining formula for `boostPolar`. -/
theorem boostPolar_def (s θ : ℝ) (u : ℍ[ℝ]) :
    boostPolar s θ u = (s : ℂ) • ((Complex.cos (Complex.I * ((θ / 2 : ℝ) : ℂ)) : ℍ[ℂ]) +
      Complex.sin (Complex.I * ((θ / 2 : ℝ) : ℂ)) • toComplex u) := by rfl

/-- At zero scale `s = 0`, `boostPolar 0 θ u` vanishes. -/
@[simp, grind =] theorem boostPolar_zero_left (θ : ℝ) (u : ℍ[ℝ]) :
    boostPolar 0 θ u = 0 := by simp [boostPolar_def]

/-- At zero rapidity `θ = 0`, `boostPolar s 0 u` reduces to the real scalar `((s : ℂ) : ℍ[ℂ])`. -/
@[simp, grind =] theorem boostPolar_zero_angle (s : ℝ) (u : ℍ[ℝ]) :
    boostPolar s 0 u = ((s : ℂ) : ℍ[ℂ]) := by ext <;> simp [boostPolar_def]

/-- Expansion of `boostPolar s θ u` into its real scalar part $s \cosh(\theta / 2)$ and imaginary
pure vector part $i (s \sinh(\theta / 2)) u$. -/
theorem boostPolar_eq_coe_add_I_smul (s θ : ℝ) (u : ℍ[ℝ]) :
    boostPolar s θ u = (((s * Real.cosh (θ / 2) : ℝ) : ℂ) : ℍ[ℂ]) +
      Complex.I • toComplex ((s * Real.sinh (θ / 2)) • u) := by
  rw [boostPolar_def, cos_I_mul_half, sin_I_mul_half]; ext <;> simp <;> ring

/-- For unit pure $u \in \mathbb{H}[\mathbb{R}]$, `boostPolar s θ u` satisfies $\overline{q} = q^*$.
-/
theorem star_boostPolar_eq_complexConj_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (s θ : ℝ) :
    star (boostPolar s θ u) = complexConj (boostPolar s θ u) := by
  rw [boostPolar_eq_coe_add_I_smul]
  ext <;> simp [hu.isPure.re_eq_zero, -Complex.ofReal_cosh, -Complex.ofReal_sinh, mul_comm]

/-- For unit pure $u \in \mathbb{H}[\mathbb{R}]$, `(boostPolar s θ u).normSq` equals $s^2$. -/
@[grind =] theorem normSq_boostPolar_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (s θ : ℝ) :
    (boostPolar s θ u).normSq = ((s ^ 2 : ℝ) : ℂ) := by
  simpa [boostPolar_def] using normSq_smul_cos_add_sin_smul_complex_of_isUnitPure hu.toComplex
    (s : ℂ) (Complex.I * ((θ / 2 : ℝ) : ℂ))

/-- For unit pure $u \in \mathbb{H}[\mathbb{R}]$, `hermitianNormSq (boostPolar s θ u)` equals
$s^2 \cosh \theta$. -/
theorem hermitianNormSq_boostPolar_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (s θ : ℝ) :
    hermitianNormSq (boostPolar s θ u) = s ^ 2 * Real.cosh θ := by
  rw [hermitianNormSq_eq_realPart_normSq_add_imagPart_normSq, boostPolar_eq_coe_add_I_smul,
    realPart.map_add, imagPart.map_add, realPart_coe, imagPart_coe, realPart_I_smul,
    imagPart_I_smul, realPart_toComplex, imagPart_toComplex]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Quaternion.coe_zero, neg_zero, add_zero,
    zero_add, normSq_coe, normSq_smul, hu.normSq_eq_one, mul_one]
  have hcosh := Real.cosh_add (θ / 2) (θ / 2); rw [add_halves] at hcosh; rw [hcosh]; ring

/-- For unit pure $u \in \mathbb{H}[\mathbb{R}]$, `(boostPolar s θ u).re` equals
$s \cosh(\theta / 2)$. -/
@[grind =] theorem re_boostPolar_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (s θ : ℝ) :
    (boostPolar s θ u).re = ((s * Real.cosh (θ / 2) : ℝ) : ℂ) := by
  rw [boostPolar_def, re_smul_cos_add_sin_smul_complex_of_isUnitPure hu.toComplex, cos_I_mul_half,
    Complex.ofReal_mul]

/-- For unit pure $u \in \mathbb{H}[\mathbb{R}]$, `(boostPolar s θ u).imagPart.im` equals
$(s \sinh(\theta / 2)) u$. -/
@[grind =] theorem im_imagPart_boostPolar_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (s θ : ℝ) :
    (boostPolar s θ u).imagPart.im = (s * Real.sinh (θ / 2)) • u := by
  rw [boostPolar_eq_coe_add_I_smul]; ext <;> simp [hu.isPure.re_eq_zero]

/-- Hyperbolic cosine identity for `boostPolar`: for `s ≠ 0` and `hu : u.IsUnitPure`,
$\alpha / s = \cosh(\theta / 2) = \cos(i\theta / 2)$. -/
theorem re_div_boostPolar_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) {s : ℝ} (hs : s ≠ 0)
    (θ : ℝ) :
    (boostPolar s θ u).re / (s : ℂ) = (Real.cosh (θ / 2) : ℂ) ∧
      (boostPolar s θ u).re / (s : ℂ) = Complex.cos (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
  rw [re_boostPolar_of_isUnitPure hu, Complex.ofReal_mul,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs), cos_I_mul_half]; exact ⟨rfl, rfl⟩

/-- Real Euclidean norm quotient for the boost vector part: for `0 < s` and `hu : u.IsUnitPure`,
$\sqrt{\langle \underline{\beta} \mid \underline{\beta} \rangle} / s = |\sinh(\theta / 2)|$. -/
theorem sqrt_inner_imagPart_div_boostPolar_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) {s : ℝ}
    (hs : 0 < s) (θ : ℝ) :
    Real.sqrt ⟪(boostPolar s θ u).imagPart.im, (boostPolar s θ u).imagPart.im⟫ / s =
      |Real.sinh (θ / 2)| := by
  rw [im_imagPart_boostPolar_of_isUnitPure hu, real_inner_smul_left, real_inner_smul_right,
    Quaternion.inner_self, hu.normSq_eq_one, mul_one, ← sq, Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_pos hs, mul_div_cancel_left₀ _ hs.ne']

/-- Nonnegative-rapidity hyperbolic sine identity for `boostPolar`: for `0 < s`,
`0 ≤ Real.sinh (θ / 2)`, and `hu : u.IsUnitPure`,
$i \frac{\sqrt{\langle \underline{\beta} \mid \underline{\beta} \rangle}}{s} =
i \sinh\frac{\theta}{2} = \sin\left(i\frac{\theta}{2}\right)$. -/
theorem I_mul_sqrt_inner_imagPart_div_boostPolar_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure)
    {s : ℝ} (hs : 0 < s) {θ : ℝ} (hθ : 0 ≤ Real.sinh (θ / 2)) :
    Complex.I * ((Real.sqrt ⟪(boostPolar s θ u).imagPart.im,
        (boostPolar s θ u).imagPart.im⟫ / s : ℝ) : ℂ) =
      Complex.I * (Real.sinh (θ / 2) : ℂ) ∧
    Complex.I * ((Real.sqrt ⟪(boostPolar s θ u).imagPart.im,
        (boostPolar s θ u).imagPart.im⟫ / s : ℝ) : ℂ) =
      Complex.sin (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
  rw [sqrt_inner_imagPart_div_boostPolar_of_isUnitPure hu hs θ, abs_of_nonneg hθ, sin_I_mul_half]
  exact ⟨rfl, rfl⟩

/-- Nonpositive-rapidity hyperbolic sine identity for `boostPolar`: for `0 < s`,
`Real.sinh (θ / 2) ≤ 0`, and `hu : u.IsUnitPure`,
$i \frac{\sqrt{\langle \underline{\beta} \mid \underline{\beta} \rangle}}{s} =
-i \sinh\frac{\theta}{2} = -\sin\left(i\frac{\theta}{2}\right)$. -/
theorem I_mul_sqrt_inner_imagPart_div_boostPolar_neg_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure)
    {s : ℝ} (hs : 0 < s) {θ : ℝ} (hθ : Real.sinh (θ / 2) ≤ 0) :
    Complex.I * ((Real.sqrt ⟪(boostPolar s θ u).imagPart.im,
        (boostPolar s θ u).imagPart.im⟫ / s : ℝ) : ℂ) =
      -(Complex.I * (Real.sinh (θ / 2) : ℂ)) ∧
    Complex.I * ((Real.sqrt ⟪(boostPolar s θ u).imagPart.im,
        (boostPolar s θ u).imagPart.im⟫ / s : ℝ) : ℂ) =
      -Complex.sin (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
  rw [sqrt_inner_imagPart_div_boostPolar_of_isUnitPure hu hs θ, abs_of_nonpos hθ,
    Complex.ofReal_neg, mul_neg, sin_I_mul_half]
  exact ⟨rfl, rfl⟩

/-- Without the imaginary unit factor `Complex.I`, the real quotient
$\sqrt{\langle \underline{\beta} \mid \underline{\beta} \rangle} / s$ does not equal
$i \sinh(\theta / 2)$ for nonzero rapidity $\theta$. -/
theorem exists_sqrt_inner_imagPart_div_ne_I_mul_sinh :
    ∃ (s θ : ℝ) (u : ℍ[ℝ]), 0 < s ∧ 0 < θ ∧ u.IsUnitPure ∧
      ((Real.sqrt ⟪(boostPolar s θ u).imagPart.im,
        (boostPolar s θ u).imagPart.im⟫ / s : ℝ) : ℂ) ≠
        Complex.I * (Real.sinh (θ / 2) : ℂ) := by
  refine ⟨1, 2, basisI ℝ, zero_lt_one, two_pos, isUnitPure_basisI, fun h ↦ ?_⟩
  have him := congrArg Complex.im h
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_add] at him
  have hexp : Real.exp (-(2 / 2 : ℝ)) < Real.exp (2 / 2 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  rw [Real.sinh_eq] at him; linarith

/-- For negative rapidity `θ < 0` and `0 < s`, even with `Complex.I` included,
$i \frac{\sqrt{\langle \underline{\beta} \mid \underline{\beta} \rangle}}{s}$ equals
$-\sin(i\theta / 2)$ rather than $+\sin(i\theta / 2)$. -/
theorem exists_I_mul_sqrt_inner_imagPart_div_ne_sin_of_neg :
    ∃ (s θ : ℝ) (u : ℍ[ℝ]), 0 < s ∧ θ < 0 ∧ u.IsUnitPure ∧
      Complex.I * ((Real.sqrt ⟪(boostPolar s θ u).imagPart.im,
        (boostPolar s θ u).imagPart.im⟫ / s : ℝ) : ℂ) ≠
        Complex.sin (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
  refine ⟨1, -2, basisI ℝ, zero_lt_one, by norm_num, isUnitPure_basisI, fun h ↦ ?_⟩
  have hexp : Real.exp (-2 / 2 : ℝ) < Real.exp (-(-2 / 2 : ℝ)) := Real.exp_lt_exp.mpr (by norm_num)
  have hsinh_neg : Real.sinh (-2 / 2 : ℝ) < 0 := by rw [Real.sinh_eq]; linarith
  have hneg := (I_mul_sqrt_inner_imagPart_div_boostPolar_neg_of_isUnitPure isUnitPure_basisI
    zero_lt_one hsinh_neg.le).1
  rw [sin_I_mul_half] at h
  have him := congrArg Complex.im (hneg.symm.trans h)
  simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    one_mul] at him
  linarith

private lemma exists_cosh_sinh_of_one_le {c d : ℝ} (hd : 0 ≤ d) (hcd : c ^ 2 - d ^ 2 = 1)
    (hc : 1 ≤ c) :
    ∃ θ : ℝ, 0 ≤ θ ∧ Real.cosh (θ / 2) = c ∧ Real.sinh (θ / 2) = d := by
  let x : ℝ := c + d
  have hx_ge_one : 1 ≤ x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge_one
  have hx_inv : x⁻¹ = c - d :=
    inv_eq_of_mul_eq_one_right (by change (c + d) * (c - d) = 1; linarith)
  refine ⟨2 * Real.log x, mul_nonneg zero_le_two (Real.log_nonneg hx_ge_one), ?_, ?_⟩ <;> {
    have hdiv : 2 * Real.log x / 2 = Real.log x := by ring
    simp only [hdiv, Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_log hx_pos, hx_inv]; ring }

/-- Converse boost polar parameterization: every boost biquaternion `q : ℍ[ℂ]` with
$\overline{q} = q^*$, `0 < q.re.re`, and `0 < q.re.re ^ 2 - ⟪q.imagPart.im, q.imagPart.im⟫` admits
`q = boostPolar s θ u` with `0 < s`, `(s ^ 2 : ℂ) = q.normSq`, `0 ≤ θ`, and `u.IsUnitPure`. -/
theorem exists_boostPolar_of_star_eq_complexConj {q : ℍ[ℂ]} (hq : star q = complexConj q)
    (hre : 0 < q.re.re) (hnorm : 0 < q.re.re ^ 2 - ⟪q.imagPart.im, q.imagPart.im⟫) :
    ∃ (s θ : ℝ) (u : ℍ[ℝ]),
      0 < s ∧ ((s ^ 2 : ℝ) : ℂ) = q.normSq ∧ 0 ≤ θ ∧ u.IsUnitPure ∧ q = boostPolar s θ u := by
  let β : ℍ[ℝ] := q.imagPart.im
  let s : ℝ := Real.sqrt (q.re.re ^ 2 - ⟪β, β⟫)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hnorm
  have hs_sq : s ^ 2 = q.re.re ^ 2 - ⟪β, β⟫ := Real.sq_sqrt hnorm.le
  have hs_normSq : ((s ^ 2 : ℝ) : ℂ) = q.normSq := by rw [normSq_of_star_eq_complexConj hq, hs_sq]
  let b : ℝ := Real.sqrt ⟪β, β⟫
  have hb_sq : b ^ 2 = ⟪β, β⟫ := Real.sq_sqrt real_inner_self_nonneg
  have hcd : (q.re.re / s) ^ 2 - (b / s) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← sub_div, hb_sq, ← hs_sq, div_self (pow_ne_zero 2 hs_pos.ne')]
  have hc_pos : 0 < q.re.re / s := div_pos hre hs_pos
  obtain ⟨θ, hθ_nonneg, hcosh, hsinh⟩ := exists_cosh_sinh_of_one_le
    (div_nonneg (Real.sqrt_nonneg _) hs_pos.le) hcd (by nlinarith [sq_nonneg (b / s)])
  have hre_eq : s * Real.cosh (θ / 2) = q.re.re := by rw [hcosh, mul_div_cancel₀ _ hs_pos.ne']
  have hb_eq : s * Real.sinh (θ / 2) = b := by rw [hsinh, mul_div_cancel₀ _ hs_pos.ne']
  by_cases hβ : β = 0
  · refine ⟨s, θ, basisI ℝ, hs_pos, hs_normSq, hθ_nonneg, isUnitPure_basisI, ?_⟩
    have hb0 : b = 0 := by simp [b, hβ]
    rw [(star_eq_complexConj_iff_eq_re_add_I_smul q).mp hq, boostPolar_eq_coe_add_I_smul, hre_eq,
      hb_eq, hb0, zero_smul]; simp [β, hβ]
  · let u : ℍ[ℝ] := b⁻¹ • β
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (real_inner_self_pos.mpr hβ)
    have hu_norm : u.normSq = 1 := by
      rw [normSq_smul, inv_pow, hb_sq, Quaternion.inner_self,
        inv_mul_cancel₀ (normSq_ne_zero.mpr hβ)]
    refine ⟨s, θ, u, hs_pos, hs_normSq, hθ_nonneg,
      isUnitPure_iff.mpr ⟨((isPure_im q.imagPart).smul b⁻¹).re_eq_zero, hu_norm⟩, ?_⟩
    rw [(star_eq_complexConj_iff_eq_re_add_I_smul q).mp hq, boostPolar_eq_coe_add_I_smul, hre_eq,
      hb_eq]
    congr 2; rw [smul_smul, mul_inv_cancel₀ hb_pos.ne', one_smul]

end BoostPolarForm

end Papers.arxiv_2111_05640
