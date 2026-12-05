module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Gaál, "Calculating "small" solutions
   of inhomogeneous relative Thue inequalities", arXiv:2102.09942 (arXiv:2102.09942v1),
   https://arxiv.org/abs/2102.09942. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.NumberField.House
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Imaginary Quadratic Reduction for Totally Real Inhomogeneous Relative Thue Inequalities

This module formalizes Section 4 of István Gaál, *"Calculating 'small' solutions of inhomogeneous
relative Thue inequalities"* (`arXiv:2102.09942v1`), under standard Lean axioms.

For a nonzero natural number $d$, we model the imaginary quadratic field $M = \mathbb{Q}(i\sqrt{d})$
as the rational quadratic algebra `QuadraticAlgebra ℚ (-(d : ℚ)) 0`, equip it with `Field` and
`NumberField` instances, construct its canonical complex embedding sending the generator $\omega$ to
$i\sqrt{d}$, classify all complex embeddings of $\mathbb{Q}(i\sqrt{d})$ as this embedding and its
complex conjugate, and deduce that the house $\overline{|z|}$ equals the Euclidean modulus under the
canonical embedding.

For squarefree $d$, we prove the complete integral basis parameterization of the ring of integers
$\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ in both congruence regimes $d \equiv 3 \pmod{4}$ and
$d \equiv 1, 2 \pmod{4}$, and formalize the reduction of totally real inhomogeneous relative Thue
inequalities over $\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ to pairs of absolute inhomogeneous Thue
inequalities over $\mathbb{Z}$ by separating real and imaginary parts factor-by-factor.

## Main declarations

* `Papers.arxiv_2102_09942.ImagQuadField`: the imaginary quadratic rational algebra
  $\mathbb{Q}(i\sqrt{d}) = \mathrm{QuadraticAlgebra}\,\mathbb{Q}\,(-d)\,0$, with `Field`,
  `Algebra ℚ`, and `NumberField` instances for `[NeZero d]`.
* `Papers.arxiv_2102_09942.imagQuadEmbed`: the canonical ring embedding
  $\mathbb{Q}(i\sqrt{d}) \hookrightarrow \mathbb{C}$ sending $\langle a, b \rangle \mapsto
  a + b i \sqrt{d}$.
* `Papers.arxiv_2102_09942.eq_imagQuadEmbed_or_conj`,
  `Papers.arxiv_2102_09942.norm_embedding_eq_norm_imagQuadEmbed`,
  `Papers.arxiv_2102_09942.house_eq_norm_imagQuadEmbed`: classification of all complex embeddings
  of $\mathbb{Q}(i\sqrt{d})$ and identification of `NumberField.house` with the modulus under
  `imagQuadEmbed`.
* `Papers.arxiv_2102_09942.d_mod_four_cases`: every squarefree $d$ satisfies
  $d \equiv 3 \pmod{4}$ or $d \equiv 1, 2 \pmod{4}$.
* `Papers.arxiv_2102_09942.mkIntMod4Eq3`,
  `Papers.arxiv_2102_09942.mem_ringOfIntegers_iff_mod4_eq_three`,
  `Papers.arxiv_2102_09942.existsUnique_mkIntMod4Eq3`,
  `Papers.arxiv_2102_09942.basisMod4Eq3`: integral parameterization and explicit
  $\mathbb{Z}$-basis $\{1, \frac{1 + i\sqrt{d}}{2}\}$ of $\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ when
  $d$ is squarefree and $d \equiv 3 \pmod{4}$.
* `Papers.arxiv_2102_09942.mkIntMod4Eq12`,
  `Papers.arxiv_2102_09942.mem_ringOfIntegers_iff_mod4_eq_one_or_two`,
  `Papers.arxiv_2102_09942.existsUnique_mkIntMod4Eq12`,
  `Papers.arxiv_2102_09942.basisMod4Eq12`: integral parameterization and explicit
  $\mathbb{Z}$-basis $\{1, i\sqrt{d}\}$ of $\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ when $d$ is
  squarefree and $d \equiv 1, 2 \pmod{4}$.
* `Papers.arxiv_2102_09942.abs_prod_re_im_of_mod4_eq_three`,
  `Papers.arxiv_2102_09942.exists_int_thue_of_mod4_eq_three`: reduction of totally real
  inhomogeneous relative Thue inequalities when $d \equiv 3 \pmod{4}$.
* `Papers.arxiv_2102_09942.abs_prod_re_im_of_mod4_eq_one_or_two`,
  `Papers.arxiv_2102_09942.exists_int_thue_of_mod4_eq_one_or_two`: reduction of totally real
  inhomogeneous relative Thue inequalities when $d \equiv 1, 2 \pmod{4}$ (with repaired imaginary
  shift $\frac{1}{\sqrt{d}}\lambda_{j2}$).
* `Papers.arxiv_2102_09942.counterexample_thm4_re12`: concrete counterexample over
  $M = \mathbb{Q}(i\sqrt{2})$ refuting the printed shift $\frac{2}{\sqrt{d}}\lambda_{j1}$ in the
  second inequality for $d \equiv 1, 2 \pmod{4}$.

## Source correspondence

* Section 4 (``, lines 721–750): `ImagQuadField`, `imagQuadEmbed`,
  `house_eq_norm_imagQuadEmbed`, `d_mod_four_cases`, `mkIntMod4Eq3`,
  `mem_ringOfIntegers_iff_mod4_eq_three`, `basisMod4Eq3`, `mkIntMod4Eq12`,
  `mem_ringOfIntegers_iff_mod4_eq_one_or_two`, `basisMod4Eq12`.
* Section 4, Theorem 4 (``, eqs. ``, ``, ``,
  ``, ``, lines 751–815): `abs_prod_re_im_of_mod4_eq_three`,
  `exists_int_thue_of_mod4_eq_three`, `abs_prod_re_im_of_mod4_eq_one_or_two`,
  `exists_int_thue_of_mod4_eq_one_or_two`.

## Formalization Notes

In `arXiv:2102.09942v1`, Section 4, Theorem 4 (``), the displayed inequality
`` for the case $d \equiv 1, 2 \pmod{4}$ prints the inhomogeneous shift
$\frac{2}{\sqrt{d}}\lambda_{j1}$ instead of $\frac{1}{\sqrt{d}}\lambda_{j2}$. Since
$\beta_j = (x_1 - \alpha_j y_1 + \lambda_{j1}) + i(x_2 \sqrt{d} - \alpha_j y_2 \sqrt{d} +
\lambda_{j2})$ has imaginary part $\sqrt{d}(x_2 - \alpha_j y_2 + \frac{1}{\sqrt{d}}\lambda_{j2})$,
dividing $|\prod_{j=1}^n \mathrm{Im}(\beta_j)| \le c_0$ by $\sqrt{d}^n$ yields the shift
$\frac{1}{\sqrt{d}}\lambda_{j2}$ (as subsequently used in Section 5.2, eq. ``). The
declaration `counterexample_thm4_re12` verifies on $M = \mathbb{Q}(i\sqrt{2})$ ($d = 2$, $n = 3$,
$\alpha = (1, 2, 3)$, $\lambda_j = 1$, $c_0 = 1$, $X = Y = 0$) that all hypotheses of Section 4
hold while the printed inequality `` fails, and `abs_prod_re_im_of_mod4_eq_one_or_two`
proves the repaired statement.
-/

@[expose] public section

open scoped NumberField QuadraticAlgebra

namespace Papers.arxiv_2102_09942

/-! ### Imaginary quadratic field carrier and canonical complex embedding -/

/-- The imaginary quadratic rational algebra $\mathbb{Q}(i\sqrt{d})$, modeled as the quadratic
algebra over $\mathbb{Q}$ with generator $\omega$ satisfying $\omega^2 = -d$. -/
abbrev ImagQuadField (d : ℕ) : Type :=
  QuadraticAlgebra ℚ (-(d : ℚ)) 0

/-- For any nonzero natural number $d$, $-d$ is not a square in $\mathbb{Q}$, providing `Field`
and `NumberField` instances on `ImagQuadField d`. -/
scoped instance instFactNotIsSquareNegNatCastRat (d : ℕ) [NeZero d] :
    Fact (¬ IsSquare (-(d : ℚ))) :=
  ⟨not_isSquare_of_neg (by simpa using NeZero.pos d)⟩

private lemma sq_I_mul_sqrt_natCast (d : ℕ) :
    (Complex.I * (Real.sqrt d : ℂ)) * (Complex.I * (Real.sqrt d : ℂ)) = -(d : ℂ) := by
  calc
    (Complex.I * (Real.sqrt d : ℂ)) * (Complex.I * (Real.sqrt d : ℂ))
        = (Complex.I * Complex.I) * ↑(Real.sqrt d * Real.sqrt d) := by push_cast; ring
    _ = -(d : ℂ) := by
      rw [Complex.I_mul_I, Real.mul_self_sqrt (Nat.cast_nonneg d)]
      push_cast
      ring

/-- The canonical $\mathbb{Q}$-algebra homomorphism $\mathbb{Q}(i\sqrt{d}) \to \mathbb{C}$ sending
the generator $\omega$ to $i\sqrt{d}$. -/
noncomputable def imagQuadAlgHom (d : ℕ) : ImagQuadField d →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨Complex.I * (Real.sqrt d : ℂ), by
    rw [sq_I_mul_sqrt_natCast]
    simp [Algebra.smul_def]⟩

/-- The canonical ring embedding $\mathbb{Q}(i\sqrt{d}) \to \mathbb{C}$ sending
$\langle a, b \rangle$ to $a + b i \sqrt{d}$. -/
noncomputable def imagQuadEmbed (d : ℕ) : ImagQuadField d →+* ℂ :=
  (imagQuadAlgHom d).toRingHom

/-- Unfolding formula for `imagQuadEmbed` in terms of rational real and imaginary coordinates. -/
theorem imagQuadEmbed_def (d : ℕ) (z : ImagQuadField d) :
    imagQuadEmbed d z = (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (Real.sqrt d : ℂ)) := by
  simp [imagQuadEmbed, imagQuadAlgHom, Algebra.smul_def]

@[simp, grind =]
theorem imagQuadEmbed_apply (d : ℕ) (z : ImagQuadField d) :
    imagQuadEmbed d z = (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (Real.sqrt d : ℂ)) :=
  imagQuadEmbed_def d z

/-- Real part of `imagQuadEmbed d z`. -/
theorem imagQuadEmbed_re (d : ℕ) (z : ImagQuadField d) :
    (imagQuadEmbed d z).re = z.re := by
  simp [imagQuadEmbed_apply]

/-- Imaginary part of `imagQuadEmbed d z`. -/
theorem imagQuadEmbed_im (d : ℕ) (z : ImagQuadField d) :
    (imagQuadEmbed d z).im = z.im * Real.sqrt d := by
  simp [imagQuadEmbed_apply]

/-- Image of the canonical quadratic generator $\omega = \langle 0, 1 \rangle$ under
`imagQuadEmbed d`. -/
theorem imagQuadEmbed_omega (d : ℕ) :
    imagQuadEmbed d QuadraticAlgebra.omega = Complex.I * (Real.sqrt d : ℂ) := by
  simp [imagQuadEmbed_apply]

/-- Squared Euclidean modulus of `imagQuadEmbed d z` in $\mathbb{C}$. -/
theorem norm_sq_imagQuadEmbed (d : ℕ) (z : ImagQuadField d) :
    ‖imagQuadEmbed d z‖ ^ 2 = (z.re : ℝ) ^ 2 + d * (z.im : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, imagQuadEmbed_re, imagQuadEmbed_im]
  have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
  calc
    (z.re : ℝ) * z.re + z.im * Real.sqrt d * (z.im * Real.sqrt d)
        = (z.re : ℝ) ^ 2 + (Real.sqrt d * Real.sqrt d) * (z.im : ℝ) ^ 2 := by ring
    _ = (z.re : ℝ) ^ 2 + d * (z.im : ℝ) ^ 2 := by rw [hsq]

/-- Every ring homomorphism from `ImagQuadField d` to $\mathbb{C}$ is either `imagQuadEmbed d`
or its composition with complex conjugation. -/
theorem eq_imagQuadEmbed_or_conj {d : ℕ} (σ : ImagQuadField d →+* ℂ) :
    σ = imagQuadEmbed d ∨ σ = (starRingEnd ℂ).comp (imagQuadEmbed d) := by
  have hrat : ∀ q : ℚ, σ (algebraMap ℚ (ImagQuadField d) q) = (q : ℂ) :=
    eq_ratCast (σ.comp (algebraMap ℚ (ImagQuadField d)))
  have hdecomp : ∀ z : ImagQuadField d,
      σ z = (z.re : ℂ) + (z.im : ℂ) * σ QuadraticAlgebra.omega := by
    intro z
    have hz : z = algebraMap ℚ (ImagQuadField d) z.re +
        algebraMap ℚ (ImagQuadField d) z.im * QuadraticAlgebra.omega := by
      ext <;> simp [Algebra.algebraMap_eq_smul_one]
    conv_lhs => rw [hz]
    rw [map_add, map_mul, hrat, hrat]
  let w : ℂ := Complex.I * (Real.sqrt d : ℂ)
  have homega_sq : σ QuadraticAlgebra.omega * σ QuadraticAlgebra.omega = -(d : ℂ) := by
    rw [← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp
  have hfactor : (σ QuadraticAlgebra.omega - w) * (σ QuadraticAlgebra.omega + w) = 0 := by
    calc
      (σ QuadraticAlgebra.omega - w) * (σ QuadraticAlgebra.omega + w)
          = σ QuadraticAlgebra.omega * σ QuadraticAlgebra.omega - w * w := by ring
      _ = -(d : ℂ) - -(d : ℂ) := by rw [homega_sq, sq_I_mul_sqrt_natCast]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hfactor with hsub | hadd
  · left
    ext z
    rw [hdecomp z, sub_eq_zero.mp hsub, imagQuadEmbed_apply]
  · right
    ext z
    have hw : σ QuadraticAlgebra.omega = -w := eq_neg_of_add_eq_zero_left hadd
    rw [RingHom.comp_apply, hdecomp z, hw, imagQuadEmbed_apply]
    simp [w, mul_neg]

/-- Every complex embedding of `ImagQuadField d` induces the same complex modulus as
`imagQuadEmbed d`. -/
theorem norm_embedding_eq_norm_imagQuadEmbed {d : ℕ} (σ : ImagQuadField d →+* ℂ)
    (z : ImagQuadField d) :
    ‖σ z‖ = ‖imagQuadEmbed d z‖ := by
  rcases eq_imagQuadEmbed_or_conj σ with rfl | rfl
  · rfl
  · rw [RingHom.comp_apply, Complex.norm_conj]

/-- For any nonzero $d$, the house of an element of $\mathbb{Q}(i\sqrt{d})$ equals its complex
modulus under `imagQuadEmbed d`. -/
theorem house_eq_norm_imagQuadEmbed {d : ℕ} [NeZero d] (z : ImagQuadField d) :
    NumberField.house z = ‖imagQuadEmbed d z‖ := by
  rw [NumberField.house_eq_sup']
  have hconst : ∀ φ : ImagQuadField d →+* ℂ, ‖φ z‖₊ = ‖imagQuadEmbed d z‖₊ := fun φ ↦
    Subtype.ext (norm_embedding_eq_norm_imagQuadEmbed φ z)
  simp_rw [hconst, Finset.sup'_const]
  rfl

/-! ### Integral basis parameterization of $\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ -/

/-- Every squarefree natural number $d$ satisfies either $d \equiv 3 \pmod{4}$ or
$d \equiv 1, 2 \pmod{4}$ (since $4 \nmid d$). -/
theorem d_mod_four_cases {d : ℕ} (hsq : Squarefree d) :
    d % 4 = 3 ∨ (d % 4 = 1 ∨ d % 4 = 2) := by
  have hnot4 : d % 4 ≠ 0 := by
    intro h0
    have hdvd : 2 * 2 ∣ d := by omega
    exact absurd (Nat.isUnit_iff.mp (hsq 2 hdvd)) (by decide)
  omega

/-- An element $z \in \mathbb{Q}(i\sqrt{d})$ is integral over $\mathbb{Z}$ if and only if its
quadratic trace $2 \mathrm{Re}(z)$ and norm $\mathrm{Re}(z)^2 + d\,\mathrm{Im}(z)^2$ are
integers. -/
theorem isIntegral_iff_trace_and_norm_int {d : ℕ} (z : ImagQuadField d) :
    IsIntegral ℤ z ↔
      (∃ t : ℤ, (t : ℚ) = 2 * z.re) ∧ (∃ n : ℤ, (n : ℚ) = z.re ^ 2 + (d : ℚ) * z.im ^ 2) := by
  constructor
  · intro hz
    have hz_star : IsIntegral ℤ (star z) := map_isIntegral_int (starRingEnd _) hz
    let f : ℚ →ₐ[ℤ] ImagQuadField d := IsScalarTower.toAlgHom ℤ ℚ (ImagQuadField d)
    have hinj : Function.Injective f := fun x y h ↦ by
      simpa [f, Algebra.algebraMap_eq_smul_one] using congrArg QuadraticAlgebra.re h
    have htr_alg : f (2 * z.re) = z + star z := by
      ext <;> simp [f, Algebra.algebraMap_eq_smul_one]
      ring
    have hnm_alg : f (z.re ^ 2 + (d : ℚ) * z.im ^ 2) = z * star z := by
      ext <;> simp [f, Algebra.algebraMap_eq_smul_one] <;> ring
    have htr_int : IsIntegral ℤ (2 * z.re) :=
      (isIntegral_algHom_iff f hinj).mp (htr_alg ▸ hz.add hz_star)
    have hnm_int : IsIntegral ℤ (z.re ^ 2 + (d : ℚ) * z.im ^ 2) :=
      (isIntegral_algHom_iff f hinj).mp (hnm_alg ▸ hz.mul hz_star)
    exact ⟨IsIntegrallyClosed.isIntegral_iff.mp htr_int,
      IsIntegrallyClosed.isIntegral_iff.mp hnm_int⟩
  · rintro ⟨⟨t, ht⟩, ⟨n, hn⟩⟩
    refine ⟨Polynomial.X ^ 2 + (Polynomial.C (-t) * Polynomial.X + Polynomial.C n), ?_, ?_⟩
    · refine Polynomial.monic_X_pow_add
        (lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_))
      · exact (Polynomial.degree_C_mul_X_le (-t)).trans_lt (by decide)
      · exact Polynomial.degree_C_le.trans_lt (by decide)
    · rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_add,
        Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]
      have htr : QuadraticAlgebra.trace z = (t : ℚ) := by
        simpa [QuadraticAlgebra.trace_def] using ht.symm
      have hnm : QuadraticAlgebra.norm z = (n : ℚ) := by
        rw [QuadraticAlgebra.norm_def]
        linarith [show z.re * z.re + 0 * z.re * z.im - -(d : ℚ) * z.im * z.im =
          z.re ^ 2 + (d : ℚ) * z.im ^ 2 by ring]
      have hchar := QuadraticAlgebra.sq_sub_trace_smul_add_norm_eq_zero z
      rw [htr, hnm, Algebra.smul_def] at hchar
      simp only [eq_intCast, map_neg] at hchar ⊢
      linear_combination hchar

private lemma rat_eq_intCast_of_mul_sq_eq_intCast {d : ℕ} (hsq : Squarefree d) {q : ℚ} {m : ℤ}
    (hm : (d : ℚ) * q ^ 2 = (m : ℚ)) : ∃ a : ℤ, (a : ℚ) = q := by
  have hm_nonneg : 0 ≤ m := by
    have hq_nonneg : (0 : ℚ) ≤ (m : ℚ) := by
      rw [← hm]
      positivity
    exact_mod_cast hq_nonneg
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hclearQ : (d : ℚ) * (q.num : ℚ) ^ 2 = (m : ℚ) * (q.den : ℚ) ^ 2 := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    calc
      (d : ℚ) * (q.num : ℚ) ^ 2 = (d : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) ^ 2 * (q.den : ℚ) ^ 2 := by
        field_simp
      _ = (m : ℚ) * (q.den : ℚ) ^ 2 := by rw [← hq, hm]
  have hclearN : d * q.num.natAbs ^ 2 = m.toNat * q.den ^ 2 := by
    have hZ : (d : ℤ) * q.num ^ 2 = m * (q.den : ℤ) ^ 2 := by exact_mod_cast hclearQ
    have hnum_sq : q.num ^ 2 = ((q.num.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Int.natAbs_sq]
    have hm_eq : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg hm_nonneg).symm
    rw [hnum_sq, hm_eq] at hZ
    exact_mod_cast hZ
  have hdvd_mul : q.den ^ 2 ∣ d * q.num.natAbs ^ 2 := ⟨m.toNat, by linarith⟩
  have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (q.reduced.pow 2 2).symm
  have hdvd_d : q.den * q.den ∣ d := by
    simpa [pow_two] using hcop.dvd_of_dvd_mul_right hdvd_mul
  have hden_one : q.den = 1 := Nat.isUnit_iff.mp (hsq q.den hdvd_d)
  refine ⟨q.num, ?_⟩
  simpa [hden_one] using Rat.num_div_den q

section Mod4Eq3

/-- Construct the algebraic integer $x_1 + x_2 \frac{1 + i\sqrt{d}}{2} \in
\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ when $d \equiv 3 \pmod{4}$. -/
def mkIntMod4Eq3 {d : ℕ} [NeZero d] (hmod : d % 4 = 3) (x₁ x₂ : ℤ) :
    𝓞 (ImagQuadField d) :=
  ⟨⟨(x₁ : ℚ) + (x₂ : ℚ) / 2, (x₂ : ℚ) / 2⟩, by
    change IsIntegral ℤ _
    rw [isIntegral_iff_trace_and_norm_int]
    refine ⟨⟨2 * x₁ + x₂, by push_cast; ring⟩, ?_⟩
    have hdiv : (4 : ℤ) ∣ (2 * x₁ + x₂) ^ 2 + (d : ℤ) * x₂ ^ 2 := by
      have hd4 : (d : ℤ) % 4 = 3 := by omega
      rw [Int.dvd_iff_emod_eq_zero]
      have hx2 : x₂ % 2 = 0 ∨ x₂ % 2 = 1 := Int.emod_two_eq_zero_or_one x₂
      rcases hx2 with hx0 | hx1
      · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hx0
        have hring : (2 * x₁ + 2 * k) ^ 2 + (d : ℤ) * (2 * k) ^ 2 =
            4 * ((x₁ + k) ^ 2 + (d : ℤ) * k ^ 2) := by ring
        rw [hring, Int.mul_emod_right]
      · have hk : ∃ k : ℤ, x₂ = 2 * k + 1 := ⟨x₂ / 2, by omega⟩
        obtain ⟨k, rfl⟩ := hk
        have hring : (2 * x₁ + (2 * k + 1)) ^ 2 + (d : ℤ) * (2 * k + 1) ^ 2 =
            4 * ((x₁ + k) * (x₁ + k + 1) + (d : ℤ) * (k ^ 2 + k)) + ((d : ℤ) + 1) := by ring
        rw [hring]
        omega
    obtain ⟨n, hn⟩ := hdiv
    refine ⟨n, ?_⟩
    have hnQ : 4 * (n : ℚ) = ((2 * x₁ + x₂ : ℤ) : ℚ) ^ 2 + (d : ℚ) * (x₂ : ℚ) ^ 2 := by
      exact_mod_cast hn.symm
    dsimp only
    linarith [show (((2 * x₁ + x₂ : ℤ) : ℚ) ^ 2 + (d : ℚ) * (x₂ : ℚ) ^ 2) / 4 =
        ((x₁ : ℚ) + (x₂ : ℚ) / 2) ^ 2 + (d : ℚ) * ((x₂ : ℚ) / 2) ^ 2 by push_cast; ring]⟩

/-- Coercion of `mkIntMod4Eq3 hmod x₁ x₂` to `ImagQuadField d`. -/
theorem mkIntMod4Eq3_def {d : ℕ} [NeZero d] (hmod : d % 4 = 3) (x₁ x₂ : ℤ) :
    ((mkIntMod4Eq3 hmod x₁ x₂ : 𝓞 (ImagQuadField d)) : ImagQuadField d) =
      ⟨(x₁ : ℚ) + (x₂ : ℚ) / 2, (x₂ : ℚ) / 2⟩ :=
  rfl

@[simp, grind =]
theorem mkIntMod4Eq3_coe_re {d : ℕ} [NeZero d] (hmod : d % 4 = 3) (x₁ x₂ : ℤ) :
    ((mkIntMod4Eq3 hmod x₁ x₂ : 𝓞 (ImagQuadField d)) : ImagQuadField d).re =
      (x₁ : ℚ) + (x₂ : ℚ) / 2 :=
  rfl

@[simp, grind =]
theorem mkIntMod4Eq3_coe_im {d : ℕ} [NeZero d] (hmod : d % 4 = 3) (x₁ x₂ : ℤ) :
    ((mkIntMod4Eq3 hmod x₁ x₂ : 𝓞 (ImagQuadField d)) : ImagQuadField d).im = (x₂ : ℚ) / 2 :=
  rfl

/-- Complex image of `mkIntMod4Eq3 hmod x₁ x₂` in the basis $1, \frac{1 + i\sqrt{d}}{2}$. -/
theorem imagQuadEmbed_mkIntMod4Eq3 {d : ℕ} [NeZero d] (hmod : d % 4 = 3) (x₁ x₂ : ℤ) :
    imagQuadEmbed d (mkIntMod4Eq3 hmod x₁ x₂ : ImagQuadField d) =
      (x₁ : ℂ) + (x₂ : ℂ) * ((1 + Complex.I * (Real.sqrt d : ℂ)) / 2) := by
  rw [imagQuadEmbed_apply, mkIntMod4Eq3_coe_re, mkIntMod4Eq3_coe_im]
  push_cast
  ring

/-- Complex image of `mkIntMod4Eq3 hmod x₁ x₂` written over the common denominator $2$. -/
theorem imagQuadEmbed_mkIntMod4Eq3_div {d : ℕ} [NeZero d] (hmod : d % 4 = 3) (x₁ x₂ : ℤ) :
    imagQuadEmbed d (mkIntMod4Eq3 hmod x₁ x₂ : ImagQuadField d) =
      (((2 * x₁ + x₂ : ℤ) : ℂ) + (x₂ : ℂ) * (Complex.I * (Real.sqrt d : ℂ))) / 2 := by
  rw [imagQuadEmbed_mkIntMod4Eq3]
  push_cast
  ring

@[simp]
theorem mkIntMod4Eq3_inj {d : ℕ} [NeZero d] (hmod : d % 4 = 3) {x₁ x₂ y₁ y₂ : ℤ} :
    mkIntMod4Eq3 hmod x₁ x₂ = mkIntMod4Eq3 hmod y₁ y₂ ↔ x₁ = y₁ ∧ x₂ = y₂ := by
  constructor
  · intro h
    have hval : ((mkIntMod4Eq3 hmod x₁ x₂ : 𝓞 (ImagQuadField d)) : ImagQuadField d) =
        (mkIntMod4Eq3 hmod y₁ y₂ : ImagQuadField d) := congrArg _ h
    have him : (x₂ : ℚ) / 2 = (y₂ : ℚ) / 2 := congrArg QuadraticAlgebra.im hval
    have hx₂Q : (x₂ : ℚ) = (y₂ : ℚ) := by linarith
    have hx₂ : x₂ = y₂ := Int.cast_injective hx₂Q
    subst hx₂
    have hre : (x₁ : ℚ) + (x₂ : ℚ) / 2 = (y₁ : ℚ) + (x₂ : ℚ) / 2 :=
      congrArg QuadraticAlgebra.re hval
    have hx₁Q : (x₁ : ℚ) = (y₁ : ℚ) := by linarith
    exact ⟨Int.cast_injective hx₁Q, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For squarefree $d \equiv 3 \pmod{4}$, an element of $\mathbb{Q}(i\sqrt{d})$ is integral over
$\mathbb{Z}$ if and only if it has the form $x_1 + x_2 \frac{1 + i\sqrt{d}}{2}$ with
$x_1, x_2 \in \mathbb{Z}$. -/
theorem mem_ringOfIntegers_iff_mod4_eq_three {d : ℕ} (hsq : Squarefree d) (hmod : d % 4 = 3)
    (z : ImagQuadField d) :
    IsIntegral ℤ z ↔ ∃ x₁ x₂ : ℤ, z = ⟨(x₁ : ℚ) + (x₂ : ℚ) / 2, (x₂ : ℚ) / 2⟩ := by
  have hd_ne : NeZero d := ⟨by omega⟩
  constructor
  · intro hz
    obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := (isIntegral_iff_trace_and_norm_int z).mp hz
    have h4n : (d : ℚ) * (2 * z.im) ^ 2 = ((4 * n - t ^ 2 : ℤ) : ℚ) := by
      push_cast
      have hre : z.re = (t : ℚ) / 2 := by linarith
      rw [hre] at hn
      linarith
    obtain ⟨a, ha⟩ := rat_eq_intCast_of_mul_sq_eq_intCast hsq h4n
    have hmodZ : (t ^ 2 + (d : ℤ) * a ^ 2) % 4 = 0 := by
      have hZ : t ^ 2 + (d : ℤ) * a ^ 2 = 4 * n := by
        have hQ : (t : ℚ) ^ 2 + (d : ℚ) * (a : ℚ) ^ 2 = 4 * (n : ℚ) := by
          rw [ha]
          push_cast at h4n
          linarith
        exact_mod_cast hQ
      omega
    have hpar : (t - a) % 2 = 0 := by
      have hd4 : (d : ℤ) % 4 = 3 := by omega
      have ht2 : t % 2 = 0 ∨ t % 2 = 1 := Int.emod_two_eq_zero_or_one t
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
      rcases ht2 with ht0 | ht1 <;> rcases ha2 with ha0 | ha1
      · omega
      · exfalso
        obtain ⟨kt, rfl⟩ := Int.dvd_of_emod_eq_zero ht0
        obtain ⟨ka, rfl⟩ : ∃ ka : ℤ, a = 2 * ka + 1 := ⟨a / 2, by omega⟩
        have hring : (2 * kt) ^ 2 + (d : ℤ) * (2 * ka + 1) ^ 2 =
            4 * (kt ^ 2 + (d : ℤ) * (ka ^ 2 + ka)) + (d : ℤ) := by ring
        rw [hring] at hmodZ
        omega
      · exfalso
        obtain ⟨kt, rfl⟩ : ∃ kt : ℤ, t = 2 * kt + 1 := ⟨t / 2, by omega⟩
        obtain ⟨ka, rfl⟩ := Int.dvd_of_emod_eq_zero ha0
        have hring : (2 * kt + 1) ^ 2 + (d : ℤ) * (2 * ka) ^ 2 =
            4 * (kt ^ 2 + kt + (d : ℤ) * ka ^ 2) + 1 := by ring
        rw [hring] at hmodZ
        omega
      · omega
    obtain ⟨x₁, hx₁⟩ := Int.dvd_of_emod_eq_zero hpar
    refine ⟨x₁, a, ?_⟩
    ext
    · have ht_eq : t = 2 * x₁ + a := by omega
      rw [ht_eq] at ht
      push_cast at ht
      linarith
    · dsimp only
      linarith
  · rintro ⟨x₁, x₂, rfl⟩
    exact (mkIntMod4Eq3 hmod x₁ x₂).isIntegral_coe

/-- Every element of $\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ for squarefree $d \equiv 3 \pmod{4}$
admits a unique representation `mkIntMod4Eq3 hmod x₁ x₂`. -/
theorem existsUnique_mkIntMod4Eq3 {d : ℕ} [NeZero d] (hsq : Squarefree d) (hmod : d % 4 = 3)
    (X : 𝓞 (ImagQuadField d)) :
    ∃! p : ℤ × ℤ, X = mkIntMod4Eq3 hmod p.1 p.2 := by
  obtain ⟨x₁, x₂, hx⟩ :=
    (mem_ringOfIntegers_iff_mod4_eq_three hsq hmod (X : ImagQuadField d)).mp X.2
  have hX : X = mkIntMod4Eq3 hmod x₁ x₂ := NumberField.RingOfIntegers.ext hx
  refine ⟨(x₁, x₂), hX, ?_⟩
  rintro ⟨y₁, y₂⟩ hy
  have hinj := (mkIntMod4Eq3_inj hmod).mp (hX.symm.trans hy)
  exact Prod.ext hinj.1.symm hinj.2.symm

/-- Explicit $\mathbb{Z}$-basis $\{1, \frac{1 + i\sqrt{d}}{2}\}$ of
$\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ when $d$ is squarefree and $d \equiv 3 \pmod{4}$. -/
noncomputable def basisMod4Eq3 {d : ℕ} [NeZero d] (hsq : Squarefree d) (hmod : d % 4 = 3) :
    Module.Basis (Fin 2) ℤ (𝓞 (ImagQuadField d)) :=
  let φ : (Fin 2 → ℤ) →ₗ[ℤ] 𝓞 (ImagQuadField d) :=
    { toFun := fun f ↦ mkIntMod4Eq3 hmod (f 0) (f 1)
      map_add' := fun f g ↦ by
        apply NumberField.RingOfIntegers.ext
        ext <;> simp <;> ring
      map_smul' := fun c f ↦ by
        apply NumberField.RingOfIntegers.ext
        ext <;> simp [zsmul_eq_mul] <;> ring }
  have hbij : Function.Bijective φ := by
    refine ⟨fun f g hfg ↦ ?_, fun X ↦ ?_⟩
    · have hinj := (mkIntMod4Eq3_inj hmod).mp hfg
      ext i
      fin_cases i
      · exact hinj.1
      · exact hinj.2
    · obtain ⟨⟨x₁, x₂⟩, hX, -⟩ := existsUnique_mkIntMod4Eq3 hsq hmod X
      exact ⟨![x₁, x₂], hX.symm⟩
  (Pi.basisFun ℤ (Fin 2)).map (LinearEquiv.ofBijective φ hbij)

@[simp]
theorem basisMod4Eq3_zero {d : ℕ} [NeZero d] (hsq : Squarefree d) (hmod : d % 4 = 3) :
    basisMod4Eq3 hsq hmod 0 = 1 := by
  rw [basisMod4Eq3, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.ofBijective_apply]
  apply NumberField.RingOfIntegers.ext
  ext <;> simp

@[simp]
theorem basisMod4Eq3_one {d : ℕ} [NeZero d] (hsq : Squarefree d) (hmod : d % 4 = 3) :
    basisMod4Eq3 hsq hmod 1 = mkIntMod4Eq3 hmod 0 1 := by
  rw [basisMod4Eq3, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.ofBijective_apply]
  apply NumberField.RingOfIntegers.ext
  ext <;> simp

end Mod4Eq3

section Mod4Eq12

/-- Construct the algebraic integer $x_1 + x_2 i\sqrt{d} \in \mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$
from integer coordinates $x_1, x_2 \in \mathbb{Z}$. -/
def mkIntMod4Eq12 {d : ℕ} [NeZero d] (x₁ x₂ : ℤ) : 𝓞 (ImagQuadField d) :=
  ⟨⟨(x₁ : ℚ), (x₂ : ℚ)⟩, by
    change IsIntegral ℤ _
    rw [isIntegral_iff_trace_and_norm_int]
    exact ⟨⟨2 * x₁, by push_cast; ring⟩,
      ⟨x₁ ^ 2 + (d : ℤ) * x₂ ^ 2, by push_cast; ring⟩⟩⟩

/-- Coercion of `mkIntMod4Eq12 x₁ x₂` to `ImagQuadField d`. -/
theorem mkIntMod4Eq12_def {d : ℕ} [NeZero d] (x₁ x₂ : ℤ) :
    ((mkIntMod4Eq12 x₁ x₂ : 𝓞 (ImagQuadField d)) : ImagQuadField d) = ⟨(x₁ : ℚ), (x₂ : ℚ)⟩ :=
  rfl

@[simp, grind =]
theorem mkIntMod4Eq12_coe_re {d : ℕ} [NeZero d] (x₁ x₂ : ℤ) :
    ((mkIntMod4Eq12 x₁ x₂ : 𝓞 (ImagQuadField d)) : ImagQuadField d).re = (x₁ : ℚ) :=
  rfl

@[simp, grind =]
theorem mkIntMod4Eq12_coe_im {d : ℕ} [NeZero d] (x₁ x₂ : ℤ) :
    ((mkIntMod4Eq12 x₁ x₂ : 𝓞 (ImagQuadField d)) : ImagQuadField d).im = (x₂ : ℚ) :=
  rfl

/-- Complex image of `mkIntMod4Eq12 x₁ x₂` under `imagQuadEmbed d`. -/
theorem imagQuadEmbed_mkIntMod4Eq12 {d : ℕ} [NeZero d] (x₁ x₂ : ℤ) :
    imagQuadEmbed d (mkIntMod4Eq12 (d := d) x₁ x₂ : ImagQuadField d) =
      (x₁ : ℂ) + (x₂ : ℂ) * (Complex.I * (Real.sqrt d : ℂ)) := by
  simp [imagQuadEmbed_apply]

@[simp]
theorem mkIntMod4Eq12_inj {d : ℕ} [NeZero d] {x₁ x₂ y₁ y₂ : ℤ} :
    mkIntMod4Eq12 (d := d) x₁ x₂ = mkIntMod4Eq12 y₁ y₂ ↔ x₁ = y₁ ∧ x₂ = y₂ := by
  constructor
  · intro h
    have hval : ((mkIntMod4Eq12 (d := d) x₁ x₂ : 𝓞 (ImagQuadField d)) : ImagQuadField d) =
        (mkIntMod4Eq12 (d := d) y₁ y₂ : ImagQuadField d) := congrArg _ h
    exact ⟨Int.cast_injective (congrArg QuadraticAlgebra.re hval),
      Int.cast_injective (congrArg QuadraticAlgebra.im hval)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For squarefree $d \equiv 1, 2 \pmod{4}$, an element of $\mathbb{Q}(i\sqrt{d})$ is integral over
$\mathbb{Z}$ if and only if it has the form $x_1 + x_2 i\sqrt{d}$ with $x_1, x_2 \in \mathbb{Z}$. -/
theorem mem_ringOfIntegers_iff_mod4_eq_one_or_two {d : ℕ} (hsq : Squarefree d)
    (hmod : d % 4 = 1 ∨ d % 4 = 2) (z : ImagQuadField d) :
    IsIntegral ℤ z ↔ ∃ x₁ x₂ : ℤ, z = ⟨(x₁ : ℚ), (x₂ : ℚ)⟩ := by
  have hd_ne : NeZero d := ⟨by omega⟩
  constructor
  · intro hz
    obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := (isIntegral_iff_trace_and_norm_int z).mp hz
    have h4n : (d : ℚ) * (2 * z.im) ^ 2 = ((4 * n - t ^ 2 : ℤ) : ℚ) := by
      push_cast
      have hre : z.re = (t : ℚ) / 2 := by linarith
      rw [hre] at hn
      linarith
    obtain ⟨a, ha⟩ := rat_eq_intCast_of_mul_sq_eq_intCast hsq h4n
    have hmodZ : (t ^ 2 + (d : ℤ) * a ^ 2) % 4 = 0 := by
      have hZ : t ^ 2 + (d : ℤ) * a ^ 2 = 4 * n := by
        have hQ : (t : ℚ) ^ 2 + (d : ℚ) * (a : ℚ) ^ 2 = 4 * (n : ℚ) := by
          rw [ha]
          push_cast at h4n
          linarith
        exact_mod_cast hQ
      omega
    have heven : t % 2 = 0 ∧ a % 2 = 0 := by
      have hd4 : (d : ℤ) % 4 = 1 ∨ (d : ℤ) % 4 = 2 := by omega
      have ht2 : t % 2 = 0 ∨ t % 2 = 1 := Int.emod_two_eq_zero_or_one t
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
      rcases ht2 with ht0 | ht1 <;> rcases ha2 with ha0 | ha1
      · exact ⟨ht0, ha0⟩
      · exfalso
        obtain ⟨kt, rfl⟩ := Int.dvd_of_emod_eq_zero ht0
        obtain ⟨ka, rfl⟩ : ∃ ka : ℤ, a = 2 * ka + 1 := ⟨a / 2, by omega⟩
        have hring : (2 * kt) ^ 2 + (d : ℤ) * (2 * ka + 1) ^ 2 =
            4 * (kt ^ 2 + (d : ℤ) * (ka ^ 2 + ka)) + (d : ℤ) := by ring
        rw [hring] at hmodZ
        omega
      · exfalso
        obtain ⟨kt, rfl⟩ : ∃ kt : ℤ, t = 2 * kt + 1 := ⟨t / 2, by omega⟩
        obtain ⟨ka, rfl⟩ := Int.dvd_of_emod_eq_zero ha0
        have hring : (2 * kt + 1) ^ 2 + (d : ℤ) * (2 * ka) ^ 2 =
            4 * (kt ^ 2 + kt + (d : ℤ) * ka ^ 2) + 1 := by ring
        rw [hring] at hmodZ
        omega
      · exfalso
        obtain ⟨kt, rfl⟩ : ∃ kt : ℤ, t = 2 * kt + 1 := ⟨t / 2, by omega⟩
        obtain ⟨ka, rfl⟩ : ∃ ka : ℤ, a = 2 * ka + 1 := ⟨a / 2, by omega⟩
        have hring : (2 * kt + 1) ^ 2 + (d : ℤ) * (2 * ka + 1) ^ 2 =
            4 * (kt ^ 2 + kt + (d : ℤ) * (ka ^ 2 + ka)) + (1 + (d : ℤ)) := by ring
        rw [hring] at hmodZ
        omega
    obtain ⟨x₁, rfl⟩ := Int.dvd_of_emod_eq_zero heven.1
    obtain ⟨x₂, rfl⟩ := Int.dvd_of_emod_eq_zero heven.2
    refine ⟨x₁, x₂, ?_⟩
    ext
    · push_cast at ht
      dsimp only
      linarith
    · push_cast at ha
      dsimp only
      linarith
  · rintro ⟨x₁, x₂, rfl⟩
    exact (mkIntMod4Eq12 (d := d) x₁ x₂).isIntegral_coe

/-- Every element of $\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ for squarefree $d \equiv 1, 2 \pmod{4}$
admits a unique representation `mkIntMod4Eq12 x₁ x₂`. -/
theorem existsUnique_mkIntMod4Eq12 {d : ℕ} [NeZero d] (hsq : Squarefree d)
    (hmod : d % 4 = 1 ∨ d % 4 = 2) (X : 𝓞 (ImagQuadField d)) :
    ∃! p : ℤ × ℤ, X = mkIntMod4Eq12 p.1 p.2 := by
  obtain ⟨x₁, x₂, hx⟩ :=
    (mem_ringOfIntegers_iff_mod4_eq_one_or_two hsq hmod (X : ImagQuadField d)).mp X.2
  have hX : X = mkIntMod4Eq12 x₁ x₂ := NumberField.RingOfIntegers.ext hx
  refine ⟨(x₁, x₂), hX, ?_⟩
  rintro ⟨y₁, y₂⟩ hy
  have hinj := mkIntMod4Eq12_inj.mp (hX.symm.trans hy)
  exact Prod.ext hinj.1.symm hinj.2.symm

/-- Explicit $\mathbb{Z}$-basis $\{1, i\sqrt{d}\}$ of $\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ when
$d$ is squarefree and $d \equiv 1, 2 \pmod{4}$. -/
noncomputable def basisMod4Eq12 {d : ℕ} [NeZero d] (hsq : Squarefree d)
    (hmod : d % 4 = 1 ∨ d % 4 = 2) :
    Module.Basis (Fin 2) ℤ (𝓞 (ImagQuadField d)) :=
  let φ : (Fin 2 → ℤ) →ₗ[ℤ] 𝓞 (ImagQuadField d) :=
    { toFun := fun f ↦ mkIntMod4Eq12 (f 0) (f 1)
      map_add' := fun f g ↦ by
        apply NumberField.RingOfIntegers.ext
        ext <;> simp
      map_smul' := fun c f ↦ by
        apply NumberField.RingOfIntegers.ext
        ext <;> simp [zsmul_eq_mul] }
  have hbij : Function.Bijective φ := by
    refine ⟨fun f g hfg ↦ ?_, fun X ↦ ?_⟩
    · have hinj := mkIntMod4Eq12_inj.mp hfg
      ext i
      fin_cases i
      · exact hinj.1
      · exact hinj.2
    · obtain ⟨⟨x₁, x₂⟩, hX, -⟩ := existsUnique_mkIntMod4Eq12 hsq hmod X
      exact ⟨![x₁, x₂], hX.symm⟩
  (Pi.basisFun ℤ (Fin 2)).map (LinearEquiv.ofBijective φ hbij)

@[simp]
theorem basisMod4Eq12_zero {d : ℕ} [NeZero d] (hsq : Squarefree d)
    (hmod : d % 4 = 1 ∨ d % 4 = 2) :
    basisMod4Eq12 hsq hmod 0 = 1 := by
  rw [basisMod4Eq12, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.ofBijective_apply]
  apply NumberField.RingOfIntegers.ext
  ext <;> simp

@[simp]
theorem basisMod4Eq12_one {d : ℕ} [NeZero d] (hsq : Squarefree d)
    (hmod : d % 4 = 1 ∨ d % 4 = 2) :
    basisMod4Eq12 hsq hmod 1 = mkIntMod4Eq12 0 1 := by
  rw [basisMod4Eq12, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.ofBijective_apply]
  apply NumberField.RingOfIntegers.ext
  ext <;> simp

end Mod4Eq12

/-! ### Reduction of totally real inhomogeneous relative Thue inequalities to $\mathbb{Z}$ -/

private lemma abs_prod_re_and_im_le {n : ℕ} (β : Fin n → ℂ) {c0 : ℝ}
    (h : ‖∏ j : Fin n, β j‖ ≤ c0) :
    |∏ j : Fin n, (β j).re| ≤ c0 ∧ |∏ j : Fin n, (β j).im| ≤ c0 := by
  have hprod_norm : ∏ j : Fin n, ‖β j‖ ≤ c0 := by
    rwa [← Complex.norm_prod]
  constructor
  · rw [Finset.abs_prod]
    refine le_trans ?_ hprod_norm
    gcongr with j
    exact Complex.abs_re_le_norm (β j)
  · rw [Finset.abs_prod]
    refine le_trans ?_ hprod_norm
    gcongr with j
    exact Complex.abs_im_le_norm (β j)

/-- Reduction of a totally real inhomogeneous relative Thue inequality over
$\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ to two absolute inhomogeneous Thue inequalities over
$\mathbb{Z}$ in the congruence case $d \equiv 3 \pmod{4}$. -/
theorem abs_prod_re_im_of_mod4_eq_three {d n : ℕ} [NeZero d] (hmod : d % 4 = 3)
    {X Y : 𝓞 (ImagQuadField d)} {x₁ x₂ y₁ y₂ : ℤ}
    (hX : X = mkIntMod4Eq3 hmod x₁ x₂) (hY : Y = mkIntMod4Eq3 hmod y₁ y₂)
    (α lam1 lam2 : Fin n → ℝ) {c0 : ℝ}
    (hre : ‖∏ j : Fin n, (imagQuadEmbed d (X : ImagQuadField d) -
      (α j : ℂ) * imagQuadEmbed d (Y : ImagQuadField d) +
      ((lam1 j : ℂ) + Complex.I * (lam2 j : ℂ)))‖ ≤ c0) :
    |∏ j : Fin n, (((2 * x₁ + x₂ : ℤ) : ℝ) - α j * ((2 * y₁ + y₂ : ℤ) : ℝ) +
      2 * lam1 j)| ≤ (2 : ℝ) ^ n * c0 ∧
    |∏ j : Fin n, ((x₂ : ℝ) - α j * (y₂ : ℝ) +
      (2 / Real.sqrt d) * lam2 j)| ≤ (2 : ℝ) ^ n * c0 / (Real.sqrt d) ^ n := by
  subst hX
  subst hY
  let β : Fin n → ℂ := fun j ↦
    imagQuadEmbed d (mkIntMod4Eq3 hmod x₁ x₂ : ImagQuadField d) -
      (α j : ℂ) * imagQuadEmbed d (mkIntMod4Eq3 hmod y₁ y₂ : ImagQuadField d) +
      ((lam1 j : ℂ) + Complex.I * (lam2 j : ℂ))
  obtain ⟨hre_le, him_le⟩ := abs_prod_re_and_im_le β hre
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hsqrt_ne : Real.sqrt d ≠ 0 := hsqrt_pos.ne'
  constructor
  · have hfactor_re : ∀ j : Fin n,
        (((2 * x₁ + x₂ : ℤ) : ℝ) - α j * ((2 * y₁ + y₂ : ℤ) : ℝ) + 2 * lam1 j) =
          2 * (β j).re := by
      intro j
      simp only [β, imagQuadEmbed_mkIntMod4Eq3_div]
      simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re]
      ring
    simp_rw [hfactor_re, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 2) n)]
    gcongr
  · have hfactor_im : ∀ j : Fin n,
        ((x₂ : ℝ) - α j * (y₂ : ℝ) + (2 / Real.sqrt d) * lam2 j) =
          (2 / Real.sqrt d) * (β j).im := by
      intro j
      have him_j : (β j).im = ((x₂ : ℝ) * Real.sqrt d - α j * ((y₂ : ℝ) * Real.sqrt d) +
          2 * lam2 j) / 2 := by
        simp only [β, imagQuadEmbed_mkIntMod4Eq3_div]
        simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.div_ofNat_im]
        ring
      rw [him_j]
      field_simp [hsqrt_ne]
    simp_rw [hfactor_im, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, abs_mul,
      abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt d) n)]
    calc
      (2 / Real.sqrt d) ^ n * |∏ j : Fin n, (β j).im|
          = (2 : ℝ) ^ n * |∏ j : Fin n, (β j).im| / Real.sqrt d ^ n := by
        rw [div_pow, div_mul_eq_mul_div]
      _ ≤ (2 : ℝ) ^ n * c0 / Real.sqrt d ^ n := by gcongr

/-- End-to-end reduction over $\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ for squarefree
$d \equiv 3 \pmod{4}$: any algebraic integer pair $(X, Y)$ satisfying the relative Thue inequality
admits unique integer coordinates $(x_1, x_2)$ and $(y_1, y_2)$ satisfying both absolute Thue
inequalities over $\mathbb{Z}$. -/
theorem exists_int_thue_of_mod4_eq_three {d n : ℕ} [NeZero d] (hsq : Squarefree d)
    (hmod : d % 4 = 3) (X Y : 𝓞 (ImagQuadField d)) (α lam1 lam2 : Fin n → ℝ) {c0 : ℝ}
    (hre : ‖∏ j : Fin n, (imagQuadEmbed d (X : ImagQuadField d) -
      (α j : ℂ) * imagQuadEmbed d (Y : ImagQuadField d) +
      ((lam1 j : ℂ) + Complex.I * (lam2 j : ℂ)))‖ ≤ c0) :
    ∃ x₁ x₂ y₁ y₂ : ℤ,
      X = mkIntMod4Eq3 hmod x₁ x₂ ∧
      Y = mkIntMod4Eq3 hmod y₁ y₂ ∧
      |∏ j : Fin n, (((2 * x₁ + x₂ : ℤ) : ℝ) - α j * ((2 * y₁ + y₂ : ℤ) : ℝ) +
        2 * lam1 j)| ≤ (2 : ℝ) ^ n * c0 ∧
      |∏ j : Fin n, ((x₂ : ℝ) - α j * (y₂ : ℝ) +
        (2 / Real.sqrt d) * lam2 j)| ≤ (2 : ℝ) ^ n * c0 / (Real.sqrt d) ^ n := by
  obtain ⟨⟨x₁, x₂⟩, hX, -⟩ := existsUnique_mkIntMod4Eq3 hsq hmod X
  obtain ⟨⟨y₁, y₂⟩, hY, -⟩ := existsUnique_mkIntMod4Eq3 hsq hmod Y
  obtain ⟨h1, h2⟩ := abs_prod_re_im_of_mod4_eq_three hmod hX hY α lam1 lam2 hre
  exact ⟨x₁, x₂, y₁, y₂, hX, hY, h1, h2⟩

/-- Reduction of a totally real inhomogeneous relative Thue inequality over
$\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ to two absolute inhomogeneous Thue inequalities over
$\mathbb{Z}$ for coordinates in $\mathbb{Z}[i\sqrt{d}]$ ($d \equiv 1, 2 \pmod{4}$), with repaired
imaginary shift $\frac{1}{\sqrt{d}}\lambda_{j2}$. -/
theorem abs_prod_re_im_of_mod4_eq_one_or_two {d n : ℕ} [NeZero d]
    {X Y : 𝓞 (ImagQuadField d)} {x₁ x₂ y₁ y₂ : ℤ}
    (hX : X = mkIntMod4Eq12 x₁ x₂) (hY : Y = mkIntMod4Eq12 y₁ y₂)
    (α lam1 lam2 : Fin n → ℝ) {c0 : ℝ}
    (hre : ‖∏ j : Fin n, (imagQuadEmbed d (X : ImagQuadField d) -
      (α j : ℂ) * imagQuadEmbed d (Y : ImagQuadField d) +
      ((lam1 j : ℂ) + Complex.I * (lam2 j : ℂ)))‖ ≤ c0) :
    |∏ j : Fin n, ((x₁ : ℝ) - α j * (y₁ : ℝ) + lam1 j)| ≤ c0 ∧
    |∏ j : Fin n, ((x₂ : ℝ) - α j * (y₂ : ℝ) +
      (1 / Real.sqrt d) * lam2 j)| ≤ c0 / (Real.sqrt d) ^ n := by
  subst hX
  subst hY
  let β : Fin n → ℂ := fun j ↦
    imagQuadEmbed d (mkIntMod4Eq12 (d := d) x₁ x₂ : ImagQuadField d) -
      (α j : ℂ) * imagQuadEmbed d (mkIntMod4Eq12 (d := d) y₁ y₂ : ImagQuadField d) +
      ((lam1 j : ℂ) + Complex.I * (lam2 j : ℂ))
  obtain ⟨hre_le, him_le⟩ := abs_prod_re_and_im_le β hre
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hsqrt_ne : Real.sqrt d ≠ 0 := hsqrt_pos.ne'
  constructor
  · have hfactor_re : ∀ j : Fin n,
        ((x₁ : ℝ) - α j * (y₁ : ℝ) + lam1 j) = (β j).re := by
      intro j
      simp [β]
    simp_rw [hfactor_re]
    exact hre_le
  · have hfactor_im : ∀ j : Fin n,
        ((x₂ : ℝ) - α j * (y₂ : ℝ) + (1 / Real.sqrt d) * lam2 j) =
          (1 / Real.sqrt d) * (β j).im := by
      intro j
      have him_j : (β j).im = (x₂ : ℝ) * Real.sqrt d - α j * ((y₂ : ℝ) * Real.sqrt d) +
          lam2 j := by
        simp [β]
      rw [him_j]
      field_simp [hsqrt_ne]
    simp_rw [hfactor_im, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, abs_mul,
      abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt d) n)]
    calc
      (1 / Real.sqrt d) ^ n * |∏ j : Fin n, (β j).im|
          = |∏ j : Fin n, (β j).im| / Real.sqrt d ^ n := by
        rw [one_div_pow, one_div_mul_eq_div]
      _ ≤ c0 / Real.sqrt d ^ n := by gcongr

/-- End-to-end reduction over $\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ for squarefree
$d \equiv 1, 2 \pmod{4}$: any algebraic integer pair $(X, Y)$ satisfying the relative Thue
inequality admits unique integer coordinates $(x_1, x_2)$ and $(y_1, y_2)$ satisfying both
absolute Thue inequalities over $\mathbb{Z}$. -/
theorem exists_int_thue_of_mod4_eq_one_or_two {d n : ℕ} [NeZero d] (hsq : Squarefree d)
    (hmod : d % 4 = 1 ∨ d % 4 = 2) (X Y : 𝓞 (ImagQuadField d)) (α lam1 lam2 : Fin n → ℝ)
    {c0 : ℝ}
    (hre : ‖∏ j : Fin n, (imagQuadEmbed d (X : ImagQuadField d) -
      (α j : ℂ) * imagQuadEmbed d (Y : ImagQuadField d) +
      ((lam1 j : ℂ) + Complex.I * (lam2 j : ℂ)))‖ ≤ c0) :
    ∃ x₁ x₂ y₁ y₂ : ℤ,
      X = mkIntMod4Eq12 x₁ x₂ ∧
      Y = mkIntMod4Eq12 y₁ y₂ ∧
      |∏ j : Fin n, ((x₁ : ℝ) - α j * (y₁ : ℝ) + lam1 j)| ≤ c0 ∧
      |∏ j : Fin n, ((x₂ : ℝ) - α j * (y₂ : ℝ) +
        (1 / Real.sqrt d) * lam2 j)| ≤ c0 / (Real.sqrt d) ^ n := by
  obtain ⟨⟨x₁, x₂⟩, hX, -⟩ := existsUnique_mkIntMod4Eq12 hsq hmod X
  obtain ⟨⟨y₁, y₂⟩, hY, -⟩ := existsUnique_mkIntMod4Eq12 hsq hmod Y
  obtain ⟨h1, h2⟩ := abs_prod_re_im_of_mod4_eq_one_or_two hX hY α lam1 lam2 hre
  exact ⟨x₁, x₂, y₁, y₂, hX, hY, h1, h2⟩

/-! ### Counterexample to the printed imaginary shift for $d \equiv 1, 2 \pmod{4}$ -/

/-- Over $M = \mathbb{Q}(i\sqrt{2})$ ($d = 2$, squarefree with $2 \equiv 2 \pmod{4}$), taking
$n = 3$, distinct nonzero real numbers $\alpha = (1, 2, 3)$, real shifts $\lambda_{j1} = 1$,
$\lambda_{j2} = 0$, $c_0 = 1 > 0$, and $X = Y = 0 \in \mathcal{O}_{\mathbb{Q}(i\sqrt{2})}$
($x_1 = x_2 = y_1 = y_2 = 0$), the relative Thue inequality holds ($|1| \le 1$), yet the printed
inequality with shift $\frac{2}{\sqrt{2}}\lambda_{j1}$ fails since
$(\frac{2}{\sqrt{2}})^3 = \frac{8}{\sqrt{2}^3} > \frac{1}{\sqrt{2}^3}$. -/
theorem counterexample_thm4_re12 :
    let d : ℕ := 2
    let α : Fin 3 → ℝ := ![1, 2, 3]
    let lam1 : Fin 3 → ℝ := ![1, 1, 1]
    let lam2 : Fin 3 → ℝ := ![0, 0, 0]
    let c0 : ℝ := 1
    let X : 𝓞 (ImagQuadField 2) := mkIntMod4Eq12 0 0
    let Y : 𝓞 (ImagQuadField 2) := mkIntMod4Eq12 0 0
    1 < d ∧ Squarefree d ∧ (d % 4 = 1 ∨ d % 4 = 2) ∧
    Function.Injective α ∧ (∀ j : Fin 3, α j ≠ 0) ∧ 0 < c0 ∧
    ‖∏ j : Fin 3, (imagQuadEmbed d (X : ImagQuadField d) -
      (α j : ℂ) * imagQuadEmbed d (Y : ImagQuadField d) +
      ((lam1 j : ℂ) + Complex.I * (lam2 j : ℂ)))‖ ≤ c0 ∧
    ¬ (|∏ j : Fin 3, (((0 : ℤ) : ℝ) - α j * ((0 : ℤ) : ℝ) +
      (2 / Real.sqrt d) * lam1 j)| ≤ c0 / (Real.sqrt d) ^ 3) := by
  refine ⟨by decide, Nat.prime_two.squarefree, Or.inr (by decide), ?_, ?_, by norm_num, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro j
    fin_cases j <;> norm_num
  · have hprod : (∏ j : Fin 3, (imagQuadEmbed 2 (mkIntMod4Eq12 (d := 2) 0 0 : ImagQuadField 2) -
        (![(1 : ℝ), 2, 3] j : ℂ) *
          imagQuadEmbed 2 (mkIntMod4Eq12 (d := 2) 0 0 : ImagQuadField 2) +
        ((![(1 : ℝ), 1, 1] j : ℂ) + Complex.I * (![(0 : ℝ), 0, 0] j : ℂ)))) = 1 := by
      rw [Fin.prod_univ_three]
      simp
    rw [hprod, norm_one]
  · intro hle
    have hsqrt_pos : 0 < Real.sqrt (2 : ℕ) := Real.sqrt_pos.mpr (by positivity)
    have hpow_pos : 0 < Real.sqrt (2 : ℕ) ^ 3 := pow_pos hsqrt_pos 3
    have hlhs : |∏ j : Fin 3, (((0 : ℤ) : ℝ) - ![(1 : ℝ), 2, 3] j * ((0 : ℤ) : ℝ) +
        (2 / Real.sqrt (2 : ℕ)) * ![(1 : ℝ), 1, 1] j)| = 8 / Real.sqrt (2 : ℕ) ^ 3 := by
      rw [Fin.prod_univ_three]
      simp only [Int.cast_zero, mul_zero, sub_zero, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_one, zero_add]
      have h8 : (2 / Real.sqrt (2 : ℕ)) * (2 / Real.sqrt (2 : ℕ)) * (2 / Real.sqrt (2 : ℕ)) =
          8 / Real.sqrt (2 : ℕ) ^ 3 := by ring
      rw [h8, abs_of_pos (div_pos (by norm_num) hpow_pos)]
    rw [hlhs, div_le_div_iff_of_pos_right hpow_pos] at hle
    norm_num at hle

end Papers.arxiv_2102_09942
