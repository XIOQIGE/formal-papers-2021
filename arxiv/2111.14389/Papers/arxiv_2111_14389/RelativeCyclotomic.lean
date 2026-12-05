module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P Vanchinathan, Krithika M, "An Infinite,
   Two-parameter Family of Polynomials with Factorization Similar to $X^m-1$", arXiv:2111.14389,
   https://arxiv.org/abs/2111.14389, DOI: https://doi.org/10.1080/00927872.2022.2100898.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.RatFunc.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2111_14389.Defs

import PaperLib.FieldTheory.Galois.Compositum
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Relative Cyclotomic Polynomials and Main Factorization Theorem

This module formalizes Section 3 and Abstract items (i)–(iii) of M. Krithika and
P. Vanchinathan, *An Infinite, Two-parameter Family of Polynomials with Factorization Similar
to $X^m - 1$* (`arXiv:2111.14389`), together with the Galois-group direct product structure
used in Section 4 and the counterexample documenting the missing $\alpha \neq 0$ hypothesis.

## Main declarations

- `Papers.arxiv_2111_14389.counterexample_mainTheorem_zero`: counterexample at $\alpha = 0$
  and $m = 3$ showing that the Main Theorem and the separability claim for $h(x^m)$ require
  $\alpha \neq 0$ (equivalently $h(x) \neq x$).
- `Papers.arxiv_2111_14389.adjoin_mul_primitiveRoot_eq_sup`: equality of intermediate fields
  $\mathbb{Q}(\alpha \zeta_d) = \mathbb{Q}(\alpha, \zeta_d)$.
- `Papers.arxiv_2111_14389.natDegree_relativeCyclotomic_eq`: degree formula
  $\deg \Phi_{d, f} = (\deg f) \cdot \varphi(d)$.
- `Papers.arxiv_2111_14389.relativeCyclotomic_eq_of_minpoly_eq`: independence of
  $\Phi_{d, f}$ from the choice of root $\alpha$ of $f$, primitive $d$-th root $\eta$, and
  ambient field.
- `Papers.arxiv_2111_14389.mainTheorem_factorization`: factorization
  $F_m(x) = \prod_{d \mid m} \Phi_{d, f}(x)$ over $\mathbb{Q}$.
- `Papers.arxiv_2111_14389.mainTheorem_unique_irreducible_factors`: squarefreeness of $F_m$
  and exact classification of its monic irreducible factors.
- `Papers.arxiv_2111_14389.mainTheorem_complex`: complex specialization with
  $\zeta = \exp(2 \pi i / m)$.
- `Papers.arxiv_2111_14389.relativePowerPoly_int_coeffs` and
  `Papers.arxiv_2111_14389.relativeCyclotomic_int_coeffs`: integrality of coefficients when
  $\alpha$ is an algebraic integer.
- `Papers.arxiv_2111_14389.relativePowerPoly_one_eq_X_pow_sub_one` and
  `Papers.arxiv_2111_14389.relativeCyclotomic_one_eq_cyclotomic`: recovery of $X^m - 1$ and
  $\Phi_d$ when $f(x) = x - 1$.
- `Papers.arxiv_2111_14389.corollary_isGaloisPolynomial_relativeCyclotomic`: preservation of
  the Galois polynomial property.
- `Papers.arxiv_2111_14389.gal_relativeCyclotomic_mulEquiv_prod` and
  `Papers.arxiv_2111_14389.gal_relativeCyclotomic_mulEquiv_prod_units_zmod`: direct product
  decomposition $\mathrm{Gal}(\Phi_{d, f}) \cong \mathrm{Gal}(f) \times
  (\mathbb{Z}/d\mathbb{Z})^\times$.
- `Papers.arxiv_2111_14389.relativeCyclotomic_eq_prod_relativePowerPoly_pow_moebius`:
  multiplicative Möbius inversion formula for $\Phi_{m, f}$ in $\mathbb{Q}(X)$.

## Source correspondence

- `main.tex` (`arXiv:2111.14389`), Abstract items (i)–(iii)
  (lines 28–33), Section 3 (Main Theorem, lines 214–290; Corollary, lines 293–294; Remark on
  Möbius inversion, lines 314–318), and Section 4 opening (lines 320–328).
- Note on Remark (lines 317–318): the source prints $\mu(n/d)$ as a typographical slip for
  $\mu(m/d)$, where $m$ is the running index throughout the formula.

## Formalization Notes

- Section 3 Main Theorem (lines 214–229) and its proof (lines 242–243) omit the hypothesis
  $\alpha \neq 0$ (equivalently $f(x) \neq x$). At $\alpha = 0$ and $m = 3$, all stated
  hypotheses hold, yet $F_3(x) = x^3$ has no irreducible factor of degree
  $\deg(f) \cdot \varphi(3) = 2$ and $h(x^3) = x^3$ is not separable. This is witnessed by
  `counterexample_mainTheorem_zero`; the repaired Main Theorem requires `α ≠ 0` and holds for
  all `0 < m` and all algebraic `α`.
-/

public section

namespace Papers.arxiv_2111_14389

open Polynomial IntermediateField
open scoped TensorProduct

section Counterexample

private lemma minpoly_zero_eq_X {E : Type*} [Field E] [CharZero E] :
    minpoly ℚ (0 : E) = X :=
  (minpoly.eq_of_irreducible_of_monic Polynomial.irreducible_X (by simp) Polynomial.monic_X).symm

/-- For any `m ≥ 2`, the composition `X.comp (X ^ m) = X ^ m ∈ ℚ[X]` is not separable, refuting
the unrestricted claim that `h(X ^ m)` has distinct roots for every irreducible `h ∈ ℚ[X]`. -/
theorem not_separable_X_comp_X_pow {m : ℕ} (hm : 2 ≤ m) :
    ¬ ((X : ℚ[X]).comp (X ^ m)).Separable := by
  rw [X_comp]
  intro hsep
  have hdvd : (X : ℚ[X]) * X ∣ X ^ m := by
    rw [← sq]
    exact pow_dvd_pow X hm
  exact Polynomial.not_isUnit_X (hsep.squarefree X hdvd)

/-- Counterexample at `α = 0 ∈ ℂ` and `m = 3` demonstrating the necessity of `α ≠ 0`: all
hypotheses other than `α ≠ 0` hold, yet `F_3(X) = X ^ 3` has no irreducible factor of degree
`deg(minpoly ℚ 0) * φ(3) = 2` and `X.comp (X ^ 3)` is not separable. -/
theorem counterexample_mainTheorem_zero :
    IsIntegral ℤ (0 : ℂ) ∧
      (ℚ⟮(0 : ℂ)⟯ : IntermediateField ℚ ℂ).LinearDisjoint
        ℚ⟮Complex.exp (2 * Real.pi * Complex.I / 3)⟯ ∧
      (minpoly ℚ ((0 : ℂ) ^ 3)).natDegree = (minpoly ℚ (0 : ℂ)).natDegree ∧
      relativePowerPoly (0 : ℂ) 3 = X ^ 3 ∧
      (¬ ∃ p : ℚ[X], Irreducible p ∧ p ∣ relativePowerPoly (0 : ℂ) 3 ∧
        p.natDegree = (minpoly ℚ (0 : ℂ)).natDegree * Nat.totient 3) ∧
      ¬ ((X : ℚ[X]).comp (X ^ 3)).Separable := by
  have hbot : (ℚ⟮(0 : ℂ)⟯ : IntermediateField ℚ ℂ) = ⊥ :=
    le_antisymm (adjoin_simple_le_iff.mpr (zero_mem ⊥)) bot_le
  have hF3 : relativePowerPoly (0 : ℂ) 3 = X ^ 3 := by
    rw [relativePowerPoly_def, powerMinpoly_def, zero_pow (by norm_num), minpoly_zero_eq_X, X_comp]
  refine ⟨isIntegral_zero, ?_, by rw [zero_pow (by norm_num)], hF3, ?_,
    not_separable_X_comp_X_pow (by norm_num)⟩
  · rw [hbot]
    exact IntermediateField.LinearDisjoint.bot_left ℚ ℂ _
  · rintro ⟨p, hp_irr, hp_dvd, hp_deg⟩
    rw [hF3] at hp_dvd
    rw [minpoly_zero_eq_X, natDegree_X] at hp_deg
    have hle : p.natDegree ≤ (X : ℚ[X]).natDegree :=
      Polynomial.natDegree_le_of_dvd (hp_irr.prime.dvd_of_dvd_pow hp_dvd) Polynomial.X_ne_zero
    rw [natDegree_X] at hle
    have htot : Nat.totient 3 = 2 := by decide
    omega

end Counterexample

section MainTheorem

variable {E : Type*} [Field E] [CharZero E]

private lemma intermediateField_eq_of_le_of_finrank_eq
    {K L : IntermediateField ℚ E} [FiniteDimensional ℚ L]
    (hKL : K ≤ L) (hfin : Module.finrank ℚ K = Module.finrank ℚ L) : K = L := by
  have hsub : K.toSubmodule = L.toSubmodule := Submodule.eq_of_le_of_finrank_eq hKL hfin
  ext x
  exact SetLike.ext_iff.mp hsub x

omit [CharZero E] in
private lemma isPrimitiveRoot_pow_div {ζ : E} {m d : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hd : d ∣ m) (hm : 0 < m) :
    IsPrimitiveRoot (ζ ^ (m / d)) d := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_mul_pos_left hm
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_right hm
  rw [Nat.mul_div_cancel_left k hd_pos]
  simpa [Nat.mul_div_cancel d hk] using hζ.pow_of_dvd hk.ne' (dvd_mul_left k d)

omit [CharZero E] in
private lemma isIntegral_int_of_isPrimitiveRoot {η : E} {d : ℕ}
    (hη : IsPrimitiveRoot η d) (hd : 0 < d) : IsIntegral ℤ η :=
  ⟨X ^ d - 1, Polynomial.monic_X_pow_sub_C (1 : ℤ) hd.ne', by simp [hη.pow_eq_one]⟩

private lemma isIntegral_rat_of_isPrimitiveRoot {η : E} {d : ℕ}
    (hη : IsPrimitiveRoot η d) (hd : 0 < d) : IsIntegral ℚ η :=
  (isIntegral_int_of_isPrimitiveRoot hη hd).tower_top

private lemma minpoly_eq_cyclotomic_of_isPrimitiveRoot {η : E} {d : ℕ}
    (hη : IsPrimitiveRoot η d) (hd : 0 < d) : minpoly ℚ η = Polynomial.cyclotomic d ℚ := by
  have : NeZero (d : ℚ) := ⟨Nat.cast_ne_zero.mpr hd.ne'⟩
  have : NeZero (d : E) := ⟨Nat.cast_ne_zero.mpr hd.ne'⟩
  exact (hη.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hd)).symm

private lemma finrank_adjoin_isPrimitiveRoot {η : E} {d : ℕ}
    (hη : IsPrimitiveRoot η d) (hd : 0 < d) : Module.finrank ℚ ℚ⟮η⟯ = d.totient := by
  rw [IntermediateField.adjoin.finrank (isIntegral_rat_of_isPrimitiveRoot hη hd),
    minpoly_eq_cyclotomic_of_isPrimitiveRoot hη hd, Polynomial.natDegree_cyclotomic]

omit [CharZero E] in
private lemma pow_div_pow_eq_one {ζ : E} {m d : ℕ} (hζ : IsPrimitiveRoot ζ m) :
    (ζ ^ (m / d)) ^ m = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- If `α` is algebraic over `ℚ` and `α ^ m` has the same degree over `ℚ` as `α`, then
`ℚ⟮α ^ m⟯ = ℚ⟮α⟯`. -/
theorem adjoin_pow_eq_adjoin {α : E} {m : ℕ} (hα : IsIntegral ℚ α)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree) :
    (ℚ⟮α ^ m⟯ : IntermediateField ℚ E) = ℚ⟮α⟯ := by
  have : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα
  have hle : (ℚ⟮α ^ m⟯ : IntermediateField ℚ E) ≤ ℚ⟮α⟯ :=
    adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self ℚ α) m)
  apply intermediateField_eq_of_le_of_finrank_eq hle
  rw [IntermediateField.adjoin.finrank (hα.pow m), IntermediateField.adjoin.finrank hα, hdeg]

/-- Divisor transfer for the degree hypothesis: if `deg(α ^ m) = deg(α)` and `d ∣ m`, then
`deg(α ^ d) = deg(α)`. -/
theorem natDegree_minpoly_pow_of_dvd {α : E} {m d : ℕ} (hα : IsIntegral ℚ α)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree) (hd : d ∣ m) :
    (minpoly ℚ (α ^ d)).natDegree = (minpoly ℚ α).natDegree := by
  obtain ⟨k, rfl⟩ := hd
  have hle₁ : (ℚ⟮α ^ (d * k)⟯ : IntermediateField ℚ E) ≤ ℚ⟮α ^ d⟯ := by
    rw [adjoin_simple_le_iff, pow_mul]
    exact pow_mem (mem_adjoin_simple_self ℚ (α ^ d)) k
  have hle₂ : (ℚ⟮α ^ d⟯ : IntermediateField ℚ E) ≤ ℚ⟮α⟯ :=
    adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self ℚ α) d)
  have heq : (ℚ⟮α ^ d⟯ : IntermediateField ℚ E) = ℚ⟮α⟯ :=
    le_antisymm hle₂ ((adjoin_pow_eq_adjoin hα hdeg).symm.le.trans hle₁)
  rw [← IntermediateField.adjoin.finrank (hα.pow d), ← IntermediateField.adjoin.finrank hα, heq]

/-- Divisor transfer for linear disjointness: if `ℚ⟮α⟯` and `ℚ⟮ζ⟯` are linearly disjoint over `ℚ`,
then `ℚ⟮α⟯` and `ℚ⟮ζ ^ (m / d)⟯` are also linearly disjoint over `ℚ`. -/
theorem linearDisjoint_adjoin_pow_div {α ζ : E}
    (hdisj : (ℚ⟮α⟯ : IntermediateField ℚ E).LinearDisjoint ℚ⟮ζ⟯) (m d : ℕ) :
    (ℚ⟮α⟯ : IntermediateField ℚ E).LinearDisjoint ℚ⟮ζ ^ (m / d)⟯ :=
  hdisj.of_le_right (adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self ℚ ζ) (m / d)))

/-- If `α ≠ 0` is algebraic over `ℚ`, `deg(α ^ m) = deg(α)`, and `η ^ m = 1`, then
`ℚ⟮α * η⟯ = ℚ⟮α⟯ ⊔ ℚ⟮η⟯`. -/
theorem adjoin_mul_eq_sup_of_pow_eq_one {α η : E} {m : ℕ}
    (hα : IsIntegral ℚ α) (hα0 : α ≠ 0)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree)
    (hη : η ^ m = 1) :
    (ℚ⟮α * η⟯ : IntermediateField ℚ E) = ℚ⟮α⟯ ⊔ ℚ⟮η⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact mul_mem
      (le_sup_left (a := (ℚ⟮α⟯ : IntermediateField ℚ E)) (b := ℚ⟮η⟯) (mem_adjoin_simple_self ℚ α))
      (le_sup_right (a := (ℚ⟮α⟯ : IntermediateField ℚ E)) (b := ℚ⟮η⟯) (mem_adjoin_simple_self ℚ η))
  · have hαm : α ^ m ∈ (ℚ⟮α * η⟯ : IntermediateField ℚ E) := by
      rw [← mul_one (α ^ m), ← hη, ← mul_pow]
      exact pow_mem (mem_adjoin_simple_self ℚ (α * η)) m
    have hle_α : (ℚ⟮α⟯ : IntermediateField ℚ E) ≤ ℚ⟮α * η⟯ := by
      rw [← adjoin_pow_eq_adjoin hα hdeg, adjoin_simple_le_iff]
      exact hαm
    have hη_mem : η ∈ (ℚ⟮α * η⟯ : IntermediateField ℚ E) := by
      have hprod : α⁻¹ * (α * η) ∈ (ℚ⟮α * η⟯ : IntermediateField ℚ E) :=
        mul_mem (inv_mem (hle_α (mem_adjoin_simple_self ℚ α)))
          (mem_adjoin_simple_self ℚ (α * η))
      rwa [inv_mul_cancel_left₀ hα0] at hprod
    exact sup_le hle_α (adjoin_simple_le_iff.mpr hη_mem)

/-- For a primitive `m`-th root of unity `ζ` and any `d`, under `α ≠ 0` and
`deg(α ^ m) = deg(α)`, the simple extension `ℚ⟮α * ζ ^ (m / d)⟯` equals the compositum
`ℚ⟮α⟯ ⊔ ℚ⟮ζ ^ (m / d)⟯`. -/
theorem adjoin_mul_primitiveRoot_eq_sup {α ζ : E} {m d : ℕ}
    (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree) :
    (ℚ⟮α * ζ ^ (m / d)⟯ : IntermediateField ℚ E) = ℚ⟮α⟯ ⊔ ℚ⟮ζ ^ (m / d)⟯ :=
  adjoin_mul_eq_sup_of_pow_eq_one hα hα0 hdeg (pow_div_pow_eq_one hζ)

/-- Degree formula for the relative cyclotomic polynomial: for every divisor `d ∣ m`,
`(relativeCyclotomic α (ζ ^ (m / d))).natDegree = (minpoly ℚ α).natDegree * d.totient`. -/
theorem natDegree_relativeCyclotomic_eq {α ζ : E} {m d : ℕ}
    (hm : 0 < m) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    (hdisj : (ℚ⟮α⟯ : IntermediateField ℚ E).LinearDisjoint ℚ⟮ζ⟯)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree)
    (hd : d ∣ m) :
    (relativeCyclotomic α (ζ ^ (m / d))).natDegree = (minpoly ℚ α).natDegree * d.totient := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hζd : IsPrimitiveRoot (ζ ^ (m / d)) d := isPrimitiveRoot_pow_div hζ hd hm
  have hζd_int : IsIntegral ℚ (ζ ^ (m / d)) := isIntegral_rat_of_isPrimitiveRoot hζd hd_pos
  have hdisj_d := linearDisjoint_adjoin_pow_div hdisj m d
  rw [relativeCyclotomic_def, ← IntermediateField.adjoin.finrank (hα.mul hζd_int),
    adjoin_mul_primitiveRoot_eq_sup hα hα0 hζ hdeg, hdisj_d.finrank_sup,
    IntermediateField.adjoin.finrank hα, finrank_adjoin_isPrimitiveRoot hζd hd_pos]

private lemma minpoly_powerBasis_gen {x : E} (hx : IsIntegral ℚ x) :
    minpoly ℚ (IntermediateField.adjoin.powerBasis hx).gen = minpoly ℚ x := by
  simpa using (minpoly.algHom_eq ℚ⟮x⟯.val ℚ⟮x⟯.val.injective
    (IntermediateField.adjoin.powerBasis hx).gen).symm

private lemma val_aeval_mk {K : IntermediateField ℚ E} {x : E} (hx : x ∈ K) (p : ℚ[X]) :
    (aeval (⟨x, hx⟩ : K) p : E) = aeval x p := by
  simpa using (Polynomial.aeval_algHom_apply K.val (⟨x, hx⟩ : K) p).symm

private def intermediateFieldToSubalgebraEquiv (A : IntermediateField ℚ E) :
    ↥A ≃ₐ[ℚ] ↥A.toSubalgebra :=
  { toFun := fun x ↦ ⟨x.1, x.2⟩
    invFun := fun x ↦ ⟨x.1, x.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    commutes' := fun _ ↦ rfl }

/-- Well-definedness of `relativeCyclotomic`: the polynomial depends only on `minpoly ℚ α` and
the order `d` of the primitive root of unity `η`, provided `ℚ⟮α⟯` and `ℚ⟮η⟯` are linearly
disjoint over `ℚ`. -/
theorem relativeCyclotomic_eq_of_minpoly_eq
    {E' : Type*} [Field E'] [CharZero E']
    {α η : E} {α' η' : E'} {d : ℕ} (hd : 0 < d)
    (hα : IsIntegral ℚ α) (hmin : minpoly ℚ α' = minpoly ℚ α)
    (hη : IsPrimitiveRoot η d) (hη' : IsPrimitiveRoot η' d)
    (hdisj : (ℚ⟮α⟯ : IntermediateField ℚ E).LinearDisjoint ℚ⟮η⟯)
    (hdisj' : (ℚ⟮α'⟯ : IntermediateField ℚ E').LinearDisjoint ℚ⟮η'⟯) :
    relativeCyclotomic α' η' = relativeCyclotomic α η := by
  have hα' : IsIntegral ℚ α' := by
    by_contra h
    exact minpoly.ne_zero hα (hmin.symm.trans (minpoly.eq_zero h))
  let pbA := IntermediateField.adjoin.powerBasis hα
  let pbA' := IntermediateField.adjoin.powerBasis hα'
  let pbB := IntermediateField.adjoin.powerBasis (isIntegral_rat_of_isPrimitiveRoot hη hd)
  let pbB' := IntermediateField.adjoin.powerBasis (isIntegral_rat_of_isPrimitiveRoot hη' hd)
  have hminA : minpoly ℚ pbA.gen = minpoly ℚ pbA'.gen := by
    rw [minpoly_powerBasis_gen, minpoly_powerBasis_gen, hmin]
  have hminB : minpoly ℚ pbB.gen = minpoly ℚ pbB'.gen := by
    rw [minpoly_powerBasis_gen, minpoly_powerBasis_gen,
      minpoly_eq_cyclotomic_of_isPrimitiveRoot hη hd,
      minpoly_eq_cyclotomic_of_isPrimitiveRoot hη' hd]
  let eA : ℚ⟮α⟯.toSubalgebra ≃ₐ[ℚ] ℚ⟮α'⟯.toSubalgebra :=
    (intermediateFieldToSubalgebraEquiv ℚ⟮α⟯).symm.trans
      ((pbA.equivOfMinpoly pbA' hminA).trans (intermediateFieldToSubalgebraEquiv ℚ⟮α'⟯))
  let eB : ℚ⟮η⟯.toSubalgebra ≃ₐ[ℚ] ℚ⟮η'⟯.toSubalgebra :=
    (intermediateFieldToSubalgebraEquiv ℚ⟮η⟯).symm.trans
      ((pbB.equivOfMinpoly pbB' hminB).trans (intermediateFieldToSubalgebraEquiv ℚ⟮η'⟯))
  let eT := Algebra.TensorProduct.congr eA eB
  let φ := Subalgebra.mulMap (ℚ⟮α⟯ : IntermediateField ℚ E).toSubalgebra ℚ⟮η⟯.toSubalgebra
  let φ' := Subalgebra.mulMap (ℚ⟮α'⟯ : IntermediateField ℚ E').toSubalgebra ℚ⟮η'⟯.toSubalgebra
  have hφ_inj : Function.Injective φ :=
    Subalgebra.linearDisjoint_iff_injective.mp (IntermediateField.linearDisjoint_iff'.mp hdisj)
  have hφ'_inj : Function.Injective φ' :=
    Subalgebra.linearDisjoint_iff_injective.mp (IntermediateField.linearDisjoint_iff'.mp hdisj')
  let x : ℚ⟮α⟯.toSubalgebra ⊗[ℚ] ℚ⟮η⟯.toSubalgebra :=
    ⟨α, mem_adjoin_simple_self ℚ α⟩ ⊗ₜ[ℚ] ⟨η, mem_adjoin_simple_self ℚ η⟩
  have hφx : φ x = α * η := rfl
  have hA_gen : eA ⟨α, mem_adjoin_simple_self ℚ α⟩ = ⟨α', mem_adjoin_simple_self ℚ α'⟩ := by
    apply Subtype.ext
    change ((pbA.equivOfMinpoly pbA' hminA pbA.gen : ℚ⟮α'⟯) : E') = α'
    rw [pbA.equivOfMinpoly_gen pbA' hminA]
    rfl
  have hB_gen : eB ⟨η, mem_adjoin_simple_self ℚ η⟩ = ⟨η', mem_adjoin_simple_self ℚ η'⟩ := by
    apply Subtype.ext
    change ((pbB.equivOfMinpoly pbB' hminB pbB.gen : ℚ⟮η'⟯) : E') = η'
    rw [pbB.equivOfMinpoly_gen pbB' hminB]
    rfl
  have hφ'ex : φ' (eT x) = α' * η' := by
    change (eA ⟨α, mem_adjoin_simple_self ℚ α⟩ : E') * (eB ⟨η, mem_adjoin_simple_self ℚ η⟩ : E') =
      α' * η'
    rw [hA_gen, hB_gen]
  rw [relativeCyclotomic_def, relativeCyclotomic_def, ← hφx, ← hφ'ex,
    minpoly.algHom_eq φ hφ_inj x, minpoly.algHom_eq φ' hφ'_inj (eT x)]
  exact minpoly.algHom_eq eT.toAlgHom eT.injective x

/-- Specialization of well-definedness to the divisor root `ζ ^ (m / d)` of a primitive `m`-th
root of unity `ζ`. -/
theorem relativeCyclotomic_eq_of_minpoly_eq_div
    {E' : Type*} [Field E'] [CharZero E']
    {α ζ : E} {α' η' : E'} {m d : ℕ} (hm : 0 < m) (hd : d ∣ m)
    (hα : IsIntegral ℚ α) (hmin : minpoly ℚ α' = minpoly ℚ α)
    (hζ : IsPrimitiveRoot ζ m) (hη' : IsPrimitiveRoot η' d)
    (hdisj : (ℚ⟮α⟯ : IntermediateField ℚ E).LinearDisjoint ℚ⟮ζ⟯)
    (hdisj' : (ℚ⟮α'⟯ : IntermediateField ℚ E').LinearDisjoint ℚ⟮η'⟯) :
    relativeCyclotomic α' η' = relativeCyclotomic α (ζ ^ (m / d)) :=
  relativeCyclotomic_eq_of_minpoly_eq (Nat.pos_of_dvd_of_pos hd hm) hα hmin
    (isPrimitiveRoot_pow_div hζ hd hm) hη' (linearDisjoint_adjoin_pow_div hdisj m d) hdisj'

/-- For any `η` satisfying `η ^ m = 1`, the relative cyclotomic polynomial `relativeCyclotomic α η`
divides `relativePowerPoly α m`. -/
theorem relativeCyclotomic_dvd_relativePowerPoly_of_pow_eq_one {α η : E} {m : ℕ}
    (hη : η ^ m = 1) : relativeCyclotomic α η ∣ relativePowerPoly α m := by
  rw [relativeCyclotomic_def]
  apply minpoly.dvd
  rw [aeval_relativePowerPoly, mul_pow, hη, mul_one, powerMinpoly_def, minpoly.aeval]

/-- For a primitive `m`-th root of unity `ζ` and any `d`, `relativeCyclotomic α (ζ ^ (m / d))`
divides `relativePowerPoly α m`. -/
theorem relativeCyclotomic_dvd_relativePowerPoly {α ζ : E} {m d : ℕ}
    (hζ : IsPrimitiveRoot ζ m) :
    relativeCyclotomic α (ζ ^ (m / d)) ∣ relativePowerPoly α m :=
  relativeCyclotomic_dvd_relativePowerPoly_of_pow_eq_one (pow_div_pow_eq_one hζ)

/-- Distinct divisors `d₁ ≠ d₂` of `m` yield distinct relative cyclotomic polynomials
`relativeCyclotomic α (ζ ^ (m / d₁)) ≠ relativeCyclotomic α (ζ ^ (m / d₂))`. -/
theorem relativeCyclotomic_ne_of_ne {α ζ : E} {m d₁ d₂ : ℕ}
    (hm : 0 < m) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree)
    (hd₁ : d₁ ∣ m) (hd₂ : d₂ ∣ m) (hne : d₁ ≠ d₂) :
    relativeCyclotomic α (ζ ^ (m / d₁)) ≠ relativeCyclotomic α (ζ ^ (m / d₂)) := by
  intro heq
  let η₁ : E := ζ ^ (m / d₁)
  let η₂ : E := ζ ^ (m / d₂)
  have hη₁ : IsPrimitiveRoot η₁ d₁ := isPrimitiveRoot_pow_div hζ hd₁ hm
  have hη₂ : IsPrimitiveRoot η₂ d₂ := isPrimitiveRoot_pow_div hζ hd₂ hm
  let pb₁ := IntermediateField.adjoin.powerBasis
    (hα.mul (isIntegral_rat_of_isPrimitiveRoot hη₁ (Nat.pos_of_dvd_of_pos hd₁ hm)))
  let pb₂ := IntermediateField.adjoin.powerBasis
    (hα.mul (isIntegral_rat_of_isPrimitiveRoot hη₂ (Nat.pos_of_dvd_of_pos hd₂ hm)))
  have hmin : minpoly ℚ pb₁.gen = minpoly ℚ pb₂.gen := by
    rw [minpoly_powerBasis_gen, minpoly_powerBasis_gen]
    simpa [relativeCyclotomic_def] using heq
  let e : ℚ⟮α * η₁⟯ ≃ₐ[ℚ] ℚ⟮α * η₂⟯ := pb₁.equivOfMinpoly pb₂ hmin
  have he_gen : (e ⟨α * η₁, mem_adjoin_simple_self ℚ (α * η₁)⟩ : E) = α * η₂ :=
    congr_arg Subtype.val (pb₁.equivOfMinpoly_gen pb₂ hmin)
  have hsup₁ : (ℚ⟮α * η₁⟯ : IntermediateField ℚ E) = ℚ⟮α⟯ ⊔ ℚ⟮η₁⟯ :=
    adjoin_mul_primitiveRoot_eq_sup hα hα0 hζ hdeg
  have hsup₂ : (ℚ⟮α * η₂⟯ : IntermediateField ℚ E) = ℚ⟮α⟯ ⊔ ℚ⟮η₂⟯ :=
    adjoin_mul_primitiveRoot_eq_sup hα hα0 hζ hdeg
  have hα₁ : α ∈ (ℚ⟮α * η₁⟯ : IntermediateField ℚ E) :=
    hsup₁.symm ▸ (le_sup_left (a := (ℚ⟮α⟯ : IntermediateField ℚ E)) (b := ℚ⟮η₁⟯)
      (mem_adjoin_simple_self ℚ α))
  have hη₁_mem : η₁ ∈ (ℚ⟮α * η₁⟯ : IntermediateField ℚ E) :=
    hsup₁.symm ▸ (le_sup_right (a := (ℚ⟮α⟯ : IntermediateField ℚ E)) (b := ℚ⟮η₁⟯)
      (mem_adjoin_simple_self ℚ η₁))
  have hα₂ : α ∈ (ℚ⟮α * η₂⟯ : IntermediateField ℚ E) :=
    hsup₂.symm ▸ (le_sup_left (a := (ℚ⟮α⟯ : IntermediateField ℚ E)) (b := ℚ⟮η₂⟯)
      (mem_adjoin_simple_self ℚ α))
  have hη₂_mem : η₂ ∈ (ℚ⟮α * η₂⟯ : IntermediateField ℚ E) :=
    hsup₂.symm ▸ (le_sup_right (a := (ℚ⟮α⟯ : IntermediateField ℚ E)) (b := ℚ⟮η₂⟯)
      (mem_adjoin_simple_self ℚ η₂))
  have hαm₁ : α ^ m ∈ (ℚ⟮α * η₁⟯ : IntermediateField ℚ E) := pow_mem hα₁ m
  have hαm₂ : α ^ m ∈ (ℚ⟮α * η₂⟯ : IntermediateField ℚ E) := pow_mem hα₂ m
  have he_αm : e ⟨α ^ m, hαm₁⟩ = ⟨α ^ m, hαm₂⟩ := by
    have h1 : (⟨α * η₁, mem_adjoin_simple_self ℚ (α * η₁)⟩ : ℚ⟮α * η₁⟯) ^ m = ⟨α ^ m, hαm₁⟩ :=
      Subtype.ext (by simp [η₁, mul_pow, pow_div_pow_eq_one hζ])
    have h2 : (⟨α * η₂, mem_adjoin_simple_self ℚ (α * η₂)⟩ : ℚ⟮α * η₂⟯) ^ m = ⟨α ^ m, hαm₂⟩ :=
      Subtype.ext (by simp [η₂, mul_pow, pow_div_pow_eq_one hζ])
    rw [← h1, map_pow]
    apply Subtype.ext
    simpa [he_gen] using congr_arg Subtype.val h2
  have he_α : (e ⟨α, hα₁⟩ : E) = α := by
    have hmem : α ∈ Algebra.adjoin ℚ ({α ^ m} : Set E) := by
      have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (hα.pow m).isAlgebraic
      rw [← hsub, adjoin_pow_eq_adjoin hα hdeg]
      exact mem_adjoin_simple_self ℚ α
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨p, hp⟩ := hmem
    have hsub₁ : (⟨α, hα₁⟩ : ℚ⟮α * η₁⟯) = aeval (⟨α ^ m, hαm₁⟩ : ℚ⟮α * η₁⟯) p :=
      Subtype.ext (hp.symm.trans (val_aeval_mk hαm₁ p).symm)
    have he_eval : e (aeval (⟨α ^ m, hαm₁⟩ : ℚ⟮α * η₁⟯) p) =
        aeval (⟨α ^ m, hαm₂⟩ : ℚ⟮α * η₂⟯) p := by
      rw [← he_αm]
      exact (Polynomial.aeval_algHom_apply e.toAlgHom (⟨α ^ m, hαm₁⟩ : ℚ⟮α * η₁⟯) p).symm
    rw [hsub₁, he_eval]
    exact (val_aeval_mk hαm₂ p).trans hp
  have he_η : e ⟨η₁, hη₁_mem⟩ = ⟨η₂, hη₂_mem⟩ := by
    apply Subtype.ext
    have hmul : (⟨α, hα₁⟩ : ℚ⟮α * η₁⟯) * ⟨η₁, hη₁_mem⟩ =
        ⟨α * η₁, mem_adjoin_simple_self ℚ (α * η₁)⟩ := Subtype.ext rfl
    have hprod := congr_arg (fun y : ℚ⟮α * η₂⟯ ↦ (y : E)) (congr_arg e hmul)
    rw [map_mul, IntermediateField.coe_mul, he_gen, he_α] at hprod
    exact mul_left_cancel₀ hα0 hprod
  have hd₂_dvd_d₁ : d₂ ∣ d₁ := by
    apply hη₂.dvd_of_pow_eq_one
    have hpow : (⟨η₁, hη₁_mem⟩ : ℚ⟮α * η₁⟯) ^ d₁ = 1 := Subtype.ext (by simp [hη₁.pow_eq_one])
    have h := congr_arg (fun y : ℚ⟮α * η₂⟯ ↦ (y : E)) (congr_arg e hpow)
    rw [map_pow, he_η, map_one, IntermediateField.coe_pow, OneMemClass.coe_one] at h
    exact h
  have hd₁_dvd_d₂ : d₁ ∣ d₂ := by
    apply hη₁.dvd_of_pow_eq_one
    have hpow : (⟨η₂, hη₂_mem⟩ : ℚ⟮α * η₂⟯) ^ d₂ = 1 := Subtype.ext (by simp [hη₂.pow_eq_one])
    have hpow' : e ((⟨η₁, hη₁_mem⟩ : ℚ⟮α * η₁⟯) ^ d₂) = e 1 := by
      rw [map_pow, he_η, hpow, map_one]
    exact congr_arg Subtype.val (e.injective hpow')
  exact hne (Nat.dvd_antisymm hd₁_dvd_d₂ hd₂_dvd_d₁)

private lemma isCoprime_of_monic_irreducible_ne {p q : ℚ[X]}
    (hp_mon : p.Monic) (hq_mon : q.Monic)
    (hp_irr : Irreducible p) (hq_irr : Irreducible q) (hne : p ≠ q) : IsCoprime p q := by
  rw [hp_irr.coprime_iff_not_dvd]
  intro hdvd
  exact hne (Polynomial.eq_of_monic_of_associated hp_mon hq_mon
    (hp_irr.associated_of_dvd hq_irr hdvd))

private lemma monic_irreducible_pairwise_coprime_relativeCyclotomic {α ζ : E} {m : ℕ}
    (hm : 0 < m) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree) :
    (∀ d ∈ m.divisors, (relativeCyclotomic α (ζ ^ (m / d))).Monic) ∧
    (∀ d ∈ m.divisors, Irreducible (relativeCyclotomic α (ζ ^ (m / d)))) ∧
    (m.divisors : Set ℕ).Pairwise
      (fun d₁ d₂ ↦ IsCoprime (relativeCyclotomic α (ζ ^ (m / d₁)))
        (relativeCyclotomic α (ζ ^ (m / d₂)))) := by
  have hmon : ∀ d ∈ m.divisors, (relativeCyclotomic α (ζ ^ (m / d))).Monic := fun d hd ↦ by
    have hdiv := Nat.dvd_of_mem_divisors hd
    exact monic_relativeCyclotomic hα
      (isIntegral_rat_of_isPrimitiveRoot (isPrimitiveRoot_pow_div hζ hdiv hm)
        (Nat.pos_of_dvd_of_pos hdiv hm))
  have hirr : ∀ d ∈ m.divisors, Irreducible (relativeCyclotomic α (ζ ^ (m / d))) := fun d hd ↦ by
    have hdiv := Nat.dvd_of_mem_divisors hd
    exact irreducible_relativeCyclotomic hα
      (isIntegral_rat_of_isPrimitiveRoot (isPrimitiveRoot_pow_div hζ hdiv hm)
        (Nat.pos_of_dvd_of_pos hdiv hm))
  refine ⟨hmon, hirr, fun d₁ hd₁ d₂ hd₂ hne ↦
    isCoprime_of_monic_irreducible_ne (hmon d₁ hd₁) (hmon d₂ hd₂) (hirr d₁ hd₁) (hirr d₂ hd₂)
      (relativeCyclotomic_ne_of_ne hm hα hα0 hζ hdeg
        (Nat.dvd_of_mem_divisors hd₁) (Nat.dvd_of_mem_divisors hd₂) hne)⟩

/-- For a nonzero algebraic element `α` over `ℚ`, `m > 0`, and a primitive `m`-th root of unity
`ζ` such that `ℚ⟮α⟯` and `ℚ⟮ζ⟯` are linearly disjoint over `ℚ` and `deg(α ^ m) = deg(α)`, the
polynomial `relativePowerPoly α m` factors over `ℚ` as the product of
`relativeCyclotomic α (ζ ^ (m / d))` over all divisors `d ∈ m.divisors`. -/
theorem mainTheorem_factorization {α ζ : E} {m : ℕ}
    (hm : 0 < m) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    (hdisj : (ℚ⟮α⟯ : IntermediateField ℚ E).LinearDisjoint ℚ⟮ζ⟯)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree) :
    relativePowerPoly α m = ∏ d ∈ m.divisors, relativeCyclotomic α (ζ ^ (m / d)) := by
  obtain ⟨hmon, _, hcop⟩ :=
    monic_irreducible_pairwise_coprime_relativeCyclotomic hm hα hα0 hζ hdeg
  have hdvd : (∏ d ∈ m.divisors, relativeCyclotomic α (ζ ^ (m / d))) ∣ relativePowerPoly α m :=
    Finset.prod_dvd_of_coprime hcop fun d _ ↦ relativeCyclotomic_dvd_relativePowerPoly hζ
  have hdeg_eq :
      (∏ d ∈ m.divisors, relativeCyclotomic α (ζ ^ (m / d))).natDegree =
        (relativePowerPoly α m).natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
    calc
      ∑ d ∈ m.divisors, (relativeCyclotomic α (ζ ^ (m / d))).natDegree
          = ∑ d ∈ m.divisors, (minpoly ℚ α).natDegree * d.totient :=
            Finset.sum_congr rfl fun d hd ↦
              natDegree_relativeCyclotomic_eq hm hα hα0 hζ hdisj hdeg (Nat.dvd_of_mem_divisors hd)
      _ = (minpoly ℚ α).natDegree * ∑ d ∈ m.divisors, d.totient := (Finset.mul_sum ..).symm
      _ = (minpoly ℚ α).natDegree * m := by rw [Nat.sum_totient]
      _ = (powerMinpoly α m).natDegree * m := by rw [powerMinpoly_def, hdeg]
      _ = (relativePowerPoly α m).natDegree := (natDegree_relativePowerPoly α m).symm
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (Polynomial.monic_prod_of_monic _ _ hmon)
    (monic_relativePowerPoly hα hm.ne') hdvd hdeg_eq.ge

private lemma squarefree_finset_prod_of_pairwise_coprime {ι : Type*}
    (s : Finset ι) (f : ι → ℚ[X])
    (hsq : ∀ i ∈ s, Squarefree (f i))
    (hcop : (s : Set ι).Pairwise (fun i j ↦ IsCoprime (f i) (f j))) :
    Squarefree (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, squarefree_mul_iff]
    have hcop_at : IsCoprime (f a) (∏ b ∈ t, f b) :=
      IsCoprime.prod_right fun b hb ↦
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
    exact ⟨hcop_at.isRelPrime, hsq a (Finset.mem_insert_self a t),
      ih (fun i hi ↦ hsq i (Finset.mem_insert_of_mem hi)) (hcop.mono (by simp))⟩

private lemma prime_dvd_finset_prod_iff {ι : Type*}
    {p : ℚ[X]} (hp : Prime p) (s : Finset ι) (f : ι → ℚ[X]) :
    p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h)
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

/-- For a nonzero algebraic element `α` over `ℚ`, `m > 0`, and a primitive `m`-th root of unity
`ζ` such that `ℚ⟮α⟯` and `ℚ⟮ζ⟯` are linearly disjoint over `ℚ` and `deg(α ^ m) = deg(α)`,
`relativePowerPoly α m` is squarefree and its monic irreducible factors over `ℚ` are in bijection
with `d ∈ m.divisors` via `d ↦ relativeCyclotomic α (ζ ^ (m / d))`. -/
theorem mainTheorem_unique_irreducible_factors {α ζ : E} {m : ℕ}
    (hm : 0 < m) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    (hdisj : (ℚ⟮α⟯ : IntermediateField ℚ E).LinearDisjoint ℚ⟮ζ⟯)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree) :
    Squarefree (relativePowerPoly α m) ∧
      ∀ p : ℚ[X], p.Monic → Irreducible p →
        (p ∣ relativePowerPoly α m ↔
          ∃! d, d ∈ m.divisors ∧ p = relativeCyclotomic α (ζ ^ (m / d))) := by
  have hfac := mainTheorem_factorization hm hα hα0 hζ hdisj hdeg
  obtain ⟨hmon, hirr, hcop⟩ :=
    monic_irreducible_pairwise_coprime_relativeCyclotomic hm hα hα0 hζ hdeg
  refine ⟨?_, ?_⟩
  · rw [hfac]
    exact squarefree_finset_prod_of_pairwise_coprime m.divisors _
      (fun d hd ↦ (hirr d hd).squarefree) hcop
  · intro p hp_mon hp_irr
    constructor
    · intro hp_dvd
      rw [hfac, prime_dvd_finset_prod_iff hp_irr.prime] at hp_dvd
      obtain ⟨d, hd, hpd⟩ := hp_dvd
      have hpeq : p = relativeCyclotomic α (ζ ^ (m / d)) :=
        Polynomial.eq_of_monic_of_associated hp_mon (hmon d hd)
          (hp_irr.associated_of_dvd (hirr d hd) hpd)
      refine ⟨d, ⟨hd, hpeq⟩, ?_⟩
      rintro d' ⟨hd', hpeq'⟩
      by_contra hne
      exact relativeCyclotomic_ne_of_ne hm hα hα0 hζ hdeg
        (Nat.dvd_of_mem_divisors hd') (Nat.dvd_of_mem_divisors hd) hne
        (hpeq'.symm.trans hpeq)
    · rintro ⟨d, ⟨_, rfl⟩, _⟩
      exact relativeCyclotomic_dvd_relativePowerPoly hζ

/-- For a nonzero algebraic element `α` over `ℚ`, `m > 0`, and a primitive `m`-th root of unity
`ζ` such that `ℚ⟮α⟯` and `ℚ⟮ζ⟯` are linearly disjoint over `ℚ` and `deg(α ^ m) = deg(α)`, the
polynomial `relativePowerPoly α m` is separable over `ℚ`. -/
theorem separable_relativePowerPoly {α ζ : E} {m : ℕ}
    (hm : 0 < m) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    (hdisj : (ℚ⟮α⟯ : IntermediateField ℚ E).LinearDisjoint ℚ⟮ζ⟯)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree) :
    (relativePowerPoly α m).Separable :=
  PerfectField.separable_iff_squarefree.mpr
    (mainTheorem_unique_irreducible_factors hm hα hα0 hζ hdisj hdeg).1

/-- For a nonzero algebraic number `α ∈ ℂ` and `m > 0` such that `ℚ⟮α⟯` and
`ℚ⟮Complex.exp (2 * Real.pi * Complex.I / m)⟯` are linearly disjoint over `ℚ` and
`deg(α ^ m) = deg(α)`, `relativePowerPoly α m` is squarefree and factors over `ℚ` into the
irreducible polynomials `relativeCyclotomic α (Complex.exp (2 * Real.pi * Complex.I / m) ^ (m / d))`
of degree `(minpoly ℚ α).natDegree * d.totient` for `d ∈ m.divisors`. -/
theorem mainTheorem_complex {α : ℂ} {m : ℕ}
    (hm : 0 < m) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0)
    (hdisj : (ℚ⟮α⟯ : IntermediateField ℚ ℂ).LinearDisjoint
      ℚ⟮Complex.exp (2 * Real.pi * Complex.I / m)⟯)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree) :
    relativePowerPoly α m =
      ∏ d ∈ m.divisors,
        relativeCyclotomic α ((Complex.exp (2 * Real.pi * Complex.I / m)) ^ (m / d)) ∧
    (∀ d ∈ m.divisors,
      Irreducible
        (relativeCyclotomic α ((Complex.exp (2 * Real.pi * Complex.I / m)) ^ (m / d))) ∧
      (relativeCyclotomic α
        ((Complex.exp (2 * Real.pi * Complex.I / m)) ^ (m / d))).natDegree =
          (minpoly ℚ α).natDegree * d.totient) ∧
    Squarefree (relativePowerPoly α m) := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m :=
    Complex.isPrimitiveRoot_exp m hm.ne'
  refine ⟨mainTheorem_factorization hm hα hα0 hζ hdisj hdeg, ?_,
    (mainTheorem_unique_irreducible_factors hm hα hα0 hζ hdisj hdeg).1⟩
  intro d hd
  have hdiv := Nat.dvd_of_mem_divisors hd
  exact ⟨irreducible_relativeCyclotomic hα
      (isIntegral_rat_of_isPrimitiveRoot (isPrimitiveRoot_pow_div hζ hdiv hm)
        (Nat.pos_of_dvd_of_pos hdiv hm)),
    natDegree_relativeCyclotomic_eq hm hα hα0 hζ hdisj hdeg hdiv⟩

private lemma algebraMap_int_rat_eq : algebraMap ℤ ℚ = Int.castRingHom ℚ := by
  ext
  simp

/-- If `α` is an algebraic integer, then `powerMinpoly α m` is the image of a monic integer
polynomial in `ℤ[X]`. -/
theorem powerMinpoly_int_coeffs {α : E} (hα : IsIntegral ℤ α) (m : ℕ) :
    ∃ g : ℤ[X], g.Monic ∧ powerMinpoly α m = g.map (Int.castRingHom ℚ) := by
  refine ⟨minpoly ℤ (α ^ m), minpoly.monic (hα.pow m), ?_⟩
  rw [powerMinpoly_def, ← algebraMap_int_rat_eq]
  exact minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hα.pow m)

/-- If `α` is an algebraic integer and `m ≠ 0`, then `relativePowerPoly α m` is the image of a
monic integer polynomial in `ℤ[X]`. -/
theorem relativePowerPoly_int_coeffs {α : E} (hα : IsIntegral ℤ α) {m : ℕ} (hm : m ≠ 0) :
    ∃ g : ℤ[X], g.Monic ∧ relativePowerPoly α m = g.map (Int.castRingHom ℚ) := by
  obtain ⟨h, hh_mon, hh_eq⟩ := powerMinpoly_int_coeffs hα m
  refine ⟨h.comp (X ^ m), hh_mon.comp (monic_X_pow m) (by simp [hm]), ?_⟩
  rw [relativePowerPoly_def, hh_eq, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]

/-- If `α` is an algebraic integer and `η` is a primitive `d`-th root of unity (`0 < d`), then
`relativeCyclotomic α η` is the image of a monic integer polynomial in `ℤ[X]`. -/
theorem relativeCyclotomic_int_coeffs {α η : E} (hα : IsIntegral ℤ α) {d : ℕ}
    (hd : 0 < d) (hη : IsPrimitiveRoot η d) :
    ∃ g : ℤ[X], g.Monic ∧ relativeCyclotomic α η = g.map (Int.castRingHom ℚ) := by
  have hint : IsIntegral ℤ (α * η) := hα.mul (isIntegral_int_of_isPrimitiveRoot hη hd)
  refine ⟨minpoly ℤ (α * η), minpoly.monic hint, ?_⟩
  rw [relativeCyclotomic_def, ← algebraMap_int_rat_eq]
  exact minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint

/-- When the base algebraic number is `α = 1` (with minimal polynomial `X - 1`),
`relativePowerPoly 1 m = X ^ m - 1`. -/
theorem relativePowerPoly_one_eq_X_pow_sub_one (m : ℕ) :
    relativePowerPoly (1 : E) m = X ^ m - 1 := by
  have hmin : minpoly ℚ (1 : E) = X - 1 :=
    (minpoly.eq_of_irreducible_of_monic (Polynomial.irreducible_X_sub_C (1 : ℚ))
      (by simp) (Polynomial.monic_X_sub_C (1 : ℚ))).symm
  rw [relativePowerPoly_def, powerMinpoly_def, one_pow, hmin, sub_comp, X_comp, one_comp]

/-- When the base algebraic number is `α = 1` and `η` is a primitive `d`-th root of unity
(`0 < d`), `relativeCyclotomic 1 η = Polynomial.cyclotomic d ℚ`. -/
theorem relativeCyclotomic_one_eq_cyclotomic {η : E} {d : ℕ}
    (hd : 0 < d) (hη : IsPrimitiveRoot η d) :
    relativeCyclotomic (1 : E) η = Polynomial.cyclotomic d ℚ := by
  rw [relativeCyclotomic_def, one_mul]
  exact minpoly_eq_cyclotomic_of_isPrimitiveRoot hη hd

end MainTheorem

section GaloisGroup

variable {E : Type*} [Field E] [CharZero E]

private lemma isGalois_adjoin_isPrimitiveRoot {η : E} {d : ℕ}
    (hd : 0 < d) (hη : IsPrimitiveRoot η d) : IsGalois ℚ ℚ⟮η⟯ := by
  have hroot : aeval η (Polynomial.cyclotomic d ℚ) = 0 := by
    rw [← minpoly_eq_cyclotomic_of_isPrimitiveRoot hη hd]
    exact minpoly.aeval ℚ η
  exact (isGaloisPolynomial_iff_isGalois_of_root
    (Polynomial.cyclotomic.irreducible_rat hd) hroot).mp (isGaloisPolynomial_cyclotomic hd.ne')

/-- For a nonzero algebraic element `α` over `ℚ`, `m > 0`, and a primitive `m`-th root of unity
`ζ` such that `ℚ⟮α⟯` and `ℚ⟮ζ⟯` are linearly disjoint over `ℚ`, `deg(α ^ m) = deg(α)`, and
`ℚ⟮α⟯ / ℚ` is Galois, every divisor `d ∣ m` yields a Galois polynomial
`relativeCyclotomic α (ζ ^ (m / d))` of degree `d.totient * (minpoly ℚ α).natDegree`. -/
theorem corollary_isGaloisPolynomial_relativeCyclotomic {α ζ : E} {m d : ℕ}
    (hm : 0 < m) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    (hdisj : (ℚ⟮α⟯ : IntermediateField ℚ E).LinearDisjoint ℚ⟮ζ⟯)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree)
    (hgal : IsGalois ℚ ℚ⟮α⟯) (hd : d ∣ m) :
    IsGaloisPolynomial (relativeCyclotomic α (ζ ^ (m / d))) ∧
      (relativeCyclotomic α (ζ ^ (m / d))).natDegree = d.totient * (minpoly ℚ α).natDegree := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hζd : IsPrimitiveRoot (ζ ^ (m / d)) d := isPrimitiveRoot_pow_div hζ hd hm
  have hζd_int := isIntegral_rat_of_isPrimitiveRoot hζd hd_pos
  have : IsGalois ℚ ℚ⟮ζ ^ (m / d)⟯ := isGalois_adjoin_isPrimitiveRoot hd_pos hζd
  have hgal_mul : IsGalois ℚ ℚ⟮α * ζ ^ (m / d)⟯ :=
    IsGalois.of_algEquiv
      (IntermediateField.equivOfEq (adjoin_mul_primitiveRoot_eq_sup hα hα0 hζ hdeg).symm)
  refine ⟨(isGaloisPolynomial_iff_isGalois_of_root
      (irreducible_relativeCyclotomic hα hζd_int) (aeval_relativeCyclotomic α _)).mpr hgal_mul, ?_⟩
  rw [natDegree_relativeCyclotomic_eq hm hα hα0 hζ hdisj hdeg hd, mul_comm]

private lemma galSupInfSubgroup_eq_top_of_inf_eq_bot
    {M N : IntermediateField ℚ E} [Normal ℚ M] [IsGalois ℚ N] [FiniteDimensional ℚ N]
    (hinf : M ⊓ N = ⊥) : IntermediateField.galSupInfSubgroup M N = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [IntermediateField.mem_galSupInfSubgroup_iff]
  intro x
  have hx : x.1 ∈ (⊥ : IntermediateField ℚ E) := (SetLike.ext_iff.mp hinf x.1).mp x.2
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hx
  have hxM : (⟨x.1, x.2.1⟩ : M) = algebraMap ℚ M q := Subtype.ext hq.symm
  have hxN : (⟨x.1, x.2.2⟩ : N) = algebraMap ℚ N q := Subtype.ext hq.symm
  rw [hxM, hxN, f.1.commutes, f.2.commutes]
  rfl

private lemma isCyclotomicExtension_adjoin_isPrimitiveRoot {η : E} {d : ℕ}
    (hd : 0 < d) (hη : IsPrimitiveRoot η d) :
    IsCyclotomicExtension {d} ℚ ℚ⟮η⟯ := by
  rw [IsCyclotomicExtension.iff_adjoin_eq_top]
  let r : ℚ⟮η⟯ := ⟨η, mem_adjoin_simple_self ℚ η⟩
  have hr : IsPrimitiveRoot r d := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨Subtype.ext (by simpa [r] using hη.pow_eq_one), fun l hl ↦ ?_⟩
    exact hη.dvd_of_pow_eq_one l (congr_arg Subtype.val hl)
  refine ⟨fun n hn _ ↦ ?_, ?_⟩
  · rw [Set.mem_singleton_iff.mp hn]
    exact ⟨r, hr⟩
  · rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ Algebra.adjoin ℚ ({η} : Set E) := by
      have hsub : (ℚ⟮η⟯ : IntermediateField ℚ E).toSubalgebra = Algebra.adjoin ℚ ({η} : Set E) :=
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (isIntegral_rat_of_isPrimitiveRoot hη hd).isAlgebraic
      have hx' := x.2
      change x.1 ∈ (ℚ⟮η⟯ : IntermediateField ℚ E).toSubalgebra at hx'
      rwa [hsub] at hx'
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, hp⟩ := hx
    have hmem_r : r ∈ {b : ℚ⟮η⟯ | ∃ n ∈ ({d} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} :=
      ⟨d, Set.mem_singleton d, hd.ne', hr.pow_eq_one⟩
    have hle : Algebra.adjoin ℚ ({r} : Set ℚ⟮η⟯) ≤
        Algebra.adjoin ℚ {b : ℚ⟮η⟯ | ∃ n ∈ ({d} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} :=
      Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hmem_r)
    apply hle
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨p, Subtype.ext ((val_aeval_mk (mem_adjoin_simple_self ℚ η) p).trans hp)⟩

/-- For a nonzero algebraic element `α` over `ℚ`, `m > 0`, and a primitive `m`-th root of unity
`ζ` such that `ℚ⟮α⟯` and `ℚ⟮ζ⟯` are linearly disjoint over `ℚ`, `deg(α ^ m) = deg(α)`, and
`ℚ⟮α⟯ / ℚ` is Galois, for every divisor `d ∣ m` the Galois group of
`relativeCyclotomic α (ζ ^ (m / d))` is isomorphic to
`(minpoly ℚ α).Gal × (Polynomial.cyclotomic d ℚ).Gal`. -/
theorem gal_relativeCyclotomic_mulEquiv_prod {α ζ : E} {m d : ℕ}
    (hm : 0 < m) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    (hdisj : (ℚ⟮α⟯ : IntermediateField ℚ E).LinearDisjoint ℚ⟮ζ⟯)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree)
    (hgal : IsGalois ℚ ℚ⟮α⟯) (hd : d ∣ m) :
    Nonempty
      ((relativeCyclotomic α (ζ ^ (m / d))).Gal ≃*
        (minpoly ℚ α).Gal × (Polynomial.cyclotomic d ℚ).Gal) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hζd : IsPrimitiveRoot (ζ ^ (m / d)) d := isPrimitiveRoot_pow_div hζ hd hm
  have hζd_int := isIntegral_rat_of_isPrimitiveRoot hζd hd_pos
  have : FiniteDimensional ℚ ℚ⟮ζ ^ (m / d)⟯ := IntermediateField.adjoin.finiteDimensional hζd_int
  have : IsGalois ℚ ℚ⟮ζ ^ (m / d)⟯ := isGalois_adjoin_isPrimitiveRoot hd_pos hζd
  have htop := galSupInfSubgroup_eq_top_of_inf_eq_bot
    (linearDisjoint_adjoin_pow_div hdisj m d).inf_eq_bot
  let eSupProd : Gal(↥((ℚ⟮α⟯ : IntermediateField ℚ E) ⊔ ℚ⟮ζ ^ (m / d)⟯)/ℚ) ≃*
      Gal(ℚ⟮α⟯/ℚ) × Gal(ℚ⟮ζ ^ (m / d)⟯/ℚ) :=
    (IntermediateField.galSupRestrictInfEquiv (ℚ⟮α⟯ : IntermediateField ℚ E) ℚ⟮ζ ^ (m / d)⟯).trans
      ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)
  have hgal_Φ := (corollary_isGaloisPolynomial_relativeCyclotomic hm hα hα0 hζ hdisj hdeg hgal hd).1
  have : (relativeCyclotomic α (ζ ^ (m / d))).IsSplittingField ℚ ℚ⟮α * ζ ^ (m / d)⟯ :=
    hgal_Φ.isSplittingField_of_root (aeval_relativeCyclotomic α _)
  have hgal_f : IsGaloisPolynomial (minpoly ℚ α) :=
    (isGaloisPolynomial_iff_isGalois_of_root (minpoly.irreducible hα) (minpoly.aeval ℚ α)).mpr hgal
  have : (minpoly ℚ α).IsSplittingField ℚ ℚ⟮α⟯ :=
    hgal_f.isSplittingField_of_root (minpoly.aeval ℚ α)
  have hroot_cyc : aeval (ζ ^ (m / d)) (Polynomial.cyclotomic d ℚ) = 0 := by
    rw [← minpoly_eq_cyclotomic_of_isPrimitiveRoot hζd hd_pos]
    exact minpoly.aeval ℚ _
  have : (Polynomial.cyclotomic d ℚ).IsSplittingField ℚ ℚ⟮ζ ^ (m / d)⟯ :=
    (isGaloisPolynomial_cyclotomic hd_pos.ne').isSplittingField_of_root hroot_cyc
  let eΦ : (relativeCyclotomic α (ζ ^ (m / d))).SplittingField ≃ₐ[ℚ]
      ↥((ℚ⟮α⟯ : IntermediateField ℚ E) ⊔ ℚ⟮ζ ^ (m / d)⟯) :=
    (Polynomial.IsSplittingField.algEquiv ℚ⟮α * ζ ^ (m / d)⟯ _).symm.trans
      (IntermediateField.equivOfEq (adjoin_mul_primitiveRoot_eq_sup hα hα0 hζ hdeg))
  let ef : ℚ⟮α⟯ ≃ₐ[ℚ] (minpoly ℚ α).SplittingField :=
    Polynomial.IsSplittingField.algEquiv ℚ⟮α⟯ _
  let ec : ℚ⟮ζ ^ (m / d)⟯ ≃ₐ[ℚ] (Polynomial.cyclotomic d ℚ).SplittingField :=
    Polynomial.IsSplittingField.algEquiv ℚ⟮ζ ^ (m / d)⟯ _
  exact ⟨(AlgEquiv.autCongr eΦ).trans
    (eSupProd.trans (MulEquiv.prodCongr (AlgEquiv.autCongr ef) (AlgEquiv.autCongr ec)))⟩

/-- For a nonzero algebraic element `α` over `ℚ`, `m > 0`, and a primitive `m`-th root of unity
`ζ` such that `ℚ⟮α⟯` and `ℚ⟮ζ⟯` are linearly disjoint over `ℚ`, `deg(α ^ m) = deg(α)`, and
`ℚ⟮α⟯ / ℚ` is Galois, for every divisor `d ∣ m` the Galois group of
`relativeCyclotomic α (ζ ^ (m / d))` is isomorphic to `(minpoly ℚ α).Gal × (ZMod d)ˣ`. -/
theorem gal_relativeCyclotomic_mulEquiv_prod_units_zmod {α ζ : E} {m d : ℕ}
    (hm : 0 < m) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    (hdisj : (ℚ⟮α⟯ : IntermediateField ℚ E).LinearDisjoint ℚ⟮ζ⟯)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree)
    (hgal : IsGalois ℚ ℚ⟮α⟯) (hd : d ∣ m) :
    Nonempty
      ((relativeCyclotomic α (ζ ^ (m / d))).Gal ≃* (minpoly ℚ α).Gal × (ZMod d)ˣ) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hζd : IsPrimitiveRoot (ζ ^ (m / d)) d := isPrimitiveRoot_pow_div hζ hd hm
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : IsCyclotomicExtension {d} ℚ ℚ⟮ζ ^ (m / d)⟯ :=
    isCyclotomicExtension_adjoin_isPrimitiveRoot hd_pos hζd
  obtain ⟨e⟩ := gal_relativeCyclotomic_mulEquiv_prod hm hα hα0 hζ hdisj hdeg hgal hd
  let eCyc : (Polynomial.cyclotomic d ℚ).Gal ≃* (ZMod d)ˣ :=
    galCyclotomicEquivUnitsZMod (L := ℚ⟮ζ ^ (m / d)⟯)
      (Polynomial.cyclotomic.irreducible_rat hd_pos)
  exact ⟨e.trans (MulEquiv.prodCongr (MulEquiv.refl _) eCyc)⟩

end GaloisGroup

section MoebiusInversion

variable {E : Type*} [Field E] [CharZero E]

private lemma div_mul_div_of_dvd {c n m : ℕ} (hcn : c ∣ n) (hnm : n ∣ m) (hn : 0 < n) :
    (m / n) * (n / c) = m / c := by
  obtain ⟨a, rfl⟩ := hcn
  obtain ⟨b, rfl⟩ := hnm
  have hc : 0 < c := Nat.pos_of_mul_pos_right hn
  rw [Nat.mul_div_cancel_left b hn, Nat.mul_div_cancel_left a hc, mul_assoc,
    Nat.mul_div_cancel_left (a * b) hc, mul_comm]

/-- Multiplicative Möbius inversion in `RatFunc ℚ`: for a nonzero algebraic element `α` over `ℚ`,
`m > 0`, and a primitive `m`-th root of unity `ζ` such that `ℚ⟮α⟯` and `ℚ⟮ζ⟯` are linearly disjoint
over `ℚ` and `deg(α ^ m) = deg(α)`, `relativeCyclotomic α ζ` equals the Möbius-weighted product of
`relativePowerPoly α d` over all divisors `d ∈ m.divisors`. -/
theorem relativeCyclotomic_eq_prod_relativePowerPoly_pow_moebius {α ζ : E} {m : ℕ}
    (hm : 0 < m) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    (hdisj : (ℚ⟮α⟯ : IntermediateField ℚ E).LinearDisjoint ℚ⟮ζ⟯)
    (hdeg : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree) :
    algebraMap ℚ[X] (RatFunc ℚ) (relativeCyclotomic α ζ) =
      ∏ d ∈ m.divisors,
        (algebraMap ℚ[X] (RatFunc ℚ) (relativePowerPoly α d)) ^
          ArithmeticFunction.moebius (m / d) := by
  classical
  let f : ℕ → RatFunc ℚ := fun n ↦
    if n ∣ m then algebraMap ℚ[X] (RatFunc ℚ) (relativeCyclotomic α (ζ ^ (m / n))) else 1
  let g : ℕ → RatFunc ℚ := fun n ↦
    if n ∣ m then algebraMap ℚ[X] (RatFunc ℚ) (relativePowerPoly α n) else 1
  let s : Set ℕ := {n | n ∣ m}
  have hs : ∀ a b, a ∣ b → b ∈ s → a ∈ s := fun _ _ hab hb ↦ hab.trans hb
  have hf : ∀ n > 0, f n ≠ 0 := by
    intro n hn
    dsimp only [f]
    split_ifs with hnm
    · rw [Ne, IsFractionRing.to_map_eq_zero_iff]
      exact (monic_relativeCyclotomic hα
        (isIntegral_rat_of_isPrimitiveRoot (isPrimitiveRoot_pow_div hζ hnm hm) hn)).ne_zero
    · exact one_ne_zero
  have hg : ∀ n > 0, g n ≠ 0 := by
    intro n hn
    dsimp only [g]
    split_ifs with hnm
    · rw [Ne, IsFractionRing.to_map_eq_zero_iff]
      exact (monic_relativePowerPoly hα hn.ne').ne_zero
    · exact one_ne_zero
  have hprod : ∀ n > 0, n ∈ s → ∏ c ∈ n.divisors, f c = g n := by
    intro n hn hnm
    have hnm' : n ∣ m := hnm
    have hζn : IsPrimitiveRoot (ζ ^ (m / n)) n := isPrimitiveRoot_pow_div hζ hnm' hm
    have hfac := mainTheorem_factorization hn hα hα0 hζn
      (linearDisjoint_adjoin_pow_div hdisj m n) (natDegree_minpoly_pow_of_dvd hα hdeg hnm')
    have hfn : ∀ c ∈ n.divisors,
        f c = algebraMap ℚ[X] (RatFunc ℚ)
          (relativeCyclotomic α ((ζ ^ (m / n)) ^ (n / c))) := by
      intro c hc
      have hcn : c ∣ n := Nat.dvd_of_mem_divisors hc
      have hcm : c ∣ m := hcn.trans hnm'
      dsimp only [f]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hcm).elim), ← pow_mul, div_mul_div_of_dvd hcn hnm' hn]
    rw [Finset.prod_congr rfl hfn, ← map_prod, ← hfac]
    simp [g, hnm']
  have hinv := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_on_of_ne_zero
    s hs hf hg).mp hprod m hm dvd_rfl
  have hfm : f m = algebraMap ℚ[X] (RatFunc ℚ) (relativeCyclotomic α ζ) := by
    simp [f, Nat.div_self hm]
  rw [hfm] at hinv
  rw [← hinv, Nat.prod_divisorsAntidiagonal' (fun x y ↦ g y ^ ArithmeticFunction.moebius x)]
  refine Finset.prod_congr rfl fun d hd ↦ ?_
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  simp [g, hdm]

end MoebiusInversion

end Papers.arxiv_2111_14389
