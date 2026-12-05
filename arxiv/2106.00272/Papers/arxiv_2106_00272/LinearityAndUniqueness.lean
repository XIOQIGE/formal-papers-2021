module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna R. Gharibyan, Hakop A. Hakopian, "On
   polynomial solutions of PDE", arXiv:2106.00272v1, https://arxiv.org/abs/2106.00272. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00272.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Partial-Derivative Invariance, Nonzero-Constant-Term Criterion, and Unique Solvability

Formalizes Theorem 1.3, Corollary 1.4, and Proposition 2.4 from Anna R. Gharibyan and
Hakop A. Hakopian, *On polynomial solutions of PDE* (`arXiv:2106.00272v1`):

1. **Theorem 1.3 (`theorem_1_3`, `theorem_1_3_bivariate`)**: If `f₀` solves the homogeneous PDE
   `p(D) f = 0`, then every partial derivative `pderiv i f₀` also solves `p(D) f = 0`.
2. **Corollary 1.4 (`corollary_1_4`, `corollary_1_4_iff_coeff_zero`, `corollary_1_4_bivariate`)**:
   Over an integral domain, `p(D) f = 0` has a nonzero polynomial solution if and only if `1` is a
   solution, i.e., `p(D) 1 = p.coeff 0 = 0`.
3. **Proposition 2.4 (`proposition_2_4`, `proposition_2_4_bivariate`)**: When `p.coeff 0 ≠ 0` and
   `q ∈ Π_m`, the inhomogeneous PDE `p(D) f = q` has a unique solution `f₀ ∈ Π_m`, and `f₀` is
   also the unique solution in `Π_k` for every `k ≥ m`.

## Main declarations

* `theorem_1_3`, `theorem_1_3_bivariate`: partial derivatives of homogeneous solutions are
  homogeneous solutions (Theorem 1.3).
* `corollary_1_4`, `corollary_1_4_iff_coeff_zero`, `corollary_1_4_bivariate`: existence of a
  nonzero homogeneous solution iff `p.coeff 0 = 0` (Corollary 1.4).
* `proposition_2_4`, `proposition_2_4_bivariate`: unique solvability in `Π_m` and persistence of
  uniqueness in `Π_k` (`k ≥ m`) when `p.coeff 0 ≠ 0` (Proposition 2.4).

## Source correspondence

* Section 1, lines 110–116 of `main.tex`:
  - Theorem 1.3: `theorem_1_3`, `theorem_1_3_bivariate`.
  - Corollary 1.4: `corollary_1_4`, `corollary_1_4_iff_coeff_zero`,
    `corollary_1_4_bivariate`.
* Section 2, lines 203–220 of `main.tex`:
  - Proposition 2.4: `proposition_2_4`, `proposition_2_4_bivariate`.
-/

public section

namespace Papers.arxiv_2106_00272

open MvPolynomial

section HomogeneousInvariance

/-- If a polynomial `f₀` is a solution of the homogeneous PDE `p(D) f = 0`, then every partial
derivative `pderiv i f₀` is also a solution. -/
theorem theorem_1_3 {σ R : Type*} [CommSemiring R]
    (p f₀ : MvPolynomial σ R) (hf₀ : MvPolynomial.diffOp p f₀ = 0) (i : σ) :
    MvPolynomial.diffOp p (MvPolynomial.pderiv i f₀) = 0 := by
  rw [diffOp_comm_pderiv, hf₀, map_zero]

/-- If a bivariate polynomial `f₀` solves `p(D) f = 0`, then its partial derivatives in `x`
(`i = 0`) and `y` (`i = 1`) also solve `p(D) f = 0`. -/
theorem theorem_1_3_bivariate {R : Type*} [CommSemiring R]
    (p f₀ : MvPolynomial (Fin 2) R) (hf₀ : MvPolynomial.diffOp p f₀ = 0) (i : Fin 2) :
    MvPolynomial.diffOp p (MvPolynomial.pderiv i f₀) = 0 :=
  theorem_1_3 p f₀ hf₀ i

/-- If the constant term `p.coeff 0` is nonzero over a ring without zero divisors, then
`p(D) f = 0` implies `f = 0`. -/
theorem eq_zero_of_diffOp_eq_zero_of_coeff_zero_ne_zero
    {σ R : Type*} [CommRing R] [NoZeroDivisors R]
    {p f : MvPolynomial σ R} (hp0 : p.coeff 0 ≠ 0) (hf : MvPolynomial.diffOp p f = 0) :
    f = 0 := by
  by_contra hne
  have hord : HasZeroOrderAtOrigin p 0 := hasZeroOrderAtOrigin_zero_iff.mpr hp0
  have hmem : f ∈ MvPolynomial.restrictTotalDegree σ R (f.totalDegree + 0) := by
    rw [add_zero, MvPolynomial.mem_restrictTotalDegree]
  have htop := homogeneousComponent_diffOp_of_hasZeroOrderAtOrigin hord hmem
  rw [hf, map_zero, add_zero, MvPolynomial.homogeneousComponent_zero, MvPolynomial.diffOp_C,
    LinearMap.smul_apply] at htop
  rcases smul_eq_zero.mp htop.symm with hc | hcomp
  · exact hp0 hc
  · exact upperHomogeneousLayer_ne_zero hne hcomp

/-- Over a nontrivial ring without zero divisors, the homogeneous PDE `p(D) f = 0` admits a
nonzero polynomial solution if and only if `1` is a solution (`p(D) 1 = 0`). -/
theorem corollary_1_4 {σ R : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R]
    (p : MvPolynomial σ R) :
    (∃ f : MvPolynomial σ R, f ≠ 0 ∧ MvPolynomial.diffOp p f = 0) ↔
      MvPolynomial.diffOp p 1 = 0 := by
  refine ⟨?_, fun h1 ↦ ⟨1, one_ne_zero, h1⟩⟩
  rintro ⟨f, hne, hf⟩
  by_contra h1
  rw [diffOp_one_apply, MvPolynomial.C_eq_zero] at h1
  exact hne (eq_zero_of_diffOp_eq_zero_of_coeff_zero_ne_zero h1 hf)

/-- Over a nontrivial ring without zero divisors, the homogeneous PDE `p(D) f = 0` admits a
nonzero polynomial solution if and only if the constant term `p.coeff 0` vanishes. -/
theorem corollary_1_4_iff_coeff_zero {σ R : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R]
    (p : MvPolynomial σ R) :
    (∃ f : MvPolynomial σ R, f ≠ 0 ∧ MvPolynomial.diffOp p f = 0) ↔
      p.coeff 0 = 0 := by
  rw [corollary_1_4, diffOp_one_apply, MvPolynomial.C_eq_zero]

/-- For a bivariate polynomial `p` over a nontrivial ring without zero divisors, the homogeneous
PDE `p(D) f = 0` has a nonzero polynomial solution if and only if `p(0, 0) = 0`. -/
theorem corollary_1_4_bivariate {R : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R]
    (p : MvPolynomial (Fin 2) R) :
    (∃ f : MvPolynomial (Fin 2) R, f ≠ 0 ∧ MvPolynomial.diffOp p f = 0) ↔
      p.coeff 0 = 0 :=
  corollary_1_4_iff_coeff_zero p

end HomogeneousInvariance

section NonzeroConstantTermUniqueness

/-- When `p.coeff 0 ≠ 0` over an integral domain, `p(D)` is injective on `MvPolynomial σ R`. -/
theorem diffOp_injective_of_coeff_zero_ne_zero
    {σ R : Type*} [CommRing R] [NoZeroDivisors R]
    {p : MvPolynomial σ R} (hp0 : p.coeff 0 ≠ 0) :
    Function.Injective (MvPolynomial.diffOp p) := by
  intro f₁ f₂ h
  have hsub : MvPolynomial.diffOp p (f₁ - f₂) = 0 := by
    rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_diffOp_eq_zero_of_coeff_zero_ne_zero hp0 hsub)

/-- Restriction of `p(D)` as a linear endomorphism of `MvPolynomial.restrictTotalDegree σ R m`
when `p.coeff 0 ≠ 0`. -/
noncomputable def diffOpRestrictTotalDegreeEnd
    {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} (hp0 : p.coeff 0 ≠ 0) (m : ℕ) :
    MvPolynomial.restrictTotalDegree σ R m →ₗ[R] MvPolynomial.restrictTotalDegree σ R m where
  toFun f :=
    ⟨MvPolynomial.diffOp p f.1, by
      rw [MvPolynomial.mem_restrictTotalDegree]
      have hord : HasZeroOrderAtOrigin p 0 := hasZeroOrderAtOrigin_zero_iff.mpr hp0
      have hdeg := diffOp_totalDegree_le_of_hasZeroOrderAtOrigin (f := f.1) hord
      have hf : f.1.totalDegree ≤ m := (MvPolynomial.mem_restrictTotalDegree σ m f.1).mp f.2
      omega⟩
  map_add' f g := Subtype.ext (map_add (MvPolynomial.diffOp p) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (MvPolynomial.diffOp p) c f.1)

/-- Suppose `q ∈ Π_m^{(k)}` and the constant term of `p` is nonzero (`p.coeff 0 ≠ 0`). Then the
PDE `p(D) f = q` has a unique solution `f₀ ∈ Π_m^{(k)}`, and `f₀` is also the unique solution in
`Π_k^{(k)}` for every `k ≥ m`. -/
theorem proposition_2_4 {σ K : Type*} [Finite σ] [Field K]
    {p q : MvPolynomial σ K} {m : ℕ} (hp0 : p.coeff 0 ≠ 0)
    (hq : q ∈ MvPolynomial.restrictTotalDegree σ K m) :
    ∃ f₀ ∈ MvPolynomial.restrictTotalDegree σ K m,
      MvPolynomial.diffOp p f₀ = q ∧
      ∀ (k : ℕ), m ≤ k → ∀ f ∈ MvPolynomial.restrictTotalDegree σ K k,
        MvPolynomial.diffOp p f = q → f = f₀ := by
  have hinj : Function.Injective (diffOpRestrictTotalDegreeEnd hp0 m) := by
    intro f₁ f₂ h
    exact Subtype.ext (diffOp_injective_of_coeff_zero_ne_zero hp0 (congrArg Subtype.val h))
  have hsurj : Function.Surjective (diffOpRestrictTotalDegreeEnd hp0 m) :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨f₀, hf₀⟩ := hsurj ⟨q, hq⟩
  refine ⟨f₀.1, f₀.2, congrArg Subtype.val hf₀, fun k _ f _ hf ↦ ?_⟩
  exact diffOp_injective_of_coeff_zero_ne_zero hp0 (hf.trans (congrArg Subtype.val hf₀).symm)

/-- Suppose `p ∈ Π_n`, `q ∈ Π_m`, and the free term `a_{00} = p.coeff 0` is nonzero. Then
`p(D) f = q` has a unique solution `f₀ ∈ Π_m`, and `f₀` is the unique solution in `Π_k` for
every `k ≥ m`. -/
theorem proposition_2_4_bivariate {K : Type*} [Field K]
    {p q : MvPolynomial (Fin 2) K} {m : ℕ} (hp0 : p.coeff 0 ≠ 0)
    (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin 2) K m) :
    ∃ f₀ ∈ MvPolynomial.restrictTotalDegree (Fin 2) K m,
      MvPolynomial.diffOp p f₀ = q ∧
      ∀ (k : ℕ), m ≤ k → ∀ f ∈ MvPolynomial.restrictTotalDegree (Fin 2) K k,
        MvPolynomial.diffOp p f = q → f = f₀ :=
  proposition_2_4 hp0 hq

end NonzeroConstantTermUniqueness

end Papers.arxiv_2106_00272
