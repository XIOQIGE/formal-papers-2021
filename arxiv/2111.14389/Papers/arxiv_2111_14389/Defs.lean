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

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Core Definitions for Relative Cyclotomic Polynomials

This module introduces the foundational definitions from Sections 2 and 3 of
M. Krithika and P. Vanchinathan, *An Infinite, Two-parameter Family of Polynomials with
Factorization Similar to $X^m - 1$* (`arXiv:2111.14389`):

- **Uniform degree**: algebraic numbers $\alpha \neq 0$ whose nonzero integer powers $\alpha^m$
  all have the same degree over $\mathbb{Q}$ as $\alpha$.
- **Galois polynomials**: irreducible polynomials $f \in \mathbb{Q}[X]$ for which adjoining any
  single root yields a splitting field of $f$ over $\mathbb{Q}$.
- **Relative cyclotomic polynomials**: for an algebraic element $\alpha$ and an integer $m$,
  the power minimal polynomial $f_m(x) = \mathrm{minpoly}_{\mathbb{Q}}(\alpha^m)$, the
  composed polynomial $F_m(x) = f_m(x^m)$, and the relative cyclotomic factors
  $\Phi_{d, f}(x) = \mathrm{minpoly}_{\mathbb{Q}}(\alpha \eta)$ for primitive $d$-th roots
  of unity $\eta$.

## Main declarations

- `Papers.arxiv_2111_14389.HasUniformDegree`
- `Papers.arxiv_2111_14389.HasUniformDegreeOf`
- `Papers.arxiv_2111_14389.IsGaloisPolynomial`
- `Papers.arxiv_2111_14389.isGaloisPolynomial_iff_isSplittingField_of_root`
- `Papers.arxiv_2111_14389.isGaloisPolynomial_iff_isGalois_of_root`
- `Papers.arxiv_2111_14389.isGaloisPolynomial_iff_natCard_gal`
- `Papers.arxiv_2111_14389.isGaloisPolynomial_cyclotomic`
- `Papers.arxiv_2111_14389.powerMinpoly`
- `Papers.arxiv_2111_14389.relativePowerPoly`
- `Papers.arxiv_2111_14389.relativeCyclotomic`

## Source correspondence

- `main.tex` (`arXiv:2111.14389`), Section 2 (Uniform Degree,
  lines 90–94; Galois polynomial and cyclotomic observation, lines 199–205) and Section 3
  (definitions of $f_m$, $F_m$, and $\Phi_{d, f}$, lines 223–233, 287–289).

## Formalization Notes

None in the definitions themselves; `HasUniformDegree` includes $\alpha \neq 0$ so that negative
integer powers $\alpha^m$ ($m < 0$) are genuine field inverses rather than totalized `0⁻¹ = 0`.
-/

public section

namespace Papers.arxiv_2111_14389

open Polynomial IntermediateField

section UniformDegree

variable {K : Type*} [Field K] [CharZero K]

/-- An algebraic number `α ≠ 0` has *uniform degree* over `ℚ` if every nonzero integer power
`α ^ m` (`m ∈ ℤ`, `m ≠ 0`) has the same degree over `ℚ` as `α`. -/
def HasUniformDegree (α : K) : Prop :=
  IsIntegral ℚ α ∧ α ≠ 0 ∧
    ∀ m : ℤ, m ≠ 0 → (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree

theorem hasUniformDegree_def (α : K) :
    HasUniformDegree α =
      (IsIntegral ℚ α ∧ α ≠ 0 ∧
        ∀ m : ℤ, m ≠ 0 → (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree) := by
  unfold HasUniformDegree
  rfl

@[simp]
theorem hasUniformDegree_iff (α : K) :
    HasUniformDegree α ↔
      IsIntegral ℚ α ∧ α ≠ 0 ∧
        ∀ m : ℤ, m ≠ 0 → (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree :=
  Iff.rfl

theorem HasUniformDegree.isIntegral {α : K} (h : HasUniformDegree α) : IsIntegral ℚ α :=
  h.1

theorem HasUniformDegree.ne_zero {α : K} (h : HasUniformDegree α) : α ≠ 0 :=
  h.2.1

theorem HasUniformDegree.natDegree_minpoly_zpow {α : K} (h : HasUniformDegree α)
    {m : ℤ} (hm : m ≠ 0) :
    (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree :=
  h.2.2 m hm

theorem HasUniformDegree.natDegree_minpoly_pow {α : K} (h : HasUniformDegree α)
    {m : ℕ} (hm : m ≠ 0) :
    (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree := by
  have hm' : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
  simpa [zpow_natCast] using h.natDegree_minpoly_zpow hm'

/-- The minimal polynomial over `ℚ` of `α⁻¹` has the same degree as that of `α`. -/
theorem natDegree_minpoly_inv {α : K} (hα : IsIntegral ℚ α) :
    (minpoly ℚ α⁻¹).natDegree = (minpoly ℚ α).natDegree := by
  have : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα
  have hinv_sub : IsIntegral ℚ (⟨α, mem_adjoin_simple_self ℚ α⟩⁻¹ : ℚ⟮α⟯) :=
    Algebra.IsIntegral.isIntegral _
  have hinv : IsIntegral ℚ α⁻¹ := by
    have hmap := hinv_sub.map ℚ⟮α⟯.val
    simpa using hmap
  have heq : (ℚ⟮α⁻¹⟯ : IntermediateField ℚ K) = ℚ⟮α⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact inv_mem (mem_adjoin_simple_self ℚ α)
    · rw [adjoin_simple_le_iff]
      simpa [inv_inv] using inv_mem (mem_adjoin_simple_self ℚ α⁻¹)
  rw [← IntermediateField.adjoin.finrank hinv, ← IntermediateField.adjoin.finrank hα, heq]

/-- An element `α` of a characteristic-zero field has uniform degree over `ℚ` iff it is nonzero,
algebraic over `ℚ`, and every nonzero natural power `α ^ m` has the same degree over `ℚ` as `α`. -/
theorem hasUniformDegree_iff_nat {α : K} :
    HasUniformDegree α ↔
      IsIntegral ℚ α ∧ α ≠ 0 ∧
        ∀ m : ℕ, m ≠ 0 → (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree := by
  constructor
  · intro h
    exact ⟨h.isIntegral, h.ne_zero, fun m hm ↦ h.natDegree_minpoly_pow hm⟩
  · rintro ⟨hα, hne, hnat⟩
    refine ⟨hα, hne, fun m hm ↦ ?_⟩
    cases m with
    | ofNat n =>
      have hn : n ≠ 0 := fun h0 ↦ hm (by simp [h0])
      simpa using hnat n hn
    | negSucc n =>
      rw [zpow_negSucc]
      rw [natDegree_minpoly_inv (hα.pow (n + 1))]
      exact hnat (n + 1) (Nat.succ_ne_zero n)

/-- Uniform degree is preserved by `ℚ`-algebra homomorphisms between characteristic-zero fields. -/
theorem hasUniformDegree_map {L : Type*} [Field L] [CharZero L]
    (φ : K →ₐ[ℚ] L) {α : K} :
    HasUniformDegree (φ α) ↔ HasUniformDegree α := by
  have hinj : Function.Injective φ := φ.injective
  have hmin : ∀ x : K, minpoly ℚ (φ x) = minpoly ℚ x := fun x ↦
    minpoly.algHom_eq φ hinj x
  simp only [hasUniformDegree_iff, isIntegral_algHom_iff φ hinj,
    map_ne_zero_iff φ hinj, ← map_zpow₀, hmin]

/-- An algebraic number `α` has *uniform degree `d`* over `ℚ` if `α` has uniform degree and
its degree over `ℚ` equals `d`. -/
def HasUniformDegreeOf (α : K) (d : ℕ) : Prop :=
  HasUniformDegree α ∧ (minpoly ℚ α).natDegree = d

theorem hasUniformDegreeOf_def (α : K) (d : ℕ) :
    HasUniformDegreeOf α d = (HasUniformDegree α ∧ (minpoly ℚ α).natDegree = d) := by
  unfold HasUniformDegreeOf
  rfl

@[simp]
theorem hasUniformDegreeOf_iff (α : K) (d : ℕ) :
    HasUniformDegreeOf α d ↔ HasUniformDegree α ∧ (minpoly ℚ α).natDegree = d :=
  Iff.rfl

theorem HasUniformDegreeOf.hasUniformDegree {α : K} {d : ℕ} (h : HasUniformDegreeOf α d) :
    HasUniformDegree α :=
  h.1

theorem HasUniformDegreeOf.natDegree_minpoly {α : K} {d : ℕ} (h : HasUniformDegreeOf α d) :
    (minpoly ℚ α).natDegree = d :=
  h.2

theorem hasUniformDegreeOf_map {L : Type*} [Field L] [CharZero L]
    (φ : K →ₐ[ℚ] L) {α : K} {d : ℕ} :
    HasUniformDegreeOf (φ α) d ↔ HasUniformDegreeOf α d := by
  simp only [hasUniformDegreeOf_iff, hasUniformDegree_map,
    minpoly.algHom_eq φ φ.injective]

end UniformDegree

section GaloisPolynomial

/-- A polynomial `f ∈ ℚ[X]` is a *Galois polynomial* if it is irreducible and adjoining a single
root of `f` produces a splitting field of `f` over `ℚ`. -/
def IsGaloisPolynomial (f : ℚ[X]) : Prop :=
  ∃ h : Irreducible f,
    let : Fact (Irreducible f) := ⟨h⟩
    f.IsSplittingField ℚ (AdjoinRoot f)

theorem isGaloisPolynomial_def (f : ℚ[X]) :
    IsGaloisPolynomial f =
      (∃ h : Irreducible f,
        let : Fact (Irreducible f) := ⟨h⟩
        f.IsSplittingField ℚ (AdjoinRoot f)) := by
  unfold IsGaloisPolynomial
  rfl

theorem IsGaloisPolynomial.irreducible {f : ℚ[X]} (hf : IsGaloisPolynomial f) :
    Irreducible f :=
  hf.1

theorem IsGaloisPolynomial.isSplittingField_adjoinRoot {f : ℚ[X]}
    (hf : IsGaloisPolynomial f) [Fact (Irreducible f)] :
    f.IsSplittingField ℚ (AdjoinRoot f) := by
  obtain ⟨_, hsplit⟩ := hf
  exact hsplit

private lemma isIntegral_of_irreducible_aeval_zero {K : Type*} [Field K] [CharZero K]
    {f : ℚ[X]} (hf : Irreducible f) {α : K} (hα : aeval α f = 0) :
    IsIntegral ℚ α := by
  refine ⟨f * C f.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hf.ne_zero, ?_⟩
  rw [eval₂_mul, eval₂_C, ← aeval_def, hα, zero_mul]

private lemma minpoly_eq_mul_inv_leadingCoeff {K : Type*} [Field K] [CharZero K]
    {f : ℚ[X]} (hf : Irreducible f) {α : K} (hα : aeval α f = 0) :
    minpoly ℚ α = f * C f.leadingCoeff⁻¹ := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · exact (associated_mul_unit_right f _
      (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)).isUnit)).irreducible hf
  · simp [hα]
  · exact Polynomial.monic_mul_leadingCoeff_inv hf.ne_zero

private lemma aeval_sub_eq_zero {K : Type*} [Field K] [CharZero K]
    {f : ℚ[X]} {α : K} (hα : aeval α f = 0) :
    aeval (⟨α, mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯) f = 0 := by
  apply Subtype.ext
  have h := Polynomial.aeval_algHom_apply ℚ⟮α⟯.val (⟨α, mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯) f
  simpa using h.symm.trans hα

private lemma adjoinRoot_equiv_adjoin_of_root {K : Type*} [Field K] [CharZero K]
    {f : ℚ[X]} [Fact (Irreducible f)]
    {α : K} (hα : aeval α f = 0) :
    Nonempty (AdjoinRoot f ≃ₐ[ℚ] ℚ⟮α⟯) := by
  let e1 : AdjoinRoot f →ₐ[ℚ] ℚ⟮α⟯ :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ ℚ⟮α⟯) ⟨α, mem_adjoin_simple_self ℚ α⟩
      (aeval_sub_eq_zero hα)
  have hsurj : Function.Surjective e1 := by
    intro x
    have hsub : (ℚ⟮α⟯ : IntermediateField ℚ K) ≤ e1.fieldRange.map ℚ⟮α⟯.val := by
      rw [adjoin_simple_le_iff]
      refine ⟨⟨α, mem_adjoin_simple_self ℚ α⟩, ?_, rfl⟩
      exact ⟨AdjoinRoot.root f, AdjoinRoot.liftAlgHom_root _ _ _ _⟩
    obtain ⟨y, ⟨z, hz⟩, hy⟩ := hsub x.2
    exact ⟨z, hz.trans (Subtype.ext hy)⟩
  exact ⟨AlgEquiv.ofBijective e1 ⟨e1.injective, hsurj⟩⟩

/-- For an irreducible polynomial `f ∈ ℚ[X]` and any root `α` of `f` in any characteristic-zero
field `K`, `f` is a Galois polynomial iff `ℚ⟮α⟯` is a splitting field of `f` over `ℚ`. -/
theorem isGaloisPolynomial_iff_isSplittingField_of_root
    {K : Type*} [Field K] [CharZero K] {f : ℚ[X]} {α : K}
    (hf : Irreducible f) (hα : aeval α f = 0) :
    IsGaloisPolynomial f ↔ f.IsSplittingField ℚ ℚ⟮α⟯ := by
  let : Fact (Irreducible f) := ⟨hf⟩
  obtain ⟨e⟩ := adjoinRoot_equiv_adjoin_of_root hα
  constructor
  · intro hg
    have : f.IsSplittingField ℚ (AdjoinRoot f) := hg.isSplittingField_adjoinRoot
    exact Polynomial.IsSplittingField.of_algEquiv (L := ℚ⟮α⟯) f e
  · intro hsplit
    exact ⟨hf, Polynomial.IsSplittingField.of_algEquiv (L := AdjoinRoot f) f e.symm⟩

/-- For a Galois polynomial `f ∈ ℚ[X]` and any root `α` of `f` in any characteristic-zero
field `K`, the simple extension `ℚ⟮α⟯` is a splitting field of `f` over `ℚ`. -/
theorem IsGaloisPolynomial.isSplittingField_of_root
    {K : Type*} [Field K] [CharZero K] {f : ℚ[X]} (hg : IsGaloisPolynomial f)
    {α : K} (hα : aeval α f = 0) :
    f.IsSplittingField ℚ ℚ⟮α⟯ :=
  (isGaloisPolynomial_iff_isSplittingField_of_root hg.irreducible hα).mp hg

/-- For an irreducible `f ∈ ℚ[X]` with root `α ∈ K`, `f` is a Galois polynomial iff `ℚ⟮α⟯/ℚ` is a
Galois extension. -/
theorem isGaloisPolynomial_iff_isGalois_of_root
    {K : Type*} [Field K] [CharZero K] {f : ℚ[X]} {α : K}
    (hf : Irreducible f) (hα : aeval α f = 0) :
    IsGaloisPolynomial f ↔ IsGalois ℚ ℚ⟮α⟯ := by
  rw [isGaloisPolynomial_iff_isSplittingField_of_root hf hα]
  have hf_ne : f ≠ 0 := hf.ne_zero
  have hint : IsIntegral ℚ α := isIntegral_of_irreducible_aeval_zero hf hα
  have hmin : minpoly ℚ α = f * C f.leadingCoeff⁻¹ := minpoly_eq_mul_inv_leadingCoeff hf hα
  constructor
  · intro hsplit
    exact IsGalois.of_separable_splitting_field hf.separable
  · intro hgal
    have hsplits_min : ((minpoly ℚ α).map (algebraMap ℚ ℚ⟮α⟯)).Splits := by
      have hnorm : Normal ℚ ℚ⟮α⟯ := hgal.to_normal
      have hmin_eq : minpoly ℚ (⟨α, mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯) = minpoly ℚ α :=
        (minpoly.algHom_eq ℚ⟮α⟯.val ℚ⟮α⟯.val.injective ⟨α, mem_adjoin_simple_self ℚ α⟩).symm
      simpa [hmin_eq] using hnorm.splits (⟨α, mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯)
    have hsplits_f : (f.map (algebraMap ℚ ℚ⟮α⟯)).Splits := by
      rw [hmin, Polynomial.map_mul, Polynomial.map_C] at hsplits_min
      have hc_ne : C ((algebraMap ℚ ℚ⟮α⟯) f.leadingCoeff⁻¹) ≠ 0 :=
        C_ne_zero.mpr (map_ne_zero_iff (algebraMap ℚ ℚ⟮α⟯) (algebraMap ℚ ℚ⟮α⟯).injective |>.mpr
          (inv_ne_zero (leadingCoeff_ne_zero.mpr hf_ne)))
      exact hsplits_min.of_dvd
        (mul_ne_zero (Polynomial.map_ne_zero hf_ne) hc_ne) (dvd_mul_right _ _)
    refine ⟨hsplits_f, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hmem : (⟨α, mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯) ∈ f.rootSet ℚ⟮α⟯ := by
      rw [mem_rootSet_of_ne hf_ne]
      exact aeval_sub_eq_zero hα
    have hle : Algebra.adjoin ℚ ({⟨α, mem_adjoin_simple_self ℚ α⟩} : Set ℚ⟮α⟯) ≤
        Algebra.adjoin ℚ (f.rootSet ℚ⟮α⟯ : Set ℚ⟮α⟯) :=
      Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hmem)
    apply hle
    have htop : Algebra.adjoin ℚ ({⟨α, mem_adjoin_simple_self ℚ α⟩} : Set ℚ⟮α⟯) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : y.1 ∈ Algebra.adjoin ℚ ({α} : Set K) := by
        have hsub : (ℚ⟮α⟯ : IntermediateField ℚ K).toSubalgebra = Algebra.adjoin ℚ ({α} : Set K) :=
          IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic
        rw [← hsub]
        exact y.2
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy ⊢
      obtain ⟨p, hp⟩ := hy
      refine ⟨p, Subtype.ext ?_⟩
      have h := Polynomial.aeval_algHom_apply ℚ⟮α⟯.val (⟨α, mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯) p
      simpa using h.symm.trans hp
    rw [htop]
    trivial

private lemma intermediateField_eq_top_of_finrank_eq {K : Type*} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] (F : IntermediateField ℚ K)
    (h : Module.finrank ℚ F = Module.finrank ℚ K) : F = ⊤ := by
  have hsub : F.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq h
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  have hx : x ∈ (⊤ : Submodule ℚ K) := trivial
  rw [← hsub] at hx
  exact hx

/-- A polynomial `f ∈ ℚ[X]` is a Galois polynomial iff it is irreducible and the order of its
Galois group `f.Gal` equals its degree `f.natDegree`. -/
theorem isGaloisPolynomial_iff_natCard_gal {f : ℚ[X]} :
    IsGaloisPolynomial f ↔ Irreducible f ∧ Nat.card f.Gal = f.natDegree := by
  constructor
  · intro hg
    have hf : Irreducible f := hg.irreducible
    let : Fact (Irreducible f) := ⟨hf⟩
    have : f.IsSplittingField ℚ (AdjoinRoot f) := hg.isSplittingField_adjoinRoot
    refine ⟨hf, ?_⟩
    rw [Polynomial.Gal.card_of_separable hf.separable]
    have e : AdjoinRoot f ≃ₐ[ℚ] f.SplittingField :=
      Polynomial.IsSplittingField.algEquiv (AdjoinRoot f) f
    rw [← e.toLinearEquiv.finrank_eq]
    exact (AdjoinRoot.powerBasis hf.ne_zero).finrank
  · rintro ⟨hf, hcard⟩
    let : Fact (Irreducible f) := ⟨hf⟩
    have hsep : f.Separable := hf.separable
    rw [Polynomial.Gal.card_of_separable hsep] at hcard
    have hsplits : (f.map (algebraMap ℚ f.SplittingField)).Splits :=
      Polynomial.SplittingField.splits f
    obtain ⟨α, hα⟩ : ∃ α : f.SplittingField, aeval α f = 0 := by
      have hne : (f.map (algebraMap ℚ f.SplittingField)).roots ≠ 0 := by
        intro h0
        have hdeg := Polynomial.Splits.natDegree_eq_card_roots hsplits
        rw [Polynomial.natDegree_map, h0, Multiset.card_zero] at hdeg
        exact hf.natDegree_pos.ne' hdeg
      obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hne
      exact ⟨α, by
        have hmem := (Polynomial.mem_roots (Polynomial.map_ne_zero hf.ne_zero)).mp hα
        rwa [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
          at hmem⟩
    have hint : IsIntegral ℚ α := isIntegral_of_irreducible_aeval_zero hf hα
    have hmin : minpoly ℚ α = f * C f.leadingCoeff⁻¹ := minpoly_eq_mul_inv_leadingCoeff hf hα
    have hfin_adjoin : Module.finrank ℚ ℚ⟮α⟯ = f.natDegree := by
      rw [IntermediateField.adjoin.finrank hint, hmin,
        Polynomial.natDegree_mul hf.ne_zero
          (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero))),
        Polynomial.natDegree_C, add_zero]
    have htop : (ℚ⟮α⟯ : IntermediateField ℚ f.SplittingField) = ⊤ :=
      intermediateField_eq_top_of_finrank_eq ℚ⟮α⟯ (hfin_adjoin.trans hcard.symm)
    rw [isGaloisPolynomial_iff_isSplittingField_of_root hf hα]
    exact Polynomial.IsSplittingField.of_algEquiv (L := ℚ⟮α⟯) f
      (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq htop.symm))

/-- Every classical cyclotomic polynomial `Φ_n(X) ∈ ℚ[X]` (`n ≠ 0`) is a Galois polynomial. -/
theorem isGaloisPolynomial_cyclotomic {n : ℕ} (hn : n ≠ 0) :
    IsGaloisPolynomial (cyclotomic n ℚ) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hirr : Irreducible (cyclotomic n ℚ) := Polynomial.cyclotomic.irreducible_rat hpos
  let L := (cyclotomic n ℚ).SplittingField
  have hsplits : ((cyclotomic n ℚ).map (algebraMap ℚ L)).Splits :=
    Polynomial.SplittingField.splits (cyclotomic n ℚ)
  have hne : ((cyclotomic n ℚ).map (algebraMap ℚ L)).roots ≠ 0 := by
    intro h0
    have hdeg := Polynomial.Splits.natDegree_eq_card_roots hsplits
    rw [Polynomial.natDegree_map, h0, Multiset.card_zero] at hdeg
    exact hirr.natDegree_pos.ne' hdeg
  obtain ⟨ζ, hζ_mem⟩ := Multiset.exists_mem_of_ne_zero hne
  have hζ_root : aeval ζ (cyclotomic n ℚ) = 0 := by
    have hm := (Polynomial.mem_roots (Polynomial.map_ne_zero hirr.ne_zero)).mp hζ_mem
    rwa [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at hm
  have hζ_prim : IsPrimitiveRoot ζ n := by
    have hroot : (cyclotomic n L).IsRoot ζ := by
      have hm := (Polynomial.mem_roots (Polynomial.map_ne_zero hirr.ne_zero)).mp hζ_mem
      rwa [Polynomial.map_cyclotomic] at hm
    have : NeZero (n : L) := ⟨Nat.cast_ne_zero.mpr hn⟩
    exact (Polynomial.isRoot_cyclotomic_iff).mp hroot
  have : NeZero n := ⟨hn⟩
  have htop : (ℚ⟮ζ⟯ : IntermediateField ℚ L) = ⊤ := by
    have hroots_sub : ((cyclotomic n ℚ).rootSet L : Set L) ⊆ (ℚ⟮ζ⟯ : Set L) := by
      intro x hx
      rw [mem_rootSet_of_ne hirr.ne_zero] at hx
      have hx_pow : x ^ n = 1 := by
        have hdvd : cyclotomic n ℚ ∣ X ^ n - 1 := Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ
        have h0 : aeval x (X ^ n - 1 : ℚ[X]) = 0 := by
          obtain ⟨q, hq⟩ := hdvd
          rw [hq, map_mul, hx, zero_mul]
        simpa [sub_eq_zero] using h0
      obtain ⟨k, _, rfl⟩ := hζ_prim.eq_pow_of_pow_eq_one hx_pow
      exact pow_mem (mem_adjoin_simple_self ℚ ζ) k
    have htop_alg : Algebra.adjoin ℚ ((cyclotomic n ℚ).rootSet L : Set L) = ⊤ :=
      Polynomial.SplittingField.adjoin_rootSet (cyclotomic n ℚ)
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin ℚ ((cyclotomic n ℚ).rootSet L : Set L) := by
      rw [htop_alg]; trivial
    exact Algebra.adjoin_le (R := ℚ) (S := ℚ⟮ζ⟯.toSubalgebra) hroots_sub hx
  rw [isGaloisPolynomial_iff_isSplittingField_of_root hirr hζ_root]
  exact Polynomial.IsSplittingField.of_algEquiv (L := ℚ⟮ζ⟯) (cyclotomic n ℚ)
    (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq htop.symm))

end GaloisPolynomial

section RelativeCyclotomic

variable {E : Type*} [Field E] [CharZero E]

/-- The minimal polynomial `f_m(x)` of `α^m` over `ℚ`. -/
noncomputable def powerMinpoly (α : E) (m : ℕ) : ℚ[X] :=
  minpoly ℚ (α ^ m)

theorem powerMinpoly_def (α : E) (m : ℕ) :
    powerMinpoly α m = minpoly ℚ (α ^ m) := by
  unfold powerMinpoly
  rfl

@[simp]
theorem powerMinpoly_one (α : E) : powerMinpoly α 1 = minpoly ℚ α := by
  simp [powerMinpoly]

/-- The polynomial `F_m(x) := f_m(x^m)`, where `f_m` is the minimal polynomial of `α^m` over `ℚ`. -/
noncomputable def relativePowerPoly (α : E) (m : ℕ) : ℚ[X] :=
  (powerMinpoly α m).comp (X ^ m)

theorem relativePowerPoly_def (α : E) (m : ℕ) :
    relativePowerPoly α m = (powerMinpoly α m).comp (X ^ m) := by
  unfold relativePowerPoly
  rfl

@[simp]
theorem relativePowerPoly_one (α : E) : relativePowerPoly α 1 = minpoly ℚ α := by
  simp [relativePowerPoly, powerMinpoly]

theorem aeval_relativePowerPoly (α x : E) (m : ℕ) :
    aeval x (relativePowerPoly α m) = aeval (x ^ m) (powerMinpoly α m) := by
  rw [relativePowerPoly_def, aeval_comp, map_pow, aeval_X]

theorem aeval_self_relativePowerPoly (α : E) (m : ℕ) :
    aeval α (relativePowerPoly α m) = 0 := by
  rw [aeval_relativePowerPoly, powerMinpoly_def, minpoly.aeval]

theorem monic_powerMinpoly {α : E} (hα : IsIntegral ℚ α) (m : ℕ) :
    (powerMinpoly α m).Monic :=
  minpoly.monic (hα.pow m)

theorem monic_relativePowerPoly {α : E} (hα : IsIntegral ℚ α) {m : ℕ} (hm : m ≠ 0) :
    (relativePowerPoly α m).Monic :=
  (monic_powerMinpoly hα m).comp (monic_X_pow m) (by simp [hm])

theorem natDegree_relativePowerPoly (α : E) (m : ℕ) :
    (relativePowerPoly α m).natDegree = (powerMinpoly α m).natDegree * m := by
  rw [relativePowerPoly_def, natDegree_comp, natDegree_X_pow]

/-- The relative cyclotomic polynomial `Φ_{d, f}(x) = minpoly ℚ (α * η)` attached to an algebraic
element `α` and a primitive `d`-th root of unity `η`. -/
noncomputable def relativeCyclotomic (α η : E) : ℚ[X] :=
  minpoly ℚ (α * η)

theorem relativeCyclotomic_def (α η : E) :
    relativeCyclotomic α η = minpoly ℚ (α * η) := by
  unfold relativeCyclotomic
  rfl

@[simp]
theorem relativeCyclotomic_one (α : E) : relativeCyclotomic α 1 = minpoly ℚ α := by
  simp [relativeCyclotomic]

theorem monic_relativeCyclotomic {α η : E} (hα : IsIntegral ℚ α) (hη : IsIntegral ℚ η) :
    (relativeCyclotomic α η).Monic :=
  minpoly.monic (hα.mul hη)

theorem irreducible_relativeCyclotomic {α η : E} (hα : IsIntegral ℚ α) (hη : IsIntegral ℚ η) :
    Irreducible (relativeCyclotomic α η) :=
  minpoly.irreducible (hα.mul hη)

theorem aeval_relativeCyclotomic (α η : E) :
    aeval (α * η) (relativeCyclotomic α η) = 0 :=
  minpoly.aeval ℚ (α * η)

end RelativeCyclotomic

end Papers.arxiv_2111_14389
