module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giordano Santilli, Daniele Taufer,
   "First-degree prime ideals of composite extensions", arXiv:2111.04660,
   https://arxiv.org/abs/2111.04660, DOI: https://doi.org/10.1515/jmc-2024-0036. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import Mathlib.RingTheory.Finiteness.Quotient

/-!
# First-Degree Prime Ideals of Monogenic Orders

Formalization of first-degree prime ideals in monogenic orders `ℤ[θ]` and their modular-root
bijection from Giordano Santilli and Daniele Taufer, *First-degree prime ideals of composite
extensions* (`arXiv:2111.04660`, `main.tex`, lines 305–334).

## Main declarations

* **First-degree prime ideals and finite quotients of `ℤ[θ]`**:
  * `IsFirstDegreePrime`, `isFirstDegreePrime_def`, `IsFirstDegreePrime.ne_bot`,
    `IsFirstDegreePrime.isPrime`, `IsFirstDegreePrime.prime_cardQuot`,
    `IsFirstDegreePrime.ne_top`, `IsFirstDegreePrime.isMaximal`,
    `isFirstDegreePrime_iff_of_infinite`, `isFirstDegreePrime_comap_iff`,
    `isFirstDegreePrime_map_iff`.
  * `isIntegral_of_monic_aeval_eq_zero`, `hasFiniteQuotients_adjoin_singleton`,
    `cardQuot_ne_zero_of_ne_bot`.
* **Evaluation homomorphism `ev_{θ ↦ r}`, `(r, p)` ideals, and modular-root bijection**:
  * `firstDegreePrimeIdeal`, `firstDegreePrimeIdeal_def`, `natCast_mem_firstDegreePrimeIdeal`,
    `gen_sub_val_mem_firstDegreePrimeIdeal`, `firstDegreePrimeIdeal_of_intCast_eq`,
    `minpoly_int_eq_of_monic_irreducible`, `adjoinSingletonEquivAdjoinRoot`.
  * `adjoinEvalZMod`, `adjoinEvalZMod_def`, `adjoinEvalZMod_surjective`,
    `ker_adjoinEvalZMod_of_neZero`, `ker_adjoinEvalZMod`, `quotientFirstDegreePrimeIdealEquivZMod`,
    `aeval_mem_firstDegreePrimeIdeal_iff`, `isFirstDegreePrime_firstDegreePrimeIdeal_iff`,
    `cardQuot_firstDegreePrimeIdeal`, `firstDegreePrimeIdeal_injective`,
    `firstDegreePrimeIdeal_eq_iff`.
  * `firstDegreePrimeEquiv`, `coe_firstDegreePrimeEquiv_apply`,
    `firstDegreePrimeIdeal_firstDegreePrimeEquiv_symm`, `firstDegreePrimeEquiv_symm_eq_iff`,
    `firstDegreePrimeEquiv_symm_mk`, `gen_sub_val_mem_iff_firstDegreePrimeEquiv_symm`.

## Source correspondence

* `main.tex`, Section 3 (lines 305–334):
  * Definition 3.1 (`main.tex:310–313`): `IsFirstDegreePrime`.
  * Theorem 3.2 (`main.tex:316–334`): `firstDegreePrimeIdeal`, `adjoinEvalZMod`,
    `ker_adjoinEvalZMod`, `firstDegreePrimeEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_04660

open Polynomial
open scoped IntermediateField

/-! ### First-degree prime ideals -/

section CommRing

variable {R : Type*} [CommRing R]

/-- A nonzero prime ideal `P` of a commutative ring `R` is a *first-degree prime ideal* if its
quotient `R ⧸ P` has prime cardinality `P.cardQuot`. -/
def IsFirstDegreePrime (P : Ideal R) : Prop := P ≠ ⊥ ∧ P.IsPrime ∧ Nat.Prime P.cardQuot

/-- Unfolding characterization of `IsFirstDegreePrime`. -/
theorem isFirstDegreePrime_def (P : Ideal R) :
    IsFirstDegreePrime P ↔ P ≠ ⊥ ∧ P.IsPrime ∧ Nat.Prime P.cardQuot := by
  rw [IsFirstDegreePrime]

theorem IsFirstDegreePrime.ne_bot {P : Ideal R} (h : IsFirstDegreePrime P) : P ≠ ⊥ := h.1

theorem IsFirstDegreePrime.isPrime {P : Ideal R} (h : IsFirstDegreePrime P) : P.IsPrime := h.2.1

theorem IsFirstDegreePrime.prime_cardQuot {P : Ideal R} (h : IsFirstDegreePrime P) :
    Nat.Prime P.cardQuot := h.2.2

theorem IsFirstDegreePrime.ne_top {P : Ideal R} (h : IsFirstDegreePrime P) : P ≠ ⊤ :=
  h.isPrime.ne_top

/-- Every first-degree prime ideal of a commutative ring is maximal, since its quotient is a
finite integral domain and hence a field. -/
theorem IsFirstDegreePrime.isMaximal {P : Ideal R} (h : IsFirstDegreePrime P) : P.IsMaximal := by
  have _ := h.isPrime
  have _ : Finite (R ⧸ P) :=
    Nat.finite_of_card_ne_zero (by rw [← Submodule.cardQuot_apply]; exact h.prime_cardQuot.ne_zero)
  exact Ideal.Quotient.maximal_of_isField P (Finite.isField_of_domain (R ⧸ P))

/-- Over an infinite commutative ring `R`, `P ≠ ⊥` is automatic from `Nat.Prime P.cardQuot`
because `(⊥ : Ideal R).cardQuot = 0`. -/
theorem isFirstDegreePrime_iff_of_infinite [Infinite R] {P : Ideal R} :
    IsFirstDegreePrime P ↔ P.IsPrime ∧ Nat.Prime P.cardQuot := by
  refine ⟨fun h ↦ ⟨h.isPrime, h.prime_cardQuot⟩, fun ⟨hp, hcard⟩ ↦ ⟨?_, hp, hcard⟩⟩
  rintro rfl
  exact hcard.ne_zero (Submodule.cardQuot_bot R R)

/-- First-degree primality is preserved under preimage along a ring isomorphism. -/
theorem isFirstDegreePrime_comap_iff {S : Type*} [CommRing S] (e : R ≃+* S) (P : Ideal S) :
    IsFirstDegreePrime (P.comap (e : R →+* S)) ↔ IsFirstDegreePrime P := by
  have hbot : P.comap (e : R →+* S) ≠ ⊥ ↔ P ≠ ⊥ := by
    refine not_iff_not.mpr ?_
    rw [← Ideal.comap_bot_of_injective (e : R →+* S) e.injective]
    exact ⟨fun h ↦ Ideal.comap_injective_of_surjective (e : R →+* S) e.surjective h,
      fun h ↦ h ▸ rfl⟩
  have hprime : (P.comap (e : R →+* S)).IsPrime ↔ P.IsPrime :=
    ⟨fun h ↦ by simpa [Ideal.comap_comap] using h.comap (e.symm : S →+* R), fun h ↦ h.comap _⟩
  have hmap : P = (P.comap (e : R →+* S)).map (e : R →+* S) := by
    refine le_antisymm (fun y hy ↦ ?_) Ideal.map_comap_le
    have hmem : e.symm y ∈ P.comap (e : R →+* S) := by
      rw [Ideal.mem_comap]; change e (e.symm y) ∈ P; rwa [e.apply_symm_apply]
    have hmem' := Ideal.mem_map_of_mem (e : R →+* S) hmem
    change e (e.symm y) ∈ (P.comap (e : R →+* S)).map (e : R →+* S) at hmem'
    rwa [e.apply_symm_apply] at hmem'
  have hq := Ideal.quotientEquiv (P.comap (e : R →+* S)) P e hmap
  have hcard : (P.comap (e : R →+* S)).cardQuot = P.cardQuot := by
    rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply, Nat.card_congr hq.toEquiv]
  rw [isFirstDegreePrime_def, isFirstDegreePrime_def, hbot, hprime, hcard]

/-- First-degree primality is preserved under image along a ring isomorphism. -/
theorem isFirstDegreePrime_map_iff {S : Type*} [CommRing S] (e : R ≃+* S) (P : Ideal R) :
    IsFirstDegreePrime (P.map (e : R →+* S)) ↔ IsFirstDegreePrime P := by
  have heq : P.map (e : R →+* S) = P.comap (e.symm : S →+* R) := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  rw [heq, isFirstDegreePrime_comap_iff]

end CommRing

/-! ### Monogenic orders `ℤ[θ]`, evaluation maps `ev_{θ ↦ r}`, and `(r, p)` ideals -/

section Field

variable {E : Type*} [Field E]

private lemma coe_aeval_gen (θ : E) (P : ℤ[X]) :
    ((aeval (⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ :
      ↥(Algebra.adjoin ℤ ({θ} : Set E))) P : ↥(Algebra.adjoin ℤ ({θ} : Set E))) : E) =
      aeval θ P := by
  simp

/-- Any root `θ` in a field `E` of a monic integer polynomial `f : ℤ[X]` is integral over `ℤ`. -/
theorem isIntegral_of_monic_aeval_eq_zero {f : ℤ[X]} (hf : f.Monic) {θ : E}
    (hθ : aeval θ f = 0) : IsIntegral ℤ θ :=
  ⟨f, hf, by rwa [← aeval_def]⟩

/-- For an algebraic integer `θ` in a field `E`, the monogenic subalgebra `ℤ[θ]` has finite
quotients modulo every nonzero ideal. -/
theorem hasFiniteQuotients_adjoin_singleton {θ : E} (hθ : IsIntegral ℤ θ) :
    Ring.HasFiniteQuotients ↥(Algebra.adjoin ℤ ({θ} : Set E)) := by
  have : Module.Finite ℤ ↥(Algebra.adjoin ℤ ({θ} : Set E)) := .of_fg hθ.fg_adjoin_singleton
  exact Ring.HasFiniteQuotients.of_module_finite ℤ ↥(Algebra.adjoin ℤ ({θ} : Set E))

/-- Every nonzero ideal `I` of `ℤ[θ]` for an algebraic integer `θ` has nonzero quotient
cardinality `I.cardQuot ≠ 0`. -/
theorem cardQuot_ne_zero_of_ne_bot {θ : E} (hθ : IsIntegral ℤ θ)
    {I : Ideal ↥(Algebra.adjoin ℤ ({θ} : Set E))} (hI : I ≠ ⊥) :
    I.cardQuot ≠ 0 := by
  have := hasFiniteQuotients_adjoin_singleton hθ
  exact (Ring.HasFiniteQuotients.cardQuot_pos I hI).ne'

/-- For `θ : E`, `p : ℕ`, and `r : ZMod p`, the ideal `(p, θ - r)` of `ℤ[θ]` generated by `p`
and `θ - r.val`. -/
def firstDegreePrimeIdeal (θ : E) (p : ℕ) (r : ZMod p) :
    Ideal ↥(Algebra.adjoin ℤ ({θ} : Set E)) :=
  Ideal.span {(p : ↥(Algebra.adjoin ℤ ({θ} : Set E))),
    ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ -
      (r.val : ↥(Algebra.adjoin ℤ ({θ} : Set E)))}

/-- Unfolding formula for `firstDegreePrimeIdeal`. -/
theorem firstDegreePrimeIdeal_def (θ : E) (p : ℕ) (r : ZMod p) :
    firstDegreePrimeIdeal θ p r =
      Ideal.span {(p : ↥(Algebra.adjoin ℤ ({θ} : Set E))),
        ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ -
          (r.val : ↥(Algebra.adjoin ℤ ({θ} : Set E)))} := by
  rw [firstDegreePrimeIdeal]

@[simp]
theorem natCast_mem_firstDegreePrimeIdeal (θ : E) (p : ℕ) (r : ZMod p) :
    (p : ↥(Algebra.adjoin ℤ ({θ} : Set E))) ∈ firstDegreePrimeIdeal θ p r := by
  rw [firstDegreePrimeIdeal]
  exact Ideal.subset_span (Set.mem_insert _ _)

@[simp]
theorem gen_sub_val_mem_firstDegreePrimeIdeal (θ : E) (p : ℕ) (r : ZMod p) :
    ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ -
      (r.val : ↥(Algebra.adjoin ℤ ({θ} : Set E))) ∈ firstDegreePrimeIdeal θ p r := by
  rw [firstDegreePrimeIdeal]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- When `p ≠ 0`, the ideal `firstDegreePrimeIdeal θ p r` can be generated using any integer
representative `k : ℤ` of the residue `r : ZMod p`. -/
theorem firstDegreePrimeIdeal_of_intCast_eq (θ : E) (p : ℕ) [NeZero p] (r : ZMod p) {k : ℤ}
    (hk : (k : ZMod p) = r) :
    firstDegreePrimeIdeal θ p r =
      Ideal.span {(p : ↥(Algebra.adjoin ℤ ({θ} : Set E))),
        ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ -
          (k : ↥(Algebra.adjoin ℤ ({θ} : Set E)))} := by
  let A := ↥(Algebra.adjoin ℤ ({θ} : Set E))
  let gen : A := ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩
  have hmod : (k : ZMod p) = ((r.val : ℤ) : ZMod p) := by
    rw [hk, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hmod.symm
  have hcast : (k : A) - (r.val : A) = (p : A) * (m : A) := by
    simpa using congr_arg (Int.cast : ℤ → A) hm
  rw [firstDegreePrimeIdeal_def]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hx,
        show gen - (r.val : A) = (gen - (k : A)) + ((k : A) - (r.val : A)) by ring, hcast]
      exact Ideal.add_mem _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hx,
        show gen - (k : A) = (gen - (r.val : A)) - ((k : A) - (r.val : A)) by ring, hcast]
      exact Ideal.sub_mem _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))

private lemma eval₂_gen_eq_zero_of_aeval {f : ℤ[X]} {θ : E} (hθ : aeval θ f = 0) :
    eval₂ (Algebra.ofId ℤ ↥(Algebra.adjoin ℤ ({θ} : Set E)) :
      ℤ →+* ↥(Algebra.adjoin ℤ ({θ} : Set E)))
        ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ f = 0 := by
  apply Subtype.ext
  have hhom : (Algebra.ofId ℤ ↥(Algebra.adjoin ℤ ({θ} : Set E)) :
      ℤ →+* ↥(Algebra.adjoin ℤ ({θ} : Set E))) =
      algebraMap ℤ ↥(Algebra.adjoin ℤ ({θ} : Set E)) := Subsingleton.elim _ _
  rw [hhom, ← aeval_def, coe_aeval_gen, hθ, ZeroMemClass.coe_zero]

private lemma coe_liftAlgHom_mk {f : ℤ[X]} {θ : E} (hθ : aeval θ f = 0) (P : ℤ[X]) :
    (((AdjoinRoot.liftAlgHom f (Algebra.ofId ℤ ↥(Algebra.adjoin ℤ ({θ} : Set E)))
      ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ (eval₂_gen_eq_zero_of_aeval hθ))
        (AdjoinRoot.mk f P) : ↥(Algebra.adjoin ℤ ({θ} : Set E))) : E) =
      aeval θ P := by
  rw [AdjoinRoot.liftAlgHom_mk]
  have hhom : (Algebra.ofId ℤ ↥(Algebra.adjoin ℤ ({θ} : Set E)) :
      ℤ →+* ↥(Algebra.adjoin ℤ ({θ} : Set E))) =
      algebraMap ℤ ↥(Algebra.adjoin ℤ ({θ} : Set E)) := Subsingleton.elim _ _
  rw [hhom, ← aeval_def, coe_aeval_gen]

end Field

section CharZero

variable {E : Type*} [Field E] [CharZero E]

/-- A monic irreducible integer polynomial annihilating `θ` in a characteristic-zero field `E`
is equal to the integral minimal polynomial `minpoly ℤ θ`. -/
theorem minpoly_int_eq_of_monic_irreducible {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible f)
    {θ : E} (hθ : aeval θ f = 0) :
    f = minpoly ℤ θ := by
  have hint : IsIntegral ℤ θ := isIntegral_of_monic_aeval_eq_zero hf hθ
  have hdvd : minpoly ℤ θ ∣ f := minpoly.isIntegrallyClosed_dvd hint hθ
  exact eq_of_monic_of_associated hf (minpoly.monic hint)
    (Irreducible.associated_of_dvd (minpoly.irreducible hint) hirr hdvd).symm

/-- For a monic irreducible polynomial `f : ℤ[X]` with root `θ : E`, `AdjoinRoot f` is
canonically isomorphic as a `ℤ`-algebra to `ℤ[θ]`, sending `AdjoinRoot.root f` to `θ`. -/
noncomputable def adjoinSingletonEquivAdjoinRoot {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible f) {θ : E} (hθ : aeval θ f = 0) :
    AdjoinRoot f ≃ₐ[ℤ] ↥(Algebra.adjoin ℤ ({θ} : Set E)) :=
  AlgEquiv.ofBijective
    (AdjoinRoot.liftAlgHom f (Algebra.ofId ℤ ↥(Algebra.adjoin ℤ ({θ} : Set E)))
      ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ (eval₂_gen_eq_zero_of_aeval hθ))
    ⟨by
      rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
      have hx0 : aeval θ P = 0 := by
        rw [← coe_liftAlgHom_mk hθ P]
        have hx' : (AdjoinRoot.liftAlgHom f (Algebra.ofId ℤ ↥(Algebra.adjoin ℤ ({θ} : Set E)))
            ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ (eval₂_gen_eq_zero_of_aeval hθ))
              (AdjoinRoot.mk f P) = 0 := hx
        rw [hx', ZeroMemClass.coe_zero]
      have hmin : f = minpoly ℤ θ := minpoly_int_eq_of_monic_irreducible hf hirr hθ
      exact AdjoinRoot.mk_eq_zero.mpr
        (hmin ▸ minpoly.isIntegrallyClosed_dvd (isIntegral_of_monic_aeval_eq_zero hf hθ) hx0),
     by
      rintro ⟨y, hy⟩
      have hy' : y ∈ (aeval (R := ℤ) θ).range := by
        rwa [← Algebra.adjoin_singleton_eq_range_aeval]
      obtain ⟨P, hP⟩ := (aeval (R := ℤ) θ).mem_range.mp hy'
      exact ⟨AdjoinRoot.mk f P, Subtype.ext ((coe_liftAlgHom_mk hθ P).trans hP)⟩⟩

@[simp, grind =]
theorem adjoinSingletonEquivAdjoinRoot_apply_mk {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible f) {θ : E} (hθ : aeval θ f = 0) (P : ℤ[X]) :
    adjoinSingletonEquivAdjoinRoot hf hirr hθ (AdjoinRoot.mk f P) =
      ⟨aeval θ P, aeval_mem_adjoin_singleton ℤ θ⟩ := by
  apply Subtype.ext
  rw [adjoinSingletonEquivAdjoinRoot]
  exact coe_liftAlgHom_mk hθ P

@[simp, grind =]
theorem adjoinSingletonEquivAdjoinRoot_apply_root {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible f) {θ : E} (hθ : aeval θ f = 0) :
    adjoinSingletonEquivAdjoinRoot hf hirr hθ (AdjoinRoot.root f) =
      ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ := by
  rw [← AdjoinRoot.mk_X, adjoinSingletonEquivAdjoinRoot_apply_mk]
  apply Subtype.ext; simp

@[simp, grind =]
theorem adjoinSingletonEquivAdjoinRoot_symm_apply_gen {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible f) {θ : E} (hθ : aeval θ f = 0)
    (hmem : θ ∈ Algebra.adjoin ℤ ({θ} : Set E)) :
    (adjoinSingletonEquivAdjoinRoot hf hirr hθ).symm ⟨θ, hmem⟩ = AdjoinRoot.root f := by
  apply (adjoinSingletonEquivAdjoinRoot hf hirr hθ).injective; simp

/-- Inverse of `adjoinSingletonEquivAdjoinRoot` evaluated on a polynomial expression in `θ`. -/
theorem adjoinSingletonEquivAdjoinRoot_symm_apply_aeval {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible f) {θ : E} (hθ : aeval θ f = 0) (P : ℤ[X])
    (hmem : aeval θ P ∈ Algebra.adjoin ℤ ({θ} : Set E)) :
    (adjoinSingletonEquivAdjoinRoot hf hirr hθ).symm ⟨aeval θ P, hmem⟩ =
      AdjoinRoot.mk f P := by
  apply (adjoinSingletonEquivAdjoinRoot hf hirr hθ).injective
  rw [AlgEquiv.apply_symm_apply, adjoinSingletonEquivAdjoinRoot_apply_mk]

/-- The modular evaluation homomorphism `ev_{θ ↦ r} : ℤ[θ] →+* ZMod p` sending `θ` to a root
`r : ZMod p` of `minpoly ℤ θ`. -/
noncomputable def adjoinEvalZMod {θ : E} (hθ : IsIntegral ℤ θ) {p : ℕ} {r : ZMod p}
    (hr : aeval r (minpoly ℤ θ) = 0) :
    ↥(Algebra.adjoin ℤ ({θ} : Set E)) →+* ZMod p :=
  (AdjoinRoot.lift (algebraMap ℤ (ZMod p)) r
    (aeval_def r (minpoly ℤ θ) ▸ hr)).comp
    (minpoly.equivAdjoin hθ).symm.toRingHom

/-- Unfolding formula for `adjoinEvalZMod`. -/
theorem adjoinEvalZMod_def {θ : E} (hθ : IsIntegral ℤ θ) {p : ℕ} {r : ZMod p}
    (hr : aeval r (minpoly ℤ θ) = 0) :
    adjoinEvalZMod hθ hr =
      (AdjoinRoot.lift (algebraMap ℤ (ZMod p)) r
        (aeval_def r (minpoly ℤ θ) ▸ hr)).comp
        (minpoly.equivAdjoin hθ).symm.toRingHom := by rw [adjoinEvalZMod]

/-- Evaluating `adjoinEvalZMod` on `P(θ)` yields `P(r)` in `ZMod p`. -/
theorem adjoinEvalZMod_aeval {θ : E} (hθ : IsIntegral ℤ θ) {p : ℕ} {r : ZMod p}
    (hr : aeval r (minpoly ℤ θ) = 0) (P : ℤ[X])
    (hmem : aeval θ P ∈ Algebra.adjoin ℤ ({θ} : Set E)) :
    adjoinEvalZMod hθ hr ⟨aeval θ P, hmem⟩ = aeval r P := by
  have heqE : (((minpoly.equivAdjoin hθ) (AdjoinRoot.mk (minpoly ℤ θ) P) :
      ↥(Algebra.adjoin ℤ ({θ} : Set E))) : E) = aeval θ P := by
    rw [minpoly.coe_equivAdjoin, AdjoinRoot.Minpoly.coe_toAdjoin, AdjoinRoot.liftAlgHom_mk]
    have hhom : (Algebra.ofId ℤ ↥(Algebra.adjoin ℤ ({θ} : Set E)) :
        ℤ →+* ↥(Algebra.adjoin ℤ ({θ} : Set E))) =
        algebraMap ℤ ↥(Algebra.adjoin ℤ ({θ} : Set E)) := Subsingleton.elim _ _
    rw [hhom, ← aeval_def, coe_aeval_gen]
  have heq : (minpoly.equivAdjoin hθ) (AdjoinRoot.mk (minpoly ℤ θ) P) =
      ⟨aeval θ P, hmem⟩ := Subtype.ext heqE
  have hsymm : (minpoly.equivAdjoin hθ).symm ⟨aeval θ P, hmem⟩ =
      AdjoinRoot.mk (minpoly ℤ θ) P :=
    (minpoly.equivAdjoin hθ).injective (by rw [AlgEquiv.apply_symm_apply, heq])
  rw [adjoinEvalZMod_def]
  change AdjoinRoot.lift (algebraMap ℤ (ZMod p)) r (aeval_def r (minpoly ℤ θ) ▸ hr)
    ((minpoly.equivAdjoin hθ).symm ⟨aeval θ P, hmem⟩) = aeval r P
  rw [hsymm, AdjoinRoot.lift_mk, aeval_def]

@[simp, grind =]
theorem adjoinEvalZMod_gen {θ : E} (hθ : IsIntegral ℤ θ) {p : ℕ} {r : ZMod p}
    (hr : aeval r (minpoly ℤ θ) = 0)
    (hmem : θ ∈ Algebra.adjoin ℤ ({θ} : Set E)) :
    adjoinEvalZMod hθ hr ⟨θ, hmem⟩ = r := by
  have hX : (⟨θ, hmem⟩ : ↥(Algebra.adjoin ℤ ({θ} : Set E))) =
      ⟨aeval θ X, aeval_mem_adjoin_singleton ℤ θ⟩ := by
    apply Subtype.ext; simp
  rw [hX, adjoinEvalZMod_aeval, aeval_X]

/-- The modular evaluation homomorphism `adjoinEvalZMod hθ hr : ℤ[θ] →+* ZMod p` is surjective. -/
theorem adjoinEvalZMod_surjective {θ : E} (hθ : IsIntegral ℤ θ) {p : ℕ} {r : ZMod p}
    (hr : aeval r (minpoly ℤ θ) = 0) :
    Function.Surjective (adjoinEvalZMod hθ hr) := by
  intro x
  rcases eq_or_ne p 0 with rfl | hp0
  · let k : ℤ := x
    refine ⟨(k : ↥(Algebra.adjoin ℤ ({θ} : Set E))), ?_⟩
    rw [map_intCast]; exact ZMod.intCast_zmod_cast x
  · have : NeZero p := ⟨hp0⟩
    refine ⟨(x.val : ↥(Algebra.adjoin ℤ ({θ} : Set E))), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]

/-- When `p ≠ 0`, the kernel of the modular evaluation homomorphism `adjoinEvalZMod hθ hr`
is `firstDegreePrimeIdeal θ p r`. -/
theorem ker_adjoinEvalZMod_of_neZero {θ : E} (hθ : IsIntegral ℤ θ) {p : ℕ} [NeZero p]
    {r : ZMod p} (hr : aeval r (minpoly ℤ θ) = 0) :
    RingHom.ker (adjoinEvalZMod hθ hr) = firstDegreePrimeIdeal θ p r := by
  let A := ↥(Algebra.adjoin ℤ ({θ} : Set E))
  let gen : A := ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩
  refine le_antisymm ?_ ?_
  · rintro ⟨y, hy⟩ hx
    have hy' : y ∈ (aeval (R := ℤ) θ).range := by
      rwa [← Algebra.adjoin_singleton_eq_range_aeval]
    obtain ⟨P, hP⟩ := (aeval (R := ℤ) θ).mem_range.mp hy'
    have hx_eq : (⟨y, hy⟩ : A) =
        ⟨aeval θ P, aeval_mem_adjoin_singleton ℤ θ⟩ := Subtype.ext hP.symm
    have hx0 : adjoinEvalZMod hθ hr
        ⟨aeval θ P, aeval_mem_adjoin_singleton ℤ θ⟩ = 0 := hx_eq ▸ hx
    rw [adjoinEvalZMod_aeval] at hx0
    let k : ℤ := (r.val : ℤ)
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := k)
    have hP_eq : P = (X - C k) * Q + C (P.eval k) :=
      eq_add_of_sub_eq hQ
    have heval_mod : ((P.eval k : ℤ) : ZMod p) = 0 := by
      have hrk : (k : ZMod p) = r := by simp [k]
      rw [← hrk] at hx0
      simpa [aeval_def, eval₂_at_intCast] using hx0
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (P.eval k) p).mp heval_mod
    have hx_decomp : (⟨y, hy⟩ : A) =
        (gen - (r.val : A)) * aeval gen Q + (p : A) * (m : A) := by
      apply Subtype.ext
      let φ : A →+* E := (Algebra.adjoin ℤ ({θ} : Set E)).toSubring.subtype
      have hval : (aeval gen Q : E) = aeval θ Q := coe_aeval_gen θ Q
      have hlhs : aeval θ P =
          (θ - (k : E)) * aeval θ Q + ((P.eval k : ℤ) : E) := by
        conv_lhs => rw [hP_eq]
        simp
      have hrhs : (((gen - (r.val : A)) * aeval gen Q + (p : A) * (m : A) : A) : E) =
          (θ - (r.val : E)) * (aeval gen Q : E) + (p : E) * (m : E) := by
        change φ ((gen - (r.val : A)) * aeval gen Q + (p : A) * (m : A)) = _
        rw [map_add, map_mul, map_sub, map_natCast, map_mul, map_natCast, map_intCast]; rfl
      change y = (((gen - (r.val : A)) * aeval gen Q + (p : A) * (m : A) : A) : E)
      rw [← hP, hlhs, hrhs, hval, hm]; simp [k]
    rw [hx_decomp]
    exact Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (gen_sub_val_mem_firstDegreePrimeIdeal θ p r))
      (Ideal.mul_mem_right _ _ (natCast_mem_firstDegreePrimeIdeal θ p r))
  · rw [firstDegreePrimeIdeal_def, Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · rw [map_natCast, ZMod.natCast_self]
    · rw [Set.mem_singleton_iff.mp hx, map_sub, adjoinEvalZMod_gen,
        map_natCast, ZMod.natCast_zmod_val, sub_self]

/-- For a prime `p`, the kernel of `ev_{θ ↦ r} : ℤ[θ] →+* ZMod p` is the ideal
`firstDegreePrimeIdeal θ p r = (p, θ - r)`. -/
theorem ker_adjoinEvalZMod {θ : E} (hθ : IsIntegral ℤ θ) {p : ℕ} (hp : p.Prime)
    {r : ZMod p} (hr : aeval r (minpoly ℤ θ) = 0) :
    RingHom.ker (adjoinEvalZMod hθ hr) = firstDegreePrimeIdeal θ p r := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact ker_adjoinEvalZMod_of_neZero hθ hr

/-- When `p ≠ 0` and `r : ZMod p` is a root of `minpoly ℤ θ`, the quotient
`ℤ[θ] ⧸ firstDegreePrimeIdeal θ p r` is canonically ring-isomorphic to `ZMod p`. -/
noncomputable def quotientFirstDegreePrimeIdealEquivZMod {θ : E} (hθ : IsIntegral ℤ θ)
    {p : ℕ} [NeZero p] {r : ZMod p} (hr : aeval r (minpoly ℤ θ) = 0) :
    (↥(Algebra.adjoin ℤ ({θ} : Set E)) ⧸ firstDegreePrimeIdeal θ p r) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (ker_adjoinEvalZMod_of_neZero hθ hr).symm).trans
    (RingHom.quotientKerEquivOfSurjective (adjoinEvalZMod_surjective hθ hr))

@[simp, grind =]
theorem quotientFirstDegreePrimeIdealEquivZMod_mk {θ : E} (hθ : IsIntegral ℤ θ)
    {p : ℕ} [NeZero p] {r : ZMod p} (hr : aeval r (minpoly ℤ θ) = 0)
    (x : ↥(Algebra.adjoin ℤ ({θ} : Set E))) :
    quotientFirstDegreePrimeIdealEquivZMod hθ hr
      (Ideal.Quotient.mk (firstDegreePrimeIdeal θ p r) x) = adjoinEvalZMod hθ hr x := by
  rw [quotientFirstDegreePrimeIdealEquivZMod]; rfl

/-- For an algebraic integer `θ`, a prime `p`, a root `r : ZMod p` of `minpoly ℤ θ`, and any
integer polynomial `P : ℤ[X]`, `P(θ)` lies in `firstDegreePrimeIdeal θ p r` if and only if
`P(r) = 0` in `ZMod p`. -/
theorem aeval_mem_firstDegreePrimeIdeal_iff {θ : E} (hθ : IsIntegral ℤ θ) {p : ℕ} (hp : p.Prime)
    {r : ZMod p} (hr : aeval r (minpoly ℤ θ) = 0) (P : ℤ[X]) :
    ⟨aeval θ P, aeval_mem_adjoin_singleton ℤ θ⟩ ∈
      firstDegreePrimeIdeal θ p r ↔ aeval r P = 0 := by
  rw [← ker_adjoinEvalZMod hθ hp hr, RingHom.mem_ker, adjoinEvalZMod_aeval]

/-- When `p` is prime and `r : ZMod p` is a root of `minpoly ℤ θ`, the quotient cardinality of
`firstDegreePrimeIdeal θ p r` is `p`. -/
theorem cardQuot_firstDegreePrimeIdeal {θ : E} (hθ : IsIntegral ℤ θ) {p : ℕ} (hp : p.Prime)
    {r : ZMod p} (hr : aeval r (minpoly ℤ θ) = 0) :
    (firstDegreePrimeIdeal θ p r).cardQuot = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Submodule.cardQuot_apply,
    Nat.card_congr (quotientFirstDegreePrimeIdealEquivZMod hθ hr).toEquiv, Nat.card_zmod]

/-- For `p ≠ 0`, distinct modular roots of `minpoly ℤ θ` determine distinct ideals
`firstDegreePrimeIdeal θ p r`. -/
theorem firstDegreePrimeIdeal_injective {θ : E} (hθ : IsIntegral ℤ θ) {p : ℕ} [NeZero p]
    {r₁ r₂ : ZMod p} (hr₂ : aeval r₂ (minpoly ℤ θ) = 0)
    (hEq : firstDegreePrimeIdeal θ p r₁ = firstDegreePrimeIdeal θ p r₂) :
    r₁ = r₂ := by
  have hmem : ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ -
      (r₁.val : ↥(Algebra.adjoin ℤ ({θ} : Set E))) ∈ RingHom.ker (adjoinEvalZMod hθ hr₂) := by
    rw [ker_adjoinEvalZMod_of_neZero hθ hr₂, ← hEq]
    exact gen_sub_val_mem_firstDegreePrimeIdeal θ p r₁
  rw [RingHom.mem_ker, map_sub, adjoinEvalZMod_gen, map_natCast, ZMod.natCast_zmod_val,
    sub_eq_zero] at hmem
  exact hmem.symm

/-- Equality criterion for `firstDegreePrimeIdeal` at a root `r₂` of `minpoly ℤ θ`. -/
theorem firstDegreePrimeIdeal_eq_iff {θ : E} (hθ : IsIntegral ℤ θ) {p : ℕ} [NeZero p]
    {r₁ r₂ : ZMod p} (hr₂ : aeval r₂ (minpoly ℤ θ) = 0) :
    firstDegreePrimeIdeal θ p r₁ = firstDegreePrimeIdeal θ p r₂ ↔ r₁ = r₂ :=
  ⟨firstDegreePrimeIdeal_injective hθ hr₂, fun h ↦ h ▸ rfl⟩

/-- For an algebraic integer `θ`, a prime `p`, and `r : ZMod p`, the ideal
`firstDegreePrimeIdeal θ p r` is a first-degree prime ideal of `ℤ[θ]` if and only if `r` is a
root of `minpoly ℤ θ` in `ZMod p`. -/
@[simp, grind =]
theorem isFirstDegreePrime_firstDegreePrimeIdeal_iff {θ : E} (hθ : IsIntegral ℤ θ) {p : ℕ}
    (hp : p.Prime) (r : ZMod p) :
    IsFirstDegreePrime (firstDegreePrimeIdeal θ p r) ↔
      aeval r (minpoly ℤ θ) = 0 := by
  let A := ↥(Algebra.adjoin ℤ ({θ} : Set E))
  let gen : A := ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨fun hI ↦ ?_, fun hr ↦ ?_⟩
  · by_contra hne
    let f := minpoly ℤ θ
    let k : ℤ := (r.val : ℤ)
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := k)
    have hf_eq : f = (X - C k) * Q + C (f.eval k) :=
      eq_add_of_sub_eq hQ
    have hf_gen : ((f.eval k : ℤ) : A) = ((r.val : A) - gen) * aeval gen Q := by
      apply Subtype.ext
      have h0 : aeval θ f = 0 := minpoly.aeval ℤ θ
      have hval : (aeval gen Q : E) = aeval θ Q := coe_aeval_gen θ Q
      have h1 : (0 : E) = (θ - (k : E)) * aeval θ Q + ((f.eval k : ℤ) : E) := by
        rw [← h0]; conv_lhs => rw [hf_eq]
        simp
      let φ : A →+* E := (Algebra.adjoin ℤ ({θ} : Set E)).toSubring.subtype
      have hrhs : ((((r.val : A) - gen) * aeval gen Q : A) : E) =
          ((r.val : E) - θ) * (aeval gen Q : E) := by
        change φ (((r.val : A) - gen) * aeval gen Q) = _
        rw [map_mul, map_sub, map_natCast]; rfl
      have hlhs : (((f.eval k : ℤ) : A) : E) = ((f.eval k : ℤ) : E) := map_intCast φ (f.eval k)
      have hk_coe : (k : E) = (r.val : E) := by simp [k]
      rw [hlhs, hrhs, hval, ← hk_coe]
      linear_combination -h1
    have heval_mem : ((f.eval k : ℤ) : A) ∈ firstDegreePrimeIdeal θ p r := by
      rw [hf_gen, show (r.val : A) - gen = -(gen - (r.val : A)) by ring]
      exact Ideal.mul_mem_right _ _
        (Submodule.neg_mem _ (gen_sub_val_mem_firstDegreePrimeIdeal θ p r))
    have heval_mod_ne : ((f.eval k : ℤ) : ZMod p) ≠ 0 := fun hz ↦
      hne (by rw [← (show (k : ZMod p) = r by simp [k])]; simpa [f, aeval_def,
        eval₂_at_intCast] using hz)
    have hnot_dvd : ¬ ((p : ℤ) ∣ f.eval k) := by rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcop_nat : Nat.Coprime p (f.eval k).natAbs :=
      hp.coprime_iff_not_dvd.mpr (fun hd ↦ hnot_dvd (Int.ofNat_dvd_left.mpr hd))
    have hcop : IsCoprime (p : ℤ) (f.eval k) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_nat)
    obtain ⟨u, v, huv⟩ := hcop
    have hone_mem : (1 : A) ∈ firstDegreePrimeIdeal θ p r := by
      have huvA : (u : A) * (p : A) + (v : A) * ((f.eval k : ℤ) : A) = 1 := by
        simpa using congr_arg (Int.cast : ℤ → A) huv
      rw [← huvA]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (natCast_mem_firstDegreePrimeIdeal θ p r))
        (Ideal.mul_mem_left _ _ heval_mem)
    exact hI.ne_top ((Ideal.eq_top_iff_one _).mpr hone_mem)
  · have hne_bot : firstDegreePrimeIdeal θ p r ≠ ⊥ := fun hbot ↦ by
      have hp_mem : (p : A) = 0 :=
        Ideal.mem_bot.mp (hbot ▸ natCast_mem_firstDegreePrimeIdeal θ p r)
      have hpE : (p : E) = 0 := by simpa using congr_arg Subtype.val hp_mem
      exact hp.ne_zero (Nat.cast_eq_zero.mp hpE)
    have hprime : (firstDegreePrimeIdeal θ p r).IsPrime := by
      rw [← ker_adjoinEvalZMod hθ hp hr]; exact RingHom.ker_isPrime _
    rw [isFirstDegreePrime_def, cardQuot_firstDegreePrimeIdeal hθ hp hr]
    exact ⟨hne_bot, hprime, hp⟩

private lemma exists_root_of_isPrime_of_cardQuot_eq {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible f)
    {θ : E} (hθ : aeval θ f = 0) {p : ℕ} (hp : p.Prime)
    {P : Ideal ↥(Algebra.adjoin ℤ ({θ} : Set E))} (hP_prime : P.IsPrime)
    (hP_card : P.cardQuot = p) :
    ∃ r : ZMod p, aeval r f = 0 ∧ firstDegreePrimeIdeal θ p r = P := by
  let A := ↥(Algebra.adjoin ℤ ({θ} : Set E))
  let gen : A := ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩
  have hint : IsIntegral ℤ θ := isIntegral_of_monic_aeval_eq_zero hf hθ
  have hmin : f = minpoly ℤ θ := minpoly_int_eq_of_monic_irreducible hf hirr hθ
  have : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hfin : Finite (A ⧸ P) :=
    Nat.finite_of_card_ne_zero (by rw [← Submodule.cardQuot_apply, hP_card]; exact hp.ne_zero)
  let _ : Fintype (A ⧸ P) := Fintype.ofFinite (A ⧸ P)
  have hcard_fintype : Fintype.card (A ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, hP_card]
  have hp_zero : (p : A ⧸ P) = 0 := by rw [← nsmul_one, ← hcard_fintype, card_nsmul_eq_zero]
  have _ : Nontrivial (A ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP_prime.ne_top
  let _ : CharP (A ⧸ P) p :=
    ringChar.of_eq ((hp.dvd_iff_eq CharP.ringChar_ne_one).mp (ringChar.dvd hp_zero)).symm
  let ψ : ZMod p →+* (A ⧸ P) := ZMod.castHom (dvd_refl p) (A ⧸ P)
  let e : ZMod p ≃+* (A ⧸ P) := RingEquiv.ofBijective ψ
    ((Fintype.bijective_iff_injective_and_card ψ).mpr
      ⟨RingHom.injective ψ, by rw [ZMod.card, hcard_fintype]⟩)
  let π : A →+* ZMod p := e.symm.toRingHom.comp (Ideal.Quotient.mk P)
  let r : ZMod p := π gen
  have hπ_aeval : ∀ g : ℤ[X],
      π ⟨aeval θ g, aeval_mem_adjoin_singleton ℤ θ⟩ =
        aeval r g := fun g ↦ by
    have hg_eq : (⟨aeval θ g, aeval_mem_adjoin_singleton ℤ θ⟩ : A) =
        aeval gen g := Subtype.ext (coe_aeval_gen θ g).symm
    rw [hg_eq, aeval_def, aeval_def,
      hom_eval₂ g (algebraMap ℤ A) π gen,
      (Subsingleton.elim (π.comp (algebraMap ℤ A)) (algebraMap ℤ (ZMod p)))]
  have hr_root : aeval r f = 0 := by
    rw [← hπ_aeval f, show (⟨aeval θ f, _⟩ : A) = 0 from Subtype.ext hθ, map_zero]
  have hr_min : aeval r (minpoly ℤ θ) = 0 := hmin ▸ hr_root
  have hπ_eq : π = adjoinEvalZMod hint hr_min := by
    ext ⟨y, hy⟩
    have hy' : y ∈ (aeval (R := ℤ) θ).range := by
      rwa [← Algebra.adjoin_singleton_eq_range_aeval]
    obtain ⟨g, hg⟩ := (aeval (R := ℤ) θ).mem_range.mp hy'
    rw [show (⟨y, hy⟩ : A) = ⟨aeval θ g, aeval_mem_adjoin_singleton ℤ θ⟩ from
      Subtype.ext hg.symm, hπ_aeval, adjoinEvalZMod_aeval]
  have hker_π : RingHom.ker π = P := by
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply]
    change e.symm (Ideal.Quotient.mk P x) = 0 ↔ x ∈ P
    rw [map_eq_zero_iff e.symm e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨r, hr_root, by rw [← ker_adjoinEvalZMod hint hp hr_min, ← hπ_eq, hker_π]⟩

/-- Bijection between modular roots `r ∈ ZMod p` of a monic irreducible integer polynomial `f`
with root `θ : E` and prime ideals of `ℤ[θ]` of quotient cardinality `p`. -/
noncomputable def firstDegreePrimeEquiv {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible f)
    {θ : E} (hθ : aeval θ f = 0) {p : ℕ} (hp : p.Prime) :
    {r : ZMod p // aeval r f = 0} ≃
      {P : Ideal ↥(Algebra.adjoin ℤ ({θ} : Set E)) // P.IsPrime ∧ P.cardQuot = p} :=
  Equiv.ofBijective
    (fun r ↦
      ⟨firstDegreePrimeIdeal θ p r.1,
        ((isFirstDegreePrime_firstDegreePrimeIdeal_iff
          (isIntegral_of_monic_aeval_eq_zero hf hθ) hp r.1).mpr
          (minpoly_int_eq_of_monic_irreducible hf hirr hθ ▸ r.2)).isPrime,
        cardQuot_firstDegreePrimeIdeal (isIntegral_of_monic_aeval_eq_zero hf hθ) hp
          (minpoly_int_eq_of_monic_irreducible hf hirr hθ ▸ r.2)⟩)
    ⟨by
      rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hEq
      have : NeZero p := ⟨hp.ne_zero⟩
      exact Subtype.ext (firstDegreePrimeIdeal_injective (isIntegral_of_monic_aeval_eq_zero hf hθ)
        (minpoly_int_eq_of_monic_irreducible hf hirr hθ ▸ hr₂) (Subtype.ext_iff.mp hEq)),
     by
      rintro ⟨P, hP_prime, hP_card⟩
      obtain ⟨r, hr, hP⟩ := exists_root_of_isPrime_of_cardQuot_eq hf hirr hθ hp hP_prime hP_card
      exact ⟨⟨r, hr⟩, Subtype.ext hP⟩⟩

@[simp, grind =]
theorem coe_firstDegreePrimeEquiv_apply {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible f)
    {θ : E} (hθ : aeval θ f = 0) {p : ℕ} (hp : p.Prime)
    (r : {r : ZMod p // aeval r f = 0}) :
    (firstDegreePrimeEquiv hf hirr hθ hp r).1 = firstDegreePrimeIdeal θ p r.1 := by
  rw [firstDegreePrimeEquiv]; rfl

@[simp, grind =]
theorem firstDegreePrimeIdeal_firstDegreePrimeEquiv_symm {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible f) {θ : E} (hθ : aeval θ f = 0) {p : ℕ} (hp : p.Prime)
    (P : {P : Ideal ↥(Algebra.adjoin ℤ ({θ} : Set E)) // P.IsPrime ∧ P.cardQuot = p}) :
    firstDegreePrimeIdeal θ p ((firstDegreePrimeEquiv hf hirr hθ hp).symm P).1 = P.1 := by
  let e := firstDegreePrimeEquiv hf hirr hθ hp
  rw [← coe_firstDegreePrimeEquiv_apply hf hirr hθ hp (e.symm P), e.apply_symm_apply]

/-- Characterization of the modular root extracted by `(firstDegreePrimeEquiv ...).symm`. -/
theorem firstDegreePrimeEquiv_symm_eq_iff {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible f)
    {θ : E} (hθ : aeval θ f = 0) {p : ℕ} (hp : p.Prime)
    (P : {P : Ideal ↥(Algebra.adjoin ℤ ({θ} : Set E)) // P.IsPrime ∧ P.cardQuot = p})
    (r : ZMod p) :
    ((firstDegreePrimeEquiv hf hirr hθ hp).symm P).1 = r ↔
      firstDegreePrimeIdeal θ p r = P.1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun h ↦ h ▸ firstDegreePrimeIdeal_firstDegreePrimeEquiv_symm hf hirr hθ hp P, fun h ↦ ?_⟩
  let r₀ := (firstDegreePrimeEquiv hf hirr hθ hp).symm P
  exact (firstDegreePrimeIdeal_injective (isIntegral_of_monic_aeval_eq_zero hf hθ)
    (minpoly_int_eq_of_monic_irreducible hf hirr hθ ▸ r₀.2)
    (h.trans (firstDegreePrimeIdeal_firstDegreePrimeEquiv_symm hf hirr hθ hp P).symm)).symm

@[simp, grind =]
theorem firstDegreePrimeEquiv_symm_mk {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible f)
    {θ : E} (hθ : aeval θ f = 0) {p : ℕ} (hp : p.Prime) (r : ZMod p)
    (hP : (firstDegreePrimeIdeal θ p r).IsPrime ∧ (firstDegreePrimeIdeal θ p r).cardQuot = p) :
    ((firstDegreePrimeEquiv hf hirr hθ hp).symm ⟨firstDegreePrimeIdeal θ p r, hP⟩).1 = r :=
  (firstDegreePrimeEquiv_symm_eq_iff hf hirr hθ hp ⟨firstDegreePrimeIdeal θ p r, hP⟩ r).mpr rfl

/-- Membership of `θ - r.val` in a norm-`p` prime ideal `P` characterizes its residue root `r`. -/
theorem gen_sub_val_mem_iff_firstDegreePrimeEquiv_symm {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible f) {θ : E} (hθ : aeval θ f = 0) {p : ℕ} (hp : p.Prime)
    (P : {P : Ideal ↥(Algebra.adjoin ℤ ({θ} : Set E)) // P.IsPrime ∧ P.cardQuot = p})
    (r : ZMod p) :
    ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ -
      (r.val : ↥(Algebra.adjoin ℤ ({θ} : Set E))) ∈ P.1 ↔
        ((firstDegreePrimeEquiv hf hirr hθ hp).symm P).1 = r := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hint : IsIntegral ℤ θ := isIntegral_of_monic_aeval_eq_zero hf hθ
  let r₀ := (firstDegreePrimeEquiv hf hirr hθ hp).symm P
  have hr₀_min : aeval r₀.1 (minpoly ℤ θ) = 0 :=
    minpoly_int_eq_of_monic_irreducible hf hirr hθ ▸ r₀.2
  have hP : P.1 = RingHom.ker (adjoinEvalZMod hint hr₀_min) := by
    rw [ker_adjoinEvalZMod hint hp hr₀_min]
    exact (firstDegreePrimeIdeal_firstDegreePrimeEquiv_symm hf hirr hθ hp P).symm
  rw [hP, RingHom.mem_ker, map_sub, adjoinEvalZMod_gen, map_natCast, ZMod.natCast_zmod_val,
    sub_eq_zero]

end CharZero

end Papers.arxiv_2111_04660

end
