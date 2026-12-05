module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béchir Amri (Bechir Amri), "On the structure of the ring of integer-valued entire functions",
arXiv:2110.12872 (https://arxiv.org/abs/2110.12872). Original paper copyright (c) 2021
Béchir Amri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2110_12872.Defs
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Common Fraction Field and Integral Closure Analysis of $\mathfrak{A}$

This module formalizes Theorem 3.11 (`main.tex:290-298`) of Béchir Amri, *On the structure of
the ring of integer-valued entire functions* (`arXiv:2110.12872`), constructing the canonical
fraction-field isomorphism between $\mathfrak{A}$ (`Papers.arxiv_2110_12872.IntValuedEntire`)
and $\mathcal{O}(\mathbb{C})$ (`Complex.EntireFunction`), refuting the claimed integral closure
of $\mathfrak{A}$, and proving the sharp repaired integral-closure results:

1. **Common fraction field**: canonical ring isomorphism `IntValuedEntire.fractionRingEquiv`
   identifying `FractionRing IntValuedEntire` with `FractionRing Complex.EntireFunction`,
   compatible with `algebraMap` (`IntValuedEntire.fractionRingEquiv_algebraMap`).
2. **Counterexample to integral closure**: `IntValuedEntire.not_isIntegrallyClosed`, witnessed by
   $x = (i \sin(\pi z)) / \sin(\pi z) \in \mathrm{Frac}(\mathfrak{A})$ satisfying $x^2 + 1 = 0$
   with $x \notin \mathfrak{A}$.
3. **Repaired integral-closure characterization**: any element of $\mathrm{Frac}(\mathfrak{A})$
   integral over $\mathfrak{A}$ arises from an entire function $f \in \mathcal{O}(\mathbb{C})$
   taking algebraic-integer values on $\mathbb{Z}$ (`exists_entire_isIntegral_int_of_isIntegral`),
   and lies in $\mathfrak{A}$ whenever $f(\mathbb{Z}) \subseteq \mathbb{Q}$
   (`mem_range_algebraMap_of_isIntegral_of_rat_on_int`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2110_12872`:

* `IntValuedEntire.fractionRingEquiv`
* `IntValuedEntire.fractionRingEquiv_algebraMap`
* `IntValuedEntire.not_isIntegrallyClosed`
* `IntValuedEntire.exists_entire_isIntegral_int_of_isIntegral`
* `IntValuedEntire.mem_range_algebraMap_of_isIntegral_of_rat_on_int`

## Source correspondence

Corresponds to Section 3, Theorem 3.11 (`main.tex:290-298`) of `arXiv:2110.12872`:
* Common fraction field (`main.tex:294-296`): `IntValuedEntire.fractionRingEquiv`,
  `IntValuedEntire.fractionRingEquiv_algebraMap`.
* Integral closure claim (`main.tex:290-292, 297`): refuted by
  `IntValuedEntire.not_isIntegrallyClosed`; sharp repaired versions in
  `IntValuedEntire.exists_entire_isIntegral_int_of_isIntegral` and
  `IntValuedEntire.mem_range_algebraMap_of_isIntegral_of_rat_on_int`.

## Formalization Notes

* Theorem 3.11 (`main.tex:290-298`) states that $\mathfrak{A}$ is integrally closed. While
  $\mathrm{Frac}(\mathfrak{A}) \simeq \mathrm{Frac}(\mathcal{O}(\mathbb{C}))$ holds
  (`IntValuedEntire.fractionRingEquiv`), `IntValuedEntire.not_isIntegrallyClosed` disproves
  integral closure using $i \sin(\pi z) / \sin(\pi z)$, whose values on $\mathbb{Z}$ are algebraic
  integers outside $\mathbb{Q}$. `IntValuedEntire.exists_entire_isIntegral_int_of_isIntegral` and
  `IntValuedEntire.mem_range_algebraMap_of_isIntegral_of_rat_on_int` prove the sharp repaired
  statements.
-/

public section

namespace Papers.arxiv_2110_12872

open Complex Filter Function Set Topology
open scoped nonZeroDivisors

namespace IntValuedEntire

section FractionFieldAndIntegralClosure

/-- Canonical ring isomorphism identifying the fraction fields of $\mathfrak{A}$ and
$\mathcal{O}(\mathbb{C})$ (used in Theorem 3.11 of `arXiv:2110.12872`). -/
noncomputable def fractionRingEquiv :
    FractionRing IntValuedEntire ≃+* FractionRing Complex.EntireFunction :=
  let toFrac : FractionRing IntValuedEntire →+* FractionRing Complex.EntireFunction :=
    IsLocalization.lift (M := IntValuedEntire⁰)
      (g := (algebraMap Complex.EntireFunction (FractionRing Complex.EntireFunction)).comp
        toEntireHom)
      (fun ⟨x, hx⟩ ↦ by
        have hx0 : x ≠ 0 := nonZeroDivisors.ne_zero hx
        have hxe : toEntireHom x ≠ 0 :=
          (map_ne_zero_iff toEntireHom toEntireHom_injective).mpr hx0
        exact IsLocalization.map_units (FractionRing Complex.EntireFunction)
          ⟨toEntireHom x, mem_nonZeroDivisors_of_ne_zero hxe⟩)
  RingEquiv.ofBijective toFrac
    ⟨by
      rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
      intro x hx
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective IntValuedEntire x
      have hmap : toFrac
          (algebraMap IntValuedEntire (FractionRing IntValuedEntire) a /
            algebraMap IntValuedEntire (FractionRing IntValuedEntire) b) = 0 := hx
      rw [map_div₀] at hmap
      have hnum : toFrac (algebraMap IntValuedEntire (FractionRing IntValuedEntire) a) = 0 := by
        refine (div_eq_zero_iff.mp hmap).resolve_right ?_
        dsimp only [toFrac]
        rw [IsLocalization.lift_eq, RingHom.comp_apply, toEntireHom_apply]
        exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
          (fun h0 ↦ nonZeroDivisors.ne_zero hb (toEntire_injective h0))
      dsimp only [toFrac] at hnum
      rw [IsLocalization.lift_eq, RingHom.comp_apply, toEntireHom_apply] at hnum
      have ha0 : a.toEntire = 0 :=
        IsFractionRing.injective Complex.EntireFunction (FractionRing Complex.EntireFunction)
          (hnum.trans (map_zero _).symm)
      have ha0' : a = 0 := toEntire_injective ha0
      simp [ha0'],
    by
      intro y
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective Complex.EntireFunction y
      let as : IntValuedEntire := ⟨a * Complex.EntireFunction.sinePi, fun n ↦ ⟨0, by
        rw [Complex.EntireFunction.mul_apply,
          Complex.EntireFunction.sinePi_eq_zero_iff.mpr ⟨n, rfl⟩, mul_zero, Int.cast_zero]⟩⟩
      let bs : IntValuedEntire := ⟨b * Complex.EntireFunction.sinePi, fun n ↦ ⟨0, by
        rw [Complex.EntireFunction.mul_apply,
          Complex.EntireFunction.sinePi_eq_zero_iff.mpr ⟨n, rfl⟩, mul_zero, Int.cast_zero]⟩⟩
      refine ⟨algebraMap IntValuedEntire (FractionRing IntValuedEntire) as /
        algebraMap IntValuedEntire (FractionRing IntValuedEntire) bs, ?_⟩
      dsimp only [toFrac]
      rw [map_div₀, IsLocalization.lift_eq, IsLocalization.lift_eq,
        RingHom.comp_apply, RingHom.comp_apply, toEntireHom_apply, toEntireHom_apply]
      have has_eq : as.toEntire = a * Complex.EntireFunction.sinePi := rfl
      have hbs_eq : bs.toEntire = b * Complex.EntireFunction.sinePi := rfl
      rw [has_eq, hbs_eq]
      have hsin_nz : Complex.EntireFunction.sinePi ≠ 0 := by
        intro hs0
        apply sinePi_ne_zero
        ext z
        rw [zero_apply, sinePi_apply, ← Complex.EntireFunction.sinePi_apply, hs0,
          Complex.EntireFunction.zero_apply]
      have hsin_map : algebraMap Complex.EntireFunction (FractionRing Complex.EntireFunction)
          Complex.EntireFunction.sinePi ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hsin_nz
      rw [map_mul, map_mul, mul_div_mul_right _ _ hsin_map]⟩

/-- Compatibility of `IntValuedEntire.fractionRingEquiv` with `algebraMap`. -/
@[simp]
theorem fractionRingEquiv_algebraMap (f : IntValuedEntire) :
    fractionRingEquiv (algebraMap IntValuedEntire (FractionRing IntValuedEntire) f) =
      algebraMap Complex.EntireFunction (FractionRing Complex.EntireFunction) f.toEntire := by
  change IsLocalization.lift (M := IntValuedEntire⁰)
    (g := (algebraMap Complex.EntireFunction (FractionRing Complex.EntireFunction)).comp
      toEntireHom)
    _ (algebraMap IntValuedEntire (FractionRing IntValuedEntire) f) = _
  rw [IsLocalization.lift_eq, RingHom.comp_apply, toEntireHom_apply]

/-- Compatibility of `IntValuedEntire.fractionRingEquiv.symm` with `algebraMap`. -/
@[simp]
theorem fractionRingEquiv_symm_algebraMap (f : IntValuedEntire) :
    fractionRingEquiv.symm
        (algebraMap Complex.EntireFunction (FractionRing Complex.EntireFunction) f.toEntire) =
      algebraMap IntValuedEntire (FractionRing IntValuedEntire) f :=
  fractionRingEquiv.symm_apply_eq.mpr (fractionRingEquiv_algebraMap f).symm

/-- **Counterexample to Theorem 3.11** (`arXiv:2110.12872`): $\mathfrak{A}$ is not integrally
closed. The element $x = (i \sin(\pi z)) / \sin(\pi z) \in \mathrm{Frac}(\mathfrak{A})$
satisfies $x^2 + 1 = 0$, yet $x \notin \mathfrak{A}$. -/
theorem not_isIntegrallyClosed : ¬ IsIntegrallyClosed IntValuedEntire := by
  intro hic
  rw [isIntegrallyClosed_iff (FractionRing IntValuedEntire)] at hic
  let g : IntValuedEntire := ⟨Complex.I • Complex.EntireFunction.sinePi, fun n ↦ ⟨0, by
    rw [Complex.EntireFunction.smul_apply, Complex.EntireFunction.sinePi_eq_zero_iff.mpr ⟨n, rfl⟩,
      mul_zero, Int.cast_zero]⟩⟩
  have hg_toEntire : g.toEntire = Complex.I • Complex.EntireFunction.sinePi := rfl
  have hg_apply (z : ℂ) : g z = Complex.I * sinePi z := by
    rw [← coe_toEntire, hg_toEntire, Complex.EntireFunction.smul_apply,
      Complex.EntireFunction.sinePi_apply, sinePi_apply]
  let x : FractionRing IntValuedEntire :=
    algebraMap IntValuedEntire (FractionRing IntValuedEntire) g /
      algebraMap IntValuedEntire (FractionRing IntValuedEntire) sinePi
  have hg2 : g ^ 2 = -(sinePi ^ 2) := by
    ext z
    rw [pow_apply, neg_apply, pow_apply, hg_apply z, mul_pow, Complex.I_sq]
    ring
  have hx_int : IsIntegral IntValuedEntire x := by
    refine ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
    have hsin_map : algebraMap IntValuedEntire (FractionRing IntValuedEntire) sinePi ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr sinePi_ne_zero
    dsimp only [x]
    rw [div_pow, ← map_pow, ← map_pow, hg2, map_neg, neg_div,
      div_self (by rw [map_pow]; exact pow_ne_zero 2 hsin_map), neg_add_cancel]
  obtain ⟨h, hh⟩ := hic hx_int
  have hmul : h * sinePi = g := by
    apply IsFractionRing.injective IntValuedEntire (FractionRing IntValuedEntire)
    have hsin_map : algebraMap IntValuedEntire (FractionRing IntValuedEntire) sinePi ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr sinePi_ne_zero
    rw [map_mul, hh]
    dsimp only [x]
    exact div_mul_cancel₀ _ hsin_map
  have hprod0 : (h.toEntire - Complex.EntireFunction.const Complex.I) *
      Complex.EntireFunction.sinePi = 0 := by
    ext z
    have h1 := congrArg (fun u : IntValuedEntire ↦ u z) hmul
    rw [mul_apply, hg_apply z] at h1
    rw [Complex.EntireFunction.zero_apply, Complex.EntireFunction.mul_apply,
      Complex.EntireFunction.sub_apply, Complex.EntireFunction.const_apply,
      Complex.EntireFunction.sinePi_apply, ← sinePi_apply, coe_toEntire, sub_mul, h1, sub_self]
  have hsin_nz : Complex.EntireFunction.sinePi ≠ 0 := by
    intro h0
    apply sinePi_ne_zero
    ext z
    rw [zero_apply, sinePi_apply, ← Complex.EntireFunction.sinePi_apply, h0,
      Complex.EntireFunction.zero_apply]
  have heq_I : h.toEntire = Complex.EntireFunction.const Complex.I :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hsin_nz)
  have h0 : (h.intVal 0 : ℂ) = Complex.I := by
    rw [coe_intVal, ← coe_toEntire]
    have hev := congrArg (fun u : Complex.EntireFunction ↦ u (0 : ℂ)) heq_I
    simpa using hev
  have him := congrArg Complex.im h0
  rw [Complex.intCast_im, Complex.I_im] at him
  exact zero_ne_one him

/-- **Repaired Theorem 3.11 (necessary condition)** (`arXiv:2110.12872`): any element of
$\mathrm{Frac}(\mathfrak{A})$ integral over $\mathfrak{A}$ belongs to $\mathcal{O}(\mathbb{C})$
and evaluates to algebraic integers at every $n \in \mathbb{Z}$. -/
theorem exists_entire_isIntegral_int_of_isIntegral {x : FractionRing IntValuedEntire}
    (hx : IsIntegral IntValuedEntire x) :
    ∃ f : Complex.EntireFunction,
      fractionRingEquiv x =
        algebraMap Complex.EntireFunction (FractionRing Complex.EntireFunction) f ∧
      ∀ n : ℤ, IsIntegral ℤ (f (n : ℂ)) := by
  obtain ⟨p, hp_monic, hp_eval⟩ := hx
  let pE : Polynomial Complex.EntireFunction := p.map toEntireHom
  have hpE_monic : pE.Monic := hp_monic.map toEntireHom
  have hcomp : fractionRingEquiv.toRingHom.comp
      (algebraMap IntValuedEntire (FractionRing IntValuedEntire)) =
      (algebraMap Complex.EntireFunction (FractionRing Complex.EntireFunction)).comp toEntireHom :=
    RingHom.ext fun g ↦ by simp
  have h0_eval : Polynomial.eval₂
      (algebraMap Complex.EntireFunction (FractionRing Complex.EntireFunction))
      (fractionRingEquiv x) pE = 0 := by
    have h0 : fractionRingEquiv.toRingHom (Polynomial.eval₂
        (algebraMap IntValuedEntire (FractionRing IntValuedEntire)) x p) = 0 := by
      rw [hp_eval, map_zero]
    rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map] at h0
    exact h0
  have hxE_int : IsIntegral Complex.EntireFunction (fractionRingEquiv x) :=
    ⟨pE, hpE_monic, h0_eval⟩
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxE_int
  have hpe_f : Polynomial.eval f pE = 0 := by
    apply IsFractionRing.injective Complex.EntireFunction (FractionRing Complex.EntireFunction)
    rw [map_zero, ← Polynomial.eval₂_at_apply, hf]
    exact h0_eval
  refine ⟨f, hf.symm, fun n ↦ ?_⟩
  refine ⟨p.map (intValRingHom n), hp_monic.map (intValRingHom n), ?_⟩
  rw [Polynomial.eval₂_map]
  have hev := congrArg (Complex.EntireFunction.evalRingHom (n : ℂ)) hpe_f
  rw [map_zero] at hev
  rw [← hev, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr (by simp [pE, hp_monic.natDegree_map toEntireHom]) fun i _ ↦ ?_
  dsimp only [pE]
  simp only [Polynomial.coeff_map, map_mul, map_pow, RingHom.comp_apply,
    Complex.EntireFunction.evalRingHom_apply, toEntireHom_apply, coe_toEntire,
    intValRingHom_apply, eq_intCast, coe_intVal]

/-- **Repaired Theorem 3.11 (sharp closure statement)** (`arXiv:2110.12872`): any element of
$\mathrm{Frac}(\mathfrak{A})$ integral over $\mathfrak{A}$ whose representing entire function
takes rational values on $\mathbb{Z}$ lies in $\mathfrak{A}$. -/
theorem mem_range_algebraMap_of_isIntegral_of_rat_on_int {x : FractionRing IntValuedEntire}
    (hx : IsIntegral IntValuedEntire x) {f : Complex.EntireFunction}
    (hf : fractionRingEquiv x =
      algebraMap Complex.EntireFunction (FractionRing Complex.EntireFunction) f)
    (hrat : ∀ n : ℤ, ∃ q : ℚ, f (n : ℂ) = q) :
    ∃ h : IntValuedEntire, algebraMap IntValuedEntire (FractionRing IntValuedEntire) h = x := by
  obtain ⟨f', hf', hf'_int⟩ := exists_entire_isIntegral_int_of_isIntegral hx
  have hfeq : f = f' := IsFractionRing.injective Complex.EntireFunction
    (FractionRing Complex.EntireFunction) (hf.symm.trans hf')
  subst hfeq
  have hmem : ∀ n : ℤ, ∃ k : ℤ, f (n : ℂ) = k := fun n ↦ by
    obtain ⟨q, hq⟩ := hrat n
    obtain ⟨k, hk⟩ := (hf'_int n).mem_range_ratCast_iff.mp ⟨q, hq.symm⟩
    exact ⟨k, hk.symm⟩
  refine ⟨⟨f, hmem⟩, fractionRingEquiv.injective ?_⟩
  rw [fractionRingEquiv_algebraMap, hf]

end FractionFieldAndIntegralClosure

end IntValuedEntire

end Papers.arxiv_2110_12872
