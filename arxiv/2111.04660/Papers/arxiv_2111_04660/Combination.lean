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

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2111_04660.FirstDegreePrimes
public import Papers.arxiv_2111_04660.LinearDisjoint

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Papers.arxiv_2111_04660.Resultant
import Papers.arxiv_2111_04660.SplittingDegree
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Combinations of First-Degree Prime Ideals in Composite Extensions

Formalization of prime-ideal combinations across linearly disjoint monogenic orders `ℤ[α]`,
`ℤ[β]`, and `ℤ[α + β]`, the simple-root and normal-coprime converse theorems, iterated multi-field
combinations, and sharpness counterexamples from Giordano Santilli and Daniele Taufer,
*First-degree prime ideals of composite extensions* (`arXiv:2111.04660`,
`main.tex`, lines 338–502, 805–808, and 929).

## Main declarations

* `isFirstDegreePrime_combination`, `isFirstDegreePrime_firstDegreePrimeIdeal_sum`
* `IsFirstDegreeCombination`, `isFirstDegreeCombination_def`,
  `isFirstDegreeCombination_firstDegreePrimeIdeal_iff`,
  `exists_isFirstDegreeCombination_firstDegreePrimeIdeal_iff`
* `exists_combination_of_rootMultiplicity_eq_one`, `exists_combination_of_normal_of_coprime`,
  `exists_combination_of_isFirstDegreePrime_of_normal_of_coprime`
* `example_only_one_normal`, `example_non_coprime_normal`

## Source correspondence

* `main.tex` (lines 338–502, 805–808, 929):
  * Proposition 3.3 (`main.tex:341–346`): `isFirstDegreePrime_combination`; iterated form
    (`main.tex:807, 929`): `isFirstDegreePrime_firstDegreePrimeIdeal_sum`.
  * Definition 3.5 (`main.tex:354–356`): `IsFirstDegreeCombination` and its `_def`/`_iff`
    API lemmas.
  * Proposition 3.6 (`main.tex:360–388`): `exists_combination_of_rootMultiplicity_eq_one`.
  * Proposition 3.10 (`main.tex:466–493`):
    `exists_combination_of_normal_of_coprime`,
    `exists_combination_of_isFirstDegreePrime_of_normal_of_coprime`.
  * Example 3.11 (`main.tex:497–513`): `example_only_one_normal`; Example 3.12 (non-coprime normal
    counterexample, `main.tex:515–524`): `example_non_coprime_normal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_04660

open Polynomial IntermediateField

/-! ### Forward Combination of First-Degree Prime Ideals -/

private lemma monic_iteratedAddResultant {R : Type*} [CommRing R] :
    ∀ {k : ℕ} {f : Fin (k + 1) → R[X]}, (∀ i, (f i).Monic) → (iteratedAddResultant f).Monic
  | 0, f, hf => iteratedAddResultant_zero f ▸ hf 0
  | _ + 1, f, hf => iteratedAddResultant_succ f ▸
      (monic_iteratedAddResultant fun i ↦ hf i.castSucc).addResultant (hf (Fin.last _))

private lemma aeval_sum_iteratedAddResultant_eq_zero {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] :
    ∀ {k : ℕ} {f : Fin (k + 1) → R[X]} {r : Fin (k + 1) → A},
      (∀ i, (f i).Monic) → (∀ i, aeval (r i) (f i) = 0) →
      aeval (∑ i, r i) (iteratedAddResultant f) = 0
  | 0, _, r, _, hr => by rw [Fin.sum_univ_one, iteratedAddResultant_zero]; exact hr 0
  | k + 1, f, r, hf, hr => by
      rw [Fin.sum_univ_castSucc, iteratedAddResultant_succ]
      exact Polynomial.aeval_add_addResultant_eq_zero
        (monic_iteratedAddResultant fun i ↦ hf i.castSucc)
        (aeval_sum_iteratedAddResultant_eq_zero (fun i ↦ hf i.castSucc) (fun i ↦ hr i.castSucc))
        (hr (Fin.last (k + 1)))

/-- If `α, β : E` are algebraic integers with `ℚ⟮α⟯` and `ℚ⟮β⟯` linearly disjoint over `ℚ`, and
`(p, α - r) ⊆ ℤ[α]` and `(p, β - s) ⊆ ℤ[β]` are first-degree prime ideals, then
`(p, (α + β) - (r + s)) ⊆ ℤ[α + β]` is a first-degree prime ideal. -/
theorem isFirstDegreePrime_combination {E : Type*} [Field E] [CharZero E] {α β : E}
    (hα : IsIntegral ℤ α) (hβ : IsIntegral ℤ β) (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯)
    {p : ℕ} (hp : p.Prime) {r s : ZMod p}
    (hr : IsFirstDegreePrime (firstDegreePrimeIdeal α p r))
    (hs : IsFirstDegreePrime (firstDegreePrimeIdeal β p s)) :
    IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p (r + s)) := by
  rw [isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα.add hβ) hp (r + s),
    minpoly_int_add_eq_addResultant_of_linearDisjoint hα hβ hdisj]
  exact Polynomial.aeval_add_addResultant_eq_zero (minpoly.monic hα)
    ((isFirstDegreePrime_firstDegreePrimeIdeal_iff hα hp r).mp hr)
    ((isFirstDegreePrime_firstDegreePrimeIdeal_iff hβ hp s).mp hs)

/-- Iterated multi-field combination: for algebraic integers `α : Fin (k + 1) → E` whose
compositum `⨆ i, ℚ⟮α i⟯` has degree `∏ i, [ℚ⟮α i⟯ : ℚ]`, if `(p, α i - r i)` is a first-degree
prime ideal of `ℤ[α i]` for every `i`, then `(p, ∑ i, α i - ∑ i, r i)` is a first-degree prime
ideal of `ℤ[∑ i, α i]`. -/
theorem isFirstDegreePrime_firstDegreePrimeIdeal_sum {E : Type*} [Field E] [CharZero E]
    {k : ℕ} {α : Fin (k + 1) → E} (hα : ∀ i, IsIntegral ℤ (α i))
    (hfin : Module.finrank ℚ ↥(⨆ i : Fin (k + 1), ℚ⟮α i⟯) =
      ∏ i : Fin (k + 1), Module.finrank ℚ ℚ⟮α i⟯)
    {p : ℕ} (hp : p.Prime) {r : Fin (k + 1) → ZMod p}
    (hr : ∀ i, IsFirstDegreePrime (firstDegreePrimeIdeal (α i) p (r i))) :
    IsFirstDegreePrime (firstDegreePrimeIdeal (∑ i, α i) p (∑ i, r i)) := by
  rw [isFirstDegreePrime_firstDegreePrimeIdeal_iff (IsIntegral.sum _ fun i _ ↦ hα i) hp _,
    minpoly_int_sum_eq_iteratedAddResultant hα hfin]
  exact aeval_sum_iteratedAddResultant_eq_zero (fun i ↦ minpoly.monic (hα i)) fun i ↦
    (isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα i) hp (r i)).mp (hr i)

/-! ### Definition and Modular-Root Characterization of Combinations -/

/-- An ideal `R` of `ℤ[α + β]` is the *combination* of `P ⊆ ℤ[α]` and `Q ⊆ ℤ[β]` if `P`, `Q`, and
`R` are first-degree prime ideals and there exist a prime `p` and residues `r, s : ZMod p` such
that `P = (p, α - r)`, `Q = (p, β - s)`, and `R = (p, (α + β) - (r + s))`. -/
def IsFirstDegreeCombination {E : Type*} [Field E] (α β : E)
    (P : Ideal ↥(Algebra.adjoin ℤ ({α} : Set E))) (Q : Ideal ↥(Algebra.adjoin ℤ ({β} : Set E)))
    (R : Ideal ↥(Algebra.adjoin ℤ ({α + β} : Set E))) : Prop :=
  IsFirstDegreePrime P ∧ IsFirstDegreePrime Q ∧ IsFirstDegreePrime R ∧
    ∃ p : ℕ, p.Prime ∧ ∃ r s : ZMod p, P = firstDegreePrimeIdeal α p r ∧
      Q = firstDegreePrimeIdeal β p s ∧ R = firstDegreePrimeIdeal (α + β) p (r + s)

/-- Unfolding characterization of `IsFirstDegreeCombination`. -/
theorem isFirstDegreeCombination_def {E : Type*} [Field E] (α β : E)
    (P : Ideal ↥(Algebra.adjoin ℤ ({α} : Set E))) (Q : Ideal ↥(Algebra.adjoin ℤ ({β} : Set E)))
    (R : Ideal ↥(Algebra.adjoin ℤ ({α + β} : Set E))) :
    IsFirstDegreeCombination α β P Q R ↔
      IsFirstDegreePrime P ∧ IsFirstDegreePrime Q ∧ IsFirstDegreePrime R ∧
        ∃ p : ℕ, p.Prime ∧ ∃ r s : ZMod p, P = firstDegreePrimeIdeal α p r ∧
          Q = firstDegreePrimeIdeal β p s ∧ R = firstDegreePrimeIdeal (α + β) p (r + s) := by
  rw [IsFirstDegreeCombination]

/-- On explicit `(p, θ - r)` ideals over linearly disjoint extensions, `IsFirstDegreeCombination`
reduces to first-degree primality of the underlying ideals and residue additivity `r + s = t`. -/
@[simp, grind =]
theorem isFirstDegreeCombination_firstDegreePrimeIdeal_iff {E : Type*} [Field E] [CharZero E]
    {α β : E} (hα : IsIntegral ℤ α) (hβ : IsIntegral ℤ β) (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯)
    {p : ℕ} (hp : p.Prime) (r s t : ZMod p) :
    IsFirstDegreeCombination α β (firstDegreePrimeIdeal α p r) (firstDegreePrimeIdeal β p s)
      (firstDegreePrimeIdeal (α + β) p t) ↔
      IsFirstDegreePrime (firstDegreePrimeIdeal α p r) ∧
        IsFirstDegreePrime (firstDegreePrimeIdeal β p s) ∧ r + s = t := by
  refine ⟨?_, fun ⟨hr, hs, hsum⟩ ↦ hsum ▸ ⟨hr, hs,
    isFirstDegreePrime_combination hα hβ hdisj hp hr hs, p, hp, r, s, rfl, rfl, rfl⟩⟩
  rintro ⟨hr, hs, ht, p', hp', r', s', hP, hQ, hR⟩
  have hr0 := (isFirstDegreePrime_firstDegreePrimeIdeal_iff hα hp r).mp hr
  have hr'0 := (isFirstDegreePrime_firstDegreePrimeIdeal_iff hα hp' r').mp (hP ▸ hr)
  have hp_eq : p = p' := by
    rw [← cardQuot_firstDegreePrimeIdeal hα hp hr0, hP,
      cardQuot_firstDegreePrimeIdeal hα hp' hr'0]
  subst hp_eq
  have : NeZero p := ⟨hp.ne_zero⟩
  have hs'0 := (isFirstDegreePrime_firstDegreePrimeIdeal_iff hβ hp s').mp (hQ ▸ hs)
  have ht0 := (isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα.add hβ) hp t).mp ht
  refine ⟨hr, hs, ?_⟩
  rw [firstDegreePrimeIdeal_injective hα hr'0 hP, firstDegreePrimeIdeal_injective hβ hs'0 hQ,
    firstDegreePrimeIdeal_injective (hα.add hβ) ht0 hR.symm]

/-- Existence of a combination representation for `firstDegreePrimeIdeal (α + β) p t` is
equivalent to existence of modular roots `r, s : ZMod p` of the underlying minimal polynomials
summing to `t`. -/
@[simp]
theorem exists_isFirstDegreeCombination_firstDegreePrimeIdeal_iff {E : Type*} [Field E]
    [CharZero E] {α β : E} (hα : IsIntegral ℤ α) (hβ : IsIntegral ℤ β)
    (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯) {p : ℕ} (hp : p.Prime) (t : ZMod p) :
    (∃ P Q, IsFirstDegreeCombination α β P Q (firstDegreePrimeIdeal (α + β) p t)) ↔
      ∃ r s : ZMod p, IsFirstDegreePrime (firstDegreePrimeIdeal α p r) ∧
        IsFirstDegreePrime (firstDegreePrimeIdeal β p s) ∧ r + s = t := by
  refine ⟨?_, fun ⟨r, s, hr, hs, hsum⟩ ↦ ⟨_, _,
    (isFirstDegreeCombination_firstDegreePrimeIdeal_iff hα hβ hdisj hp r s t).mpr ⟨hr, hs, hsum⟩⟩⟩
  rintro ⟨P, Q, hcomb⟩
  obtain ⟨hP, hQ, hR, p', hp', r', s', rfl, rfl, hR_eq⟩ :=
    (isFirstDegreeCombination_def α β P Q _).mp hcomb
  have ht0 := (isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα.add hβ) hp t).mp hR
  have hR'0 :=
    (isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα.add hβ) hp' (r' + s')).mp (hR_eq ▸ hR)
  have hp_eq : p = p' := by
    rw [← cardQuot_firstDegreePrimeIdeal (hα.add hβ) hp ht0, hR_eq,
      cardQuot_firstDegreePrimeIdeal (hα.add hβ) hp' hR'0]
  subst hp_eq
  have : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨r', s', hP, hQ, firstDegreePrimeIdeal_injective (hα.add hβ) ht0 hR_eq.symm⟩

/-! ### Simple-Root Converse via Frobenius Conjugation -/

private lemma aeval_zmod_eq_eval_map {p : ℕ} (q : ℤ[X]) (x : ZMod p) :
    aeval x q = (q.map (Int.castRingHom (ZMod p))).eval x := by
  rw [aeval_def, eval_map, Subsingleton.elim (algebraMap ℤ (ZMod p)) (Int.castRingHom (ZMod p))]

private lemma aeval_zmod_eq_zero_of_mem_roots {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (ZMod p) L] {q : ℤ[X]} (hq : q.Monic) {r : ZMod p} {γ : L}
    (hr : algebraMap (ZMod p) L r = γ)
    (hγ : γ ∈ ((q.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) L)).roots) :
    aeval r q = 0 := by
  let ι := algebraMap (ZMod p) L
  rw [aeval_zmod_eq_eval_map]; apply ι.injective
  rw [map_zero, ← eval₂_at_apply ι r, ← eval_map, hr]
  exact (mem_roots ((hq.map (Int.castRingHom (ZMod p))).map ι).ne_zero).mp hγ

private lemma exists_roots_sum_eq_of_eval_addResultant_eq_zero {p : ℕ} [Fact p.Prime]
    {f_mod g_mod : (ZMod p)[X]} (hf_mon : f_mod.Monic) (hg_mon : g_mod.Monic) {t : ZMod p}
    (ht : (f_mod.addResultant g_mod).eval t = 0) :
    let L := (f_mod * g_mod).SplittingField
    let ι := algebraMap (ZMod p) L
    (f_mod.map ι).Splits ∧ (g_mod.map ι).Splits ∧
      ∃ γ₁ ∈ (f_mod.map ι).roots, ∃ γ₂ ∈ (g_mod.map ι).roots, γ₁ + γ₂ = ι t := by
  let L := (f_mod * g_mod).SplittingField; let ι := algebraMap (ZMod p) L
  have hprod_splits := Polynomial.SplittingField.splits (f_mod * g_mod)
  rw [Polynomial.map_mul] at hprod_splits
  obtain ⟨hf_splits, hg_splits⟩ :=
    (splits_mul (hf_mon.map ι).ne_zero (hg_mon.map ι).ne_zero).mp hprod_splits
  have hfac : (f_mod.addResultant g_mod).map ι = ((f_mod.map ι).roots.map fun a ↦
      ((g_mod.map ι).roots.map fun b ↦ X - C (a + b)).prod).prod := by
    rw [Polynomial.map_addResultant hf_mon hg_mon ι,
      Polynomial.addResultant_eq_prod_roots (hf_mon.map ι) (hg_mon.map ι) hf_splits hg_splits]
  have hev0 : ((f_mod.addResultant g_mod).map ι).eval (ι t) = 0 := by
    rw [eval_map, eval₂_at_apply, ht, map_zero]
  rw [hfac, eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff,
    Multiset.mem_map] at hev0
  obtain ⟨γ₁, hγ₁, hinner0⟩ := hev0
  simp only [Function.comp_apply, eval_multiset_prod, Multiset.map_map,
    Multiset.prod_eq_zero_iff, Multiset.mem_map] at hinner0
  obtain ⟨γ₂, hγ₂, hlin0⟩ := hinner0
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hlin0
  exact ⟨hf_splits, hg_splits, γ₁, hγ₁, γ₂, hγ₂, hlin0.symm⟩

private lemma mem_range_algebraMap_zmod_of_pow_eq {p : ℕ} (hp : p.Prime) {L : Type*} [Field L]
    [Algebra (ZMod p) L] {x : L} (hx : x ^ p = x) :
    ∃ r : ZMod p, algebraMap (ZMod p) L r = x := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩; let ι := algebraMap (ZMod p) L; let P : L[X] := X ^ p - X
  have hdeg_lt : (X : L[X]).degree < (X ^ p : L[X]).degree := by
    rw [degree_X, degree_X_pow]; exact_mod_cast hp.one_lt
  have hP_deg : P.natDegree = p := natDegree_eq_of_degree_eq_some
    ((degree_sub_eq_left_of_degree_lt hdeg_lt).trans (degree_X_pow p))
  have hP_ne : P ≠ 0 := fun h0 ↦ hp.ne_zero (by rw [← hP_deg, h0, natDegree_zero])
  have hsub : (Finset.univ : Finset (ZMod p)).image ι ⊆ P.roots.toFinset := fun y hy ↦ by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
    simp only [P, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
  have hcard_img : ((Finset.univ : Finset (ZMod p)).image ι).card = p := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, ZMod.card]
  have hcard_roots : P.roots.toFinset.card ≤ p :=
    (Multiset.toFinset_card_le P.roots).trans ((card_roots' P).trans hP_deg.le)
  have heq := Finset.eq_of_subset_of_card_le hsub (hcard_roots.trans_eq hcard_img.symm)
  have hx_mem : x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]; simp [P, hx]
  obtain ⟨r, -, hr⟩ := Finset.mem_image.mp (heq ▸ hx_mem)
  exact ⟨r, hr⟩

/-- If `(p, (α + β) - t)` is a first-degree prime ideal of `ℤ[α + β]` over linearly disjoint
extensions `ℚ⟮α⟯` and `ℚ⟮β⟯` and `t` is a simple root of
`((minpoly ℤ α).addResultant (minpoly ℤ β)) mod p`, then `(p, (α + β) - t)` is a combination of
first-degree prime ideals of `ℤ[α]` and `ℤ[β]`. -/
theorem exists_combination_of_rootMultiplicity_eq_one {E : Type*} [Field E] [CharZero E]
    {α β : E} (hα : IsIntegral ℤ α) (hβ : IsIntegral ℤ β) (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯)
    {p : ℕ} (hp : p.Prime) {t : ZMod p}
    (ht : IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p t))
    (hsimple : (((minpoly ℤ α).addResultant (minpoly ℤ β)).map
      (Int.castRingHom (ZMod p))).rootMultiplicity t = 1) :
    ∃ P Q, IsFirstDegreeCombination α β P Q (firstDegreePrimeIdeal (α + β) p t) := by
  let _ : Fact p.Prime := ⟨hp⟩; let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let f_mod : (ZMod p)[X] := (minpoly ℤ α).map φ; let g_mod : (ZMod p)[X] := (minpoly ℤ β).map φ
  let R_mod : (ZMod p)[X] := ((minpoly ℤ α).addResultant (minpoly ℤ β)).map φ
  have hf_mon : f_mod.Monic := (minpoly.monic hα).map φ
  have hg_mon : g_mod.Monic := (minpoly.monic hβ).map φ
  have hR_eq : R_mod = f_mod.addResultant g_mod :=
    Polynomial.map_addResultant (minpoly.monic hα) (minpoly.monic hβ) φ
  have hR_mon : R_mod.Monic := hR_eq ▸ hf_mon.addResultant hg_mon
  have ht0 : R_mod.eval t = 0 := by
    have haev := (isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα.add hβ) hp t).mp ht
    rwa [minpoly_int_add_eq_addResultant_of_linearDisjoint hα hβ hdisj,
      aeval_zmod_eq_eval_map] at haev
  let L := (f_mod * g_mod).SplittingField; let ι := algebraMap (ZMod p) L
  have _ : CharP L p := charP_of_injective_algebraMap ι.injective p
  obtain ⟨hf_splits, hg_splits, γ₁, hγ₁, γ₂, hγ₂, hsum⟩ :=
    exists_roots_sum_eq_of_eval_addResultant_eq_zero hf_mon hg_mon (hR_eq ▸ ht0)
  have hfrob_comp : (frobenius L p).comp ι = ι := by
    ext c; simp [frobenius_def, ← map_pow, ZMod.pow_card]
  have heval_pow : ∀ (q : (ZMod p)[X]) (x : L),
      (q.map ι).eval (x ^ p) = ((q.map ι).eval x) ^ p := fun q x ↦ by
    simpa only [eval_map, hfrob_comp, frobenius_def] using (hom_eval₂ q ι (frobenius L p) x).symm
  have hγ₁_pow : γ₁ ^ p ∈ (f_mod.map ι).roots := by
    rw [mem_roots (hf_mon.map ι).ne_zero, IsRoot.def] at hγ₁ ⊢
    rw [heval_pow, hγ₁, zero_pow hp.ne_zero]
  have hγ₂_pow : γ₂ ^ p ∈ (g_mod.map ι).roots := by
    rw [mem_roots (hg_mon.map ι).ne_zero, IsRoot.def] at hγ₂ ⊢
    rw [heval_pow, hγ₂, zero_pow hp.ne_zero]
  have hsum_pow : γ₁ ^ p + γ₂ ^ p = ι t := by
    rw [← frobenius_def, ← frobenius_def, ← map_add, hsum, ← RingHom.comp_apply, hfrob_comp]
  have hγ₁_eq : γ₁ ^ p = γ₁ := by
    by_contra hne
    obtain ⟨s₁, hs₁⟩ := Multiset.exists_cons_of_mem hγ₁
    obtain ⟨s₂, hs₂⟩ := Multiset.exists_cons_of_mem
      ((Multiset.mem_cons.mp (hs₁ ▸ hγ₁_pow)).resolve_left hne)
    have hdvd : ∀ {a b : L}, b ∈ (g_mod.map ι).roots → a + b = ι t →
        X - C (ι t) ∣ ((g_mod.map ι).roots.map fun c ↦ X - C (a + c)).prod := fun hb hab ↦ by
      obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hb
      rw [hu, Multiset.map_cons, Multiset.prod_cons, hab]; exact dvd_mul_right _ _
    have hfac : R_mod.map ι = ((f_mod.map ι).roots.map fun a ↦
        ((g_mod.map ι).roots.map fun c ↦ X - C (a + c)).prod).prod := by
      rw [hR_eq, Polynomial.map_addResultant hf_mon hg_mon ι,
        Polynomial.addResultant_eq_prod_roots (hf_mon.map ι) (hg_mon.map ι) hf_splits hg_splits]
    have hsq_dvd_L : (X - C (ι t)) ^ 2 ∣ R_mod.map ι := by
      rw [hfac, hs₁, hs₂, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.prod_cons, ← mul_assoc, sq]
      exact (mul_dvd_mul (hdvd hγ₂ hsum) (hdvd hγ₂_pow hsum_pow)).trans (dvd_mul_right _ _)
    have hmap_sq : ((X - C t) ^ 2).map ι = (X - C (ι t)) ^ 2 := by simp
    exact (Polynomial.rootMultiplicity_le_iff hR_mon.ne_zero t 1).mp hsimple.le
      ((Polynomial.map_dvd_map' ι).mp (hmap_sq ▸ hsq_dvd_L))
  obtain ⟨r, hr_eq⟩ := mem_range_algebraMap_zmod_of_pow_eq hp hγ₁_eq
  have hs_eq : ι (t - r) = γ₂ := by rw [map_sub, ← hsum, ← hr_eq, add_sub_cancel_left]
  rw [exists_isFirstDegreeCombination_firstDegreePrimeIdeal_iff hα hβ hdisj hp t]
  exact ⟨r, t - r, (isFirstDegreePrime_firstDegreePrimeIdeal_iff hα hp r).mpr
    (aeval_zmod_eq_zero_of_mem_roots (minpoly.monic hα) hr_eq hγ₁),
    (isFirstDegreePrime_firstDegreePrimeIdeal_iff hβ hp (t - r)).mpr
      (aeval_zmod_eq_zero_of_mem_roots (minpoly.monic hβ) hs_eq hγ₂), add_sub_cancel r t⟩

/-! ### Normal Coprime-Degree Converse -/

private lemma finrank_dvd_of_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    {I L : IntermediateField F E} (hIL : I ≤ L) : Module.finrank F I ∣ Module.finrank F L := by
  rw [← relfinrank_bot_left I, ← relfinrank_bot_left L, ← relfinrank_mul_relfinrank bot_le hIL]
  exact dvd_mul_right _ _

private lemma eq_bot_of_finrank_eq_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    {I L : IntermediateField F E} [FiniteDimensional F L] (hIL : I ≤ L)
    (hfin : Module.finrank F I = 1) : I = ⊥ := by
  have _ : FiniteDimensional F I :=
    Submodule.finiteDimensional_of_le (show I.toSubmodule ≤ L.toSubmodule from hIL)
  have hbot : Module.finrank F ↥(⊥ : IntermediateField F E) = 1 :=
    (relfinrank_bot_left (⊥ : IntermediateField F E)).symm.trans (relfinrank_self _)
  exact (eq_of_le_of_finrank_eq (bot_le : (⊥ : IntermediateField F E) ≤ I)
    (hbot.trans hfin.symm)).symm

private lemma isSplittingField_adjoin_of_splits {E : Type*} [Field E] [CharZero E] {f : ℤ[X]}
    (hf : f.Monic) {θ : E} (hθ : aeval θ f = 0)
    (hsplits : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ⟮θ⟯)).Splits) :
    IsSplittingField ℚ ℚ⟮θ⟯ (f.map (Int.castRingHom ℚ)) := by
  have hθ_rat : IsIntegral ℚ θ := (isIntegral_of_monic_aeval_eq_zero hf hθ).tower_top
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ); let gen : ℚ⟮θ⟯ := AdjoinSimple.gen ℚ θ
  let ι : ℚ⟮θ⟯ →ₐ[ℚ] E := ℚ⟮θ⟯.val
  have hgen_aeval : aeval gen fQ = 0 := by
    apply ι.injective; rw [map_zero]; change ι (aeval gen fQ) = 0
    rw [← aeval_algHom_apply ι gen fQ]
    have hhom : (algebraMap ℚ E).comp (Int.castRingHom ℚ) = algebraMap ℤ E :=
      Subsingleton.elim _ _
    change aeval θ (f.map (Int.castRingHom ℚ)) = 0; rwa [aeval_def, eval₂_map, hhom, ← aeval_def]
  have hgen_root := (mem_rootSet_of_ne (hf.map (Int.castRingHom ℚ)).ne_zero).mpr hgen_aeval
  refine ⟨hsplits, eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨P, rfl⟩ := (adjoin.powerBasis hθ_rat).exists_eq_aeval' x
  rw [adjoin.powerBasis_gen hθ_rat]
  exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hgen_root)
    (aeval_mem_adjoin_singleton ℚ gen)

private lemma finrank_adjoin_of_monic_irreducible {E : Type*} [Field E] [CharZero E] {f : ℤ[X]}
    (hf : f.Monic) (hf_irr : Irreducible f) {θ : E} (hθ : aeval θ f = 0) :
    Module.finrank ℚ ℚ⟮θ⟯ = f.natDegree := by
  have hθ_int := isIntegral_of_monic_aeval_eq_zero hf hθ
  rw [adjoin.finrank hθ_int.tower_top, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ_int,
    ← minpoly_int_eq_of_monic_irreducible hf hf_irr hθ, hf.natDegree_map (algebraMap ℤ ℚ)]

private lemma finrank_adjoin_and_splittingField_of_normal {E : Type*} [Field E] [CharZero E]
    {f : ℤ[X]} (hf : f.Monic) (hf_irr : Irreducible f) {θ : E} (hθ : aeval θ f = 0)
    (hnorm : Normal ℚ ℚ⟮θ⟯) :
    Module.finrank ℚ ℚ⟮θ⟯ = f.natDegree ∧
      Module.finrank ℚ (f.map (Int.castRingHom ℚ)).SplittingField = f.natDegree := by
  have hθ_int := isIntegral_of_monic_aeval_eq_zero hf hθ
  have hfin_adj := finrank_adjoin_of_monic_irreducible hf hf_irr hθ
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ); let gen : ℚ⟮θ⟯ := AdjoinSimple.gen ℚ θ
  have hfQ_min : minpoly ℚ gen = fQ := by
    rw [← minpoly.algebraMap_eq ℚ⟮θ⟯.val.injective gen]; change minpoly ℚ θ = fQ
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ_int,
      ← minpoly_int_eq_of_monic_irreducible hf hf_irr hθ]
    simp [fQ, Subsingleton.elim (algebraMap ℤ ℚ) (Int.castRingHom ℚ)]
  have hsplits : (fQ.map (algebraMap ℚ ℚ⟮θ⟯)).Splits := hfQ_min ▸ Normal.splits hnorm gen
  let _ : IsSplittingField ℚ ℚ⟮θ⟯ fQ := isSplittingField_adjoin_of_splits hf hθ hsplits
  exact ⟨hfin_adj,
    (IsSplittingField.algEquiv ℚ⟮θ⟯ fQ).toLinearEquiv.finrank_eq.symm.trans hfin_adj⟩

private lemma linearDisjoint_of_coprime_finrank_of_normal {E : Type*} [Field E] [CharZero E]
    {L₁ L₂ : IntermediateField ℚ E} [FiniteDimensional ℚ L₁] [FiniteDimensional ℚ L₂]
    (hcop : Nat.Coprime (Module.finrank ℚ L₁) (Module.finrank ℚ L₂))
    (hnorm : Normal ℚ L₁ ∨ Normal ℚ L₂) : L₁.LinearDisjoint L₂ :=
  (linearDisjoint_iff_inf_eq_bot_of_normal hnorm).mpr
    (eq_bot_of_finrank_eq_one (inf_le_left : L₁ ⊓ L₂ ≤ L₁)
      (Nat.eq_one_of_dvd_coprimes hcop (finrank_dvd_of_le inf_le_left)
        (finrank_dvd_of_le inf_le_right)))

/-- If `f, g : ℤ[X]` are monic irreducible polynomials of coprime degrees whose roots `α, β : E`
generate normal extensions `ℚ⟮α⟯ / ℚ` and `ℚ⟮β⟯ / ℚ`, then for every prime `p` and `t : ZMod p`,
every first-degree prime ideal `(p, (α + β) - t)` of `ℤ[α + β]` is a combination of first-degree
prime ideals of `ℤ[α]` and `ℤ[β]`. -/
theorem exists_combination_of_normal_of_coprime {E : Type*} [Field E] [CharZero E]
    {f g : ℤ[X]} (hf : f.Monic) (hf_irr : Irreducible f) (hg : g.Monic) (hg_irr : Irreducible g)
    {α β : E} (hα : aeval α f = 0) (hβ : aeval β g = 0)
    (hcop : Nat.Coprime f.natDegree g.natDegree) (hnormα : Normal ℚ ℚ⟮α⟯) (hnormβ : Normal ℚ ℚ⟮β⟯)
    {p : ℕ} (hp : p.Prime) {t : ZMod p}
    (ht : IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p t)) :
    ∃ P Q, IsFirstDegreeCombination α β P Q (firstDegreePrimeIdeal (α + β) p t) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hα_int := isIntegral_of_monic_aeval_eq_zero hf hα
  have hβ_int := isIntegral_of_monic_aeval_eq_zero hg hβ
  have hf_min := minpoly_int_eq_of_monic_irreducible hf hf_irr hα
  have hg_min := minpoly_int_eq_of_monic_irreducible hg hg_irr hβ
  have _ : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hα_int.tower_top
  have _ : FiniteDimensional ℚ ℚ⟮β⟯ := adjoin.finiteDimensional hβ_int.tower_top
  obtain ⟨hfinα, hsplitα⟩ := finrank_adjoin_and_splittingField_of_normal hf hf_irr hα hnormα
  obtain ⟨hfinβ, hsplitβ⟩ := finrank_adjoin_and_splittingField_of_normal hg hg_irr hβ hnormβ
  have hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ :=
    linearDisjoint_of_coprime_finrank_of_normal (by rwa [hfinα, hfinβ]) (Or.inl hnormα)
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let f_mod : (ZMod p)[X] := f.map φ; let g_mod : (ZMod p)[X] := g.map φ
  have ht_eval : (f_mod.addResultant g_mod).eval t = 0 := by
    have haev := (isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα_int.add hβ_int) hp t).mp ht
    rwa [minpoly_int_add_eq_addResultant_of_linearDisjoint hα_int hβ_int hdisj, ← hf_min,
      ← hg_min, aeval_zmod_eq_eval_map, Polynomial.map_addResultant hf hg φ] at haev
  let L := (f_mod * g_mod).SplittingField; let ι := algebraMap (ZMod p) L
  obtain ⟨-, -, ν, hν, μ, hμ, hsum⟩ :=
    exists_roots_sum_eq_of_eval_addResultant_eq_zero (hf.map φ) (hg.map φ) ht_eval
  have hν_int : IsIntegral (ZMod p) ν := Algebra.IsIntegral.isIntegral ν
  have hμ_int : IsIntegral (ZMod p) μ := Algebra.IsIntegral.isIntegral μ
  have hdeg_f_dvd : (minpoly (ZMod p) ν).natDegree ∣ f.natDegree := hsplitα ▸
    natDegree_dvd_finrank_splittingField_of_monic hf hp (minpoly.irreducible hν_int)
      (minpoly.dvd _ ν ((eval_map_algebraMap f_mod ν).symm.trans
        ((mem_roots ((hf.map φ).map ι).ne_zero).mp hν)))
  have hdeg_g_dvd : (minpoly (ZMod p) μ).natDegree ∣ g.natDegree := hsplitβ ▸
    natDegree_dvd_finrank_splittingField_of_monic hg hp (minpoly.irreducible hμ_int)
      (minpoly.dvd _ μ ((eval_map_algebraMap g_mod μ).symm.trans
        ((mem_roots ((hg.map φ).map ι).ne_zero).mp hμ)))
  have hcop_h := (hcop.coprime_dvd_left hdeg_f_dvd).coprime_dvd_right hdeg_g_dvd
  have hadj_eq : (ZMod p)⟮ν⟯ = (ZMod p)⟮μ⟯ :=
    le_antisymm
      (adjoin_simple_le_iff.mpr (eq_sub_of_add_eq hsum ▸
        sub_mem (IntermediateField.algebraMap_mem _ t) (mem_adjoin_simple_self _ μ)))
      (adjoin_simple_le_iff.mpr (eq_sub_of_add_eq' hsum ▸
        sub_mem (IntermediateField.algebraMap_mem _ t) (mem_adjoin_simple_self _ ν)))
  have hdeg_eq : (minpoly (ZMod p) ν).natDegree = (minpoly (ZMod p) μ).natDegree := by
    rw [← adjoin.finrank hν_int, ← adjoin.finrank hμ_int, hadj_eq]
  have hdeg_one : Module.finrank (ZMod p) (ZMod p)⟮ν⟯ = 1 :=
    (adjoin.finrank hν_int).trans
      (Nat.eq_one_of_dvd_coprimes (hdeg_eq ▸ hcop_h) (dvd_refl _) (dvd_refl _))
  have _ : FiniteDimensional (ZMod p) (ZMod p)⟮ν⟯ := adjoin.finiteDimensional hν_int
  have hbot_ν : (ZMod p)⟮ν⟯ = ⊥ := eq_bot_of_finrank_eq_one le_rfl hdeg_one
  obtain ⟨r, hr_eq⟩ := IntermediateField.mem_bot.mp (hbot_ν ▸ mem_adjoin_simple_self (ZMod p) ν)
  have hs_eq : ι (t - r) = μ := by rw [map_sub, ← hsum, ← hr_eq, add_sub_cancel_left]
  rw [exists_isFirstDegreeCombination_firstDegreePrimeIdeal_iff hα_int hβ_int hdisj hp t]
  exact ⟨r, t - r, (isFirstDegreePrime_firstDegreePrimeIdeal_iff hα_int hp r).mpr
    (hf_min ▸ aeval_zmod_eq_zero_of_mem_roots hf hr_eq hν),
    (isFirstDegreePrime_firstDegreePrimeIdeal_iff hβ_int hp (t - r)).mpr
      (hg_min ▸ aeval_zmod_eq_zero_of_mem_roots hg hs_eq hμ), add_sub_cancel r t⟩

/-- Ideal-level form of the normal coprime-degree converse: under the hypotheses of
`exists_combination_of_normal_of_coprime`, every first-degree prime ideal `R` of `ℤ[α + β]` arises
as a combination of first-degree prime ideals of `ℤ[α]` and `ℤ[β]`. -/
theorem exists_combination_of_isFirstDegreePrime_of_normal_of_coprime {E : Type*} [Field E]
    [CharZero E] {f g : ℤ[X]} (hf : f.Monic) (hf_irr : Irreducible f) (hg : g.Monic)
    (hg_irr : Irreducible g) {α β : E} (hα : aeval α f = 0) (hβ : aeval β g = 0)
    (hcop : Nat.Coprime f.natDegree g.natDegree) (hnormα : Normal ℚ ℚ⟮α⟯) (hnormβ : Normal ℚ ℚ⟮β⟯)
    {R : Ideal ↥(Algebra.adjoin ℤ ({α + β} : Set E))} (hR : IsFirstDegreePrime R) :
    ∃ P Q, IsFirstDegreeCombination α β P Q R := by
  have hsum_int :=
    (isIntegral_of_monic_aeval_eq_zero hf hα).add (isIntegral_of_monic_aeval_eq_zero hg hβ)
  let p := R.cardQuot; have hp : p.Prime := hR.prime_cardQuot
  let e := firstDegreePrimeEquiv (minpoly.monic hsum_int) (minpoly.irreducible hsum_int)
    (minpoly.aeval ℤ (α + β)) hp
  have hR_eq : firstDegreePrimeIdeal (α + β) p (e.symm ⟨R, hR.isPrime, rfl⟩).1 = R :=
    firstDegreePrimeIdeal_firstDegreePrimeEquiv_symm (minpoly.monic hsum_int)
      (minpoly.irreducible hsum_int) (minpoly.aeval ℤ (α + β)) hp ⟨R, hR.isPrime, rfl⟩
  rw [← hR_eq] at hR ⊢
  exact exists_combination_of_normal_of_coprime hf hf_irr hg hg_irr hα hβ hcop hnormα hnormβ hp hR

/-! ### Sharpness Counterexamples for Normality and Degree Coprimality -/

private lemma X_pow_sub_prime_props {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    (X ^ n - C (p : ℤ) : ℤ[X]).Monic ∧ Irreducible (X ^ n - C (p : ℤ) : ℤ[X]) ∧
      (X ^ n - C (p : ℤ) : ℤ[X]).natDegree = n := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_not_sq : (p : ℤ) ∉ P ^ 2 := fun hdvd_mem ↦ by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hdvd_mem
    have hle := Int.le_of_dvd (Int.natCast_pos.mpr hp.pos) hdvd_mem
    have hp2 : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    nlinarith
  have heis := TauCeti.isEisensteinAt_X_pow_sub_C (Ideal.mem_span_singleton_self (p : ℤ))
    hp_not_sq hn
  have hprime : P.IsPrime := (Ideal.span_singleton_prime (Int.ofNat_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)
  have hdeg := natDegree_X_pow_sub_C (n := n) (a := (p : ℤ))
  have hmon := monic_X_pow_sub_C (p : ℤ) hn.ne'
  exact ⟨hmon, heis.irreducible hprime hmon.isPrimitive (hdeg.symm ▸ hn), hdeg⟩

private lemma normal_of_monic_aeval_splits {E : Type*} [Field E] [CharZero E] {f : ℤ[X]}
    (hf : f.Monic) {θ : E} (hθ : aeval θ f = 0)
    (hsplits : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ⟮θ⟯)).Splits) : Normal ℚ ℚ⟮θ⟯ := by
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  let _ : IsSplittingField ℚ ℚ⟮θ⟯ fQ := isSplittingField_adjoin_of_splits hf hθ hsplits
  exact Normal.of_isSplittingField fQ

private lemma X_sq_sub_three_sqrt_props :
    let f : ℤ[X] := X ^ 2 - 3; let α : ℂ := (Real.sqrt 3 : ℂ)
    f.Monic ∧ Irreducible f ∧ f.natDegree = 2 ∧ α ^ 2 - 3 = 0 ∧ aeval α f = 0 ∧
      Normal ℚ ℚ⟮α⟯ ∧ Module.finrank ℚ ℚ⟮α⟯ = 2 := by
  let f : ℤ[X] := X ^ 2 - 3; let α : ℂ := (Real.sqrt 3 : ℂ)
  obtain ⟨hf, hf_irr, hf_deg⟩ : f.Monic ∧ Irreducible f ∧ f.natDegree = 2 := by
    simpa [f] using X_pow_sub_prime_props (n := 2) (p := 3) (by decide) Nat.prime_three
  have hα_sq : α ^ 2 - 3 = 0 := by dsimp [α]; norm_cast; rw [Real.sq_sqrt (by norm_num), sub_self]
  have hα : aeval α f = 0 := by simpa [f, map_ofNat] using hα_sq
  have hnormα : Normal ℚ ℚ⟮α⟯ := by
    let gen : ℚ⟮α⟯ := AdjoinSimple.gen ℚ α
    have hgen_sq : gen ^ 2 - 3 = 0 := ℚ⟮α⟯.val.injective
      (by rw [map_sub, map_pow, map_ofNat, map_zero]; exact hα_sq)
    have hC : C gen ^ 2 - 3 = (0 : ℚ⟮α⟯[X]) := by
      rw [← C_pow, ← C_ofNat 3, ← map_sub, hgen_sq, C_0]
    have hfac : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ⟮α⟯) =
        (X - C gen) * (X - C (-gen)) := by
      simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat, map_neg, sub_neg_eq_add]; linear_combination hC
    exact normal_of_monic_aeval_splits hf hα
      (hfac ▸ (Splits.X_sub_C gen).mul (Splits.X_sub_C (-gen)))
  exact ⟨hf, hf_irr, hf_deg, hα_sq, hα, hnormα,
    (finrank_adjoin_of_monic_irreducible hf hf_irr hα).trans hf_deg⟩

private lemma isFirstDegreePrime_iff_aeval_of_monic_irr {E : Type*} [Field E] [CharZero E]
    {q : ℤ[X]} (hq : q.Monic) (hq_irr : Irreducible q) {θ : E} (hθ : aeval θ q = 0) {p : ℕ}
    (hp : p.Prime) (r : ZMod p) :
    IsFirstDegreePrime (firstDegreePrimeIdeal θ p r) ↔ aeval r q = 0 := by
  rw [isFirstDegreePrime_firstDegreePrimeIdeal_iff (isIntegral_of_monic_aeval_eq_zero hq hθ) hp r,
    ← minpoly_int_eq_of_monic_irreducible hq hq_irr hθ]

private lemma addResultant_and_minpoly_eq_of_aeval_add {E : Type*} [Field E] [CharZero E]
    {f g H : ℤ[X]} (hf : f.Monic) (hf_irr : Irreducible f) (hg : g.Monic) (hg_irr : Irreducible g)
    {α β : E} (hα : aeval α f = 0) (hβ : aeval β g = 0) (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯)
    (hH_mon : H.Monic) (hH_deg : H.natDegree = f.natDegree * g.natDegree)
    (haev : aeval (α + β) H = 0) : f.addResultant g = H ∧ minpoly ℤ (α + β) = H := by
  have hα_int := isIntegral_of_monic_aeval_eq_zero hf hα
  have hβ_int := isIntegral_of_monic_aeval_eq_zero hg hβ
  have hmin_add : minpoly ℤ (α + β) = f.addResultant g := by
    rw [minpoly_int_add_eq_addResultant_of_linearDisjoint hα_int hβ_int hdisj,
      ← minpoly_int_eq_of_monic_irreducible hf hf_irr hα,
      ← minpoly_int_eq_of_monic_irreducible hg hg_irr hβ]
  have hres : f.addResultant g = H := (eq_of_monic_of_dvd_of_natDegree_le (hf.addResultant hg)
    hH_mon (hmin_add ▸ minpoly.isIntegrallyClosed_dvd (hα_int.add hβ_int) haev)
    (hH_deg.trans (hf.natDegree_addResultant hg).symm).le).symm
  exact ⟨hres, hmin_add.trans hres⟩

/-- Sharpness counterexample when only one extension is normal: for `f = X ^ 2 - 3` and
`g = X ^ 3 - 2` in `ℤ[X]`, `f` and `g` are monic irreducible of coprime degrees `2` and `3`, and
for roots `α, β : ℂ` of `f` and `g`, `ℚ⟮α⟯ / ℚ` is normal whereas `ℚ⟮β⟯ / ℚ` is not normal,
`ℚ⟮α⟯` and `ℚ⟮β⟯` are linearly disjoint with
`f.addResultant g = X ^ 6 - 9 * X ^ 4 - 4 * X ^ 3 + 27 * X ^ 2 - 36 * X - 23`, `ℤ[α]` has no
first-degree prime ideals of norm `17`, `(17, β - 8)` is a first-degree prime ideal of `ℤ[β]`,
and `(17, (α + β) - 13)` is a first-degree prime ideal of `ℤ[α + β]` that is not a combination of
first-degree prime ideals of `ℤ[α]` and `ℤ[β]`. -/
theorem example_only_one_normal :
    let f : ℤ[X] := X ^ 2 - 3; let g : ℤ[X] := X ^ 3 - 2
    f.Monic ∧ Irreducible f ∧ g.Monic ∧ Irreducible g ∧ Nat.Coprime f.natDegree g.natDegree ∧
      f.addResultant g = X ^ 6 - 9 * X ^ 4 - 4 * X ^ 3 + 27 * X ^ 2 - 36 * X - 23 ∧
      ∃ α β : ℂ, aeval α f = 0 ∧ aeval β g = 0 ∧ Normal ℚ ℚ⟮α⟯ ∧ ¬ Normal ℚ ℚ⟮β⟯ ∧
        ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ ∧
        (∀ r : ZMod 17, ¬ IsFirstDegreePrime (firstDegreePrimeIdeal α 17 r)) ∧
        IsFirstDegreePrime (firstDegreePrimeIdeal β 17 8) ∧
        IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) 17 13) ∧
        ¬ ∃ P Q, IsFirstDegreeCombination α β P Q (firstDegreePrimeIdeal (α + β) 17 13) := by
  let f : ℤ[X] := X ^ 2 - 3; let g : ℤ[X] := X ^ 3 - 2
  let H : ℤ[X] := X ^ 6 - 9 * X ^ 4 - 4 * X ^ 3 + 27 * X ^ 2 - 36 * X - 23
  let α : ℂ := (Real.sqrt 3 : ℂ)
  obtain ⟨hf, hf_irr, hf_deg, hα_sq, hα, hnormα, hfinα⟩ := X_sq_sub_three_sqrt_props
  obtain ⟨hg, hg_irr, hg_deg⟩ : g.Monic ∧ Irreducible g ∧ g.natDegree = 3 := by
    simpa [g] using X_pow_sub_prime_props (n := 3) (p := 2) (by decide) Nat.prime_two
  have hcop : Nat.Coprime f.natDegree g.natDegree := by rw [hf_deg, hg_deg]; decide
  have hgC_deg : (g.map (algebraMap ℤ ℂ)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
      degree_eq_natDegree hg.ne_zero, hg_deg]; decide
  obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root (g.map (algebraMap ℤ ℂ)) hgC_deg
  have hβ : aeval β g = 0 := by rwa [aeval_def, ← eval_map]
  have hβ_cu : β ^ 3 - 2 = 0 := by simpa [g, map_ofNat] using hβ
  have hα_int := isIntegral_of_monic_aeval_eq_zero hf hα
  have hβ_int := isIntegral_of_monic_aeval_eq_zero hg hβ
  have _ : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hα_int.tower_top
  have _ : FiniteDimensional ℚ ℚ⟮β⟯ := adjoin.finiteDimensional hβ_int.tower_top
  have hfinβ : Module.finrank ℚ ℚ⟮β⟯ = 3 :=
    (finrank_adjoin_of_monic_irreducible hg hg_irr hβ).trans hg_deg
  have hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ :=
    linearDisjoint_of_coprime_finrank_of_normal (by rw [hfinα, hfinβ]; decide) (Or.inl hnormα)
  have haeval_H : aeval (α + β) H = 0 := by
    have h1 : (α + β) ^ 3 + 9 * (α + β) - 2 = (3 * (α + β) ^ 2 + 3) * α := by
      linear_combination (-2 * α - 3 * β) * hα_sq + hβ_cu
    have h1_sq : ((α + β) ^ 3 + 9 * (α + β) - 2) ^ 2 = (3 * (α + β) ^ 2 + 3) ^ 2 * α ^ 2 := by
      rw [h1]; ring
    have h0 : (α + β) ^ 6 - 9 * (α + β) ^ 4 - 4 * (α + β) ^ 3 +
        27 * (α + β) ^ 2 - 36 * (α + β) - 23 = 0 := by
      linear_combination h1_sq + (3 * (α + β) ^ 2 + 3) ^ 2 * hα_sq
    simpa [H, map_ofNat] using h0
  obtain ⟨hres, hmin_add⟩ := addResultant_and_minpoly_eq_of_aeval_add hf hf_irr hg hg_irr hα hβ
    hdisj (by dsimp [H]; monicity!) (by rw [hf_deg, hg_deg]; dsimp [H]; compute_degree!) haeval_H
  have hp17 : Nat.Prime 17 := by decide
  have hnoα : ∀ r : ZMod 17, ¬ IsFirstDegreePrime (firstDegreePrimeIdeal α 17 r) := fun r ↦ by
    rw [isFirstDegreePrime_iff_aeval_of_monic_irr hf hf_irr hα hp17 r]
    simpa [f, map_ofNat] using (by decide : ∀ x : ZMod 17, x ^ 2 - 3 ≠ 0) r
  have hβ8 : IsFirstDegreePrime (firstDegreePrimeIdeal β 17 8) := by
    rw [isFirstDegreePrime_iff_aeval_of_monic_irr hg hg_irr hβ hp17 8]
    simpa [g, map_ofNat] using (by decide : (8 : ZMod 17) ^ 3 - 2 = 0)
  have hαβ13 : IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) 17 13) := by
    rw [isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα_int.add hβ_int) hp17 13, hmin_add]
    simpa [H, map_ofNat] using (by decide : (13 : ZMod 17) ^ 6 - 9 * (13 : ZMod 17) ^ 4 -
      4 * (13 : ZMod 17) ^ 3 + 27 * (13 : ZMod 17) ^ 2 - 36 * (13 : ZMod 17) - 23 = 0)
  have hno_comb :
      ¬ ∃ P Q, IsFirstDegreeCombination α β P Q (firstDegreePrimeIdeal (α + β) 17 13) := by
    rw [exists_isFirstDegreeCombination_firstDegreePrimeIdeal_iff hα_int hβ_int hdisj hp17 13]
    exact fun ⟨r, _, hr, _, _⟩ ↦ hnoα r hr
  have hnot_normβ : ¬ Normal ℚ ℚ⟮β⟯ := fun hnormβ ↦ hno_comb
    (exists_combination_of_normal_of_coprime hf hf_irr hg hg_irr hα hβ hcop hnormα hnormβ
      hp17 hαβ13)
  exact ⟨hf, hf_irr, hg, hg_irr, hcop, hres, α, β, hα, hβ, hnormα, hnot_normβ, hdisj,
    hnoα, hβ8, hαβ13, hno_comb⟩

/-- Sharpness counterexample when both extensions are normal of non-coprime degrees: for
`f = X ^ 2 - 3` and `g = X ^ 4 + 1` in `ℤ[X]`, `f` and `g` are monic irreducible of non-coprime
degrees `2` and `4`, and for roots `α, β : ℂ` of `f` and `g`, `ℚ⟮α⟯ / ℚ` and `ℚ⟮β⟯ / ℚ` are both
normal and linearly disjoint with
`f.addResultant g = X ^ 8 - 12 * X ^ 6 + 56 * X ^ 4 - 72 * X ^ 2 + 100`, neither `ℤ[α]` nor
`ℤ[β]` has a first-degree prime ideal of norm `5`, yet `(5, α + β)` is a first-degree prime ideal
of `ℤ[α + β]` that is not a combination of first-degree prime ideals of `ℤ[α]` and `ℤ[β]`. -/
theorem example_non_coprime_normal :
    let f : ℤ[X] := X ^ 2 - 3; let g : ℤ[X] := X ^ 4 + 1
    f.Monic ∧ Irreducible f ∧ g.Monic ∧ Irreducible g ∧ ¬ Nat.Coprime f.natDegree g.natDegree ∧
      f.addResultant g = X ^ 8 - 12 * X ^ 6 + 56 * X ^ 4 - 72 * X ^ 2 + 100 ∧
      ∃ α β : ℂ, aeval α f = 0 ∧ aeval β g = 0 ∧ Normal ℚ ℚ⟮α⟯ ∧ Normal ℚ ℚ⟮β⟯ ∧
        ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ ∧
        (∀ r : ZMod 5, ¬ IsFirstDegreePrime (firstDegreePrimeIdeal α 5 r)) ∧
        (∀ s : ZMod 5, ¬ IsFirstDegreePrime (firstDegreePrimeIdeal β 5 s)) ∧
        IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) 5 0) ∧
        ¬ ∃ P Q, IsFirstDegreeCombination α β P Q (firstDegreePrimeIdeal (α + β) 5 0) := by
  let f : ℤ[X] := X ^ 2 - 3; let g : ℤ[X] := X ^ 4 + 1
  let H : ℤ[X] := X ^ 8 - 12 * X ^ 6 + 56 * X ^ 4 - 72 * X ^ 2 + 100
  let α : ℂ := (Real.sqrt 3 : ℂ)
  let β : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I
  obtain ⟨hf, hf_irr, hf_deg, hα_sq, hα, hnormα, hfinα⟩ := X_sq_sub_three_sqrt_props
  have hg : g.Monic := by dsimp [g]; monicity!
  have hg_irr : Irreducible g := by
    have h8 : cyclotomic (2 ^ (2 + 1)) ℤ = g := by
      rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ,
        Finset.sum_range_one]; dsimp [g]; ring
    exact h8 ▸ cyclotomic.irreducible (by norm_num)
  have hg_deg : g.natDegree = 4 := by dsimp [g]; compute_degree!
  have hnot_cop : ¬ Nat.Coprime f.natDegree g.natDegree := by rw [hf_deg, hg_deg]; decide
  have hsqrt2_sq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hβ_sq : β ^ 2 = Complex.I := by
    dsimp [β]; push_cast
    linear_combination (1 / 2 : ℂ) * Complex.I * hsqrt2_sq +
      ((Real.sqrt 2 : ℂ) ^ 2 / 4) * Complex.I_sq
  have hβ_pow4 : β ^ 4 + 1 = 0 := by
    calc β ^ 4 + 1 = (β ^ 2) ^ 2 + 1 := by ring
      _ = 0 := by rw [hβ_sq, Complex.I_sq]; ring
  have hβ : aeval β g = 0 := by simpa [g] using hβ_pow4
  have hα_int := isIntegral_of_monic_aeval_eq_zero hf hα
  have hβ_int := isIntegral_of_monic_aeval_eq_zero hg hβ
  have hnormβ : Normal ℚ ℚ⟮β⟯ := by
    let gen : ℚ⟮β⟯ := AdjoinSimple.gen ℚ β
    have hgen_pow4 : gen ^ 4 + 1 = 0 := ℚ⟮β⟯.val.injective (by simpa [gen] using hβ_pow4)
    have hC : C gen ^ 4 + 1 = (0 : ℚ⟮β⟯[X]) := by
      rw [← C_pow, ← C_1, ← map_add, hgen_pow4, C_0]
    have hfac : ((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ⟮β⟯)) =
        (X - C gen) * (X - C (-gen)) * (X - C (gen ^ 3)) * (X - C (-(gen ^ 3))) := by
      simp only [g, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        map_neg, sub_neg_eq_add, C_pow]
      linear_combination (X ^ 2 * C gen ^ 2 + 1 - C gen ^ 4) * hC
    exact normal_of_monic_aeval_splits hg hβ (hfac ▸
      (((Splits.X_sub_C gen).mul (Splits.X_sub_C (-gen))).mul
        (Splits.X_sub_C (gen ^ 3))).mul (Splits.X_sub_C (-(gen ^ 3))))
  have _ : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hα_int.tower_top
  have _ : FiniteDimensional ℚ ℚ⟮β⟯ := adjoin.finiteDimensional hβ_int.tower_top
  have hfinβ : Module.finrank ℚ ℚ⟮β⟯ = 4 :=
    (finrank_adjoin_of_monic_irreducible hg hg_irr hβ).trans hg_deg
  have hα_not_mem : α ∉ ℚ⟮β⟯ := fun hmem ↦ by
    have hsqrt2_eq : (Real.sqrt 2 : ℂ) = (1 - β ^ 2) * β := by
      rw [hβ_sq]; dsimp [β]; push_cast; linear_combination ((Real.sqrt 2 : ℂ) / 2) * Complex.I_sq
    let γR : ℝ := Real.sqrt 2 + Real.sqrt 3; let ιR : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
    have hγ_mem : ιR γR ∈ ℚ⟮β⟯ := by
      change ((Real.sqrt 2 + Real.sqrt 3 : ℝ) : ℂ) ∈ ℚ⟮β⟯; rw [Complex.ofReal_add, hsqrt2_eq]
      exact add_mem (mul_mem (sub_mem (one_mem _) (pow_mem (mem_adjoin_simple_self ℚ β) 2))
        (mem_adjoin_simple_self ℚ β)) hmem
    have hmin_γR := Polynomial.binary_resultant_sqrt_two_sqrt_three_witness.2.2.1
    have hγR_int : IsIntegral ℚ γR :=
      ⟨X ^ 4 - 10 * X ^ 2 + 1, by monicity!, hmin_γR ▸ minpoly.aeval ℚ γR⟩
    have hfin_γ : Module.finrank ℚ ℚ⟮ιR γR⟯ = 4 := by
      rw [adjoin.finrank (hγR_int.map ιR)]; change (minpoly ℚ (algebraMap ℝ ℂ γR)).natDegree = 4
      rw [minpoly.algebraMap_eq (algebraMap ℝ ℂ).injective γR, hmin_γR]; compute_degree!
    have h_eq : ℚ⟮ιR γR⟯ = ℚ⟮β⟯ :=
      eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr hγ_mem) (hfin_γ.trans hfinβ.symm)
    obtain ⟨r, -, hr⟩ := (adjoin_simple_le_iff.mpr ⟨γR, trivial, rfl⟩ :
      ℚ⟮ιR γR⟯ ≤ IntermediateField.map ιR ⊤)
      (h_eq.symm ▸ hβ_sq ▸ pow_mem (mem_adjoin_simple_self ℚ β) 2)
    have him := congrArg Complex.im hr; simp [ιR] at him
  have hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ := by
    rw [linearDisjoint_iff_inf_eq_bot_of_normal (Or.inl hnormα)]
    rcases (Nat.dvd_prime Nat.prime_two).mp (hfinα ▸ finrank_dvd_of_le inf_le_left) with h1 | h2
    · exact eq_bot_of_finrank_eq_one (inf_le_left : ℚ⟮α⟯ ⊓ ℚ⟮β⟯ ≤ ℚ⟮α⟯) h1
    · exfalso
      have hI_eq : ℚ⟮α⟯ ⊓ ℚ⟮β⟯ = ℚ⟮α⟯ := eq_of_le_of_finrank_eq inf_le_left (h2.trans hfinα.symm)
      exact hα_not_mem ((hI_eq ▸ inf_le_right : ℚ⟮α⟯ ≤ ℚ⟮β⟯) (mem_adjoin_simple_self ℚ α))
  have haeval_H : aeval (α + β) H = 0 := by
    have h1 : (α + β) ^ 2 - 3 - β ^ 2 = 2 * α * β := by linear_combination hα_sq
    have h1_sq : ((α + β) ^ 2 - 3 - β ^ 2) ^ 2 = 4 * α ^ 2 * β ^ 2 := by rw [h1]; ring
    have h2 : (α + β) ^ 4 - 6 * (α + β) ^ 2 + 8 = (2 * (α + β) ^ 2 + 6) * β ^ 2 := by
      linear_combination h1_sq + 4 * β ^ 2 * hα_sq - hβ_pow4
    have h2_sq : ((α + β) ^ 4 - 6 * (α + β) ^ 2 + 8) ^ 2 =
        (2 * (α + β) ^ 2 + 6) ^ 2 * β ^ 4 := by rw [h2]; ring
    have h0 : (α + β) ^ 8 - 12 * (α + β) ^ 6 + 56 * (α + β) ^ 4 - 72 * (α + β) ^ 2 + 100 = 0 := by
      linear_combination h2_sq + (2 * (α + β) ^ 2 + 6) ^ 2 * hβ_pow4
    simpa [H, map_ofNat] using h0
  obtain ⟨hres, hmin_add⟩ := addResultant_and_minpoly_eq_of_aeval_add hf hf_irr hg hg_irr hα hβ
    hdisj (by dsimp [H]; monicity!) (by rw [hf_deg, hg_deg]; dsimp [H]; compute_degree!) haeval_H
  have hp5 : Nat.Prime 5 := by decide
  have hnoα : ∀ r : ZMod 5, ¬ IsFirstDegreePrime (firstDegreePrimeIdeal α 5 r) := fun r ↦ by
    rw [isFirstDegreePrime_iff_aeval_of_monic_irr hf hf_irr hα hp5 r]
    simpa [f, map_ofNat] using (by decide : ∀ x : ZMod 5, x ^ 2 - 3 ≠ 0) r
  have hnoβ : ∀ s : ZMod 5, ¬ IsFirstDegreePrime (firstDegreePrimeIdeal β 5 s) := fun s ↦ by
    rw [isFirstDegreePrime_iff_aeval_of_monic_irr hg hg_irr hβ hp5 s]
    simpa [g] using (by decide : ∀ x : ZMod 5, x ^ 4 + 1 ≠ 0) s
  have hαβ0 : IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) 5 0) := by
    rw [isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα_int.add hβ_int) hp5 0, hmin_add]
    simpa [H, map_ofNat] using (by decide : (0 : ZMod 5) ^ 8 - 12 * (0 : ZMod 5) ^ 6 +
      56 * (0 : ZMod 5) ^ 4 - 72 * (0 : ZMod 5) ^ 2 + 100 = 0)
  have hno_comb :
      ¬ ∃ P Q, IsFirstDegreeCombination α β P Q (firstDegreePrimeIdeal (α + β) 5 0) := by
    rw [exists_isFirstDegreeCombination_firstDegreePrimeIdeal_iff hα_int hβ_int hdisj hp5 0]
    exact fun ⟨r, _, hr, _, _⟩ ↦ hnoα r hr
  exact ⟨hf, hf_irr, hg, hg_irr, hnot_cop, hres, α, β, hα, hβ, hnormα, hnormβ, hdisj,
    hnoα, hnoβ, hαβ0, hno_comb⟩

end Papers.arxiv_2111_04660

end
