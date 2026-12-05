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

public import Papers.arxiv_2111_04660.Divisibility

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FinCases

/-!
# Exceptional Divisibility Witness and Non-Dedekind Order Counterexample

Formalization of the non-Dedekind multiplicative-divisibility counterexample for
Theorem 4.3 and Example 4.4 from Section 4 of Giordano Santilli and Daniele Taufer,
*First-degree prime ideals of composite extensions* (`arXiv:2111.04660v3`,
`main.tex`, lines 649–707), proved under standard Lean axioms.
(For Proposition 4.9 counterexamples, sharp repairs, and the degree-6 Galois witness, see
`DegreeSixGalois.lean`.)

## Main declarations

* `not_forall_combination_dvd_span_linearGen_of_non_dedekind`: counterexample on
  `α = i`, `β = √3`, `e = 2`, `d = 1`, `p = 2` showing that multiplicative ideal divisibility
  `P ∣ I` in `Ideal ℤ[α + β]` can fail even when `I ≤ P` holds.
* `example_exceptional_divisibility`: concrete exceptional divisibility witness on
  `f = X^3 + X^2 + X + 19` and `g = X^4 - 6 X^2 - 7 X + 5` at `p = 11`.

## Source correspondence

* `main.tex` (lines 649–707):
  * Theorem 4.3 (`main.tex:649–674`):
    `not_forall_combination_dvd_span_linearGen_of_non_dedekind` (over a non-maximal monogenic
    order `ℤ[α + β]`, `I ≤ P` need not imply `P ∣ I`).
  * Example 4.4 (`main.tex:676–707`): `example_exceptional_divisibility`.

## Formalization Notes

* `main.tex`, Theorem 4.3 (lines 649–674): over a
  non-maximal monogenic order `ℤ[α + β]`, `I ≤ P` need not imply `P ∣ I` in `Ideal ℤ[α + β]`
  (`not_forall_combination_dvd_span_linearGen_of_non_dedekind`).
-/

public section

namespace Papers.arxiv_2111_04660

open Polynomial
open scoped IntermediateField

/-! ### Private Helpers for Mod-`p` Irreducibility, Linear Disjointness, and Splitting -/

section Helpers

private lemma irreducible_of_monic_of_irreducible_map_zmod {p : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hf : f.Monic) (hmod : Irreducible (f.map (Int.castRingHom (ZMod p)))) : Irreducible f := by
  let _ : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  refine ⟨fun hu ↦ hmod.not_isUnit (hu.map (Polynomial.mapRingHom φ)), fun a b hab ↦ ?_⟩
  have hf0 : f ≠ 0 := hf.ne_zero
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hab, hf.leadingCoeff]
  have hua : IsUnit a.leadingCoeff := isUnit_of_dvd_one ⟨b.leadingCoeff, hlc.symm⟩
  have hub : IsUnit b.leadingCoeff := isUnit_of_dvd_one ⟨a.leadingCoeff, by rw [mul_comm, hlc]⟩
  have hφa : φ a.leadingCoeff ≠ 0 := (hua.map φ).ne_zero
  have hφb : φ b.leadingCoeff ≠ 0 := (hub.map φ).ne_zero
  have hda : (a.map φ).natDegree = a.natDegree :=
    le_antisymm natDegree_map_le (le_natDegree_of_ne_zero (by rwa [coeff_map]))
  have hdb : (b.map φ).natDegree = b.natDegree :=
    le_antisymm natDegree_map_le (le_natDegree_of_ne_zero (by rwa [coeff_map]))
  have hmap : f.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  rcases hmod.isUnit_or_isUnit hmap with ha_u | hb_u
  · left
    have ha0 : a.natDegree = 0 := hda.symm.trans (natDegree_eq_zero_of_isUnit ha_u)
    rw [eq_C_of_natDegree_eq_zero ha0]
    exact isUnit_C.mpr (by rwa [eq_C_of_natDegree_eq_zero ha0, leadingCoeff_C] at hua)
  · right
    have hb0 : b.natDegree = 0 := hdb.symm.trans (natDegree_eq_zero_of_isUnit hb_u)
    rw [eq_C_of_natDegree_eq_zero hb0]
    exact isUnit_C.mpr (by rwa [eq_C_of_natDegree_eq_zero hb0, leadingCoeff_C] at hub)

private lemma irreducible_zmod_of_natDegree_two_or_three {p : ℕ} (hp : p.Prime) {q : (ZMod p)[X]}
    (hdeg2 : 2 ≤ q.natDegree) (hdeg3 : q.natDegree ≤ 3)
    (hroots : ∀ x : ZMod p, q.eval x ≠ 0) : Irreducible q := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three hdeg2 hdeg3,
    Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hdeg2
  exact hroots x ((mem_roots hq0).mp hx)

private lemma irreducible_zmod_two_quartic {q : (ZMod 2)[X]} (hdeg4 : q.natDegree = 4)
    (hroots : ∀ x : ZMod 2, q.eval x ≠ 0)
    (hno2 : ∀ a0 a1 a2 b0 b1 b2 : ZMod 2,
      a0 * b0 ≠ q.coeff 0 ∨ (a0 * b1 + a1 * b0) ≠ q.coeff 1 ∨
        (a0 * b2 + a1 * b1 + a2 * b0) ≠ q.coeff 2 ∨ (a1 * b2 + a2 * b1) ≠ q.coeff 3 ∨
        a2 * b2 ≠ q.coeff 4) :
    Irreducible q := by
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hdeg4
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hq0)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hq0)
  have hsum : a.natDegree + b.natDegree = 4 := by rw [← natDegree_mul ha0 hb0, ← hab, hdeg4]
  by_cases ha_deg0 : a.natDegree = 0
  · left; rw [eq_C_of_natDegree_eq_zero ha_deg0] at ha0 ⊢
    exact isUnit_C.mpr (IsUnit.mk0 _ (C_ne_zero.mp ha0))
  by_cases hb_deg0 : b.natDegree = 0
  · right; rw [eq_C_of_natDegree_eq_zero hb_deg0] at hb0 ⊢
    exact isUnit_C.mpr (IsUnit.mk0 _ (C_ne_zero.mp hb0))
  exfalso
  by_cases ha1 : a.natDegree = 1
  · obtain ⟨u, v, huv⟩ := exists_eq_X_add_C_of_natDegree_le_one ha1.le
    have hu0 : u ≠ 0 := fun h ↦ by rw [huv, h] at ha1; simp at ha1
    have ha_ev : a.eval (-v * u⁻¹) = 0 := by
      rw [huv, eval_add, eval_mul, eval_C, eval_X, eval_C, mul_comm (-v) u⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hu0, one_mul, neg_add_cancel]
    exact hroots (-v * u⁻¹) (by rw [hab, eval_mul, ha_ev, zero_mul])
  by_cases hb1 : b.natDegree = 1
  · obtain ⟨u, v, huv⟩ := exists_eq_X_add_C_of_natDegree_le_one hb1.le
    have hu0 : u ≠ 0 := fun h ↦ by rw [huv, h] at hb1; simp at hb1
    have hb_ev : b.eval (-v * u⁻¹) = 0 := by
      rw [huv, eval_add, eval_mul, eval_C, eval_X, eval_C, mul_comm (-v) u⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hu0, one_mul, neg_add_cancel]
    exact hroots (-v * u⁻¹) (by rw [hab, eval_mul, hb_ev, mul_zero])
  have ha2 : a.natDegree = 2 := by omega
  have hb2 : b.natDegree = 2 := by omega
  have hmul_c : ∀ k : ℕ,
      (a * b).coeff k = ∑ i ∈ Finset.range (k + 1), a.coeff i * b.coeff (k - i) := fun k ↦ by
    rw [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a.coeff i * b.coeff j)]
  have ha_hi : ∀ i ≥ 3, a.coeff i = 0 := fun i hi ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  have hb_hi : ∀ i ≥ 3, b.coeff i = 0 := fun i hi ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  have h0 : a.coeff 0 * b.coeff 0 = q.coeff 0 := by
    rw [hab, hmul_c 0, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
  have h1 : a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 = q.coeff 1 := by
    rw [hab, hmul_c 1]; simp [Finset.sum_range_succ]
  have h2 :
      a.coeff 0 * b.coeff 2 + a.coeff 1 * b.coeff 1 + a.coeff 2 * b.coeff 0 = q.coeff 2 := by
    rw [hab, hmul_c 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h3 : a.coeff 1 * b.coeff 2 + a.coeff 2 * b.coeff 1 = q.coeff 3 := by
    rw [hab, hmul_c 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      ha_hi 3 le_rfl, hb_hi 3 le_rfl]
    ring
  have h4 : a.coeff 2 * b.coeff 2 = q.coeff 4 := by
    rw [hab, hmul_c 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      ha_hi 3 le_rfl, ha_hi 4 (by omega), hb_hi 3 le_rfl, hb_hi 4 (by omega)]
    ring
  rcases hno2 (a.coeff 0) (a.coeff 1) (a.coeff 2) (b.coeff 0) (b.coeff 1) (b.coeff 2) with
    c | c | c | c | c
  · exact c h0
  · exact c h1
  · exact c h2
  · exact c h3
  · exact c h4

private lemma finrank_dvd_of_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    {I L : IntermediateField F E} (hIL : I ≤ L) : Module.finrank F I ∣ Module.finrank F L := by
  rw [← IntermediateField.relfinrank_bot_left I, ← IntermediateField.relfinrank_bot_left L,
    ← IntermediateField.relfinrank_mul_relfinrank bot_le hIL]
  exact dvd_mul_right _ _

private lemma linearDisjoint_of_coprime_finrank {E : Type*} [Field E] [CharZero E]
    {L₁ L₂ : IntermediateField ℚ E} [FiniteDimensional ℚ L₁] [FiniteDimensional ℚ L₂]
    (hcop : Nat.Coprime (Module.finrank ℚ L₁) (Module.finrank ℚ L₂)) :
    L₁.LinearDisjoint L₂ := by
  have _ : FiniteDimensional ℚ ↥(L₁ ⊔ L₂) := IntermediateField.finiteDimensional_sup L₁ L₂
  have hmul_dvd : Module.finrank ℚ L₁ * Module.finrank ℚ L₂ ∣ Module.finrank ℚ ↥(L₁ ⊔ L₂) :=
    hcop.mul_dvd_of_dvd_of_dvd (finrank_dvd_of_le le_sup_left) (finrank_dvd_of_le le_sup_right)
  have hle : Module.finrank ℚ ↥(L₁ ⊔ L₂) ≤ Module.finrank ℚ L₁ * Module.finrank ℚ L₂ :=
    IntermediateField.finrank_sup_le L₁ L₂
  exact (linearDisjoint_iff_finrank_sup L₁ L₂).mpr
    (le_antisymm hle (Nat.le_of_dvd Module.finrank_pos hmul_dvd))

private lemma finrank_adjoin_of_monic_irreducible {E : Type*} [Field E] [CharZero E] {f : ℤ[X]}
    (hf : f.Monic) (hf_irr : Irreducible f) {θ : E} (hθ : aeval θ f = 0) :
    Module.finrank ℚ ℚ⟮θ⟯ = f.natDegree := by
  have hθ_int := isIntegral_of_monic_aeval_eq_zero hf hθ
  rw [IntermediateField.adjoin.finrank hθ_int.tower_top,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ_int,
    ← minpoly_int_eq_of_monic_irreducible hf hf_irr hθ, hf.natDegree_map (algebraMap ℤ ℚ)]

private lemma isSplittingField_adjoin_of_splits {E : Type*} [Field E] [CharZero E] {f : ℤ[X]}
    (hf : f.Monic) {θ : E} (hθ : aeval θ f = 0)
    (hsplits : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ⟮θ⟯)).Splits) :
    IsSplittingField ℚ ℚ⟮θ⟯ (f.map (Int.castRingHom ℚ)) := by
  have hθ_rat : IsIntegral ℚ θ := (isIntegral_of_monic_aeval_eq_zero hf hθ).tower_top
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  let gen : ℚ⟮θ⟯ := IntermediateField.AdjoinSimple.gen ℚ θ
  let ι : ℚ⟮θ⟯ →ₐ[ℚ] E := ℚ⟮θ⟯.val
  have hgen_aeval : aeval gen fQ = 0 := by
    apply ι.injective; rw [map_zero]; change ι (aeval gen fQ) = 0
    rw [← aeval_algHom_apply ι gen fQ]
    have hhom : (algebraMap ℚ E).comp (Int.castRingHom ℚ) = algebraMap ℤ E :=
      Subsingleton.elim _ _
    change aeval θ (f.map (Int.castRingHom ℚ)) = 0; rwa [aeval_def, eval₂_map, hhom, ← aeval_def]
  have hgen_root := (mem_rootSet_of_ne (hf.map (Int.castRingHom ℚ)).ne_zero).mpr hgen_aeval
  refine ⟨hsplits, eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨P, rfl⟩ := (IntermediateField.adjoin.powerBasis hθ_rat).exists_eq_aeval' x
  rw [IntermediateField.adjoin.powerBasis_gen hθ_rat]
  exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hgen_root)
    (aeval_mem_adjoin_singleton ℚ gen)

private lemma normal_of_monic_aeval_splits {E : Type*} [Field E] [CharZero E] {f : ℤ[X]}
    (hf : f.Monic) {θ : E} (hθ : aeval θ f = 0)
    (hsplits : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ⟮θ⟯)).Splits) :
    Normal ℚ ℚ⟮θ⟯ := by
  let _ : IsSplittingField ℚ ℚ⟮θ⟯ (f.map (Int.castRingHom ℚ)) :=
    isSplittingField_adjoin_of_splits hf hθ hsplits
  exact Normal.of_isSplittingField (f.map (Int.castRingHom ℚ))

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

private lemma isFirstDegreePrime_iff_aeval_of_monic_irr {E : Type*} [Field E] [CharZero E]
    {q : ℤ[X]} (hq : q.Monic) (hq_irr : Irreducible q) {θ : E} (hθ : aeval θ q = 0) {p : ℕ}
    (hp : p.Prime) (r : ZMod p) :
    IsFirstDegreePrime (firstDegreePrimeIdeal θ p r) ↔ aeval r q = 0 := by
  rw [isFirstDegreePrime_firstDegreePrimeIdeal_iff (isIntegral_of_monic_aeval_eq_zero hq hθ) hp r,
    ← minpoly_int_eq_of_monic_irreducible hq hq_irr hθ]

private lemma exists_complex_root_of_monic_pos {f : ℤ[X]} (hf : f.Monic)
    (hpos : 0 < f.natDegree) : ∃ α : ℂ, aeval α f = 0 := by
  have hdeg : (f.map (algebraMap ℤ ℂ)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
      degree_eq_natDegree hf.ne_zero]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (f.map (algebraMap ℤ ℂ)) hdeg
  exact ⟨α, by rwa [aeval_def, ← eval_map]⟩

end Helpers

/-! ### Non-Maximal Monogenic Order Divisibility Counterexample -/

section NonMaximalOrderCounterexample

/-- Concrete counterexample over a non-maximal monogenic order `ℤ[α + β]` showing that
ideal containment `I ≤ P` does not imply multiplicative ideal divisibility `P ∣ I`: for
`α = i` (`f = X^2 + 1`), `β = √3` (`g = X^2 - 3`), `e = 2`, `d = 1`, `p = 2`, `r = 1`, `s = 1`,
both subring ideals satisfy `(r, p) ∣ (χ_α) ℤ[α]` and `(s, p) ∣ (χ_β) ℤ[β]`, `(r, s)` is not
exceptional, and `I = (2 + α + β) ℤ[α + β]` is contained in `P = (2, α + β) ⊆ ℤ[α + β]`, yet
`¬ (P ∣ I)` in `Ideal ℤ[α + β]`. -/
theorem not_forall_combination_dvd_span_linearGen_of_non_dedekind :
    ∃ (α β : ℂ) (e d : ℤ) (p : ℕ) (r s : ZMod p),
      IsIntegral ℤ α ∧ IsIntegral ℤ β ∧ ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ ∧
      IsCoprime e d ∧ p.Prime ∧
      IsFirstDegreePrime (firstDegreePrimeIdeal α p r) ∧
      IsFirstDegreePrime (firstDegreePrimeIdeal β p s) ∧
      firstDegreePrimeIdeal α p r ∣ Ideal.span {subringGen α (minpoly ℤ β) e d} ∧
      firstDegreePrimeIdeal β p s ∣ Ideal.span {subringGen β (minpoly ℤ α) e d} ∧
      ¬ IsExceptionalDivisibilityPair (minpoly ℤ α) (minpoly ℤ β) e d p r s ∧
      IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p (r + s)) ∧
      Ideal.span {linearGen (α + β) e d} ≤ firstDegreePrimeIdeal (α + β) p (r + s) ∧
      ¬ (firstDegreePrimeIdeal (α + β) p (r + s) ∣ Ideal.span {linearGen (α + β) e d}) := by
  let f : ℤ[X] := X ^ 2 + 1
  let g : ℤ[X] := X ^ 2 - 3
  let H : ℤ[X] := X ^ 4 - 4 * X ^ 2 + 16
  let α : ℂ := Complex.I
  let β : ℂ := (Real.sqrt 3 : ℂ)
  have hf : f.Monic := by dsimp [f]; monicity!
  have hg : g.Monic := by dsimp [g]; monicity!
  have hf_deg : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hg_deg : g.natDegree = 2 := by dsimp [g]; compute_degree!
  have hf_irr : Irreducible f :=
    irreducible_of_monic_of_irreducible_map_zmod (p := 3) (by decide) hf
      (let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
      irreducible_zmod_of_natDegree_two_or_three (by decide)
        (by rw [hf.natDegree_map, hf_deg]) (by rw [hf.natDegree_map, hf_deg]; decide) fun x ↦ by
          simp only [f, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_one, eval_add, eval_pow, eval_X, eval_one]
          fin_cases x <;> decide)
  have hg_irr : Irreducible g :=
    irreducible_of_monic_of_irreducible_map_zmod (p := 5) (by decide) hg
      (let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
      irreducible_zmod_of_natDegree_two_or_three (by decide)
        (by rw [hg.natDegree_map, hg_deg]) (by rw [hg.natDegree_map, hg_deg]; decide) fun x ↦ by
          simp only [g, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_ofNat, eval_sub, eval_pow, eval_X, eval_ofNat]
          fin_cases x <;> decide)
  have hα_sq : α ^ 2 = -1 := Complex.I_sq
  have hβ_sq : β ^ 2 = 3 := by dsimp [β]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hα : aeval α f = 0 := by simp [f, hα_sq]
  have hβ : aeval β g = 0 := by simp [g, map_ofNat, hβ_sq]
  have hα_int := isIntegral_of_monic_aeval_eq_zero hf hα
  have hβ_int := isIntegral_of_monic_aeval_eq_zero hg hβ
  have hf_min := minpoly_int_eq_of_monic_irreducible hf hf_irr hα
  have hg_min := minpoly_int_eq_of_monic_irreducible hg hg_irr hβ
  have _ : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_int.tower_top
  have _ : FiniteDimensional ℚ ℚ⟮β⟯ := IntermediateField.adjoin.finiteDimensional hβ_int.tower_top
  have hfin_a : Module.finrank ℚ ℚ⟮α⟯ = 2 :=
    (finrank_adjoin_of_monic_irreducible hf hf_irr hα).trans hf_deg
  have hfin_b : Module.finrank ℚ ℚ⟮β⟯ = 2 :=
    (finrank_adjoin_of_monic_irreducible hg hg_irr hβ).trans hg_deg
  have hnorm_a : Normal ℚ ℚ⟮α⟯ :=
    let _ : Algebra.IsQuadraticExtension ℚ ℚ⟮α⟯ := ⟨hfin_a⟩
    inferInstance
  have hα_not_mem : α ∉ ℚ⟮β⟯ := fun hmem ↦ by
    let ιR : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
    have hle : ℚ⟮β⟯ ≤ IntermediateField.map ιR ⊤ :=
      IntermediateField.adjoin_simple_le_iff.mpr ⟨Real.sqrt 3, trivial, rfl⟩
    obtain ⟨r, -, hr⟩ := hle hmem
    have him := congrArg Complex.im hr
    simp [ιR, α] at him
  have hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ := by
    rw [linearDisjoint_iff_inf_eq_bot_of_normal (Or.inl hnorm_a)]
    rcases (Nat.dvd_prime Nat.prime_two).mp (hfin_a ▸ finrank_dvd_of_le inf_le_left) with h1 | h2
    · have _ : FiniteDimensional ℚ ↥(ℚ⟮α⟯ ⊓ ℚ⟮β⟯) :=
        FiniteDimensional.of_injective (IntermediateField.inclusion inf_le_left).toLinearMap
          (IntermediateField.inclusion inf_le_left).injective
      have hbot : Module.finrank ℚ ↥(⊥ : IntermediateField ℚ ℂ) = 1 :=
        (IntermediateField.relfinrank_bot_left (⊥ : IntermediateField ℚ ℂ)).symm.trans
          (IntermediateField.relfinrank_self _)
      exact (IntermediateField.eq_of_le_of_finrank_eq (bot_le : (⊥ : IntermediateField ℚ ℂ) ≤ _)
        (hbot.trans h1.symm)).symm
    · exfalso
      have hI : ℚ⟮α⟯ ⊓ ℚ⟮β⟯ = ℚ⟮α⟯ :=
        IntermediateField.eq_of_le_of_finrank_eq inf_le_left (h2.trans hfin_a.symm)
      exact hα_not_mem
        ((hI ▸ inf_le_right : ℚ⟮α⟯ ≤ ℚ⟮β⟯) (IntermediateField.mem_adjoin_simple_self ℚ α))
  have haev_H : aeval (α + β) H = 0 := by
    have h1 : (α + β) ^ 2 - 2 = 2 * α * β := by linear_combination hα_sq + hβ_sq
    have h2 : ((α + β) ^ 2 - 2) ^ 2 = 4 * α ^ 2 * β ^ 2 := by rw [h1]; ring
    have h0 : (α + β) ^ 4 - 4 * (α + β) ^ 2 + 16 = 0 := by
      linear_combination h2 + 4 * β ^ 2 * hα_sq - 4 * hβ_sq
    simpa [H, map_ofNat] using h0
  obtain ⟨_, hmin_add⟩ := addResultant_and_minpoly_eq_of_aeval_add hf hf_irr hg hg_irr hα hβ hdisj
    (by dsimp [H]; monicity!)
    (by rw [hf_deg, hg_deg]; dsimp [H]; compute_degree!) haev_H
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hr1 : IsFirstDegreePrime (firstDegreePrimeIdeal α 2 1) := by
    rw [isFirstDegreePrime_iff_aeval_of_monic_irr hf hf_irr hα hp2 1]
    simp only [f, map_add, map_pow, aeval_X, map_one]; decide
  have hs1 : IsFirstDegreePrime (firstDegreePrimeIdeal β 2 1) := by
    rw [isFirstDegreePrime_iff_aeval_of_monic_irr hg hg_irr hβ hp2 1]
    simp only [g, map_sub, map_pow, aeval_X, map_ofNat]; decide
  let αA : ↥(Algebra.adjoin ℤ ({α} : Set ℂ)) := ⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩
  let βB : ↥(Algebra.adjoin ℤ ({β} : Set ℂ)) := ⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  have hPα_eq : firstDegreePrimeIdeal α 2 1 = Ideal.span {αA - 1} := by
    rw [firstDegreePrimeIdeal_def]
    refine le_antisymm (Ideal.span_le.mpr fun x hx ↦ ?_) (Ideal.span_le.mpr fun x hx ↦ ?_)
    · rcases Set.mem_insert_iff.mp hx with rfl | hx
      · refine Ideal.mem_span_singleton.mpr ⟨-(αA + 1), Subtype.ext ?_⟩
        change (2 : ℂ) = (α - 1) * (-(α + 1)); linear_combination hα_sq
      · rw [Set.mem_singleton_iff.mp hx]
        exact Ideal.mem_span_singleton.mpr ⟨1, by simp [αA, hv1]⟩
    · rw [Set.mem_singleton_iff.mp hx]
      have hmem := gen_sub_val_mem_firstDegreePrimeIdeal α 2 1
      rw [firstDegreePrimeIdeal_def] at hmem
      simpa [αA, hv1] using hmem
  have hPβ_eq : firstDegreePrimeIdeal β 2 1 = Ideal.span {βB - 1} := by
    rw [firstDegreePrimeIdeal_def]
    refine le_antisymm (Ideal.span_le.mpr fun x hx ↦ ?_) (Ideal.span_le.mpr fun x hx ↦ ?_)
    · rcases Set.mem_insert_iff.mp hx with rfl | hx
      · refine Ideal.mem_span_singleton.mpr ⟨βB + 1, Subtype.ext ?_⟩
        change (2 : ℂ) = (β - 1) * (β + 1); linear_combination -hβ_sq
      · rw [Set.mem_singleton_iff.mp hx]
        exact Ideal.mem_span_singleton.mpr ⟨1, by simp [βB, hv1]⟩
    · rw [Set.mem_singleton_iff.mp hx]
      have hmem := gen_sub_val_mem_firstDegreePrimeIdeal β 2 1
      rw [firstDegreePrimeIdeal_def] at hmem
      simpa [βB, hv1] using hmem
  have hdvd_α : firstDegreePrimeIdeal α 2 1 ∣ Ideal.span {subringGen α (minpoly ℤ β) 2 1} := by
    rw [hPα_eq, Ideal.span_singleton_dvd_span_singleton_iff_dvd]
    refine ⟨-2 * (αA - 1), Subtype.ext ?_⟩
    rw [← hg_min]; dsimp [g]
    have hsub : (subringGen α (X ^ 2 - 3) 2 1 : ℂ) = (α - 1) * (-2 * (α - 1)) := by
      rw [show (X ^ 2 - 3 : ℤ[X]) = X ^ 2 - C 3 by simp, coe_subringGen_X_sq_sub_C]
      push_cast; linear_combination 3 * hα_sq
    have hrhs : (((αA - 1) * (-2 * (αA - 1)) : ↥(Algebra.adjoin ℤ ({α} : Set ℂ))) : ℂ) =
        (α - 1) * (-2 * (α - 1)) := by
      trans (Algebra.adjoin ℤ ({α} : Set ℂ)).val ((αA - 1) * (-2 * (αA - 1)))
      · rfl
      · rw [map_mul, map_sub, map_mul, map_neg, map_ofNat, map_one]; rfl
    exact hsub.trans hrhs.symm
  have hdvd_β : firstDegreePrimeIdeal β 2 1 ∣ Ideal.span {subringGen β (minpoly ℤ α) 2 1} := by
    rw [hPβ_eq, Ideal.span_singleton_dvd_span_singleton_iff_dvd]
    refine ⟨10 + 6 * βB, Subtype.ext ?_⟩
    rw [← hf_min]; dsimp [f]
    have hsub : (subringGen β (X ^ 2 + 1) 2 1 : ℂ) = (β - 1) * (10 + 6 * β) := by
      rw [show (X ^ 2 + 1 : ℤ[X]) = X ^ 2 - C (-1) by simp [sub_neg_eq_add],
        coe_subringGen_X_sq_sub_C]
      push_cast; linear_combination -5 * hβ_sq
    have hrhs : (((βB - 1) * (10 + 6 * βB) : ↥(Algebra.adjoin ℤ ({β} : Set ℂ))) : ℂ) =
        (β - 1) * (10 + 6 * β) := by
      trans (Algebra.adjoin ℤ ({β} : Set ℂ)).val ((βB - 1) * (10 + 6 * βB))
      · rfl
      · rw [map_mul, map_sub, map_add, map_mul, map_ofNat, map_one]; rfl
    exact hsub.trans hrhs.symm
  have hnot_exc : ¬ IsExceptionalDivisibilityPair (minpoly ℤ α) (minpoly ℤ β) 2 1 2 1 1 := by
    rw [← hf_min, ← hg_min]
    dsimp [f, g]
    rw [show (X ^ 2 + 1 : ℤ[X]) = X ^ 2 - C (-1) by simp [sub_neg_eq_add],
      show (X ^ 2 - 3 : ℤ[X]) = X ^ 2 - C 3 by simp]
    have haev1 : aeval (1 : ZMod 2) (X ^ 2 - C (-1) : ℤ[X]) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C, eq_intCast]; decide
    have haev2 : aeval (1 : ZMod 2) (X ^ 2 - C 3 : ℤ[X]) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C, eq_intCast]; decide
    rw [isExceptionalDivisibilityPair_X_sq_sub_C_iff hp2 (by decide) haev1 haev2]
    exact fun h ↦ h.1 rfl
  have hcop : IsCoprime (2 : ℤ) 1 := isCoprime_one_right
  obtain ⟨_, hcomb, hle⟩ := span_linearGen_le_combination_of_not_exceptional hα_int hβ_int hdisj
    hcop hp2 hr1 hs1 (Ideal.le_of_dvd hdvd_α) (Ideal.le_of_dvd hdvd_β) hnot_exc
  refine ⟨α, β, 2, 1, 2, 1, 1, hα_int, hβ_int, hdisj, hcop, hp2, hr1, hs1, hdvd_α, hdvd_β,
    hnot_exc, hcomb, hle, ?_⟩
  rintro ⟨J, hJ⟩
  have hsum1 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [hsum1] at hJ
  have h2_mem : (2 : ↥(Algebra.adjoin ℤ ({α + β} : Set ℂ))) ∈ firstDegreePrimeIdeal (α + β) 2 0 :=
    natCast_mem_firstDegreePrimeIdeal (α + β) 2 0
  have hxi_mem : linearGen (α + β) 2 1 ∈
      firstDegreePrimeIdeal (α + β) 2 0 * J := hJ ▸ Ideal.mem_span_singleton_self _
  have hmul_mem : ∀ x ∈ firstDegreePrimeIdeal (α + β) 2 0 * J,
      ∃ u v : J, (x : ↥(Algebra.adjoin ℤ ({α + β} : Set ℂ))) =
        2 * (u : _) + ⟨α + β, Algebra.self_mem_adjoin_singleton ℤ (α + β)⟩ * (v : _) := by
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [firstDegreePrimeIdeal_def, Ideal.mem_span_pair] at ha
      obtain ⟨c, d, hcd⟩ := ha
      refine ⟨⟨c * b, J.mul_mem_left c hb⟩, ⟨d * b, J.mul_mem_left d hb⟩, ?_⟩
      simp only [ZMod.val_zero, Nat.cast_zero, sub_zero] at hcd
      rw [← hcd]; ring
    · rintro _ _ ⟨u₁, v₁, h₁⟩ ⟨u₂, v₂, h₂⟩
      refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
      rw [h₁, h₂]; push_cast; ring
  obtain ⟨⟨u, huJ⟩, ⟨v, hvJ⟩, huv⟩ := hmul_mem _ hxi_mem
  have hv_mem_xi : (2 : ↥(Algebra.adjoin ℤ ({α + β} : Set ℂ))) * v ∈
      Ideal.span {linearGen (α + β) 2 1} := by
    rw [hJ]; exact Ideal.mul_mem_mul h2_mem hvJ
  obtain ⟨w₂, hw₂⟩ := Ideal.mem_span_singleton.mp hv_mem_xi
  let ω : ℂ := (α + β) / 2
  have hω_pow4 : ω ^ 4 - ω ^ 2 + 1 = 0 := by
    have hH0 : (α + β) ^ 4 - 4 * (α + β) ^ 2 + 16 = 0 := by
      simpa [H, map_ofNat] using haev_H
    dsimp [ω]; linear_combination hH0 / 16
  let qω : ℤ[X] := X ^ 4 - X ^ 2 + 1
  have hqω_mon : qω.Monic := by dsimp [qω]; monicity!
  have hω_aeval : aeval ω qω = 0 := by simpa [qω] using hω_pow4
  have hω_int := isIntegral_of_monic_aeval_eq_zero hqω_mon hω_aeval
  have hω_adjoin : ℚ⟮ω⟯ = ℚ⟮α + β⟯ := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.mpr (by
      change (α + β) / 2 ∈ ℚ⟮α + β⟯
      exact div_mem (IntermediateField.mem_adjoin_simple_self ℚ (α + β)) (by norm_num)))
    (IntermediateField.adjoin_simple_le_iff.mpr (by
      rw [show α + β = 2 * ω by dsimp [ω]; ring]
      exact mul_mem (by norm_num) (IntermediateField.mem_adjoin_simple_self ℚ ω)))
  have hω_min : minpoly ℤ ω = qω := by
    have hfin_add : Module.finrank ℚ ℚ⟮α + β⟯ = 4 := by
      rw [IntermediateField.adjoin.finrank (hα_int.add hβ_int).tower_top,
        minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hα_int.add hβ_int), hmin_add,
        (by dsimp [H]; monicity! : H.Monic).natDegree_map]
      dsimp [H]; compute_degree!
    have hdeg_ω : (minpoly ℤ ω).natDegree = 4 := by
      rw [← (minpoly.monic hω_int).natDegree_map (algebraMap ℤ ℚ),
        ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hω_int,
        ← IntermediateField.adjoin.finrank hω_int.tower_top, hω_adjoin, hfin_add]
    have hqω_deg : qω.natDegree = 4 := by dsimp [qω]; compute_degree!
    exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hω_int) hqω_mon
      (minpoly.isIntegrallyClosed_dvd hω_int hω_aeval) (by rw [hdeg_ω, hqω_deg])).symm
  let K2 := AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X])
  let r2 : K2 := AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X])
  have hr2_sq : r2 ^ 2 + r2 + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root (X ^ 2 + X + 1 : (ZMod 2)[X])
    simpa [r2] using h
  have h20 : (2 : K2) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) K2) 2, (by decide : (2 : ZMod 2) = 0), map_zero]
  have hr2_qω : aeval r2 qω = 0 := by
    dsimp [qω]; simp only [map_add, map_sub, map_pow, aeval_X, map_one]
    linear_combination (r2 ^ 2 - r2 + 1) * hr2_sq + (-r2 ^ 2) * h20
  let ψ : ↥(Algebra.adjoin ℤ ({ω} : Set ℂ)) →+* K2 :=
    (AdjoinRoot.lift (algebraMap ℤ K2) r2 (by rwa [← aeval_def, hω_min])).comp
      (minpoly.equivAdjoin hω_int).symm.toRingHom
  let ωA : ↥(Algebra.adjoin ℤ ({ω} : Set ℂ)) := ⟨ω, Algebra.self_mem_adjoin_singleton ℤ ω⟩
  have hψ_ω : ψ ωA = r2 := by
    have h1 : (minpoly.equivAdjoin hω_int).symm ωA = AdjoinRoot.root (minpoly ℤ ω) := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      rw [minpoly.coe_equivAdjoin, AdjoinRoot.Minpoly.coe_toAdjoin]
      simp [ωA]
    change (AdjoinRoot.lift (algebraMap ℤ K2) r2 (by rwa [← aeval_def, hω_min]))
      ((minpoly.equivAdjoin hω_int).symm ωA) = r2
    rw [h1, AdjoinRoot.lift_root]
  have hle_ω : Algebra.adjoin ℤ ({α + β} : Set ℂ) ≤ Algebra.adjoin ℤ ({ω} : Set ℂ) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (by
      rw [show α + β = 2 * ω by dsimp [ω]; ring]
      exact mul_mem (intCast_mem _ (2 : ℤ)) (Algebra.self_mem_adjoin_singleton ℤ ω)))
  let ψ' : ↥(Algebra.adjoin ℤ ({α + β} : Set ℂ)) →+* K2 :=
    ψ.comp (Subalgebra.inclusion hle_ω).toRingHom
  have hψ'_gen : ψ' ⟨α + β, Algebra.self_mem_adjoin_singleton ℤ (α + β)⟩ = 0 := by
    have h2ω : Subalgebra.inclusion hle_ω
        ⟨α + β, Algebra.self_mem_adjoin_singleton ℤ (α + β)⟩ = (2 : _) * ωA :=
      Subtype.ext (by change α + β = 2 * ω; dsimp [ω]; ring)
    change ψ (Subalgebra.inclusion hle_ω _) = 0
    rw [h2ω, map_mul, map_ofNat, hψ_ω, h20, zero_mul]
  have hψ'_zmod : ∀ x : ↥(Algebra.adjoin ℤ ({α + β} : Set ℂ)), ψ' x = 0 ∨ ψ' x = 1 := by
    intro x
    have hx_range : (x : ℂ) ∈ (aeval (R := ℤ) (α + β)).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact x.2
    obtain ⟨P, hP⟩ := (aeval (R := ℤ) (α + β)).mem_range.mp hx_range
    have hx_eq : x = aeval ⟨α + β, Algebra.self_mem_adjoin_singleton ℤ (α + β)⟩ P := by
      apply Subtype.ext
      simp [hP]
    have hψ_eval : ψ' x = (P.coeff 0 : K2) := by
      rw [hx_eq, aeval_def, hom_eval₂ P (algebraMap ℤ _) ψ' _,
        Subsingleton.elim (ψ'.comp (algebraMap ℤ _)) (algebraMap ℤ K2), hψ'_gen,
        eval₂_at_zero, eq_intCast]
    have hhom : Int.castRingHom K2 = (algebraMap (ZMod 2) K2).comp (Int.castRingHom (ZMod 2)) :=
      Subsingleton.elim _ _
    have hcast : (P.coeff 0 : K2) = algebraMap (ZMod 2) K2 (P.coeff 0 : ZMod 2) :=
      DFunLike.congr_fun hhom (P.coeff 0)
    rw [hψ_eval, hcast]
    have h2 : (P.coeff 0 : ZMod 2) = 0 ∨ (P.coeff 0 : ZMod 2) = 1 := by
      have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      exact this _
    rcases h2 with h0 | h1
    · left; rw [h0, map_zero]
    · right; rw [h1, map_one]
  have hne10 : (1 : K2) ≠ 0 := by
    intro h10
    have hdvd : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ 1 := by
      rw [← AdjoinRoot.mk_eq_zero]
      simpa [K2] using h10
    have hdeg := natDegree_le_of_dvd hdvd one_ne_zero
    have h2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    have h1 : (1 : (ZMod 2)[X]).natDegree = 0 := natDegree_one
    omega
  have hr2_ne0 : r2 ≠ 0 := fun h0 ↦ hne10 (by linear_combination hr2_sq - (r2 + 1) * h0)
  have h1r2_ne0 : 1 + r2 ≠ 0 := fun h0 ↦ hne10 (by linear_combination hr2_sq - r2 * h0)
  have h1r2_ne1 : 1 + r2 ≠ 1 := fun h0 ↦ hr2_ne0 (by linear_combination h0)
  let uA : ↥(Algebra.adjoin ℤ ({ω} : Set ℂ)) := Subalgebra.inclusion hle_ω u
  let vA : ↥(Algebra.adjoin ℤ ({ω} : Set ℂ)) := Subalgebra.inclusion hle_ω v
  let wA : ↥(Algebra.adjoin ℤ ({ω} : Set ℂ)) := Subalgebra.inclusion hle_ω w₂
  have huv_C : (linearGen (α + β) 2 1 : ℂ) = 2 * (u : ℂ) + (α + β) * (v : ℂ) := by
    have h := congrArg (Algebra.adjoin ℤ ({α + β} : Set ℂ)).val huv
    simpa [map_add, map_mul, map_ofNat] using h
  have hw2_C : 2 * (v : ℂ) = (linearGen (α + β) 2 1 : ℂ) * (w₂ : ℂ) := by
    have h := congrArg (Algebra.adjoin ℤ ({α + β} : Set ℂ)).val hw₂
    simpa [map_mul, map_ofNat] using h
  have h1ω_eq : 1 + ωA = uA + ωA * vA := Subtype.ext (by
    change 1 + ω = (u : ℂ) + ω * (v : ℂ)
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    have hlin : 2 * (1 + ω) = (linearGen (α + β) 2 1 : ℂ) := by
      rw [coe_linearGen]; dsimp [ω]; ring
    rw [hlin, huv_C]; dsimp [ω]; ring)
  have hv_eq : vA = (1 + ωA) * wA := Subtype.ext (by
    change (v : ℂ) = (1 + ω) * (w₂ : ℂ)
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    have hlin : 2 * (1 + ω) = (linearGen (α + β) 2 1 : ℂ) := by
      rw [coe_linearGen]; dsimp [ω]; ring
    rw [hw2_C, ← hlin]; ring)
  have hψ_v : ψ vA = (1 + r2) * ψ wA := by
    have h := congrArg ψ hv_eq
    simpa [map_mul, map_add, map_one, hψ_ω] using h
  have hψ_w0 : ψ wA = 0 := by
    rcases hψ'_zmod w₂ with hw0 | hw1
    · exact hw0
    · exfalso
      have h' : ψ vA = 1 + r2 := by rw [hψ_v, show ψ wA = 1 from hw1, mul_one]
      rcases hψ'_zmod v with hv0 | hv1
      · exact h1r2_ne0 (h'.symm.trans hv0)
      · exact h1r2_ne1 (h'.symm.trans hv1)
  have hψ_v0 : ψ vA = 0 := by rw [hψ_v, hψ_w0, mul_zero]
  have hψ_1ω : 1 + r2 = ψ uA := by
    have h := congrArg ψ h1ω_eq
    simpa [map_add, map_mul, map_one, hψ_ω, hψ_v0] using h
  rcases hψ'_zmod u with hu0 | hu1
  · exact h1r2_ne0 (hψ_1ω.trans hu0)
  · exact h1r2_ne1 (hψ_1ω.trans hu1)

end NonMaximalOrderCounterexample

/-! ### Example 4.4: Concrete Exceptional Divisibility Witness -/

section ExampleExceptionalDivisibility

private abbrev PolyTab3x4 := (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)

private def polyTab3x4Eval (α β : ℂ) (t : PolyTab3x4) : ℂ :=
  let ((a0, a1, a2, a3), (b0, b1, b2, b3), (c0, c1, c2, c3)) := t
  (a0 + a1 * β + a2 * β ^ 2 + a3 * β ^ 3) +
    α * (b0 + b1 * β + b2 * β ^ 2 + b3 * β ^ 3) +
    α ^ 2 * (c0 + c1 * β + c2 * β ^ 2 + c3 * β ^ 3)

private def polyTab3x4Step (k : ℤ) (t : PolyTab3x4) : PolyTab3x4 :=
  let ((a0, a1, a2, a3), (b0, b1, b2, b3), (c0, c1, c2, c3)) := t
  ((-19 * c0 - 5 * a3 + k, -19 * c1 + a0 + 7 * a3, -19 * c2 + a1 + 6 * a3, -19 * c3 + a2),
   (a0 - c0 - 5 * b3, a1 - c1 + b0 + 7 * b3, a2 - c2 + b1 + 6 * b3, a3 - c3 + b2),
   (b0 - c0 - 5 * c3, b1 - c1 + c0 + 7 * c3, b2 - c2 + c1 + 6 * c3, b3 - c3 + c2))

private lemma polyTab3x4Eval_step {α β : ℂ} (hα : α ^ 3 + α ^ 2 + α + 19 = 0)
    (hβ : β ^ 4 - 6 * β ^ 2 - 7 * β + 5 = 0) (k : ℤ) (t : PolyTab3x4) :
    polyTab3x4Eval α β (polyTab3x4Step k t) = (k : ℂ) + (α + β) * polyTab3x4Eval α β t := by
  rcases t with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, ⟨c0, c1, c2, c3⟩⟩
  simp only [polyTab3x4Eval, polyTab3x4Step]
  push_cast
  linear_combination (-(c0 : ℂ) - c1 * β - c2 * β ^ 2 - c3 * β ^ 3) * hα -
    ((a3 : ℂ) + α * b3 + α ^ 2 * c3) * hβ

/-- Concrete witness of the exceptional case (`main.tex`,
Example 4.4, lines 676–707): for `f = X ^ 3 + X ^ 2 + X + 19` and `g = X ^ 4 - 6 X ^ 2 - 7 X + 5`,
`ℚ⟮α⟯` and `ℚ⟮β⟯` are linearly disjoint, `χ_α = -4 α^2 - 23 α - 50` and
`χ_β = β^3 + 2 β^2 + 2 β - 18`, `(1, 11) ∣ (χ_α)` and `(3, 11) ∣ (χ_β)`, yet `(1, 3)` is an
exceptional pair at `p = 11` (`ϕ(1) = 9` and `ϕ(3) = 7`), so the combination `(4, 11)` does not
contain `(1 + (α + β)) ℤ[α + β]`. -/
theorem example_exceptional_divisibility :
    let f : ℤ[X] := X ^ 3 + X ^ 2 + X + 19
    let g : ℤ[X] := X ^ 4 - 6 * X ^ 2 - 7 * X + 5
    let H : ℤ[X] := X ^ 12 + 4 * X ^ 11 - 8 * X ^ 10 + 11 * X ^ 9 + 193 * X ^ 8 +
      824 * X ^ 7 + 5663 * X ^ 6 + 8910 * X ^ 5 + 32405 * X ^ 4 + 120009 * X ^ 3 +
      185557 * X ^ 2 + 255445 * X + 24299
    f.Monic ∧ Irreducible f ∧ g.Monic ∧ Irreducible g ∧ f.addResultant g = H ∧
      ∃ α β : ℂ, aeval α f = 0 ∧ aeval β g = 0 ∧ ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ ∧
        (subringGen α g 1 1 : ℂ) = -4 * α ^ 2 - 23 * α - 50 ∧
        (subringGen β f 1 1 : ℂ) = β ^ 3 + 2 * β ^ 2 + 2 * β - 18 ∧
        (∀ r : ZMod 11,
          IsFirstDegreePrime (firstDegreePrimeIdeal α 11 r) ↔ r = 1 ∨ r = 2 ∨ r = 7) ∧
        (∀ s : ZMod 11,
          IsFirstDegreePrime (firstDegreePrimeIdeal β 11 s) ↔ s = 3 ∨ s = 9) ∧
        Ideal.span {subringGen α g 1 1} ≤ firstDegreePrimeIdeal α 11 1 ∧
        Ideal.span {subringGen β f 1 1} ≤ firstDegreePrimeIdeal β 11 3 ∧
        shiftMap 1 1 11 1 = 9 ∧ shiftMap 1 1 11 3 = 7 ∧
        IsExceptionalDivisibilityPair f g 1 1 11 1 3 ∧
        IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) 11 4) ∧
        ¬ (Ideal.span {linearGen (α + β) 1 1} ≤ firstDegreePrimeIdeal (α + β) 11 4) := by
  let f : ℤ[X] := X ^ 3 + X ^ 2 + X + 19
  let g : ℤ[X] := X ^ 4 - 6 * X ^ 2 - 7 * X + 5
  let H : ℤ[X] := X ^ 12 + 4 * X ^ 11 - 8 * X ^ 10 + 11 * X ^ 9 + 193 * X ^ 8 +
    824 * X ^ 7 + 5663 * X ^ 6 + 8910 * X ^ 5 + 32405 * X ^ 4 + 120009 * X ^ 3 +
    185557 * X ^ 2 + 255445 * X + 24299
  have hf : f.Monic := by dsimp [f]; monicity!
  have hg : g.Monic := by dsimp [g]; monicity!
  have hf_deg : f.natDegree = 3 := by dsimp [f]; compute_degree!
  have hg_deg : g.natDegree = 4 := by dsimp [g]; compute_degree!
  have hf_irr : Irreducible f :=
    irreducible_of_monic_of_irreducible_map_zmod (p := 5) (by decide) hf
      (let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
      irreducible_zmod_of_natDegree_two_or_three (by decide)
        (by rw [hf.natDegree_map, hf_deg]; decide)
        (by rw [hf.natDegree_map, hf_deg]) fun x ↦ by
          simp only [f, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_ofNat, eval_add, eval_pow, eval_X, eval_ofNat]
          fin_cases x <;> decide)
  have hg_irr : Irreducible g := by
    refine irreducible_of_monic_of_irreducible_map_zmod (p := 2) (by decide) hg ?_
    have hg_mod : g.map (Int.castRingHom (ZMod 2)) = X ^ 4 + X + 1 := by
      simp only [g, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_mul, Polynomial.map_X, Polynomial.map_ofNat]
      have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← map_ofNat (C : ZMod 2 →+* _) 2, (by decide : (2 : ZMod 2) = 0), C_0]
      have h6 : (6 : (ZMod 2)[X]) = 0 := by
        rw [← map_ofNat (C : ZMod 2 →+* _) 6, (by decide : (6 : ZMod 2) = 0), C_0]
      have h7 : (7 : (ZMod 2)[X]) = 1 := by
        rw [← map_ofNat (C : ZMod 2 →+* _) 7, (by decide : (7 : ZMod 2) = 1), C_1]
      have h5 : (5 : (ZMod 2)[X]) = 1 := by
        rw [← map_ofNat (C : ZMod 2 →+* _) 5, (by decide : (5 : ZMod 2) = 1), C_1]
      rw [h6, h7, h5]
      linear_combination -X * h2
    rw [hg_mod]
    refine irreducible_zmod_two_quartic (by compute_degree!)
      (fun x ↦ by simp only [eval_add, eval_pow, eval_X, eval_one]; fin_cases x <;> decide)
      (fun a0 a1 a2 b0 b1 b2 ↦ ?_)
    have hc0 : (X ^ 4 + X + 1 : (ZMod 2)[X]).coeff 0 = 1 := by
      simp [coeff_X_pow, coeff_X_of_ne_one (by decide : (0 : ℕ) ≠ 1)]
    have hc1 : (X ^ 4 + X + 1 : (ZMod 2)[X]).coeff 1 = 1 := by
      simp [coeff_X_pow, coeff_one]
    have hc2 : (X ^ 4 + X + 1 : (ZMod 2)[X]).coeff 2 = 0 := by
      simp [coeff_X_pow, coeff_one, coeff_X_of_ne_one (by decide : (2 : ℕ) ≠ 1)]
    have hc3 : (X ^ 4 + X + 1 : (ZMod 2)[X]).coeff 3 = 0 := by
      simp [coeff_X_pow, coeff_one, coeff_X_of_ne_one (by decide : (3 : ℕ) ≠ 1)]
    have hc4 : (X ^ 4 + X + 1 : (ZMod 2)[X]).coeff 4 = 1 := by
      simp [coeff_X_pow, coeff_one, coeff_X_of_ne_one (by decide : (4 : ℕ) ≠ 1)]
    rw [hc0, hc1, hc2, hc3, hc4]
    revert a0 a1 a2 b0 b1 b2; decide
  obtain ⟨α, hα⟩ := exists_complex_root_of_monic_pos hf (by omega)
  obtain ⟨β, hβ⟩ := exists_complex_root_of_monic_pos hg (by omega)
  have hα_int := isIntegral_of_monic_aeval_eq_zero hf hα
  have hβ_int := isIntegral_of_monic_aeval_eq_zero hg hβ
  have _ : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_int.tower_top
  have _ : FiniteDimensional ℚ ℚ⟮β⟯ := IntermediateField.adjoin.finiteDimensional hβ_int.tower_top
  have hfin_a : Module.finrank ℚ ℚ⟮α⟯ = 3 :=
    (finrank_adjoin_of_monic_irreducible hf hf_irr hα).trans hf_deg
  have hfin_b : Module.finrank ℚ ℚ⟮β⟯ = 4 :=
    (finrank_adjoin_of_monic_irreducible hg hg_irr hβ).trans hg_deg
  have hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ :=
    linearDisjoint_of_coprime_finrank (by rw [hfin_a, hfin_b]; decide)
  have hα_cu : α ^ 3 + α ^ 2 + α + 19 = 0 := by simpa [f, map_ofNat] using hα
  have hβ_p4 : β ^ 4 - 6 * β ^ 2 - 7 * β + 5 = 0 := by simpa [g, map_ofNat] using hβ
  have haev_H : aeval (α + β) H = 0 := by
    let z0 : PolyTab3x4 := ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))
    let cs : List ℤ :=
      [1, 4, -8, 11, 193, 824, 5663, 8910, 32405, 120009, 185557, 255445, 24299]
    have hfold : List.foldl (fun acc k ↦ polyTab3x4Step k acc) z0 cs = z0 := by decide
    have hev_z0 : polyTab3x4Eval α β z0 = 0 := by simp [polyTab3x4Eval, z0]
    have hstep := fun k t ↦ polyTab3x4Eval_step hα_cu hβ_p4 k t
    have hfold_eval := congrArg (polyTab3x4Eval α β) hfold
    dsimp [cs] at hfold_eval
    simp only [hstep, hev_z0] at hfold_eval
    push_cast at hfold_eval
    rw [mul_zero, add_zero, mul_one] at hfold_eval
    have hH_horner : ∀ x : ℂ, aeval x H =
        24299 + x * (255445 + x * (185557 + x * (120009 + x * (32405 + x * (8910 +
          x * (5663 + x * (824 + x * (193 + x * (11 + x * (-8 + x * (4 + x))))))))))) := by
      intro x
      simp only [H, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
      ring
    rw [hH_horner (α + β), hfold_eval]
  have hH_mon : H.Monic := by dsimp [H]; monicity!
  have hH_deg : H.natDegree = 12 := by dsimp [H]; compute_degree!
  obtain ⟨hres, _⟩ := addResultant_and_minpoly_eq_of_aeval_add hf hf_irr hg hg_irr hα hβ hdisj
    hH_mon (by rw [hf_deg, hg_deg]; exact hH_deg) haev_H
  have hχ_a : (subringGen α g 1 1 : ℂ) = -4 * α ^ 2 - 23 * α - 50 := by
    have hg_C : g = X ^ 4 + C (-6) * X ^ 2 + C (-7) * X + C 5 := by
      simp only [g, map_neg, map_ofNat]; ring
    have hc4 : g.coeff 4 = 1 := by
      rw [hg_C]; simp [coeff_X_pow, coeff_X_of_ne_one (by decide : (4 : ℕ) ≠ 1)]
    have hc3 : g.coeff 3 = 0 := by
      rw [hg_C]; simp [coeff_X_pow, coeff_X_of_ne_one (by decide : (3 : ℕ) ≠ 1)]
    have hc2 : g.coeff 2 = -6 := by
      rw [hg_C]; simp [coeff_X_pow, coeff_X_of_ne_one (by decide : (2 : ℕ) ≠ 1)]
    have hc1 : g.coeff 1 = -7 := by rw [hg_C]; simp [coeff_X_pow]
    have hc0 : g.coeff 0 = 5 := by
      rw [hg_C]; simp [coeff_X_pow, coeff_X_of_ne_one (by decide : (0 : ℕ) ≠ 1)]
    rw [coe_subringGen, hg_deg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      show (4 : ℕ) - 1 = 3 by rfl, show (4 : ℕ) - 2 = 2 by rfl, show (4 : ℕ) - 3 = 1 by rfl,
      Nat.sub_self, hc4, hc3, hc2, hc1, hc0]
    push_cast; linear_combination (α + 3) * hα_cu
  have hχ_b : (subringGen β f 1 1 : ℂ) = β ^ 3 + 2 * β ^ 2 + 2 * β - 18 := by
    have hf_C : f = X ^ 3 + X ^ 2 + X + C 19 := by simp only [f, map_ofNat]
    have hc3 : f.coeff 3 = 1 := by
      rw [hf_C]; simp [coeff_X_pow, coeff_X_of_ne_one (by decide : (3 : ℕ) ≠ 1)]
    have hc2 : f.coeff 2 = 1 := by
      rw [hf_C]; simp [coeff_X_pow, coeff_X_of_ne_one (by decide : (2 : ℕ) ≠ 1)]
    have hc1 : f.coeff 1 = 1 := by rw [hf_C]; simp [coeff_X_pow]
    have hc0 : f.coeff 0 = 19 := by
      rw [hf_C]; simp [coeff_X_pow, coeff_X_of_ne_one (by decide : (0 : ℕ) ≠ 1)]
    rw [coe_subringGen, hf_deg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl, Nat.sub_self,
      hc3, hc2, hc1, hc0]
    push_cast; ring
  have hp11 : Nat.Prime 11 := by decide
  have hr_iff : ∀ r : ZMod 11,
      IsFirstDegreePrime (firstDegreePrimeIdeal α 11 r) ↔ r = 1 ∨ r = 2 ∨ r = 7 := fun r ↦ by
    rw [isFirstDegreePrime_iff_aeval_of_monic_irr hf hf_irr hα hp11 r]
    simp only [f, map_add, map_pow, aeval_X, map_ofNat]
    revert r; decide
  have hs_iff : ∀ s : ZMod 11,
      IsFirstDegreePrime (firstDegreePrimeIdeal β 11 s) ↔ s = 3 ∨ s = 9 := fun s ↦ by
    rw [isFirstDegreePrime_iff_aeval_of_monic_irr hg hg_irr hβ hp11 s]
    simp only [g, map_sub, map_add, map_pow, map_mul, aeval_X, map_ofNat]
    revert s; decide
  have hφ1 : shiftMap 1 1 11 1 = 9 := by
    rw [shiftMap_apply, Int.cast_one, ZMod.inv_one, mul_one]; decide
  have hφ3 : shiftMap 1 1 11 3 = 7 := by
    rw [shiftMap_apply, Int.cast_one, ZMod.inv_one, mul_one]; decide
  have hr1 : IsFirstDegreePrime (firstDegreePrimeIdeal α 11 1) := (hr_iff 1).mpr (Or.inl rfl)
  have hs3 : IsFirstDegreePrime (firstDegreePrimeIdeal β 11 3) := (hs_iff 3).mpr (Or.inl rfl)
  have hr1_min := (isFirstDegreePrime_firstDegreePrimeIdeal_iff hα_int hp11 1).mp hr1
  have hs3_min := (isFirstDegreePrime_firstDegreePrimeIdeal_iff hβ_int hp11 3).mp hs3
  have hd_ne : ((1 : ℤ) : ZMod 11) ≠ 0 := by decide
  have hIα_le : Ideal.span {subringGen α g 1 1} ≤ firstDegreePrimeIdeal α 11 1 := by
    rw [Ideal.span_singleton_le_iff_mem, subringGen_eq_aeval_chiPoly,
      aeval_mem_firstDegreePrimeIdeal_iff hα_int hp11 hr1_min,
      aeval_chiPoly_zmod_eq_mul_aeval_shiftMap g hp11 hd_ne 1, hφ1]
    have h9 : aeval (9 : ZMod 11) g = 0 := by
      rw [← isFirstDegreePrime_iff_aeval_of_monic_irr hg hg_irr hβ hp11 9]
      exact (hs_iff 9).mpr (Or.inr rfl)
    rw [h9, mul_zero]
  have hIβ_le : Ideal.span {subringGen β f 1 1} ≤ firstDegreePrimeIdeal β 11 3 := by
    rw [Ideal.span_singleton_le_iff_mem, subringGen_eq_aeval_chiPoly,
      aeval_mem_firstDegreePrimeIdeal_iff hβ_int hp11 hs3_min,
      aeval_chiPoly_zmod_eq_mul_aeval_shiftMap f hp11 hd_ne 3, hφ3]
    have h7 : aeval (7 : ZMod 11) f = 0 := by
      rw [← isFirstDegreePrime_iff_aeval_of_monic_irr hf hf_irr hα hp11 7]
      exact (hr_iff 7).mpr (Or.inr (Or.inr rfl))
    rw [h7, mul_zero]
  have hexc : IsExceptionalDivisibilityPair f g 1 1 11 1 3 := by
    rw [isExceptionalDivisibilityPair_def, hφ1, hφ3]
    refine ⟨?_, by decide, ?_, by decide⟩
    · rw [← isFirstDegreePrime_iff_aeval_of_monic_irr hg hg_irr hβ hp11 9]
      exact (hs_iff 9).mpr (Or.inr rfl)
    · rw [← isFirstDegreePrime_iff_aeval_of_monic_irr hf hf_irr hα hp11 7]
      exact (hr_iff 7).mpr (Or.inr (Or.inr rfl))
  have hcomb : IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) 11 4) := by
    rw [← show (1 : ZMod 11) + 3 = 4 by decide]
    exact isFirstDegreePrime_combination hα_int hβ_int hdisj hp11 hr1 hs3
  have hnot_le : ¬ (Ideal.span {linearGen (α + β) 1 1} ≤ firstDegreePrimeIdeal (α + β) 11 4) := by
    intro hle
    have h4_min :=
      (isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα_int.add hβ_int) hp11 4).mp hcomb
    have hmem : linearGen (α + β) 1 1 ∈ firstDegreePrimeIdeal (α + β) 11 4 :=
      hle (Ideal.mem_span_singleton_self _)
    rw [linearGen_eq_aeval, aeval_mem_firstDegreePrimeIdeal_iff (hα_int.add hβ_int) hp11 h4_min]
      at hmem
    revert hmem
    simp only [map_add, map_mul, map_intCast, aeval_X, eq_intCast]
    decide
  exact ⟨hf, hf_irr, hg, hg_irr, hres, α, β, hα, hβ, hdisj, hχ_a, hχ_b, hr_iff, hs_iff, hIα_le,
    hIβ_le, hφ1, hφ3, hexc, hcomb, hnot_le⟩

end ExampleExceptionalDivisibility

end Papers.arxiv_2111_04660

end
