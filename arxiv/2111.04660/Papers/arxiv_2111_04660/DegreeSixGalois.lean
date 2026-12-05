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

public import Mathlib.FieldTheory.Galois.Basic
public import Papers.arxiv_2111_04660.Divisibility

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.IntermediateValue

/-!
# Degree-Six Galois Correspondence Counterexamples, Repairs, and Witness

Formalization of the two counterexamples, sharp prime-local and global repairs for
Proposition 4.9, and a joint monogenic degree-6 Galois witness from
Section 4 of Giordano Santilli and Daniele Taufer, *First-degree prime ideals of composite
extensions* (`arXiv:2111.04660v3`, `main.tex`, lines 755–786),
proved under standard Lean axioms. (For Example 4.4 and the non-Dedekind divisibility
counterexample, see `ExceptionalDivisibility.lean`.)

## Main declarations

* `ex_prop_case6_s3_counterexample`, `not_forall_prop_case6_s3`: `S_3` degree-6 Galois
  counterexample showing the necessity of normality of the degree-`m` subfield in
  Proposition 4.9.
* `ex_prop_case6_content_counterexample`, `not_forall_prop_case6_ideal_le`: degree-6 abelian
  Galois counterexample showing the necessity of `p ∤ χ_α` in `ℤ[α]`.
* `normal_of_finrank_eq_two`, `prop_case6_iff_of_not_dvd_chi`, `prop_case6_global_iff`:
  sharp prime-local and global repairs of Proposition 4.9.
* `degree_six_monogenic_galois_witness`: joint non-vacuity witness for `prop_case6_global_iff` on
  `f = X^2 - X - 1` and `g = X^3 - 3 X + 1` at `p = 19`.

## Source correspondence

* `main.tex`, Proposition 4.9 (lines 755–786):
  `ex_prop_case6_s3_counterexample`, `not_forall_prop_case6_s3`,
  `ex_prop_case6_content_counterexample`, `not_forall_prop_case6_ideal_le`,
  `normal_of_finrank_eq_two`, `prop_case6_iff_of_not_dvd_chi`, `prop_case6_global_iff`, and
  `degree_six_monogenic_galois_witness`.

## Formalization Notes

* `main.tex`, Proposition 4.9 (lines 755–786):
  (1) `ℚ(α + β) / ℚ` Galois of degree `2m` does not force `ℚ(β) / ℚ` to be normal
  (`ex_prop_case6_s3_counterexample`, `not_forall_prop_case6_s3`);
  (2) even when both subfields are normal and `I ∩ ℤ[α] ≠ (0)`, `χ_α ≢ 0` does not prevent
  `p ∣ χ_α` in `ℤ[α]` (`ex_prop_case6_content_counterexample`, `not_forall_prop_case6_ideal_le`);
  and (3) the global correspondence with `I ∩ ℤ[α]` and `I ∩ ℤ[β]` requires
  `ℤ[α + β] = ℤ[α, β]` (`prop_case6_global_iff`).
-/

public section

namespace Papers.arxiv_2111_04660

open Polynomial
open scoped IntermediateField

/-! ### Private Helpers -/

section Helpers

private lemma irreducible_of_monic_of_irreducible_map_zmod {p : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hf : f.Monic) (hmod : Irreducible (f.map (Int.castRingHom (ZMod p)))) : Irreducible f := by
  let _ : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  refine ⟨fun hu ↦ hmod.not_isUnit (hu.map (Polynomial.mapRingHom φ)), fun a b hab ↦ ?_⟩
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

private lemma quad_monic_natDegree_irreducible {p : ℕ} (hp : p.Prime) (f : ℤ[X]) (b c : ℤ)
    (hf_eq : f = X ^ 2 + C b * X + C c)
    (hroots : ∀ x : ZMod p, x ^ 2 + (b : ZMod p) * x + (c : ZMod p) ≠ 0) :
    f.Monic ∧ f.natDegree = 2 ∧ Irreducible f := by
  subst hf_eq
  have hf_mon : (X ^ 2 + C b * X + C c).Monic := by monicity!
  have hf_deg : (X ^ 2 + C b * X + C c).natDegree = 2 := by compute_degree!
  have hf_irr : Irreducible (X ^ 2 + C b * X + C c) :=
    irreducible_of_monic_of_irreducible_map_zmod hp hf_mon
      (let _ : Fact p.Prime := ⟨hp⟩
      irreducible_zmod_of_natDegree_two_or_three hp
        (by rw [hf_mon.natDegree_map, hf_deg])
        (by rw [hf_mon.natDegree_map, hf_deg]; decide)
        fun x ↦ by
          simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_C] using hroots x)
  exact ⟨hf_mon, hf_deg, hf_irr⟩

private lemma cubic_monic_natDegree_irreducible {p : ℕ} (hp : p.Prime) (g : ℤ[X]) (b c d : ℤ)
    (hg_eq : g = X ^ 3 + C b * X ^ 2 + C c * X + C d)
    (hroots : ∀ x : ZMod p,
      x ^ 3 + (b : ZMod p) * x ^ 2 + (c : ZMod p) * x + (d : ZMod p) ≠ 0) :
    g.Monic ∧ g.natDegree = 3 ∧ Irreducible g := by
  subst hg_eq
  have hg_mon : (X ^ 3 + C b * X ^ 2 + C c * X + C d).Monic := by monicity!
  have hg_deg : (X ^ 3 + C b * X ^ 2 + C c * X + C d).natDegree = 3 := by compute_degree!
  have hg_irr : Irreducible (X ^ 3 + C b * X ^ 2 + C c * X + C d) :=
    irreducible_of_monic_of_irreducible_map_zmod hp hg_mon
      (let _ : Fact p.Prime := ⟨hp⟩
      irreducible_zmod_of_natDegree_two_or_three hp
        (by rw [hg_mon.natDegree_map, hg_deg]; decide)
        (by rw [hg_mon.natDegree_map, hg_deg])
        fun x ↦ by
          simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_C] using hroots x)
  exact ⟨hg_mon, hg_deg, hg_irr⟩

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

private lemma composite_degree_two_three_data {E : Type*} [Field E] [CharZero E]
    {f g : ℤ[X]} (hf : f.Monic) (hf_deg : f.natDegree = 2) (hf_irr : Irreducible f)
    (hg : g.Monic) (hg_deg : g.natDegree = 3) (hg_irr : Irreducible g)
    {α β : E} (hα : aeval α f = 0) (hβ : aeval β g = 0) :
    IsIntegral ℤ α ∧ IsIntegral ℤ β ∧
      FiniteDimensional ℚ ℚ⟮α⟯ ∧ FiniteDimensional ℚ ℚ⟮β⟯ ∧ FiniteDimensional ℚ ℚ⟮α + β⟯ ∧
      Module.finrank ℚ ℚ⟮α⟯ = 2 ∧ Module.finrank ℚ ℚ⟮β⟯ = 3 ∧
      ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ ∧ ℚ⟮α⟯ ⊔ ℚ⟮β⟯ = ℚ⟮α + β⟯ ∧
      ℚ⟮α⟯ ≤ ℚ⟮α + β⟯ ∧ ℚ⟮β⟯ ≤ ℚ⟮α + β⟯ ∧ Module.finrank ℚ ℚ⟮α + β⟯ = 6 := by
  have hα_int := isIntegral_of_monic_aeval_eq_zero hf hα
  have hβ_int := isIntegral_of_monic_aeval_eq_zero hg hβ
  have hfd_a : FiniteDimensional ℚ ℚ⟮α⟯ :=
    IntermediateField.adjoin.finiteDimensional hα_int.tower_top
  have hfd_b : FiniteDimensional ℚ ℚ⟮β⟯ :=
    IntermediateField.adjoin.finiteDimensional hβ_int.tower_top
  have hfd_add : FiniteDimensional ℚ ℚ⟮α + β⟯ :=
    IntermediateField.adjoin.finiteDimensional (hα_int.add hβ_int).tower_top
  have hfin_a : Module.finrank ℚ ℚ⟮α⟯ = 2 :=
    (finrank_adjoin_of_monic_irreducible hf hf_irr hα).trans hf_deg
  have hfin_b : Module.finrank ℚ ℚ⟮β⟯ = 3 :=
    (finrank_adjoin_of_monic_irreducible hg hg_irr hβ).trans hg_deg
  have hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ :=
    linearDisjoint_of_coprime_finrank (by rw [hfin_a, hfin_b]; decide)
  have hsup : ℚ⟮α⟯ ⊔ ℚ⟮β⟯ = ℚ⟮α + β⟯ :=
    adjoin_sup_adjoin_eq_adjoin_add
      hα_int.tower_top.isAlgebraic hβ_int.tower_top.isAlgebraic hdisj
  have hfin_add : Module.finrank ℚ ℚ⟮α + β⟯ = 6 := by
    rw [← hsup, hdisj.finrank_sup, hfin_a, hfin_b]
  exact ⟨hα_int, hβ_int, hfd_a, hfd_b, hfd_add, hfin_a, hfin_b, hdisj, hsup,
    hsup ▸ le_sup_left, hsup ▸ le_sup_right, hfin_add⟩

end Helpers

/-! ### Counterexamples to the Unmodified Statement of Proposition 4.9 -/

section Counterexamples

/-- `S_3` Galois counterexample showing that `ℚ(α + β) / ℚ` being Galois of degree `2m`
(`m = 3`) does not imply that its degree-`m` subfield `ℚ(β)` is normal, nor does it preserve the
prime correspondence: for `α = i √3` (`f = X^2 + 3`), `β = 2^{1/3}` (`g = X^3 - 2`), `e = -1`,
`d = 1`, `p = 5`, `I ∩ ℤ[α]` contains `100 ≠ 0`, and `(1, 5)` divides `I` in `ℤ[α + β]`, yet
`ℤ[α]` has no norm-`5` first-degree primes. -/
theorem ex_prop_case6_s3_counterexample :
    let f : ℤ[X] := X ^ 2 + 3
    let g : ℤ[X] := X ^ 3 - 2
    Odd 3 ∧
      ∃ (α β : ℂ) (e d : ℤ) (p : ℕ),
        aeval α f = 0 ∧ aeval β g = 0 ∧
        IsIntegral ℤ α ∧ IsIntegral ℤ β ∧
        IsGalois ℚ ℚ⟮α + β⟯ ∧ Module.finrank ℚ ℚ⟮α + β⟯ = 2 * 3 ∧
        ℚ⟮α⟯ ≤ ℚ⟮α + β⟯ ∧ ℚ⟮β⟯ ≤ ℚ⟮α + β⟯ ∧
        Module.finrank ℚ ℚ⟮α⟯ = 2 ∧ Module.finrank ℚ ℚ⟮β⟯ = 3 ∧
        ¬ Normal ℚ ℚ⟮β⟯ ∧
        IsCoprime e d ∧ p.Prime ∧
        (∃ z ∈ Ideal.span {linearGen (α + β) e d},
          (z : ℂ) ∈ Algebra.adjoin ℤ ({α} : Set ℂ) ∧ z ≠ 0) ∧
        IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p 1) ∧
        Ideal.span {linearGen (α + β) e d} ≤ firstDegreePrimeIdeal (α + β) p 1 ∧
        (∀ r : ZMod p, ¬ IsFirstDegreePrime (firstDegreePrimeIdeal α p r)) := by
  let f : ℤ[X] := X ^ 2 + 3
  let g : ℤ[X] := X ^ 3 - 2
  let H : ℤ[X] := X ^ 6 + 9 * X ^ 4 - 4 * X ^ 3 + 27 * X ^ 2 + 36 * X + 31
  obtain ⟨hf, hf_deg, hf_irr⟩ := quad_monic_natDegree_irreducible (p := 5) (by decide) f 0 3
    (by simp [f]) (fun x ↦ by revert x; decide)
  obtain ⟨hg, hg_deg, hg_irr⟩ := cubic_monic_natDegree_irreducible (p := 7) (by decide) g 0 0 (-2)
    (by simp [g, sub_eq_add_neg]) (fun x ↦ by revert x; decide)
  let α : ℂ := Complex.I * Real.sqrt 3
  have hα_sq : α ^ 2 + 3 = 0 := by
    dsimp [α]
    have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    linear_combination (Real.sqrt 3 : ℂ) ^ 2 * Complex.I_sq - h3
  have hα : aeval α f = 0 := by simpa [f, map_ofNat] using hα_sq
  let gR : ℝ[X] := X ^ 3 - 2
  have hgR_cont : ContinuousOn (fun x : ℝ ↦ gR.eval x) (Set.Icc 1 2) := gR.continuous.continuousOn
  have hmem0 : (0 : ℝ) ∈ Set.Icc (gR.eval 1) (gR.eval 2) := by
    refine ⟨by simp [gR], ?_⟩
    simp only [gR, eval_sub, eval_pow, eval_X, eval_ofNat]; norm_num
  obtain ⟨β₀, ⟨hβ0_ge, _⟩, hβ0_ev⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hgR_cont hmem0
  have hβ0_cu : β₀ ^ 3 - 2 = 0 := by simpa [gR] using hβ0_ev
  let β : ℂ := (β₀ : ℂ)
  have hβ_cu : β ^ 3 - 2 = 0 := by dsimp [β]; exact_mod_cast hβ0_cu
  have hβ : aeval β g = 0 := by simpa [g, map_ofNat] using hβ_cu
  obtain ⟨hα_int, hβ_int, _, _, _, hfin_a, hfin_b, hdisj, hsup, hle_a, hle_b, _⟩ :=
    composite_degree_two_three_data hf hf_deg hf_irr hg hg_deg hg_irr hα hβ
  have hfin_add : Module.finrank ℚ ℚ⟮α + β⟯ = 2 * 3 := by
    rw [← hsup, hdisj.finrank_sup, hfin_a, hfin_b]
  have hgal : IsGalois ℚ ℚ⟮α + β⟯ := by
    rw [isGalois_iff]
    refine ⟨inferInstance, ?_⟩
    let K := ℚ⟮α + β⟯
    let αK : K := ⟨α, hle_a (IntermediateField.mem_adjoin_simple_self ℚ α)⟩
    let βK : K := ⟨β, hle_b (IntermediateField.mem_adjoin_simple_self ℚ β)⟩
    let ωK : K := (-1 + αK) / 2
    have hωK_sq : ωK ^ 2 + ωK + 1 = 0 := K.val.injective (by
      have hval : (ωK : ℂ) = (-1 + α) / 2 := by
        change (((-1 + αK) / 2 : K) : ℂ) = (-1 + α) / 2
        push_cast; rfl
      change (ωK : ℂ) ^ 2 + (ωK : ℂ) + 1 = 0
      rw [hval]; linear_combination hα_sq / 4)
    have hβK_cu : βK ^ 3 = 2 := K.val.injective (by
      rw [map_pow, map_ofNat]
      change β ^ 3 = 2
      linear_combination hβ_cu)
    let gQ : ℚ[X] := g.map (Int.castRingHom ℚ)
    have hCω : C ωK ^ 2 + C ωK + 1 = (0 : K[X]) := by
      rw [← C_pow, ← C_1, ← map_add, ← map_add, hωK_sq, C_0]
    have hCω3 : C ωK ^ 3 - 1 = (0 : K[X]) := by
      rw [← C_pow, ← C_1, ← map_sub, show ωK ^ 3 - 1 = (ωK - 1) * (ωK ^ 2 + ωK + 1) by ring,
        hωK_sq, mul_zero, C_0]
    have hCβ3 : C βK ^ 3 - 2 = (0 : K[X]) := by
      rw [← C_pow, ← C_ofNat, ← map_sub, hβK_cu, sub_self, C_0]
    have hfac : gQ.map (algebraMap ℚ K) =
        (X - C βK) * (X - C (ωK * βK)) * (X - C (ωK ^ 2 * βK)) := by
      simp only [gQ, g, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat, map_mul, C_pow]
      linear_combination (X ^ 2 * C βK - X * C βK ^ 2) * hCω -
        (X * C βK ^ 2 - C βK ^ 3) * hCω3 + hCβ3
    have hsplit_gQ : (gQ.map (algebraMap ℚ K)).Splits := hfac ▸
      ((Splits.X_sub_C βK).mul (Splits.X_sub_C (ωK * βK))).mul (Splits.X_sub_C (ωK ^ 2 * βK))
    have hgQ_ne : gQ ≠ 0 := (hg.map (Int.castRingHom ℚ)).ne_zero
    have hβ_root : βK ∈ gQ.rootSet K := (mem_rootSet_of_ne hgQ_ne).mpr (by
      rw [aeval_def, ← eval_map, hfac]; simp)
    have hωβ_root : ωK * βK ∈ gQ.rootSet K := (mem_rootSet_of_ne hgQ_ne).mpr (by
      rw [aeval_def, ← eval_map, hfac]; simp)
    have htop : Algebra.adjoin ℚ (gQ.rootSet K) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hβ_mem : βK ∈ Algebra.adjoin ℚ (gQ.rootSet K) := Algebra.subset_adjoin hβ_root
      have hωβ_mem : ωK * βK ∈ Algebra.adjoin ℚ (gQ.rootSet K) := Algebra.subset_adjoin hωβ_root
      have hω_eq : ωK = (ωK * βK) * ((1 / 2 : ℚ) • βK ^ 2) := by
        rw [Algebra.smul_def, eq_ratCast]
        calc
          ωK = ωK * (2 / 2 : K) := by norm_num
          _ = ωK * (βK ^ 3 / 2) := by rw [hβK_cu]
          _ = (ωK * βK) * ((1 / 2 : ℚ) * βK ^ 2) := by push_cast; ring
      have hω_mem : ωK ∈ Algebra.adjoin ℚ (gQ.rootSet K) :=
        hω_eq ▸ mul_mem hωβ_mem
          (Subalgebra.smul_mem (Algebra.adjoin ℚ (gQ.rootSet K)) (pow_mem hβ_mem 2) (1 / 2 : ℚ))
      have hα_mem : αK ∈ Algebra.adjoin ℚ (gQ.rootSet K) := by
        have hα_eq : αK = 2 * ωK + 1 := by dsimp [ωK]; ring
        exact hα_eq ▸ add_mem (mul_mem (ofNat_mem _ 2) hω_mem) (one_mem _)
      have hgen_mem : IntermediateField.AdjoinSimple.gen ℚ (α + β) ∈
          Algebra.adjoin ℚ (gQ.rootSet K) := by
        have hgen_eq : (IntermediateField.AdjoinSimple.gen ℚ (α + β) : K) = αK + βK :=
          Subtype.ext rfl
        exact hgen_eq ▸ add_mem hα_mem hβ_mem
      have hgen_top : Algebra.adjoin ℚ ({IntermediateField.AdjoinSimple.gen ℚ (α + β)} : Set K) =
          ⊤ := by
        rw [eq_top_iff]
        intro y _
        have hy : (y : ℂ) ∈ (ℚ⟮α + β⟯).toSubalgebra := y.2
        rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            ((hα_int.add hβ_int).tower_top.isAlgebraic),
          Algebra.adjoin_singleton_eq_range_aeval] at hy
        obtain ⟨P, hP⟩ := hy
        have hy_eq : y = aeval (IntermediateField.AdjoinSimple.gen ℚ (α + β)) P := by
          apply Subtype.ext
          change (y : ℂ) = (K.val) (aeval (IntermediateField.AdjoinSimple.gen ℚ (α + β)) P)
          rw [← aeval_algHom_apply K.val]
          exact hP.symm
        rw [hy_eq]
        exact aeval_mem_adjoin_singleton ℚ _
      have hsub : Algebra.adjoin ℚ ({IntermediateField.AdjoinSimple.gen ℚ (α + β)} : Set K) ≤
          Algebra.adjoin ℚ (gQ.rootSet K) :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr hgen_mem)
      exact hsub (hgen_top ▸ trivial)
    let _ : IsSplittingField ℚ K gQ := ⟨hsplit_gQ, htop⟩
    exact Normal.of_isSplittingField gQ
  have hnot_norm_b : ¬ Normal ℚ ℚ⟮β⟯ := by
    intro hnorm_b
    let gen : ℚ⟮β⟯ := IntermediateField.AdjoinSimple.gen ℚ β
    have hgen_min : minpoly ℚ gen = g.map (Int.castRingHom ℚ) := by
      have hmin_eq : minpoly ℚ (ℚ⟮β⟯.val gen) = minpoly ℚ gen :=
        minpoly.algebraMap_eq ℚ⟮β⟯.val.injective gen
      rw [← hmin_eq]
      change minpoly ℚ β = g.map (Int.castRingHom ℚ)
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ_int,
        ← minpoly_int_eq_of_monic_irreducible hg hg_irr hβ,
        Subsingleton.elim (algebraMap ℤ ℚ) (Int.castRingHom ℚ)]
    have hsplits_min : ((minpoly ℚ gen).map (algebraMap ℚ ℚ⟮β⟯)).Splits :=
      Normal.splits hnorm_b gen
    have hsplits : ((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ⟮β⟯)).Splits := by
      rwa [← hgen_min]
    have hgen_cu : gen ^ 3 = 2 := ℚ⟮β⟯.val.injective (by
      rw [map_pow, map_ofNat]
      change β ^ 3 = 2
      linear_combination hβ_cu)
    let q : (ℚ⟮β⟯)[X] := X ^ 2 + C gen * X + C (gen ^ 2)
    have hCgen : C gen ^ 3 - 2 = (0 : (ℚ⟮β⟯)[X]) := by
      rw [← C_pow, ← C_ofNat, ← map_sub, hgen_cu, sub_self, C_0]
    have hfac : (g.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ⟮β⟯) = (X - C gen) * q := by
      simp only [g, q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat, C_pow]
      linear_combination hCgen
    have hq_ne : q ≠ 0 := fun h0 ↦ by
      have hdeg := congrArg natDegree h0
      have hmon : q.Monic := by dsimp [q]; monicity!
      have hq2 : q.natDegree = 2 := by dsimp [q]; compute_degree!
      rw [hq2, natDegree_zero] at hdeg; omega
    have hq_split : q.Splits :=
      ((splits_mul (X_sub_C_ne_zero gen) hq_ne).mp (hfac ▸ hsplits)).2
    have hcard : q.roots.card = 2 := by
      rw [← hq_split.natDegree_eq_card_roots]
      dsimp [q]; compute_degree!
    obtain ⟨r, hr_mem⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < q.roots.card)
    have hr_ev : r ^ 2 + gen * r + gen ^ 2 = 0 := by
      have h := (mem_roots hq_ne).mp hr_mem
      simpa [q, IsRoot] using h
    let ιR : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
    have hle_R : ℚ⟮β⟯ ≤ IntermediateField.map ιR ⊤ :=
      IntermediateField.adjoin_simple_le_iff.mpr ⟨β₀, trivial, rfl⟩
    obtain ⟨r₀, -, hr₀⟩ := hle_R r.2
    have hC_eq : (r₀ : ℂ) ^ 2 + β * (r₀ : ℂ) + β ^ 2 = 0 := by
      have h := congrArg ℚ⟮β⟯.val hr_ev
      have hgen_val : ℚ⟮β⟯.val gen = β := rfl
      have hr_val : ℚ⟮β⟯.val r = (r₀ : ℂ) := hr₀.symm
      rw [map_add, map_add, map_pow, map_mul, map_pow, map_zero, hr_val, hgen_val] at h
      exact h
    have hR_eq : r₀ ^ 2 + β₀ * r₀ + β₀ ^ 2 = 0 := by
      apply Complex.ofReal_injective
      push_cast
      exact hC_eq
    nlinarith [sq_nonneg (2 * r₀ + β₀), hβ0_ge]
  have haev_H : aeval (α + β) H = 0 := by
    have h1 : (α + β) ^ 3 - 9 * (α + β) - 2 = (3 * (α + β) ^ 2 - 3) * α := by
      linear_combination (-2 * α - 3 * β) * hα_sq + hβ_cu
    have h1_sq : ((α + β) ^ 3 - 9 * (α + β) - 2) ^ 2 = (3 * (α + β) ^ 2 - 3) ^ 2 * α ^ 2 := by
      rw [h1]; ring
    have h0 : (α + β) ^ 6 + 9 * (α + β) ^ 4 - 4 * (α + β) ^ 3 +
        27 * (α + β) ^ 2 + 36 * (α + β) + 31 = 0 := by
      linear_combination h1_sq + (3 * (α + β) ^ 2 - 3) ^ 2 * hα_sq
    simpa [H, map_ofNat] using h0
  have hH_mon : H.Monic := by dsimp [H]; monicity!
  have hH_deg : H.natDegree = 6 := by dsimp [H]; compute_degree!
  obtain ⟨_, hmin_add⟩ := addResultant_and_minpoly_eq_of_aeval_add hf hf_irr hg hg_irr hα hβ hdisj
    hH_mon (by rw [hf_deg, hg_deg]; exact hH_deg) haev_H
  have hz_mem : (100 : ↥(Algebra.adjoin ℤ ({α + β} : Set ℂ))) ∈
      Ideal.span {linearGen (α + β) (-1) 1} := by
    let S := Algebra.adjoin ℤ ({α + β} : Set ℂ)
    let θA : S := ⟨α + β, Algebra.self_mem_adjoin_singleton ℤ (α + β)⟩
    refine Ideal.mem_span_singleton.mpr
      ⟨-(θA ^ 5 + θA ^ 4 + 10 * θA ^ 3 + 6 * θA ^ 2 + 33 * θA + 69), Subtype.ext ?_⟩
    have hH0 : (α + β) ^ 6 + 9 * (α + β) ^ 4 - 4 * (α + β) ^ 3 +
        27 * (α + β) ^ 2 + 36 * (α + β) + 31 = 0 := by
      simpa [H, map_ofNat] using haev_H
    change S.val 100 =
      S.val (linearGen (α + β) (-1) 1 *
        (-(θA ^ 5 + θA ^ 4 + 10 * θA ^ 3 + 6 * θA ^ 2 + 33 * θA + 69)))
    have hlin : S.val (linearGen (α + β) (-1) 1) = -1 + (α + β) := by
      change (linearGen (α + β) (-1) 1 : ℂ) = _
      rw [coe_linearGen]; push_cast; ring
    simp only [map_mul, map_neg, map_add, map_pow, map_ofNat, hlin]
    change (100 : ℂ) = (-1 + (α + β)) *
      (-((α + β) ^ 5 + (α + β) ^ 4 + 10 * (α + β) ^ 3 +
        6 * (α + β) ^ 2 + 33 * (α + β) + 69))
    linear_combination hH0
  have hz_ne0 : (100 : ↥(Algebra.adjoin ℤ ({α + β} : Set ℂ))) ≠ 0 := fun h0 ↦ by
    have h := congrArg (Algebra.adjoin ℤ ({α + β} : Set ℂ)).val h0
    rw [map_ofNat, map_zero] at h
    norm_num at h
  have hp5 : Nat.Prime 5 := by decide
  have ht1 : IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) 5 1) := by
    rw [isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα_int.add hβ_int) hp5 1, hmin_add]
    simp only [H, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    decide
  have hI_le : Ideal.span {linearGen (α + β) (-1) 1} ≤ firstDegreePrimeIdeal (α + β) 5 1 := by
    have h1_min := (isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα_int.add hβ_int) hp5 1).mp ht1
    rw [Ideal.span_singleton_le_iff_mem, linearGen_eq_aeval,
      aeval_mem_firstDegreePrimeIdeal_iff (hα_int.add hβ_int) hp5 h1_min]
    simp only [map_add, map_mul, map_intCast, aeval_X, eq_intCast]
    decide
  have hno_a : ∀ r : ZMod 5, ¬ IsFirstDegreePrime (firstDegreePrimeIdeal α 5 r) := fun r ↦ by
    rw [isFirstDegreePrime_iff_aeval_of_monic_irr hf hf_irr hα hp5 r]
    simp only [f, map_add, map_pow, aeval_X, map_ofNat]
    revert r; decide
  refine ⟨by decide, α, β, -1, 1, 5, hα, hβ, hα_int, hβ_int, hgal, hfin_add, hle_a, hle_b,
    hfin_a, hfin_b, hnot_norm_b, isCoprime_one_right, hp5,
    ⟨100, hz_mem, intCast_mem _ (100 : ℤ), hz_ne0⟩, ht1, hI_le, hno_a⟩

/-- Refutation of the unmodified statement of Proposition 4.9 when
normality of the degree-`m` subfield `ℚ(β)` is omitted. -/
theorem not_forall_prop_case6_s3 :
    ¬ ∀ (m : ℕ) (α β : ℂ) (e d : ℤ),
      Odd m → IsIntegral ℤ α → IsIntegral ℤ β →
      IsGalois ℚ ℚ⟮α + β⟯ → Module.finrank ℚ ℚ⟮α + β⟯ = 2 * m →
      ℚ⟮α⟯ ≤ ℚ⟮α + β⟯ → ℚ⟮β⟯ ≤ ℚ⟮α + β⟯ →
      Module.finrank ℚ ℚ⟮α⟯ = 2 → Module.finrank ℚ ℚ⟮β⟯ = m →
      IsCoprime e d →
      (¬ ∃ z ∈ Ideal.span {linearGen (α + β) e d},
        (z : ℂ) ∈ Algebra.adjoin ℤ ({α} : Set ℂ) ∧ z ≠ 0) ∨
        ∀ (p : ℕ) (t : ZMod p), p.Prime →
          IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p t) →
          Ideal.span {linearGen (α + β) e d} ≤ firstDegreePrimeIdeal (α + β) p t →
          ∃ r s : ZMod p, r + s = t ∧
            IsFirstDegreePrime (firstDegreePrimeIdeal α p r) ∧
            IsFirstDegreePrime (firstDegreePrimeIdeal β p s) ∧
            Ideal.span {subringGen α (minpoly ℤ β) e d} ≤ firstDegreePrimeIdeal α p r ∧
            Ideal.span {subringGen β (minpoly ℤ α) e d} ≤ firstDegreePrimeIdeal β p s := by
  intro hall
  obtain ⟨hm, α, β, e, d, p, _, _, hα_int, hβ_int, hgal, hfin_add, hle_a, hle_b, hfin_a, hfin_b,
    _, hcop, hp, hz, ht1, hI_le, hno_a⟩ := ex_prop_case6_s3_counterexample
  rcases hall 3 α β e d hm hα_int hβ_int hgal hfin_add hle_a hle_b hfin_a hfin_b hcop with
    hzero | hcorr
  · exact hzero hz
  · obtain ⟨r, _, _, hr, _⟩ := hcorr p 1 hp ht1 hI_le
    exact hno_a r hr

/-- Abelian degree-6 Galois counterexample showing that even when both subfields `ℚ(α)` and
`ℚ(β)` are normal and `I ∩ ℤ[α] ≠ (0)`, the correspondence of Proposition 4.9 still fails
if `p ∣ χ_α` in `ℤ[α]`: for `α = i` (`f = X^2 + 1`), `g = X^3 + X^2 - 2X - 1`, `e = -2`,
`d = 1`, `p = 13`, `χ_α = 13 α`, both `(5, 13) ∣ (χ_α)` and `(7, 13) ∣ (χ_β)` hold, `-169` is a
nonzero element of `I ∩ ℤ[α]`, and `(5 + 7, 13)` is a first-degree prime of `ℤ[α + β]`, yet
`I` is not contained in `(5 + 7, 13)`. -/
theorem ex_prop_case6_content_counterexample :
    let f : ℤ[X] := X ^ 2 + 1
    let g : ℤ[X] := X ^ 3 + X ^ 2 - 2 * X - 1
    Odd 3 ∧
      ∃ (α β : ℂ) (e d : ℤ) (p : ℕ),
        aeval α f = 0 ∧ aeval β g = 0 ∧
        IsIntegral ℤ α ∧ IsIntegral ℤ β ∧
        Normal ℚ ℚ⟮α⟯ ∧ Normal ℚ ℚ⟮β⟯ ∧
        IsGalois ℚ ℚ⟮α + β⟯ ∧ Module.finrank ℚ ℚ⟮α + β⟯ = 2 * 3 ∧
        ℚ⟮α⟯ ≤ ℚ⟮α + β⟯ ∧ ℚ⟮β⟯ ≤ ℚ⟮α + β⟯ ∧
        Module.finrank ℚ ℚ⟮α⟯ = 2 ∧ Module.finrank ℚ ℚ⟮β⟯ = 3 ∧
        IsCoprime e d ∧ p.Prime ∧
        (∃ z ∈ Ideal.span {linearGen (α + β) e d},
          (z : ℂ) ∈ Algebra.adjoin ℤ ({α} : Set ℂ) ∧ z ≠ 0) ∧
        (subringGen α g e d : ℂ) = 13 * α ∧
        (∀ z : ↥(Algebra.adjoin ℤ ({α} : Set ℂ)),
          (∃ w ∈ Ideal.span {linearGen (α + β) e d}, (z : ℂ) = (w : ℂ)) →
            z ∈ Ideal.span {subringGen α g e d}) ∧
        IsFirstDegreePrime (firstDegreePrimeIdeal α p 5) ∧
        Ideal.span {subringGen α g e d} ≤ firstDegreePrimeIdeal α p 5 ∧
        IsFirstDegreePrime (firstDegreePrimeIdeal β p 7) ∧
        Ideal.span {subringGen β f e d} ≤ firstDegreePrimeIdeal β p 7 ∧
        IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p (5 + 7)) ∧
        ¬ (Ideal.span {linearGen (α + β) e d} ≤
          firstDegreePrimeIdeal (α + β) p (5 + 7)) := by
  let f : ℤ[X] := X ^ 2 + 1
  let g : ℤ[X] := X ^ 3 + X ^ 2 - 2 * X - 1
  let H : ℤ[X] := X ^ 6 + 2 * X ^ 5 - 2 * X ^ 3 + 7 * X ^ 2 + 8 * X + 13
  obtain ⟨hf, hf_deg, hf_irr⟩ := quad_monic_natDegree_irreducible (p := 3) (by decide) f 0 1
    (by simp [f]) (fun x ↦ by revert x; decide)
  obtain ⟨hg, hg_deg, hg_irr⟩ := cubic_monic_natDegree_irreducible (p := 2) (by decide)
    g 1 (-2) (-1) (by simp [g, sub_eq_add_neg]) (fun x ↦ by revert x; decide)
  let α : ℂ := Complex.I
  have hα_sq : α ^ 2 + 1 = 0 := by linear_combination Complex.I_sq
  have hα : aeval α f = 0 := by simpa [f] using hα_sq
  obtain ⟨β, hβ⟩ := exists_complex_root_of_monic_pos hg (by omega)
  have hβ_cu : β ^ 3 + β ^ 2 - 2 * β - 1 = 0 := by simpa [g, map_ofNat] using hβ
  obtain ⟨hα_int, hβ_int, _, _, _, hfin_a, hfin_b, hdisj, hsup, hle_a, hle_b, _⟩ :=
    composite_degree_two_three_data hf hf_deg hf_irr hg hg_deg hg_irr hα hβ
  have hnorm_a : Normal ℚ ℚ⟮α⟯ :=
    let _ : Algebra.IsQuadraticExtension ℚ ℚ⟮α⟯ := ⟨hfin_a⟩
    inferInstance
  have hnorm_b : Normal ℚ ℚ⟮β⟯ := by
    let gen : ℚ⟮β⟯ := IntermediateField.AdjoinSimple.gen ℚ β
    have hgen_cu : gen ^ 3 + gen ^ 2 - 2 * gen - 1 = 0 := ℚ⟮β⟯.val.injective (by
      rw [map_sub, map_sub, map_add, map_pow, map_pow, map_mul, map_ofNat, map_one, map_zero]
      exact hβ_cu)
    have hfac : (g.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ⟮β⟯) =
        (X - C gen) * (X - C (gen ^ 2 - 2)) * (X - C (-gen ^ 2 - gen + 1)) := by
      simp only [g, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_mul, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one]
      have hfac' : (X - C gen) * (X - C (gen ^ 2 - 2)) * (X - C (-gen ^ 2 - gen + 1)) -
          (X ^ 3 + X ^ 2 - 2 * X - 1) =
          (-C gen * X + (C gen ^ 2 - 1)) * (C gen ^ 3 + C gen ^ 2 - 2 * C gen - 1) := by
        simp only [map_add, map_sub, map_neg, map_pow, map_ofNat, map_one]
        ring
      have hCgen : C gen ^ 3 + C gen ^ 2 - 2 * C gen - 1 = (0 : (ℚ⟮β⟯)[X]) := by
        have h := congrArg C hgen_cu
        simpa only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_one, map_zero] using h
      rw [hCgen, mul_zero] at hfac'
      exact (sub_eq_zero.mp hfac').symm
    exact normal_of_monic_aeval_splits hg hβ (hfac ▸
      ((Splits.X_sub_C gen).mul (Splits.X_sub_C (gen ^ 2 - 2))).mul
        (Splits.X_sub_C (-gen ^ 2 - gen + 1)))
  have hfin_add : Module.finrank ℚ ℚ⟮α + β⟯ = 2 * 3 := by
    rw [← hsup, hdisj.finrank_sup, hfin_a, hfin_b]
  have hgal : IsGalois ℚ ℚ⟮α + β⟯ := by
    rw [isGalois_iff]
    refine ⟨inferInstance, ?_⟩
    rw [← hsup]
    exact inferInstance
  have haev_H : aeval (α + β) H = 0 := by
    let θ := α + β
    have h1 : θ ^ 3 + θ ^ 2 - 5 * θ - 2 = (3 * θ ^ 2 + 2 * θ - 3) * α := by
      dsimp [θ]
      linear_combination (-2 * α - 3 * β - 1) * hα_sq + hβ_cu
    have h1_sq : (θ ^ 3 + θ ^ 2 - 5 * θ - 2) ^ 2 = (3 * θ ^ 2 + 2 * θ - 3) ^ 2 * α ^ 2 := by
      rw [h1]; ring
    have h0 : θ ^ 6 + 2 * θ ^ 5 - 2 * θ ^ 3 + 7 * θ ^ 2 + 8 * θ + 13 = 0 := by
      linear_combination h1_sq + (3 * θ ^ 2 + 2 * θ - 3) ^ 2 * hα_sq
    simpa [H, θ, map_ofNat] using h0
  have hH_mon : H.Monic := by dsimp [H]; monicity!
  have hH_deg : H.natDegree = 6 := by dsimp [H]; compute_degree!
  obtain ⟨_, hmin_add⟩ := addResultant_and_minpoly_eq_of_aeval_add hf hf_irr hg hg_irr hα hβ hdisj
    hH_mon (by rw [hf_deg, hg_deg]; exact hH_deg) haev_H
  have hz_mem : (-169 : ↥(Algebra.adjoin ℤ ({α + β} : Set ℂ))) ∈
      Ideal.span {linearGen (α + β) (-2) 1} := by
    let S := Algebra.adjoin ℤ ({α + β} : Set ℂ)
    let θA : S := ⟨α + β, Algebra.self_mem_adjoin_singleton ℤ (α + β)⟩
    refine Ideal.mem_span_singleton.mpr
      ⟨θA ^ 5 + 4 * θA ^ 4 + 8 * θA ^ 3 + 14 * θA ^ 2 + 35 * θA + 78, Subtype.ext ?_⟩
    have hH0 : (α + β) ^ 6 + 2 * (α + β) ^ 5 - 2 * (α + β) ^ 3 +
        7 * (α + β) ^ 2 + 8 * (α + β) + 13 = 0 := by
      simpa [H, map_ofNat] using haev_H
    change S.val (-169) =
      S.val (linearGen (α + β) (-2) 1 *
        (θA ^ 5 + 4 * θA ^ 4 + 8 * θA ^ 3 + 14 * θA ^ 2 + 35 * θA + 78))
    have hlin : S.val (linearGen (α + β) (-2) 1) = -2 + (α + β) := by
      change (linearGen (α + β) (-2) 1 : ℂ) = _
      rw [coe_linearGen]; push_cast; ring
    simp only [map_mul, map_neg, map_add, map_pow, map_ofNat, hlin]
    change (-169 : ℂ) = (-2 + (α + β)) *
      ((α + β) ^ 5 + 4 * (α + β) ^ 4 + 8 * (α + β) ^ 3 +
        14 * (α + β) ^ 2 + 35 * (α + β) + 78)
    linear_combination -hH0
  have hz_ne0 : (-169 : ↥(Algebra.adjoin ℤ ({α + β} : Set ℂ))) ≠ 0 := fun h0 ↦ by
    have h := congrArg (Algebra.adjoin ℤ ({α + β} : Set ℂ)).val h0
    rw [map_neg, map_ofNat, map_zero] at h
    norm_num at h
  have hχ_a : (subringGen α g (-2) 1 : ℂ) = 13 * α := by
    have hg_C : g = X ^ 3 + X ^ 2 + C (-2) * X + C (-1) := by
      simp only [g, map_neg, map_ofNat, map_one]; ring
    have hc3 : g.coeff 3 = 1 := by
      rw [hg_C]; simp [coeff_X_pow, coeff_one, coeff_X_of_ne_one (by decide : (3 : ℕ) ≠ 1)]
    have hc2 : g.coeff 2 = 1 := by
      rw [hg_C]; simp [coeff_X_pow, coeff_one, coeff_X_of_ne_one (by decide : (2 : ℕ) ≠ 1)]
    have hc1 : g.coeff 1 = -2 := by rw [hg_C]; simp [coeff_X_pow, coeff_one]
    have hc0 : g.coeff 0 = -1 := by
      rw [hg_C]; simp [coeff_X_pow, coeff_X_of_ne_one (by decide : (0 : ℕ) ≠ 1)]
    rw [coe_subringGen, hg_deg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl, Nat.sub_self,
      hc3, hc2, hc1, hc0]
    push_cast; linear_combination (α - 7) * hα_sq
  have hcop : IsCoprime (-2 : ℤ) 1 := isCoprime_one_right
  have hinter : ∀ z : ↥(Algebra.adjoin ℤ ({α} : Set ℂ)),
      (∃ w ∈ Ideal.span {linearGen (α + β) (-2) 1}, (z : ℂ) = (w : ℂ)) →
        z ∈ Ideal.span {subringGen α g (-2) 1} := fun z hz ↦ by
    rw [minpoly_int_eq_of_monic_irreducible hg hg_irr hβ]
    exact mem_span_subringGen_of_mem_span_linearGen hβ_int hdisj hcop hz
  have hp13 : Nat.Prime 13 := by decide
  have hr5 : IsFirstDegreePrime (firstDegreePrimeIdeal α 13 5) := by
    rw [isFirstDegreePrime_iff_aeval_of_monic_irr hf hf_irr hα hp13 5]
    simp only [f, map_add, map_pow, aeval_X, map_one]; decide
  have hs7 : IsFirstDegreePrime (firstDegreePrimeIdeal β 13 7) := by
    rw [isFirstDegreePrime_iff_aeval_of_monic_irr hg hg_irr hβ hp13 7]
    simp only [g, map_sub, map_add, map_pow, map_mul, aeval_X, map_ofNat, map_one]; decide
  have hIα_le : Ideal.span {subringGen α g (-2) 1} ≤ firstDegreePrimeIdeal α 13 5 := by
    rw [Ideal.span_singleton_le_iff_mem]
    have hmem : subringGen α g (-2) 1 = (13 : _) * ⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :=
      Subtype.ext (by
        trans (13 * α : ℂ)
        · exact hχ_a
        · have h := map_mul (Algebra.adjoin ℤ ({α} : Set ℂ)).val
            (13 : ↥(Algebra.adjoin ℤ ({α} : Set ℂ))) ⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩
          rw [map_ofNat] at h
          exact h.symm)
    rw [hmem]
    exact Ideal.mul_mem_right _ _ (natCast_mem_firstDegreePrimeIdeal α 13 5)
  have hIβ_le : Ideal.span {subringGen β f (-2) 1} ≤ firstDegreePrimeIdeal β 13 7 := by
    have hs7_min := (isFirstDegreePrime_firstDegreePrimeIdeal_iff hβ_int hp13 7).mp hs7
    rw [Ideal.span_singleton_le_iff_mem, subringGen_eq_aeval_chiPoly,
      aeval_mem_firstDegreePrimeIdeal_iff hβ_int hp13 hs7_min,
      aeval_chiPoly_zmod_eq_mul_aeval_shiftMap f hp13 (by decide : ((1 : ℤ) : ZMod 13) ≠ 0) 7]
    have hφ7 : shiftMap (-2) 1 13 7 = 8 := by
      rw [shiftMap_apply, Int.cast_one, ZMod.inv_one, Int.cast_neg, Int.cast_ofNat, mul_neg,
        one_mul, sub_neg_eq_add]
      decide
    rw [hφ7, show aeval (8 : ZMod 13) f = 0 by
      simp only [f, map_add, map_pow, aeval_X, map_one]; decide, mul_zero]
  have hcomb : IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) 13 (5 + 7)) :=
    isFirstDegreePrime_combination hα_int hβ_int hdisj hp13 hr5 hs7
  have hnot_le : ¬ (Ideal.span {linearGen (α + β) (-2) 1} ≤
      firstDegreePrimeIdeal (α + β) 13 (5 + 7)) := by
    intro hle
    have ht_min :=
      (isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα_int.add hβ_int) hp13 (5 + 7)).mp hcomb
    have hmem : linearGen (α + β) (-2) 1 ∈ firstDegreePrimeIdeal (α + β) 13 (5 + 7) :=
      hle (Ideal.mem_span_singleton_self _)
    rw [linearGen_eq_aeval, aeval_mem_firstDegreePrimeIdeal_iff (hα_int.add hβ_int) hp13 ht_min]
      at hmem
    revert hmem
    simp only [map_add, map_mul, map_intCast, aeval_X, eq_intCast]
    decide
  have h169_mem : ((-169 : ↥(Algebra.adjoin ℤ ({α + β} : Set ℂ))) : ℂ) ∈
      Algebra.adjoin ℤ ({α} : Set ℂ) := by
    rw [show ((-169 : ↥(Algebra.adjoin ℤ ({α + β} : Set ℂ))) : ℂ) = ((-169 : ℤ) : ℂ) by
      change (Algebra.adjoin ℤ ({α + β} : Set ℂ)).val (-169) = _
      rw [map_neg, map_ofNat]; norm_num]
    exact intCast_mem _ (-169 : ℤ)
  exact ⟨by decide, α, β, -2, 1, 13, hα, hβ, hα_int, hβ_int, hnorm_a, hnorm_b, hgal, hfin_add,
    hle_a, hle_b, hfin_a, hfin_b, hcop, hp13,
    ⟨-169, hz_mem, h169_mem, hz_ne0⟩,
    hχ_a, hinter, hr5, hIα_le, hs7, hIβ_le, hcomb, hnot_le⟩

/-- Refutation of the unmodified statement of Proposition 4.9 even when
both `ℚ(α)` and `ℚ(β)` are normal and `I ∩ ℤ[α] ≠ (0)`, whenever `p ∣ χ_α` in `ℤ[α]` is not
excluded. -/
theorem not_forall_prop_case6_ideal_le :
    ¬ ∀ (m : ℕ) (α β : ℂ) (e d : ℤ),
      Odd m → IsIntegral ℤ α → IsIntegral ℤ β →
      Normal ℚ ℚ⟮α⟯ → Normal ℚ ℚ⟮β⟯ →
      IsGalois ℚ ℚ⟮α + β⟯ → Module.finrank ℚ ℚ⟮α + β⟯ = 2 * m →
      ℚ⟮α⟯ ≤ ℚ⟮α + β⟯ → ℚ⟮β⟯ ≤ ℚ⟮α + β⟯ →
      Module.finrank ℚ ℚ⟮α⟯ = 2 → Module.finrank ℚ ℚ⟮β⟯ = m →
      IsCoprime e d →
      (¬ ∃ z ∈ Ideal.span {linearGen (α + β) e d},
        (z : ℂ) ∈ Algebra.adjoin ℤ ({α} : Set ℂ) ∧ z ≠ 0) ∨
        ∀ (p : ℕ) (t : ZMod p), p.Prime →
          (IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p t) ∧
              Ideal.span {linearGen (α + β) e d} ≤ firstDegreePrimeIdeal (α + β) p t ↔
            ∃ r s : ZMod p, r + s = t ∧
              IsFirstDegreePrime (firstDegreePrimeIdeal α p r) ∧
              IsFirstDegreePrime (firstDegreePrimeIdeal β p s) ∧
              Ideal.span {subringGen α (minpoly ℤ β) e d} ≤ firstDegreePrimeIdeal α p r ∧
              Ideal.span {subringGen β (minpoly ℤ α) e d} ≤ firstDegreePrimeIdeal β p s) := by
  intro hall
  obtain ⟨hm, α, β, e, d, p, hα, hβ, hα_int, hβ_int, hnorm_a, hnorm_b, hgal, hfin_add, hle_a,
    hle_b, hfin_a, hfin_b, hcop, hp, hz, _, _, hr5, hIα_le, hs7, hIβ_le, _, hnot_le⟩ :=
    ex_prop_case6_content_counterexample
  rcases hall 3 α β e d hm hα_int hβ_int hnorm_a hnorm_b hgal hfin_add hle_a hle_b hfin_a hfin_b
      hcop with hzero | hiff
  · exact hzero hz
  · obtain ⟨hf, -, hf_irr⟩ := quad_monic_natDegree_irreducible (p := 3) (by decide)
      (X ^ 2 + 1 : ℤ[X]) 0 1 (by simp) (fun x ↦ by revert x; decide)
    obtain ⟨hg, -, hg_irr⟩ := cubic_monic_natDegree_irreducible (p := 2) (by decide)
      (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X]) 1 (-2) (-1)
      (by simp [sub_eq_add_neg]) (fun x ↦ by revert x; decide)
    have hIβ_le' :
        Ideal.span {subringGen β (minpoly ℤ α) e d} ≤ firstDegreePrimeIdeal β p 7 := by
      rwa [← minpoly_int_eq_of_monic_irreducible hf hf_irr hα]
    have hIα_le' :
        Ideal.span {subringGen α (minpoly ℤ β) e d} ≤ firstDegreePrimeIdeal α p 5 := by
      rwa [← minpoly_int_eq_of_monic_irreducible hg hg_irr hβ]
    exact hnot_le ((hiff p (5 + 7) hp).mpr ⟨5, 7, rfl, hr5, hs7, hIα_le', hIβ_le'⟩).2

end Counterexamples

/-! ### Sharp Prime-Local and Global Repairs of Proposition 4.9 -/

section SharpRepairs

/-- Any degree-2 field extension `K / F` is automatically normal over `F`. -/
theorem normal_of_finrank_eq_two {F K : Type*} [Field F] [Field K] [Algebra F K]
    (hfin : Module.finrank F K = 2) : Normal F K :=
  let _ : Algebra.IsQuadraticExtension F K := ⟨hfin⟩
  inferInstance

/-- Sharp prime-local repair of Proposition 4.9: when `m` is odd,
`[ℚ(α) : ℚ] = 2`, `[ℚ(β) : ℚ] = m`, `ℚ(β) / ℚ` is normal, `e` and `d` are coprime, and `p` is
a prime not dividing `χ_α` in `ℤ[α]`, then `(p, (α + β) - t)` is a first-degree prime of
`ℤ[α + β]` containing `I = (e + d(α + β)) ℤ[α + β]` if and only if it is a combination of
first-degree primes `(p, α - r)` containing `(χ_α) ℤ[α]` and `(p, β - s)` containing
`(χ_β) ℤ[β]`. -/
theorem prop_case6_iff_of_not_dvd_chi {E : Type*} [Field E] [CharZero E]
    {α β : E} (hα : IsIntegral ℤ α) (hβ : IsIntegral ℤ β)
    {m : ℕ} (hm : Odd m) (hfin_a : Module.finrank ℚ ℚ⟮α⟯ = 2)
    (hfin_b : Module.finrank ℚ ℚ⟮β⟯ = m) (hnorm_b : Normal ℚ ℚ⟮β⟯)
    {e d : ℤ} (hcop : IsCoprime e d) {p : ℕ} (hp : p.Prime)
    (hnot_dvd : subringGen α (minpoly ℤ β) e d ∉
      Ideal.span {(p : ↥(Algebra.adjoin ℤ ({α} : Set E)))})
    (t : ZMod p) :
    (IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p t) ∧
        Ideal.span {linearGen (α + β) e d} ≤ firstDegreePrimeIdeal (α + β) p t) ↔
      ∃ r s : ZMod p, r + s = t ∧
        IsFirstDegreePrime (firstDegreePrimeIdeal α p r) ∧
        IsFirstDegreePrime (firstDegreePrimeIdeal β p s) ∧
        Ideal.span {subringGen α (minpoly ℤ β) e d} ≤ firstDegreePrimeIdeal α p r ∧
        Ideal.span {subringGen β (minpoly ℤ α) e d} ≤ firstDegreePrimeIdeal β p s := by
  let _ : Fact p.Prime := ⟨hp⟩
  have _ : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα.tower_top
  have _ : FiniteDimensional ℚ ℚ⟮β⟯ := IntermediateField.adjoin.finiteDimensional hβ.tower_top
  have hnorm_a : Normal ℚ ℚ⟮α⟯ := normal_of_finrank_eq_two hfin_a
  have hcop_deg : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  have hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ :=
    linearDisjoint_of_coprime_finrank (by rw [hfin_a, hfin_b]; exact hcop_deg)
  let f := minpoly ℤ α
  let g := minpoly ℤ β
  have hf_mon : f.Monic := minpoly.monic hα
  have hf_irr : Irreducible f := minpoly.irreducible hα
  have hg_mon : g.Monic := minpoly.monic hβ
  have hg_irr : Irreducible g := minpoly.irreducible hβ
  have hf_deg : f.natDegree = 2 := by
    dsimp [f]
    rw [← hf_mon.natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα,
      ← IntermediateField.adjoin.finrank hα.tower_top, hfin_a]
  have hg_deg : g.natDegree = m := by
    dsimp [g]
    rw [← hg_mon.natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ,
      ← IntermediateField.adjoin.finrank hβ.tower_top, hfin_b]
  refine ⟨fun ⟨ht, hI⟩ ↦ ?_, fun ⟨r, s, hsum, hr, hs, hIα, hIβ⟩ ↦ ?_⟩
  · have hcomb := exists_combination_of_normal_of_coprime hf_mon hf_irr hg_mon hg_irr
      (minpoly.aeval ℤ α) (minpoly.aeval ℤ β) (by rw [hf_deg, hg_deg]; exact hcop_deg)
      hnorm_a hnorm_b hp ht
    rw [exists_isFirstDegreeCombination_firstDegreePrimeIdeal_iff hα hβ hdisj hp t] at hcomb
    obtain ⟨r, s, hr, hs, hsum⟩ := hcomb
    obtain ⟨hIα, hIβ⟩ :=
      span_subringGen_le_of_span_linearGen_le_combination hα hβ e d hp ht hI hr hs hsum
    exact ⟨r, s, hsum, hr, hs, hIα, hIβ⟩
  · have hnot_exc : ¬ IsExceptionalDivisibilityPair f g e d p r s := by
      intro hexc
      rw [isExceptionalDivisibilityPair_def] at hexc
      obtain ⟨_, _, hφs_f, hφs_ne⟩ := hexc
      have hr_root := (isFirstDegreePrime_firstDegreePrimeIdeal_iff hα hp r).mp hr
      have hs_root := (isFirstDegreePrime_firstDegreePrimeIdeal_iff hβ hp s).mp hs
      have hm_pos : 0 < g.natDegree := by rw [hg_deg]; exact hm.pos
      have hχ_r : aeval r (chiPoly g e d) = 0 := by
        have hmem := hIα (Ideal.mem_span_singleton_self _)
        rwa [subringGen_eq_aeval_chiPoly,
          aeval_mem_firstDegreePrimeIdeal_iff hα hp hr_root] at hmem
      have hd_ne : (d : ZMod p) ≠ 0 :=
        intCast_zmod_ne_zero_of_aeval_chiPoly_eq_zero hg_mon hm_pos hcop hp hχ_r
      let r' := shiftMap e d p s
      have hχ_r' : aeval r' (chiPoly g e d) = 0 := by
        rw [aeval_chiPoly_zmod_eq_mul_aeval_shiftMap g hp hd_ne r']
        have hss : shiftMap e d p r' = s := shiftMap_shiftMap e d p s
        rw [hss, hs_root, mul_zero]
      let R : ℤ[X] := chiPoly g e d %ₘ f
      have hf_ne1 : f ≠ 1 := fun h1 ↦ by simp [h1] at hf_deg
      have hR_deg : R.natDegree ≤ 1 := by
        have hlt : R.natDegree < f.natDegree :=
          natDegree_modByMonic_lt (chiPoly g e d) hf_mon hf_ne1
        rw [hf_deg] at hlt
        exact Nat.lt_succ_iff.mp hlt
      obtain ⟨b, a, hR_eq⟩ := exists_eq_X_add_C_of_natDegree_le_one hR_deg
      have hdiv_mod : R + f * (chiPoly g e d /ₘ f) = chiPoly g e d :=
        modByMonic_add_div (chiPoly g e d) f
      have haev_R_r : aeval r R = 0 := by
        have h := congrArg (aeval r) hdiv_mod
        rw [map_add, map_mul, hr_root, zero_mul, add_zero] at h
        exact h.trans hχ_r
      have haev_R_r' : aeval r' R = 0 := by
        have h := congrArg (aeval r') hdiv_mod
        rw [map_add, map_mul, hφs_f, zero_mul, add_zero] at h
        exact h.trans hχ_r'
      have heq_r : (b : ZMod p) * r + (a : ZMod p) = 0 := by
        simpa [hR_eq, map_add, map_mul, aeval_X, aeval_C, eq_intCast] using haev_R_r
      have heq_r' : (b : ZMod p) * r' + (a : ZMod p) = 0 := by
        simpa [hR_eq, map_add, map_mul, aeval_X, aeval_C, eq_intCast] using haev_R_r'
      have hsub_rr' : (b : ZMod p) * (r' - r) = 0 := by linear_combination heq_r' - heq_r
      have hrr'_ne : r' - r ≠ 0 := sub_ne_zero.mpr hφs_ne
      have hb0 : (b : ZMod p) = 0 := (mul_eq_zero.mp hsub_rr').resolve_right hrr'_ne
      have ha0 : (a : ZMod p) = 0 := by linear_combination heq_r - r * hb0
      obtain ⟨b', hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
      obtain ⟨a', ha'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
      apply hnot_dvd
      rw [Ideal.mem_span_singleton]
      let A := ↥(Algebra.adjoin ℤ ({α} : Set E))
      refine ⟨(b' : A) * ⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ + (a' : A), Subtype.ext ?_⟩
      have hχ_eq : (subringGen α g e d : E) = aeval α R := by
        rw [subringGen_eq_aeval_chiPoly]
        have h := congrArg (aeval α) hdiv_mod
        rw [map_add, map_mul, minpoly.aeval ℤ α, zero_mul, add_zero] at h
        exact h.symm
      rw [hχ_eq, hR_eq, map_add, map_mul, aeval_X, aeval_C, aeval_C, eq_intCast, eq_intCast,
        hb', ha']
      have hrhs : (((p : A) * ((b' : A) * ⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ + (a' : A)) :
          A) : E) = ((p : ℤ) : E) * ((b' : E) * α + (a' : E)) := by
        trans (Algebra.adjoin ℤ ({α} : Set E)).val
          ((p : A) * ((b' : A) * ⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ + (a' : A)))
        · rfl
        · push_cast; rfl
      rw [hrhs]
      push_cast; ring
    obtain ⟨_, hcomb, hle⟩ := span_linearGen_le_combination_of_not_exceptional hα hβ hdisj
      hcop hp hr hs hIα hIβ hnot_exc
    exact hsum ▸ ⟨hcomb, hle⟩

/-- Global sharp repair of Proposition 4.9: when `m` is odd,
`[ℚ(α) : ℚ] = 2`, `[ℚ(β) : ℚ] = m`, `ℚ(β) / ℚ` is normal, `e` and `d` are coprime, no rational
prime divides `χ_α` in `ℤ[α]`, and `ℤ[α + β] = ℤ[α, β]`, then `I ∩ ℤ[α] = (χ_α) ℤ[α]`,
`I ∩ ℤ[β] = (χ_β) ℤ[β]`, and for every prime `p` and `t : ZMod p` the first-degree primes
`(p, (α + β) - t)` containing `I` are precisely the combinations of first-degree primes
`(p, α - r)` containing `I ∩ ℤ[α]` and `(p, β - s)` containing `I ∩ ℤ[β]`. -/
theorem prop_case6_global_iff {E : Type*} [Field E] [CharZero E]
    {α β : E} (hα : IsIntegral ℤ α) (hβ : IsIntegral ℤ β)
    {m : ℕ} (hm : Odd m) (hfin_a : Module.finrank ℚ ℚ⟮α⟯ = 2)
    (hfin_b : Module.finrank ℚ ℚ⟮β⟯ = m) (hnorm_b : Normal ℚ ℚ⟮β⟯)
    {e d : ℤ} (hcop : IsCoprime e d)
    (hnot_dvd : ∀ p : ℕ, p.Prime → subringGen α (minpoly ℤ β) e d ∉
      Ideal.span {(p : ↥(Algebra.adjoin ℤ ({α} : Set E)))})
    (hadj : Algebra.adjoin ℤ ({α + β} : Set E) = Algebra.adjoin ℤ ({α, β} : Set E)) :
    let hsub_a : Algebra.adjoin ℤ ({α} : Set E) ≤ Algebra.adjoin ℤ ({α + β} : Set E) :=
      hadj ▸ Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert α {β}))
    let hsub_b : Algebra.adjoin ℤ ({β} : Set E) ≤ Algebra.adjoin ℤ ({α + β} : Set E) :=
      hadj ▸ Algebra.adjoin_mono
        (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem α (Set.mem_singleton β)))
    let I : Ideal ↥(Algebra.adjoin ℤ ({α + β} : Set E)) := Ideal.span {linearGen (α + β) e d}
    let Iα : Ideal ↥(Algebra.adjoin ℤ ({α} : Set E)) :=
      I.comap (Subalgebra.inclusion hsub_a).toRingHom
    let Iβ : Ideal ↥(Algebra.adjoin ℤ ({β} : Set E)) :=
      I.comap (Subalgebra.inclusion hsub_b).toRingHom
    Iα = Ideal.span {subringGen α (minpoly ℤ β) e d} ∧
      Iβ = Ideal.span {subringGen β (minpoly ℤ α) e d} ∧
      ∀ (p : ℕ) (t : ZMod p), p.Prime →
        (IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p t) ∧
            I ≤ firstDegreePrimeIdeal (α + β) p t ↔
          ∃ r s : ZMod p, r + s = t ∧
            IsFirstDegreePrime (firstDegreePrimeIdeal α p r) ∧
            IsFirstDegreePrime (firstDegreePrimeIdeal β p s) ∧
            Iα ≤ firstDegreePrimeIdeal α p r ∧ Iβ ≤ firstDegreePrimeIdeal β p s) := by
  have _ : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα.tower_top
  have _ : FiniteDimensional ℚ ℚ⟮β⟯ := IntermediateField.adjoin.finiteDimensional hβ.tower_top
  have hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ := linearDisjoint_of_coprime_finrank
    (by rw [hfin_a, hfin_b]; exact Nat.coprime_two_left.mpr hm)
  have hsub_a : Algebra.adjoin ℤ ({α} : Set E) ≤ Algebra.adjoin ℤ ({α + β} : Set E) :=
    hadj ▸ Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert α {β}))
  have hsub_b : Algebra.adjoin ℤ ({β} : Set E) ≤ Algebra.adjoin ℤ ({α + β} : Set E) :=
    hadj ▸ Algebra.adjoin_mono
      (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem α (Set.mem_singleton β)))
  have hIα_eq : (Ideal.span {linearGen (α + β) e d}).comap
      (Subalgebra.inclusion hsub_a).toRingHom = Ideal.span {subringGen α (minpoly ℤ β) e d} :=
    comap_span_linearGen_eq_span_subringGen_of_adjoin_eq hβ hdisj hcop hadj hsub_a
  have hIβ_eq : (Ideal.span {linearGen (α + β) e d}).comap
      (Subalgebra.inclusion hsub_b).toRingHom = Ideal.span {subringGen β (minpoly ℤ α) e d} := by
    have hadj' : Algebra.adjoin ℤ ({β + α} : Set E) = Algebra.adjoin ℤ ({β, α} : Set E) := by
      simpa only [add_comm β α, Set.pair_comm β α] using hadj
    have hsub_b' : Algebra.adjoin ℤ ({β} : Set E) ≤ Algebra.adjoin ℤ ({β + α} : Set E) := by
      simpa only [add_comm β α] using hsub_b
    have hcom := comap_span_linearGen_eq_span_subringGen_of_adjoin_eq hα hdisj.symm hcop
      hadj' hsub_b'
    have hcongr : (Ideal.span {linearGen (β + α) e d}).comap
        (Subalgebra.inclusion hsub_b').toRingHom =
        (Ideal.span {linearGen (α + β) e d}).comap (Subalgebra.inclusion hsub_b).toRingHom := by
      ext z
      simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨⟨(u : E), by simpa only [add_comm α β] using u.2⟩, Subtype.ext ?_⟩
        have h := congrArg Subtype.val hu
        simpa [add_comm α β, coe_linearGen] using h
      · rintro ⟨u, hu⟩
        refine ⟨⟨(u : E), by simpa only [add_comm β α] using u.2⟩, Subtype.ext ?_⟩
        have h := congrArg Subtype.val hu
        simpa [add_comm β α, coe_linearGen] using h
    exact hcongr.symm.trans hcom
  refine ⟨hIα_eq, hIβ_eq, fun p t hp ↦ ?_⟩
  rw [hIα_eq, hIβ_eq]
  exact prop_case6_iff_of_not_dvd_chi hα hβ hm hfin_a hfin_b hnorm_b hcop hp (hnot_dvd p hp) t

end SharpRepairs

/-! ### Joint Non-Vacuity Degree-6 Monogenic Galois Witness -/

section DegreeSixWitness

private abbrev PolyTab2x3 := (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)

private def polyTab2x3Eval (α β : ℝ) (t : PolyTab2x3) : ℝ :=
  let ((a0, a1, a2), (b0, b1, b2)) := t
  (a0 + a1 * β + a2 * β ^ 2) + α * (b0 + b1 * β + b2 * β ^ 2)

private def polyTab2x3Step (k : ℤ) (t : PolyTab2x3) : PolyTab2x3 :=
  let ((a0, a1, a2), (b0, b1, b2)) := t
  ((b0 - a2 + k, b1 + a0 + 3 * a2, b2 + a1),
   (a0 + b0 - b2, a1 + b1 + b0 + 3 * b2, a2 + b2 + b1))

private lemma polyTab2x3Eval_step {α β : ℝ} (hα : α ^ 2 - α - 1 = 0)
    (hβ : β ^ 3 - 3 * β + 1 = 0) (k : ℤ) (t : PolyTab2x3) :
    polyTab2x3Eval α β (polyTab2x3Step k t) = (k : ℝ) + (α + β) * polyTab2x3Eval α β t := by
  rcases t with ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩
  simp only [polyTab2x3Eval, polyTab2x3Step]
  push_cast
  linear_combination -((b0 : ℝ) + b1 * β + b2 * β ^ 2) * hα - ((a2 : ℝ) + α * b2) * hβ

/-- Joint non-vacuity witness for all hypotheses and conclusions of `prop_case6_global_iff` on
`α = (1 + √5)/2` (`f = X^2 - X - 1`), `β ∈ [0, 1]` a root of `g = X^3 - 3X + 1`, `e = 1`, `d = 1`:
`ℚ(α + β) / ℚ` is Galois of degree `6`, `ℤ[α + β] = ℤ[α, β]` (`α = 45 + 99θ - 243θ^2 +
62θ^3 + 39θ^4 - 12θ^5`), `χ_α = 5α + 1` is primitive in `ℤ[α]` (`∀ p.Prime, p ∤ χ_α`), and
at `p = 19` the combination of `(15, 19) ⊆ ℤ[α]` and `(3, 19) ⊆ ℤ[β]` yields `(18, 19) ∣ I`. -/
theorem degree_six_monogenic_galois_witness :
    let f : ℤ[X] := X ^ 2 - X - 1
    let g : ℤ[X] := X ^ 3 - 3 * X + 1
    let α : ℝ := (1 + Real.sqrt 5) / 2
    ∃ β : ℝ,
      aeval α f = 0 ∧ aeval β g = 0 ∧ IsIntegral ℤ α ∧ IsIntegral ℤ β ∧
      Odd 3 ∧ Module.finrank ℚ ℚ⟮α⟯ = 2 ∧ Module.finrank ℚ ℚ⟮β⟯ = 3 ∧
      Normal ℚ ℚ⟮β⟯ ∧ IsGalois ℚ ℚ⟮α + β⟯ ∧ Module.finrank ℚ ℚ⟮α + β⟯ = 6 ∧
      IsCoprime (1 : ℤ) 1 ∧
      Algebra.adjoin ℤ ({α + β} : Set ℝ) = Algebra.adjoin ℤ ({α, β} : Set ℝ) ∧
      (subringGen α (minpoly ℤ β) 1 1 : ℝ) = 5 * α + 1 ∧
      (∀ p : ℕ, p.Prime → subringGen α (minpoly ℤ β) 1 1 ∉
        Ideal.span {(p : ↥(Algebra.adjoin ℤ ({α} : Set ℝ)))}) ∧
      IsFirstDegreePrime (firstDegreePrimeIdeal α 19 15) ∧
      IsFirstDegreePrime (firstDegreePrimeIdeal β 19 3) ∧
      Ideal.span {subringGen α (minpoly ℤ β) 1 1} ≤ firstDegreePrimeIdeal α 19 15 ∧
      Ideal.span {subringGen β (minpoly ℤ α) 1 1} ≤ firstDegreePrimeIdeal β 19 3 ∧
      IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) 19 18) ∧
      Ideal.span {linearGen (α + β) 1 1} ≤ firstDegreePrimeIdeal (α + β) 19 18 := by
  let f : ℤ[X] := X ^ 2 - X - 1
  let g : ℤ[X] := X ^ 3 - 3 * X + 1
  let α : ℝ := (1 + Real.sqrt 5) / 2
  obtain ⟨hf, hf_deg, hf_irr⟩ := quad_monic_natDegree_irreducible (p := 2) (by decide) f (-1) (-1)
    (by simp [f, sub_eq_add_neg]) (fun x ↦ by revert x; decide)
  obtain ⟨hg, hg_deg, hg_irr⟩ := cubic_monic_natDegree_irreducible (p := 2) (by decide) g 0 (-3) 1
    (by simp [g, sub_eq_add_neg]) (fun x ↦ by revert x; decide)
  have hα_sq : α ^ 2 - α - 1 = 0 := by
    dsimp [α]
    linear_combination (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) / 4
  have hα : aeval α f = 0 := by simpa [f] using hα_sq
  let gR : ℝ[X] := X ^ 3 - 3 * X + 1
  have hcont : ContinuousOn (fun x : ℝ ↦ gR.eval x) (Set.Icc 0 1) := gR.continuous.continuousOn
  have hmem0 : (0 : ℝ) ∈ Set.Icc (gR.eval 1) (gR.eval 0) :=
    ⟨by simp only [gR, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
        norm_num,
     by simp [gR]⟩
  obtain ⟨β, -, hβ_ev⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem0
  have hβ_cu : β ^ 3 - 3 * β + 1 = 0 := by simpa [gR] using hβ_ev
  have hβ : aeval β g = 0 := by simpa [g, map_ofNat] using hβ_cu
  obtain ⟨hα_int, hβ_int, _, _, _, hfin_a, hfin_b, hdisj, hsup, _, _, hfin_add⟩ :=
    composite_degree_two_three_data hf hf_deg hf_irr hg hg_deg hg_irr hα hβ
  have hnorm_a : Normal ℚ ℚ⟮α⟯ := normal_of_finrank_eq_two hfin_a
  have hnorm_b : Normal ℚ ℚ⟮β⟯ := by
    let gen : ℚ⟮β⟯ := IntermediateField.AdjoinSimple.gen ℚ β
    have hgen_cu : gen ^ 3 - 3 * gen + 1 = 0 := ℚ⟮β⟯.val.injective (by
      rw [map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, map_zero]
      exact hβ_cu)
    have hfac : (g.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ⟮β⟯) =
        (X - C gen) * (X - C (gen ^ 2 - 2)) * (X - C (-gen ^ 2 - gen + 2)) := by
      simp only [g, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_mul, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one]
      have hfac' : (X - C gen) * (X - C (gen ^ 2 - 2)) * (X - C (-gen ^ 2 - gen + 2)) -
          (X ^ 3 - 3 * X + 1) =
          (-(C gen + 1) * X + (C gen ^ 2 + C gen - 1)) * (C gen ^ 3 - 3 * C gen + 1) := by
        simp only [map_add, map_sub, map_neg, map_pow, map_ofNat]
        ring
      have hCgen : C gen ^ 3 - 3 * C gen + 1 = (0 : (ℚ⟮β⟯)[X]) := by
        have h := congrArg C hgen_cu
        simpa only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, map_zero] using h
      rw [hCgen, mul_zero] at hfac'
      exact (sub_eq_zero.mp hfac').symm
    exact normal_of_monic_aeval_splits hg hβ (hfac ▸
      ((Splits.X_sub_C gen).mul (Splits.X_sub_C (gen ^ 2 - 2))).mul
        (Splits.X_sub_C (-gen ^ 2 - gen + 2)))
  have hgal : IsGalois ℚ ℚ⟮α + β⟯ := by
    rw [isGalois_iff]
    refine ⟨inferInstance, ?_⟩
    rw [← hsup]
    exact inferInstance
  have hα_poly : α =
      45 + 99 * (α + β) - 243 * (α + β) ^ 2 + 62 * (α + β) ^ 3 +
        39 * (α + β) ^ 4 - 12 * (α + β) ^ 5 := by
    let z0 : PolyTab2x3 := ((0, 0, 0), (0, 0, 0))
    let target : PolyTab2x3 := ((0, 0, 0), (1, 0, 0))
    let cs : List ℤ := [-12, 39, 62, -243, 99, 45]
    have hfold : List.foldl (fun acc k ↦ polyTab2x3Step k acc) z0 cs = target := by decide
    have hev_z0 : polyTab2x3Eval α β z0 = 0 := by simp [polyTab2x3Eval, z0]
    have hev_t : polyTab2x3Eval α β target = α := by simp [polyTab2x3Eval, target]
    have hstep := fun k t ↦ polyTab2x3Eval_step hα_sq hβ_cu k t
    have hfold_eval := congrArg (polyTab2x3Eval α β) hfold
    dsimp [cs] at hfold_eval
    simp only [hstep, hev_z0, hev_t] at hfold_eval
    push_cast at hfold_eval
    rw [mul_zero, add_zero] at hfold_eval
    have hhorner : ∀ x : ℝ,
        45 + 99 * x - 243 * x ^ 2 + 62 * x ^ 3 + 39 * x ^ 4 - 12 * x ^ 5 =
          45 + x * (99 + x * (-243 + x * (62 + x * (39 + x * (-12))))) := by
      intro x; ring
    rw [hhorner (α + β), hfold_eval]
  have hadj : Algebra.adjoin ℤ ({α + β} : Set ℝ) = Algebra.adjoin ℤ ({α, β} : Set ℝ) := by
    refine le_antisymm ?_ ?_
    · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (add_mem
        (Algebra.subset_adjoin (Set.mem_insert α {β}))
        (Algebra.subset_adjoin (Set.mem_insert_of_mem α (Set.mem_singleton β)))))
    · have hα_mem : α ∈ Algebra.adjoin ℤ ({α + β} : Set ℝ) := by
        let θP : ℤ[X] := 45 + 99 * X - 243 * X ^ 2 + 62 * X ^ 3 + 39 * X ^ 4 - 12 * X ^ 5
        have hmem : aeval (α + β) θP ∈ Algebra.adjoin ℤ ({α + β} : Set ℝ) :=
          aeval_mem_adjoin_singleton ℤ (α + β)
        have heval : aeval (α + β) θP = α := by
          simp only [θP, map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
          exact hα_poly.symm
        let P : ℝ → Prop := fun x ↦ x ∈ Algebra.adjoin ℤ ({α + β} : Set ℝ)
        exact show P α from heval ▸ (hmem : P (aeval (α + β) θP))
      have hβ_mem : β ∈ Algebra.adjoin ℤ ({α + β} : Set ℝ) := by
        have hsum : α + β ∈ Algebra.adjoin ℤ ({α + β} : Set ℝ) :=
          Algebra.self_mem_adjoin_singleton ℤ (α + β)
        simpa [add_sub_cancel_left] using sub_mem hsum hα_mem
      exact Algebra.adjoin_le (fun x hx ↦ by
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact hα_mem
        · rw [Set.mem_singleton_iff.mp hx]; exact hβ_mem)
  have hg_min : minpoly ℤ β = g := (minpoly_int_eq_of_monic_irreducible hg hg_irr hβ).symm
  have hχ_a : (subringGen α (minpoly ℤ β) 1 1 : ℝ) = 5 * α + 1 := by
    rw [hg_min]
    have hg_C : g = X ^ 3 + C (-3) * X + C 1 := by
      simp only [g, map_neg, map_ofNat, map_one]; ring
    have hc3 : g.coeff 3 = 1 := by
      rw [hg_C]; simp [coeff_X_pow, coeff_one, coeff_X_of_ne_one (by decide : (3 : ℕ) ≠ 1)]
    have hc2 : g.coeff 2 = 0 := by
      rw [hg_C]; simp [coeff_X_pow, coeff_one, coeff_X_of_ne_one (by decide : (2 : ℕ) ≠ 1)]
    have hc1 : g.coeff 1 = -3 := by rw [hg_C]; simp [coeff_X_pow, coeff_one]
    have hc0 : g.coeff 0 = 1 := by
      rw [hg_C]; simp [coeff_X_pow, coeff_X_of_ne_one (by decide : (0 : ℕ) ≠ 1)]
    rw [coe_subringGen, hg_deg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl, Nat.sub_self,
      hc3, hc2, hc1, hc0]
    push_cast; linear_combination (α + 4) * hα_sq
  have hnot_dvd : ∀ p : ℕ, p.Prime → subringGen α (minpoly ℤ β) 1 1 ∉
      Ideal.span {(p : ↥(Algebra.adjoin ℤ ({α} : Set ℝ)))} := by
    intro p hp hmem
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
    have hu_repr : ∃ a b : ℤ, (u : ℝ) = (a : ℝ) + (b : ℝ) * α := by
      refine Algebra.adjoin_induction (p := fun x _ ↦ ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * α)
        (fun x hx ↦ ⟨0, 1, by rw [Set.mem_singleton_iff.mp hx]; simp⟩)
        (fun z ↦ ⟨z, 0, by simp⟩)
        (fun _ _ _ _ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦
          ⟨a₁ + a₂, b₁ + b₂, by rw [h₁, h₂]; push_cast; ring⟩)
        (fun _ _ _ _ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦
          ⟨a₁ * a₂ + b₁ * b₂, a₁ * b₂ + b₁ * a₂ + b₁ * b₂, by
            rw [h₁, h₂]; push_cast; linear_combination (b₁ * b₂ : ℝ) * hα_sq⟩) u.2
    obtain ⟨a, b, hab⟩ := hu_repr
    have heq_R : (5 * α + 1 : ℝ) = (p : ℝ) * ((a : ℝ) + (b : ℝ) * α) := by
      have h := congrArg (Algebra.adjoin ℤ ({α} : Set ℝ)).val hu
      rw [← hχ_a, ← hab]
      trans (Algebra.adjoin ℤ ({α} : Set ℝ)).val
        ((p : ↥(Algebra.adjoin ℤ ({α} : Set ℝ))) * u)
      · exact h
      · rw [map_mul, map_natCast]; rfl
    have hcoeff : ((7 - 2 * (p : ℤ) * a - (p : ℤ) * b : ℤ) : ℝ) =
        ((p : ℤ) * b - 5 : ℤ) * Real.sqrt 5 := by
      have heq' : 5 * (1 + Real.sqrt 5) + 2 =
          (p : ℝ) * (2 * (a : ℝ) + (b : ℝ) * (1 + Real.sqrt 5)) := by
        dsimp [α] at heq_R; linarith
      push_cast; linarith
    have hpb5 : (p : ℤ) * b - 5 = 0 := by
      by_contra hne
      have hne_R : (((p : ℤ) * b - 5 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hne
      refine (by simpa using Nat.prime_five.irrational_sqrt : Irrational (Real.sqrt 5))
        ⟨((7 - 2 * (p : ℤ) * a - (p : ℤ) * b : ℤ) : ℚ) / (((p : ℤ) * b - 5 : ℤ) : ℚ), ?_⟩
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
      exact (eq_div_of_mul_eq hne_R (by rw [mul_comm, ← hcoeff])).symm
    have hconst : (7 - 2 * (p : ℤ) * a - (p : ℤ) * b : ℤ) = 0 := by
      have : ((7 - 2 * (p : ℤ) * a - (p : ℤ) * b : ℤ) : ℝ) = 0 := by
        rw [hcoeff, hpb5, Int.cast_zero, zero_mul]
      exact_mod_cast this
    have h1pa : (p : ℤ) * a = 1 := by
      have hpb_eq : (p : ℤ) * b = 5 := by linarith
      linarith
    exact hp.not_dvd_one (Int.ofNat_dvd.mp ⟨a, h1pa.symm⟩)
  have hp19 : Nat.Prime 19 := by decide
  have hr15 : IsFirstDegreePrime (firstDegreePrimeIdeal α 19 15) := by
    rw [isFirstDegreePrime_iff_aeval_of_monic_irr hf hf_irr hα hp19 15]
    simp only [f, map_sub, map_pow, aeval_X, map_one]; decide
  have hs3 : IsFirstDegreePrime (firstDegreePrimeIdeal β 19 3) := by
    rw [isFirstDegreePrime_iff_aeval_of_monic_irr hg hg_irr hβ hp19 3]
    simp only [g, map_add, map_sub, map_pow, map_mul, aeval_X, map_ofNat, map_one]; decide
  have hr15_min := (isFirstDegreePrime_firstDegreePrimeIdeal_iff hα_int hp19 15).mp hr15
  have hs3_min := (isFirstDegreePrime_firstDegreePrimeIdeal_iff hβ_int hp19 3).mp hs3
  have hd_ne : ((1 : ℤ) : ZMod 19) ≠ 0 := by decide
  have hIα_le : Ideal.span {subringGen α (minpoly ℤ β) 1 1} ≤ firstDegreePrimeIdeal α 19 15 := by
    rw [Ideal.span_singleton_le_iff_mem, hg_min, subringGen_eq_aeval_chiPoly,
      aeval_mem_firstDegreePrimeIdeal_iff hα_int hp19 hr15_min,
      aeval_chiPoly_zmod_eq_mul_aeval_shiftMap g hp19 hd_ne 15]
    have hφ15 : shiftMap 1 1 19 15 = 3 := by
      rw [shiftMap_apply, Int.cast_one, ZMod.inv_one, mul_one]; decide
    rw [hφ15, show aeval (3 : ZMod 19) g = 0 by
      simp only [g, map_add, map_sub, map_pow, map_mul, aeval_X, map_ofNat, map_one]; decide,
      mul_zero]
  have hIβ_le : Ideal.span {subringGen β (minpoly ℤ α) 1 1} ≤ firstDegreePrimeIdeal β 19 3 := by
    rw [Ideal.span_singleton_le_iff_mem, ← minpoly_int_eq_of_monic_irreducible hf hf_irr hα,
      subringGen_eq_aeval_chiPoly, aeval_mem_firstDegreePrimeIdeal_iff hβ_int hp19 hs3_min,
      aeval_chiPoly_zmod_eq_mul_aeval_shiftMap f hp19 hd_ne 3]
    have hφ3 : shiftMap 1 1 19 3 = 15 := by
      rw [shiftMap_apply, Int.cast_one, ZMod.inv_one, mul_one]; decide
    rw [hφ3, show aeval (15 : ZMod 19) f = 0 by
      simp only [f, map_sub, map_pow, aeval_X, map_one]; decide, mul_zero]
  have hglob := prop_case6_global_iff hα_int hβ_int (by decide : Odd 3) hfin_a hfin_b hnorm_b
    isCoprime_one_right hnot_dvd hadj
  have h18 := (hglob.2.2 19 18 hp19).mpr ⟨15, 3, by decide, hr15, hs3,
    hglob.1 ▸ hIα_le, hglob.2.1 ▸ hIβ_le⟩
  exact ⟨β, hα, hβ, hα_int, hβ_int, by decide, hfin_a, hfin_b, hnorm_b, hgal, hfin_add,
    isCoprime_one_right, hadj, hχ_a, hnot_dvd, hr15, hs3, hIα_le, hIβ_le, h18.1, h18.2⟩

end DegreeSixWitness

end Papers.arxiv_2111_04660

end
