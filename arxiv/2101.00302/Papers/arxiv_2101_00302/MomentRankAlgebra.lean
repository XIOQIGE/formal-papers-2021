module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Grant Fickes, "Recurrence
   Ranks and Moment Sequences", arXiv:2101.00302, https://arxiv.org/abs/2101.00302. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00302.MeasureSeriesDefs
public import Papers.arxiv_2101_00302.Preliminaries
import PaperLib.Algebra.LinearRecurrence.BinetOperator
import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Moment Rank Equivalences: Recurrence, Hankel Kernel, Generating Function, Ideal, and Algorithm

This module proves the algebraic equivalences in the main moment-rank characterization theorem of
Joshua Cooper and Grant Fickes, *Recurrence Ranks and Moment Sequences* (`arXiv:2101.00302v1`,
Section 3), together with the Step-7 modified Vandermonde weight recovery formula and the Hankel
matrix rank and nullity formulas, isolated inside `Papers.arxiv_2101_00302` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2101_00302.HasMinimalSimpleRecurrenceNonzero`,
  `hasMinimalSimpleRecurrenceNonzero_iff_minimal_simple`,
  `hasMinimalSimpleRecurrenceNonzero_iff_minCharPoly`: minimal simple recurrence condition with
  nonzero sequence and nonzero constant characteristic coefficient, and its equivalences with
  minimal simple-order phrasing and minimal characteristic polynomial criteria.
* `Papers.arxiv_2101_00302.HasHankelKernelCond`: Hankel determinant, kernel dimension, shift
  invariance, and discriminant-variety non-containment condition.
* `Papers.arxiv_2101_00302.HasRadicalRecurrenceIdealNonzero`: radicality, minimal nonzero degree
  `r`, and nonzero constant-term membership for the recurrence ideal $R_{\mathcal{C}}$.
* `Papers.arxiv_2101_00302.hankelMatrix_eq_finVandermonde_mul`,
  `det_hankelMatrix_eq_of_isMomentRepresentation`, `hankelMatrix_rank_eq_of_ge`,
  `hankelMatrix_nullity_eq_of_ge`, `hankelMatrix_nullity_eq_of_det_ne_zero`: Vandermonde–Hankel
  congruence factorization, determinant identity for $H_{r-1, t}$, and exact rank and nullity
  formulas for finite Hankel matrices.
* `Papers.arxiv_2101_00302.hasMomentRank_iff_hasMinimalSimpleRecurrenceNonzero`,
  `hasMomentRank_iff_hasHankelKernelCond`,
  `hasMinimalSimpleRecurrenceNonzero_iff_isStrictlyProperSimplePoleSeries`,
  `hasMinimalSimpleRecurrenceNonzero_iff_hasRadicalRecurrenceIdealNonzero`,
  `hasMomentRank_iff_exists_mrankAlgReturns`, `mrankAlgReturns_spec`: algebraic equivalences for
  finite moment rank and soundness/completeness of the $\textsc{mrank}(\mathcal{C})$ Step-7
  weight recovery formula.

## Source correspondence

* `arXiv:2101.00302v1`, Section 3 ( parts (1), (2), (3), (5), (7), (9),
  Step-7 $\boldsymbol{\alpha}$ formula, and Section 3's Hankel nullity corollary).

## Formalization Notes

* In , parts (2), (5), (7), and (9) require non-vanishing constant
  characteristic coefficient (equivalently nonzero roots / strict properness / `IsUnit` on
  `modVandermonde`) and `c ≠ 0` to rule out sequences such as `(1, 0, 0, ...)` and `c = 0`.
* In Section 3's Hankel nullity corollary, the formula `finrank ker H_{m, t} = max 0 (m + 1 - r)`
  holds whenever `r - 1 ≤ m` or `(hankelMatrix c m t).det ≠ 0`, whereas for `m < r - 1` a finite
  submatrix $H_{m, t}$ can be singular (e.g., $c_n = 1^{n+1} + (-1)^{n+1}$ has $c_0 = 0$).
-/

public section

namespace Papers.arxiv_2101_00302

open Polynomial
open scoped Matrix PowerSeries

/-! ### 1. Algebraic characterization predicates -/

section Predicates

/-- Minimal simple order-`r` linear recurrence condition with nonzero sequence `c ≠ 0` and nonzero
constant characteristic term `(recurrenceCharPoly a).coeff 0 ≠ 0`. -/
def HasMinimalSimpleRecurrenceNonzero (c : ℕ → ℂ) (r : ℕ) : Prop :=
  c ≠ 0 ∧ HasRecurrenceRank c r ∧
    ∃ a : Fin (r + 1) → ℂ, SatisfiesSimpleRecurrence r a c ∧ (recurrenceCharPoly a).coeff 0 ≠ 0

@[grind =]
theorem hasMinimalSimpleRecurrenceNonzero_iff {c : ℕ → ℂ} {r : ℕ} :
    HasMinimalSimpleRecurrenceNonzero c r ↔
      c ≠ 0 ∧ HasRecurrenceRank c r ∧
        ∃ a : Fin (r + 1) → ℂ,
          SatisfiesSimpleRecurrence r a c ∧ (recurrenceCharPoly a).coeff 0 ≠ 0 :=
  Iff.rfl

/-- Hankel determinant, kernel dimension `1`, shift-invariance of kernels, and non-inclusion in the
discriminant variety `discriminantVariety r`. -/
def HasHankelKernelCond (c : ℕ → ℂ) (r : ℕ) : Prop :=
  (∀ t : ℕ, (hankelMatrix c (r - 1) t).det ≠ 0) ∧
    Module.finrank ℂ (LinearMap.ker (hankelMatrix c r 0).mulVecLin) = 1 ∧
      (∀ t : ℕ,
        LinearMap.ker (hankelMatrix c r t).mulVecLin =
          LinearMap.ker (hankelMatrix c r 0).mulVecLin) ∧
        ¬ ((LinearMap.ker (hankelMatrix c r 0).mulVecLin : Set (Fin (r + 1) → ℂ)) ⊆
            discriminantVariety r)

@[grind =]
theorem hasHankelKernelCond_iff {c : ℕ → ℂ} {r : ℕ} :
    HasHankelKernelCond c r ↔
      (∀ t : ℕ, (hankelMatrix c (r - 1) t).det ≠ 0) ∧
        Module.finrank ℂ (LinearMap.ker (hankelMatrix c r 0).mulVecLin) = 1 ∧
          (∀ t : ℕ,
            LinearMap.ker (hankelMatrix c r t).mulVecLin =
              LinearMap.ker (hankelMatrix c r 0).mulVecLin) ∧
            ¬ ((LinearMap.ker (hankelMatrix c r 0).mulVecLin : Set (Fin (r + 1) → ℂ)) ⊆
                discriminantVariety r) :=
  Iff.rfl

/-- Radicality of the recurrence ideal `recurrenceIdeal c` with least nonzero degree `r` and at
least one element having nonzero constant term. -/
def HasRadicalRecurrenceIdealNonzero (c : ℕ → ℂ) (r : ℕ) : Prop :=
  (recurrenceIdeal c).IsRadical ∧ (∃ p ∈ recurrenceIdeal c, p ≠ 0 ∧ p.natDegree = r) ∧
    (∀ p ∈ recurrenceIdeal c, p ≠ 0 → r ≤ p.natDegree) ∧
      ∃ p ∈ recurrenceIdeal c, p.coeff 0 ≠ 0

@[grind =]
theorem hasRadicalRecurrenceIdealNonzero_iff {c : ℕ → ℂ} {r : ℕ} :
    HasRadicalRecurrenceIdealNonzero c r ↔
      (recurrenceIdeal c).IsRadical ∧ (∃ p ∈ recurrenceIdeal c, p ≠ 0 ∧ p.natDegree = r) ∧
        (∀ p ∈ recurrenceIdeal c, p ≠ 0 → r ≤ p.natDegree) ∧
          ∃ p ∈ recurrenceIdeal c, p.coeff 0 ≠ 0 :=
  Iff.rfl

end Predicates

/-! ### 2. Minimal characteristic polynomial and recurrence conversion helpers -/

section Helpers

private lemma recurrenceCharPoly_coeff_fin {K : Type*} [CommRing K] {p : K[X]} {r : ℕ}
    (hdeg : p.natDegree ≤ r) :
    recurrenceCharPoly (fun j : Fin (r + 1) ↦ p.coeff (j : ℕ)) = p := by
  ext k
  by_cases hk : k ≤ r
  · simp [coeff_recurrenceCharPoly_of_le _ hk]
  · rw [coeff_recurrenceCharPoly_of_gt _ (not_le.mp hk),
      coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (not_le.mp hk))]

private lemma satisfiesRecurrence_charPoly_coeffs {K : Type*} [Field K] (E : LinearRecurrence K)
    {c : ℕ → K} (hc : E.IsSolution c) :
    SatisfiesRecurrence E.order (fun j : Fin (E.order + 1) ↦ E.charPoly.coeff (j : ℕ)) c := by
  let a : Fin (E.order + 1) → K := fun j ↦ E.charPoly.coeff (j : ℕ)
  have hdeg : E.charPoly.natDegree = E.order :=
    natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
  have ha_last : a (Fin.last E.order) ≠ 0 := by
    have hlead : E.charPoly.coeff E.order = 1 := by
      rw [← hdeg]
      exact E.charPoly_monic.coeff_natDegree
    simp [a, Fin.last, hlead]
  have hpoly : recurrenceCharPoly a = E.charPoly := recurrenceCharPoly_coeff_fin hdeg.le
  have hmem : recurrenceCharPoly a ∈ recurrenceIdeal c := by
    rw [hpoly, recurrenceIdeal_eq_annihilatorIdeal,
      LinearRecurrence.charPoly_mem_annihilatorIdeal_iff]
    exact hc
  exact satisfiesRecurrence_iff.mpr
    ⟨⟨Fin.last E.order, ha_last⟩, recurrenceCharPoly_mem_recurrenceIdeal_iff.mp hmem⟩

private lemma ne_zero_of_minCharPoly_natDegree_pos {c : ℕ → ℂ}
    (hpos : 0 < (LinearRecurrence.minCharPoly c).natDegree) : c ≠ 0 := by
  intro hc0
  have hdvd : LinearRecurrence.minCharPoly c ∣ (1 : ℂ[X]) := by
    rw [LinearRecurrence.minCharPoly_dvd_iff_mem_annihilatorIdeal, hc0,
      LinearRecurrence.annihilatorIdeal_zero]
    exact Submodule.mem_top
  have hdeg0 := natDegree_le_of_dvd hdvd one_ne_zero
  rw [natDegree_one] at hdeg0
  omega

private lemma separable_C_mul_iff {K : Type*} [Field K] {a : K} (ha : a ≠ 0) {p : K[X]} :
    (C a * p).Separable ↔ p.Separable := by
  refine ⟨fun h ↦ h.of_mul_right, fun h ↦ ?_⟩
  have hcop : IsCoprime (C a) p :=
    ⟨C a⁻¹, 0, by rw [zero_mul, add_zero, mul_comm, ← C_mul, mul_inv_cancel₀ ha, map_one]⟩
  exact ((Polynomial.separable_C a).mpr ha.isUnit).mul h hcop

private lemma eq_prod_X_sub_C_of_roots_injective {p : ℂ[X]} {r : ℕ} (hmon : p.Monic)
    (hdeg : p.natDegree = r) {β : Fin r → ℂ} (hβinj : Function.Injective β)
    (hβroots : ∀ i, p.IsRoot (β i)) : p = ∏ i : Fin r, (X - C (β i)) := by
  let Q : ℂ[X] := ∏ i : Fin r, (X - C (β i))
  have hdvd : Q ∣ p :=
    Finset.prod_dvd_of_coprime
      (fun i _ j _ hij ↦ pairwise_coprime_X_sub_C hβinj hij)
      (fun i _ ↦ dvd_iff_isRoot.mpr (hβroots i))
  have hQ_mon : Q.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (β i)
  have hQ_deg : Q.natDegree = r := by
    dsimp only [Q]
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (β i)]
    simp
  obtain ⟨U, hU⟩ := hdvd
  have hU_mon : U.Monic := hQ_mon.of_mul_monic_left (hU ▸ hmon)
  have hU_deg : U.natDegree = 0 := by
    have hmul := congrArg Polynomial.natDegree hU
    rw [natDegree_mul hQ_mon.ne_zero hU_mon.ne_zero, hdeg, hQ_deg] at hmul
    omega
  have hU1 : U = 1 := eq_one_of_monic_natDegree_zero hU_mon hU_deg
  rw [hU, hU1, mul_one]

private lemma exists_inj_roots_of_monic_separable {p : ℂ[X]} {r : ℕ} (hmon : p.Monic)
    (hdeg : p.natDegree = r) (hsep : p.Separable) :
    ∃ β : Fin r → ℂ, Function.Injective β ∧ p = ∏ i : Fin r, (X - C (β i)) := by
  classical
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hnodup : p.roots.Nodup := Polynomial.nodup_roots hsep
  have hcard_roots : p.roots.card = r := by
    rw [hsplit.natDegree_eq_card_roots] at hdeg
    exact hdeg
  let S : Finset ℂ := p.roots.toFinset
  have hS_val : S.val = p.roots :=
    (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hnodup)
  have hS_card : S.card = r := by
    change S.val.card = r
    rw [hS_val, hcard_roots]
  let e : Fin r ≃ S := (S.equivFin.trans (finCongr hS_card)).symm
  refine ⟨fun i ↦ (e i : ℂ), Subtype.coe_injective.comp e.injective, ?_⟩
  calc
    p = C p.leadingCoeff * (p.roots.map fun z ↦ X - C z).prod := hsplit.eq_prod_roots
    _ = (S.val.map fun z ↦ X - C z).prod := by rw [hmon.leadingCoeff, map_one, one_mul, hS_val]
    _ = ∏ z ∈ S, (X - C z) := rfl
    _ = ∏ z : S, (X - C (z : ℂ)) := (S.prod_coe_sort (fun z ↦ X - C z)).symm
    _ = ∏ i : Fin r, (X - C (e i : ℂ)) := (Equiv.prod_comp e (fun z : S ↦ X - C (z : ℂ))).symm

/-- For `0 < r`, `HasMinimalSimpleRecurrenceNonzero c r` holds iff `LinearRecurrence.minCharPoly c`
has degree `r`, is separable, and has nonzero constant coefficient. -/
theorem hasMinimalSimpleRecurrenceNonzero_iff_minCharPoly {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    HasMinimalSimpleRecurrenceNonzero c r ↔
      (LinearRecurrence.minCharPoly c).natDegree = r ∧
        (LinearRecurrence.minCharPoly c).Separable ∧
          (LinearRecurrence.minCharPoly c).coeff 0 ≠ 0 := by
  constructor
  · rintro ⟨hc, hrank, a, ha, ha0⟩
    have ha' := (satisfiesSimpleRecurrence_iff.mp ha).1
    have hcfin : LinearRecurrence.IsCFinite c := isCFinite_of_satisfiesRecurrence ha'
    have hdeg : (LinearRecurrence.minCharPoly c).natDegree = r :=
      (hrank.unique (rrank_eq_natDegree_minCharPoly hc hcfin).2).symm
    have hsep : (LinearRecurrence.minCharPoly c).Separable :=
      minCharPoly_separable_of_satisfiesSimpleRecurrence ha
    have hc0 : (LinearRecurrence.minCharPoly c).coeff 0 ≠ 0 := by
      intro h0
      have hdvd : LinearRecurrence.minCharPoly c ∣ recurrenceCharPoly a :=
        minCharPoly_dvd_recurrenceCharPoly_of_satisfiesRecurrence ha'
      exact ha0 (X_dvd_iff.mp ((X_dvd_iff.mpr h0).trans hdvd))
    exact ⟨hdeg, hsep, hc0⟩
  · rintro ⟨hdeg, hsep, hc0⟩
    have hmin_ne : LinearRecurrence.minCharPoly c ≠ 0 := fun h0 ↦ by
      rw [h0, natDegree_zero] at hdeg
      exact hr.ne hdeg
    have hcfin : LinearRecurrence.IsCFinite c :=
      (LinearRecurrence.minCharPoly_ne_zero_iff c).mp hmin_ne
    have hc : c ≠ 0 := ne_zero_of_minCharPoly_natDegree_pos (hdeg ▸ hr)
    have hrank : HasRecurrenceRank c r := by
      simpa [hdeg] using (rrank_eq_natDegree_minCharPoly hc hcfin).2
    let p := LinearRecurrence.minCharPoly c
    let a : Fin (r + 1) → ℂ := fun j ↦ p.coeff (j : ℕ)
    have hpoly : recurrenceCharPoly a = p := recurrenceCharPoly_coeff_fin hdeg.le
    have hmon : p.Monic := LinearRecurrence.monic_minCharPoly hcfin
    have ha_last : a (Fin.last r) ≠ 0 := by
      have hlead : p.coeff r = 1 := by
        rw [← hdeg]
        exact hmon.coeff_natDegree
      simp [a, Fin.last, hlead]
    have hmem : recurrenceCharPoly a ∈ recurrenceIdeal c := by
      rw [hpoly, recurrenceIdeal_eq_annihilatorIdeal,
        ← LinearRecurrence.minCharPoly_dvd_iff_mem_annihilatorIdeal]
    have ha_rec : SatisfiesRecurrence r a c :=
      satisfiesRecurrence_iff.mpr
        ⟨⟨Fin.last r, ha_last⟩, recurrenceCharPoly_mem_recurrenceIdeal_iff.mp hmem⟩
    have ha_simp : SatisfiesSimpleRecurrence r a c :=
      satisfiesSimpleRecurrence_iff.mpr ⟨ha_rec, hpoly ▸ hsep⟩
    exact ⟨hc, hrank, a, ha_simp, hpoly ▸ hc0⟩

/-- `HasMinimalSimpleRecurrenceNonzero c r` is equivalent to `c ≠ 0` together with `r` being the
smallest positive integer for which `c` satisfies a simple order-`r` linear recurrence, witnessed
by a simple recurrence with nonzero constant characteristic term. -/
theorem hasMinimalSimpleRecurrenceNonzero_iff_minimal_simple {c : ℕ → ℂ} {r : ℕ} :
    HasMinimalSimpleRecurrenceNonzero c r ↔
      c ≠ 0 ∧ 0 < r ∧
        (∃ a : Fin (r + 1) → ℂ,
          SatisfiesSimpleRecurrence r a c ∧ (recurrenceCharPoly a).coeff 0 ≠ 0) ∧
        ∀ r' : ℕ, 0 < r' → r' < r →
          ¬ ∃ a' : Fin (r' + 1) → ℂ, SatisfiesSimpleRecurrence r' a' c := by
  rw [hasMinimalSimpleRecurrenceNonzero_iff]
  constructor
  · rintro ⟨hc, hrank, hex⟩
    rcases hasRecurrenceRank_iff.mp hrank with ⟨hr, _, hmin⟩
    refine ⟨hc, hr, hex, fun r' hr'0 hlt ⟨a', ha'⟩ ↦ ?_⟩
    exact hmin r' hr'0 hlt ⟨a', (satisfiesSimpleRecurrence_iff.mp ha').1⟩
  · rintro ⟨hc, _, ⟨a, ha, ha0⟩, hmin⟩
    exact ⟨hc, hasRecurrenceRank_of_minimal_simpleRecurrence hc ha hmin, ⟨a, ha, ha0⟩⟩

end Helpers

/-! ### 3. Vandermonde–Hankel factorization, determinant, rank, and nullity -/

section HankelFactorizationAndRank

/-- Finite Hankel matrix factorization `H_{m, t} = Vᵀ * D_t * V` for a moment representation
`(α, β)`. -/
theorem hankelMatrix_eq_finVandermonde_mul {c : ℕ → ℂ} {r : ℕ} {α β : Fin r → ℂ}
    (h : IsMomentRepresentation c r α β) (m t : ℕ) :
    hankelMatrix c m t =
      (finVandermonde (n := m + 1) β)ᵀ * Matrix.diagonal (fun i ↦ α i * β i ^ (t + 1)) *
        finVandermonde (n := m + 1) β := by
  ext j k
  rw [hankelMatrix_apply, finVandermonde_transpose_mul_diagonal_mul_finVandermonde,
    (isMomentRepresentation_iff.mp h).2.2.2 (t + (j : ℕ) + (k : ℕ))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show t + (j : ℕ) + (k : ℕ) + 1 = (t + 1) + ((j : ℕ) + (k : ℕ)) by omega, pow_add]
  ring

/-- Determinant formula for `hankelMatrix c (r - 1) t` when `c` admits an `r`-term moment
representation `(α, β)` with `0 < r`. -/
theorem det_hankelMatrix_eq_of_isMomentRepresentation {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r)
    {α β : Fin r → ℂ} (h : IsMomentRepresentation c r α β) (t : ℕ) :
    (hankelMatrix c (r - 1) t).det =
      (∏ i : Fin r, α i * β i ^ (t + 1)) * (Matrix.vandermonde β).det ^ 2 := by
  let e : Fin (r - 1 + 1) ≃ Fin r := finCongr (Nat.sub_add_cancel hr)
  have hsub : (hankelMatrix c (r - 1) t).submatrix e.symm e.symm =
      (Matrix.vandermonde β)ᵀ * Matrix.diagonal (fun i ↦ α i * β i ^ (t + 1)) *
        Matrix.vandermonde β := by
    ext j k
    rw [Matrix.submatrix_apply, hankelMatrix_apply, Matrix.mul_assoc, Matrix.mul_apply]
    have hsum :
        ∑ i : Fin r, (Matrix.vandermonde β)ᵀ j i *
            (Matrix.diagonal (fun l ↦ α l * β l ^ (t + 1)) * Matrix.vandermonde β) i k =
          ∑ i : Fin r, α i * β i ^ (t + (e.symm j : ℕ) + (e.symm k : ℕ) + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.diagonal_mul,
        Matrix.vandermonde_apply]
      have hj : (e.symm j : ℕ) = (j : ℕ) := rfl
      have hk : (e.symm k : ℕ) = (k : ℕ) := rfl
      rw [hj, hk, show t + (j : ℕ) + (k : ℕ) + 1 = (t + 1) + (j : ℕ) + (k : ℕ) by omega,
        pow_add, pow_add]
      ring
    rw [hsum, (isMomentRepresentation_iff.mp h).2.2.2]
  have hdet := Matrix.det_reindex_self e (hankelMatrix c (r - 1) t)
  change (hankelMatrix c (r - 1) t).det = _
  rw [← hdet, show (Matrix.reindex e e (hankelMatrix c (r - 1) t)) =
      (hankelMatrix c (r - 1) t).submatrix e.symm e.symm by rfl, hsub, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  ring

/-- The leading `r × r` Hankel matrix `hankelMatrix c (r - 1) t` is nonsingular for every `t` when
`c` admits an `r`-term moment representation with `0 < r`. -/
theorem det_hankelMatrix_ne_zero_of_isMomentRepresentation {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r)
    {α β : Fin r → ℂ} (h : IsMomentRepresentation c r α β) (t : ℕ) :
    (hankelMatrix c (r - 1) t).det ≠ 0 := by
  rw [det_hankelMatrix_eq_of_isMomentRepresentation hr h t]
  have hrep := isMomentRepresentation_iff.mp h
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_) (pow_ne_zero 2 ?_)
  · exact mul_ne_zero (hrep.1 i) (pow_ne_zero (t + 1) (hrep.2.1 i))
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr hrep.2.2.1

/-- Whenever `(hankelMatrix c m t).det ≠ 0`, its kernel has dimension `0`. -/
theorem hankelMatrix_nullity_eq_of_det_ne_zero {c : ℕ → ℂ} {m t : ℕ}
    (hdet : (hankelMatrix c m t).det ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (hankelMatrix c m t).mulVecLin) = 0 := by
  have hker : LinearMap.ker (hankelMatrix c m t).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv' : (hankelMatrix c m t)⁻¹ *ᵥ ((hankelMatrix c m t) *ᵥ v) = 0 := by
      rw [Matrix.mulVecLin_apply] at hv
      rw [hv, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec] at hv'
  rw [hker, finrank_bot]

private lemma finVandermonde_transpose_mulVec_inj {r m : ℕ} (hrm : r ≤ m + 1) {β : Fin r → ℂ}
    (hβinj : Function.Injective β) :
    Function.Injective (finVandermonde (n := m + 1) β)ᵀ.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have hV : (Matrix.vandermonde β)ᵀ *ᵥ w = 0 := by
    ext j
    have hj := congrFun hw ⟨j, Nat.lt_of_lt_of_le j.isLt hrm⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.vandermonde_apply, finVandermonde_apply, Pi.zero_apply] at hj ⊢
    exact hj
  have hunit : IsUnit (Matrix.vandermonde β)ᵀ.det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hβinj
  have hw0 := congrArg ((Matrix.vandermonde β)ᵀ⁻¹ *ᵥ ·) hV
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hw0

private lemma finVandermonde_mulVec_range_eq_top {r m : ℕ} (hrm : r ≤ m + 1) {β : Fin r → ℂ}
    (hβinj : Function.Injective β) :
    LinearMap.range (finVandermonde (n := m + 1) β).mulVecLin = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro y
  have hunit : IsUnit (Matrix.vandermonde β).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hβinj)
  let z₀ : Fin r → ℂ := (Matrix.vandermonde β)⁻¹ *ᵥ y
  let z : Fin (m + 1) → ℂ := fun j ↦ if hj : (j : ℕ) < r then z₀ ⟨j, hj⟩ else 0
  refine ⟨z, ?_⟩
  ext i
  have hsplit : (finVandermonde (n := m + 1) β *ᵥ z) i = (Matrix.vandermonde β *ᵥ z₀) i := by
    let e : Fin (r + (m + 1 - r)) ≃ Fin (m + 1) := finCongr (by omega)
    calc
      (finVandermonde (n := m + 1) β *ᵥ z) i
          = ∑ j : Fin (m + 1), β i ^ (j : ℕ) * z j := by
              simp [Matrix.mulVec, dotProduct]
      _ = ∑ j : Fin (r + (m + 1 - r)), β i ^ (e j : ℕ) * z (e j) :=
            (Equiv.sum_comp e (fun j ↦ β i ^ (j : ℕ) * z j)).symm
      _ = (∑ k : Fin r, β i ^ (e (Fin.castAdd _ k) : ℕ) * z (e (Fin.castAdd _ k))) +
            ∑ k : Fin (m + 1 - r),
              β i ^ (e (Fin.natAdd r k) : ℕ) * z (e (Fin.natAdd r k)) :=
            Fin.sum_univ_add (fun j : Fin (r + (m + 1 - r)) ↦ β i ^ (e j : ℕ) * z (e j))
      _ = (∑ k : Fin r, β i ^ (k : ℕ) * z₀ k) + 0 := by
            congr 1
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hkval : (e (Fin.castAdd (m + 1 - r) k) : ℕ) = (k : ℕ) := rfl
              simp [z, hkval, k.isLt]
            · refine Finset.sum_eq_zero fun k _ ↦ ?_
              have hkge : ¬ (e (Fin.natAdd r k) : ℕ) < r := by
                change ¬ r + (k : ℕ) < r
                omega
              simp [z, hkge]
      _ = (Matrix.vandermonde β *ᵥ z₀) i := by
            simp [Matrix.mulVec, dotProduct]
  rw [Matrix.mulVecLin_apply, hsplit]
  dsimp only [z₀]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

private lemma hankelMatrix_ker_and_rank_of_isMomentRepresentation {c : ℕ → ℂ} {r m : ℕ}
    (hrm : r ≤ m + 1) {α β : Fin r → ℂ} (h : IsMomentRepresentation c r α β) (t : ℕ) :
    LinearMap.ker (hankelMatrix c m t).mulVecLin =
        LinearMap.ker (finVandermonde (n := m + 1) β).mulVecLin ∧
      (hankelMatrix c m t).rank = r ∧
        Module.finrank ℂ (LinearMap.ker (hankelMatrix c m t).mulVecLin) = m + 1 - r := by
  have hrep := isMomentRepresentation_iff.mp h
  let V := finVandermonde (n := m + 1) β
  let D := Matrix.diagonal (fun i : Fin r ↦ α i * β i ^ (t + 1))
  have hfac : hankelMatrix c m t = Vᵀ * D * V := hankelMatrix_eq_finVandermonde_mul h m t
  have hV_surj : LinearMap.range V.mulVecLin = ⊤ :=
    finVandermonde_mulVec_range_eq_top hrm hrep.2.2.1
  have hVT_inj : Function.Injective Vᵀ.mulVecLin :=
    finVandermonde_transpose_mulVec_inj hrm hrep.2.2.1
  have hD_unit : IsUnit D.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (hrep.1 i) (pow_ne_zero (t + 1) (hrep.2.1 i))
  have hD_inj : Function.Injective D.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hw0 := congrArg (D⁻¹ *ᵥ ·) hw
    rw [Matrix.mulVecLin_apply] at hw0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD_unit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hw0
  have hker : LinearMap.ker (hankelMatrix c m t).mulVecLin = LinearMap.ker V.mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hfac, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul,
      LinearMap.comp_apply, LinearMap.comp_apply]
    exact ⟨fun hv ↦ (map_eq_zero_iff D.mulVecLin hD_inj).mp
      ((map_eq_zero_iff Vᵀ.mulVecLin hVT_inj).mp hv), fun hv ↦ by rw [hv, map_zero, map_zero]⟩
  have hrank : (hankelMatrix c m t).rank = r := by
    change Module.finrank ℂ ↥(LinearMap.range (hankelMatrix c m t).mulVecLin) = r
    rw [hfac, Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hV_surj,
      Matrix.mulVecLin_mul,
      LinearMap.finrank_range_of_inj (fun x y hxy ↦ hD_inj (hVT_inj hxy)),
      Module.finrank_fin_fun]
  have hnull : Module.finrank ℂ (LinearMap.ker (hankelMatrix c m t).mulVecLin) = m + 1 - r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (hankelMatrix c m t).mulVecLin
    change (hankelMatrix c m t).rank +
        Module.finrank ℂ (LinearMap.ker (hankelMatrix c m t).mulVecLin) =
      Module.finrank ℂ (Fin (m + 1) → ℂ) at hrn
    rw [hrank, Module.finrank_fin_fun] at hrn
    omega
  exact ⟨hker, hrank, hnull⟩

/-- For a sequence `c` of moment rank `r`, every Hankel matrix `hankelMatrix c m t` with
`r - 1 ≤ m` has rank `r`. -/
theorem hankelMatrix_rank_eq_of_ge {c : ℕ → ℂ} {r m : ℕ} (h : HasMomentRank c r)
    (hm : r - 1 ≤ m) (t : ℕ) : (hankelMatrix c m t).rank = r := by
  rcases hasMomentRank_iff.mp h with ⟨hr, ⟨α, β, hrep⟩, _⟩
  exact (hankelMatrix_ker_and_rank_of_isMomentRepresentation (by omega) hrep t).2.1

/-- For a sequence `c` of moment rank `r`, every Hankel matrix `hankelMatrix c m t` with
`r - 1 ≤ m` has nullity `m + 1 - r`. -/
theorem hankelMatrix_nullity_eq_of_ge {c : ℕ → ℂ} {r m : ℕ} (h : HasMomentRank c r)
    (hm : r - 1 ≤ m) (t : ℕ) :
    Module.finrank ℂ (LinearMap.ker (hankelMatrix c m t).mulVecLin) = m + 1 - r := by
  rcases hasMomentRank_iff.mp h with ⟨hr, ⟨α, β, hrep⟩, _⟩
  exact (hankelMatrix_ker_and_rank_of_isMomentRepresentation (by omega) hrep t).2.2

end HankelFactorizationAndRank

/-! ### 4. Algebraic equivalences for moment rank and Step-7 recovery -/

section Equivalences

private lemma det_algHankel_ne_zero_of_isMomentRepresentation {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r)
    {α β : Fin r → ℂ} (h : IsMomentRepresentation c r α β) : (algHankel c r).det ≠ 0 := by
  let e : Fin (r - 1 + 1) ≃ Fin r := finCongr (Nat.sub_add_cancel hr)
  have hre : Matrix.reindex e e (hankelMatrix c (r - 1) 0) = algHankel c r := by
    ext i j
    have hi : (e.symm i : ℕ) = (i : ℕ) := rfl
    have hj : (e.symm j : ℕ) = (j : ℕ) := rfl
    simp [hi, hj]
  rw [← hre, Matrix.det_reindex_self]
  exact det_hankelMatrix_ne_zero_of_isMomentRepresentation hr h 0

private lemma forall_weights_ne_zero_of_minimal {c : ℕ → ℂ} {r : ℕ} (hc : c ≠ 0)
    (hmin : ∀ r' : ℕ, 0 < r' → r' < r → ¬ ∃ α' β' : Fin r' → ℂ, IsMomentRepresentation c r' α' β')
    {α β : Fin r → ℂ} (hβ0 : ∀ i, β i ≠ 0) (hβinj : Function.Injective β)
    (hc_eq : ∀ n : ℕ, c n = ∑ i : Fin r, α i * β i ^ (n + 1)) : ∀ i : Fin r, α i ≠ 0 := by
  intro i₀ hi₀
  classical
  let S : Finset (Fin r) := Finset.univ.filter (fun i ↦ α i ≠ 0)
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    apply hc
    ext n
    rw [hc_eq n, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hzero : α i = 0 := by
      by_contra hne
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hEmp] at hmem
      exact Finset.notMem_empty i hmem
    simp [hzero]
  have hS_lt : S.card < r := by
    have hssub : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
      fun heq ↦ by
        have hm : i₀ ∈ S := heq ▸ Finset.mem_univ i₀
        exact (Finset.mem_filter.mp hm).2 hi₀⟩
    simpa using Finset.card_lt_card hssub
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let α' : Fin S.card → ℂ := fun j ↦ α (eS j).1
  let β' : Fin S.card → ℂ := fun j ↦ β (eS j).1
  have hrep' : IsMomentRepresentation c S.card α' β' := by
    refine isMomentRepresentation_iff.mpr ⟨fun j ↦ (Finset.mem_filter.mp (eS j).2).2,
      fun j ↦ hβ0 (eS j).1, hβinj.comp (Subtype.coe_injective.comp eS.injective), fun n ↦ ?_⟩
    rw [hc_eq n]
    have hsum_S : ∑ i : Fin r, α i * β i ^ (n + 1) = ∑ i ∈ S, α i * β i ^ (n + 1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
      have hzero : α i = 0 := by
        by_contra hne
        exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hzero]
    rw [hsum_S, ← S.sum_coe_sort (fun i ↦ α i * β i ^ (n + 1)),
      Equiv.sum_comp eS (fun i : S ↦ α i.1 * β i.1 ^ (n + 1))]
  exact hmin S.card hS_ne.card_pos hS_lt ⟨α', β', hrep'⟩

/-- Moment rank `r` (`0 < r`) is equivalent to having minimal simple recurrence rank `r` with
nonzero sequence and nonzero constant characteristic coefficient. -/
theorem hasMomentRank_iff_hasMinimalSimpleRecurrenceNonzero {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    HasMomentRank c r ↔ HasMinimalSimpleRecurrenceNonzero c r := by
  constructor
  · intro hm
    have hc : c ≠ 0 := ne_zero_of_hasMomentRank hm
    have hrank : HasRecurrenceRank c r := (rrank_eq_mrank_of_hasMomentRank hm).1
    rcases (hasMomentRank_iff.mp hm).2.1 with ⟨α, β, hrep⟩
    have hβ0 : ∀ i, β i ≠ 0 := (isMomentRepresentation_iff.mp hrep).2.1
    have hβinj : Function.Injective β := (isMomentRepresentation_iff.mp hrep).2.2.1
    have hmin : LinearRecurrence.minCharPoly c = ∏ i : Fin r, (X - C (β i)) :=
      minCharPoly_eq_prod_of_isMomentRepresentation hrep
    have hdeg : (LinearRecurrence.minCharPoly c).natDegree = r := by
      rw [hmin, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (β i)]
      simp
    have hsep : (LinearRecurrence.minCharPoly c).Separable := by
      rw [hmin]
      exact separable_prod_X_sub_C_iff.mpr hβinj
    have hc0 : (LinearRecurrence.minCharPoly c).coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero, hmin, eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
        rw [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
        exact hβ0 i
    exact (hasMinimalSimpleRecurrenceNonzero_iff_minCharPoly hr).mpr ⟨hdeg, hsep, hc0⟩
  · rintro ⟨hc, hrank, a, ha, ha0⟩
    have hhelp := simple_help_roots_and_reciprocal hc hrank ha ha0
    have hlast : a (Fin.last r) ≠ 0 := hhelp.1
    have hroots0 : ∀ z : ℂ, (recurrenceCharPoly a).IsRoot z → z ≠ 0 := hhelp.2.1
    let E : LinearRecurrence ℂ := toLinearRecurrence a
    have hE_ord : E.order = r := toLinearRecurrence_order a
    have hE_sol : E.IsSolution c :=
      (isSolution_toLinearRecurrence_iff hlast).mpr
        (satisfiesRecurrence_iff.mp (satisfiesSimpleRecurrence_iff.mp ha).1).2
    have hE_char : E.charPoly = C (a (Fin.last r))⁻¹ * recurrenceCharPoly a :=
      charPoly_toLinearRecurrence hlast
    have hE_sep : E.charPoly.Separable := by
      rw [hE_char]
      exact (separable_C_mul_iff (inv_ne_zero hlast)).mpr (satisfiesSimpleRecurrence_iff.mp ha).2
    have hE_deg : E.charPoly.natDegree = r :=
      natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
    obtain ⟨β, hβinj, hβprod⟩ :=
      exists_inj_roots_of_monic_separable E.charPoly_monic hE_deg hE_sep
    let βE : Fin E.order → ℂ := fun i ↦ β ((finCongr hE_ord) i)
    have hβE_inj : Function.Injective βE := hβinj.comp (finCongr hE_ord).injective
    have hβ_char : E.charPoly = ∏ i : Fin E.order, (X - C (βE i)) := by
      rw [hβprod]
      exact (Equiv.prod_comp (finCongr hE_ord) (fun j : Fin r ↦ X - C (β j))).symm
    obtain ⟨A, hA⟩ :=
      (LinearRecurrence.isSolution_iff_exists_binetSeq hβE_inj hβ_char).mp hE_sol
    have hβ0 : ∀ i : Fin r, β i ≠ 0 := fun i ↦ by
      have hrootE : E.charPoly.IsRoot (β i) := by
        rw [IsRoot, hβprod, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [IsRoot, hE_char, eval_mul, eval_C] at hrootE
      exact hroots0 (β i) ((mul_eq_zero.mp hrootE).resolve_left (inv_ne_zero hlast))
    let α : Fin r → ℂ := fun i ↦ A ((finCongr hE_ord).symm i) * (β i)⁻¹
    have hc_eq (n : ℕ) : c n = ∑ i : Fin r, α i * β i ^ (n + 1) := by
      rw [hA n, LinearRecurrence.binetSeq_apply,
        ← Equiv.sum_comp (finCongr hE_ord).symm (fun j : Fin E.order ↦ A j * βE j ^ n)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [α, βE]
      rw [Equiv.apply_symm_apply, pow_succ', mul_assoc, ← mul_assoc (β i)⁻¹ (β i),
        inv_mul_cancel₀ (hβ0 i), one_mul]
    have hmin_r :
        ∀ r' : ℕ, 0 < r' → r' < r → ¬ ∃ α' β' : Fin r' → ℂ, IsMomentRepresentation c r' α' β' := by
      rintro r' hr'0 hlt ⟨α', β', hrep'⟩
      have hrank' :=
        (rrank_eq_mrank_of_hasMomentRank (hasMomentRank_of_isMomentRepresentation hr'0 hrep')).1
      exact hlt.ne (hrank'.unique hrank)
    have hα0 := forall_weights_ne_zero_of_minimal hc hmin_r hβ0 hβinj hc_eq
    exact hasMomentRank_of_isMomentRepresentation hr
      (isMomentRepresentation_iff.mpr ⟨hα0, hβ0, hβinj, hc_eq⟩)

private lemma zero_mem_discriminantVariety_of_mem {r : ℕ} {v : Fin (r + 1) → ℂ}
    (hv : v ∈ discriminantVariety r) : (0 : Fin (r + 1) → ℂ) ∈ discriminantVariety r := by
  rw [discriminantVariety_def] at hv ⊢
  have hsmul {s : ℂ} (hs : s ≠ 0) : s • v ∈ closure (repeatedRootLocus r) := by
    have hpre :
        closure (repeatedRootLocus r) ⊆
          (fun w : Fin (r + 1) → ℂ ↦ s • w) ⁻¹' closure (repeatedRootLocus r) := by
      refine closure_minimal (fun w hw ↦ subset_closure ?_)
        (isClosed_closure.preimage (continuous_const_smul s))
      rw [mem_repeatedRootLocus_iff] at hw ⊢
      rcases hw with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      rwa [recurrenceCharPoly_smul,
        rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hs) fun h0 ↦ by
          rw [h0, rootMultiplicity_zero] at hz
          omega),
        rootMultiplicity_C, zero_add]
    exact hpre hv
  have htend :
      Filter.Tendsto (fun n : ℕ ↦ Complex.ofReal ((1 : ℝ) / ((n : ℝ) + 1)) • v)
        Filter.atTop (nhds (0 : Fin (r + 1) → ℂ)) := by
    have hR : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1))) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hC : Filter.Tendsto (fun n : ℕ ↦ Complex.ofReal ((1 : ℝ) / ((n : ℝ) + 1)))
        Filter.atTop (nhds 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp hR
    simpa [zero_smul] using hC.smul (tendsto_const_nhds (x := v))
  refine isClosed_closure.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
  exact hsmul (Complex.ofReal_ne_zero.mpr (div_ne_zero one_ne_zero (by positivity)))

/-- Moment rank `r` (`0 < r`) is equivalent to the Hankel kernel and discriminant-variety
condition `HasHankelKernelCond c r`. -/
theorem hasMomentRank_iff_hasHankelKernelCond {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    HasMomentRank c r ↔ HasHankelKernelCond c r := by
  constructor
  · intro hm
    rcases (hasMomentRank_iff.mp hm).2.1 with ⟨α, β, hrep⟩
    have hβinj : Function.Injective β := (isMomentRepresentation_iff.mp hrep).2.2.1
    have hdet : ∀ t : ℕ, (hankelMatrix c (r - 1) t).det ≠ 0 :=
      det_hankelMatrix_ne_zero_of_isMomentRepresentation hr hrep
    have h0 := hankelMatrix_ker_and_rank_of_isMomentRepresentation (Nat.le_succ r) hrep 0
    have hkert :
        ∀ t : ℕ,
          LinearMap.ker (hankelMatrix c r t).mulVecLin =
            LinearMap.ker (hankelMatrix c r 0).mulVecLin := fun t ↦ by
      have ht := hankelMatrix_ker_and_rank_of_isMomentRepresentation (Nat.le_succ r) hrep t
      rw [ht.1, h0.1]
    have hnull0 : Module.finrank ℂ (LinearMap.ker (hankelMatrix c r 0).mulVecLin) = 1 := by
      simpa using h0.2.2
    have hnot_sub :
        ¬ ((LinearMap.ker (hankelMatrix c r 0).mulVecLin : Set (Fin (r + 1) → ℂ)) ⊆
            discriminantVariety r) := by
      let p : ℂ[X] := ∏ i : Fin r, (X - C (β i))
      let a : Fin (r + 1) → ℂ := fun j ↦ p.coeff (j : ℕ)
      have hp_deg : p.natDegree = r := by
        dsimp only [p]
        rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (β i)]
        simp
      have hpoly : recurrenceCharPoly a = p := recurrenceCharPoly_coeff_fin hp_deg.le
      have ha_ker : a ∈ LinearMap.ker (hankelMatrix c r 0).mulVecLin := by
        rw [h0.1, LinearMap.mem_ker]
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, finVandermonde_apply,
          Pi.zero_apply]
        have heval : p.eval (β i) = ∑ j : Fin (r + 1), β i ^ (j : ℕ) * a j := by
          rw [eval_eq_sum_range, hp_deg, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [← heval]
        dsimp only [p]
        rw [eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have ha_not : a ∉ discriminantVariety r :=
        not_mem_discriminantVariety_of_separable (hpoly ▸ hp_deg)
          (hpoly ▸ separable_prod_X_sub_C_iff.mpr hβinj)
      exact fun hsub ↦ ha_not (hsub ha_ker)
    exact ⟨hdet, hnull0, hkert, hnot_sub⟩
  · intro h3
    rw [hasMomentRank_iff_hasMinimalSimpleRecurrenceNonzero hr]
    rcases h3 with ⟨hdet, hnull0, hkert, hnot_sub⟩
    have hnt : Nontrivial ↥(LinearMap.ker (hankelMatrix c r 0).mulVecLin) :=
      Module.finrank_pos_iff.mp (by rw [hnull0]; exact zero_lt_one)
    obtain ⟨a₀, ha₀_ne⟩ := exists_ne (0 : ↥(LinearMap.ker (hankelMatrix c r 0).mulVecLin))
    obtain ⟨b, hb_ker, hb_not⟩ := Set.not_subset.mp hnot_sub
    have hex_a :
        ∃ a ∈ LinearMap.ker (hankelMatrix c r 0).mulVecLin,
          a ≠ 0 ∧ a ∉ discriminantVariety r := by
      by_cases hb0 : b = 0
      · refine ⟨a₀.1, a₀.2, fun h ↦ ha₀_ne (Subtype.ext h), fun ha₀_mem ↦ ?_⟩
        exact hb_not (hb0 ▸ zero_mem_discriminantVariety_of_mem ha₀_mem)
      · exact ⟨b, hb_ker, hb0, hb_not⟩
    rcases hex_a with ⟨a, ha_ker0, ha_ne, ha_not⟩
    have hc : c ≠ 0 := by
      intro hc0
      have hM0 : hankelMatrix c (r - 1) 0 = 0 := by ext i j; simp [hc0]
      have : Nonempty (Fin (r - 1 + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
      exact hdet 0 (by rw [hM0, Matrix.det_zero])
    have ha_ne' : ∃ j, a j ≠ 0 := Function.ne_iff.mp ha_ne
    have ha_rec : SatisfiesRecurrence r a c := by
      refine satisfiesRecurrence_iff.mpr ⟨ha_ne', fun t ↦ ?_⟩
      have ha_kert : a ∈ LinearMap.ker (hankelMatrix c r t).mulVecLin := by
        rw [hkert t]
        exact ha_ker0
      have hrow0 := congrFun (LinearMap.mem_ker.mp ha_kert) ⟨0, Nat.succ_pos r⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hankelMatrix_apply,
        Pi.zero_apply] at hrow0
      simpa [add_comm, mul_comm] using hrow0
    have ha_simp : SatisfiesSimpleRecurrence r a c := by
      refine satisfiesSimpleRecurrence_iff.mpr ⟨ha_rec, ?_⟩
      exact separable_of_ne_zero_of_not_mem_discriminantVariety ha_not
        (recurrenceCharPoly_ne_zero_iff.mpr ha_ne')
    have hrank : HasRecurrenceRank c r := by
      refine hasRecurrenceRank_iff.mpr ⟨hr, ⟨a, ha_rec⟩, ?_⟩
      rintro r' hr'0 hlt ⟨a', ha'⟩
      rcases satisfiesRecurrence_iff.mp ha' with ⟨⟨j0, hj0⟩, hrec'⟩
      let b' : Fin (r - 1 + 1) → ℂ := fun k ↦
        if hk : (k : ℕ) < r' + 1 then a' ⟨k, hk⟩ else 0
      have hb'_ne : b' ≠ 0 := fun hb0 ↦ by
        have hk := congrFun hb0 ⟨j0, by omega⟩
        simp only [b', j0.isLt, ↓reduceDIte, Pi.zero_apply] at hk
        exact hj0 hk
      have hb'_ker : hankelMatrix c (r - 1) 0 *ᵥ b' = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, hankelMatrix_apply, Pi.zero_apply]
        let e : Fin ((r' + 1) + ((r - 1 + 1) - (r' + 1))) ≃ Fin (r - 1 + 1) :=
          finCongr (by omega)
        rw [← Equiv.sum_comp e (fun k ↦ c (0 + (i : ℕ) + (k : ℕ)) * b' k),
          Fin.sum_univ_add (fun j ↦ c (0 + (i : ℕ) + (e j : ℕ)) * b' (e j))]
        have hsum1 :
            ∑ j : Fin (r' + 1), c (0 + (i : ℕ) + (e (Fin.castAdd _ j) : ℕ)) *
                b' (e (Fin.castAdd _ j)) = 0 := by
          have heq :
              (∑ j : Fin (r' + 1), c (0 + (i : ℕ) + (e (Fin.castAdd _ j) : ℕ)) *
                  b' (e (Fin.castAdd _ j))) =
                ∑ j : Fin (r' + 1), a' j * c ((j : ℕ) + (i : ℕ)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hval : (e (Fin.castAdd ((r - 1 + 1) - (r' + 1)) j) : ℕ) = (j : ℕ) := rfl
            simp only [b', hval, j.isLt, ↓reduceDIte, zero_add]
            rw [mul_comm, add_comm (i : ℕ) (j : ℕ)]
          rw [heq]
          exact hrec' (i : ℕ)
        have hsum2 :
            ∑ j : Fin ((r - 1 + 1) - (r' + 1)),
                c (0 + (i : ℕ) + (e (Fin.natAdd (r' + 1) j) : ℕ)) *
                  b' (e (Fin.natAdd (r' + 1) j)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hge : ¬ (e (Fin.natAdd (r' + 1) j) : ℕ) < r' + 1 := by
            change ¬ r' + 1 + (j : ℕ) < r' + 1
            omega
          dsimp only [b']
          rw [dite_eq_right_iff.mpr fun hlt ↦ absurd hlt hge, mul_zero]
        rw [hsum1, hsum2, add_zero]
      have hb0 := congrArg ((hankelMatrix c (r - 1) 0)⁻¹ *ᵥ ·) hb'_ker
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hdet 0).isUnit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hb0
      exact hb'_ne hb0
    have ha0 : (recurrenceCharPoly a).coeff 0 ≠ 0 := by
      rw [coeff_zero_recurrenceCharPoly]
      intro ha0
      let eR : Fin (r + 1) ≃ Fin ((r - 1 + 1) + 1) := finCongr (by omega)
      let b' : Fin (r - 1 + 1) → ℂ := fun j ↦ a (eR.symm (j.succ))
      have hb'_ne : b' ≠ 0 := by
        obtain ⟨k, hk⟩ := ha_ne'
        intro hb0
        have hk0 : (eR k : ℕ) ≠ 0 := by
          intro heq
          apply hk
          have h0 : k = 0 := Fin.ext (by simpa [eR] using heq)
          exact h0 ▸ ha0
        let k' : Fin (r - 1 + 1) := ⟨(eR k : ℕ) - 1, by omega⟩
        have hsucc : k'.succ = eR k := Fin.ext (by simp [k']; omega)
        have hzk := congrFun hb0 k'
        simp only [b', Pi.zero_apply, hsucc, Equiv.symm_apply_apply] at hzk
        exact hk hzk
      have hb'_ker : hankelMatrix c (r - 1) 1 *ᵥ b' = 0 := by
        ext i
        have hi := congrFun (LinearMap.mem_ker.mp ha_ker0) ⟨(i : ℕ), by omega⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hankelMatrix_apply,
          Pi.zero_apply] at hi ⊢
        rw [← Equiv.sum_comp eR.symm (fun k ↦ c (0 + (i : ℕ) + (k : ℕ)) * a k),
          Fin.sum_univ_succ] at hi
        have h0 : eR.symm 0 = 0 := Fin.ext rfl
        rw [h0, ha0, mul_zero, zero_add] at hi
        rw [← hi]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (eR.symm j.succ : ℕ) = (j : ℕ) + 1 := rfl
        rw [hj, show 1 + (i : ℕ) + (j : ℕ) = 0 + (i : ℕ) + ((j : ℕ) + 1) by omega]
      have hb0 := congrArg ((hankelMatrix c (r - 1) 1)⁻¹ *ᵥ ·) hb'_ker
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hdet 1).isUnit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hb0
      exact hb'_ne hb0
    exact ⟨hc, hrank, a, ha_simp, ha0⟩

/-- Minimal simple recurrence rank `r` with nonzero sequence and nonzero constant characteristic
term is equivalent to `ogf c` being a strictly proper reduced rational series with `r` simple
poles. -/
theorem hasMinimalSimpleRecurrenceNonzero_iff_isStrictlyProperSimplePoleSeries {c : ℕ → ℂ}
    {r : ℕ} (hr : 0 < r) :
    HasMinimalSimpleRecurrenceNonzero c r ↔ IsStrictlyProperSimplePoleSeries (ogf c) r := by
  constructor
  · rintro ⟨hc, hrank, a, ha, ha0⟩
    have hhelp := simple_help_roots_and_reciprocal hc hrank ha ha0
    have hlast : a (Fin.last r) ≠ 0 := hhelp.1
    let E : LinearRecurrence ℂ := toLinearRecurrence a
    have hE_ord : E.order = r := toLinearRecurrence_order a
    have hE_sol : E.IsSolution c :=
      (isSolution_toLinearRecurrence_iff hlast).mpr
        (satisfiesRecurrence_iff.mp (satisfiesSimpleRecurrence_iff.mp ha).1).2
    let Q : ℂ[X] := E.denomPoly
    let P : ℂ[X] := E.numeratorPoly c
    have hQ_eq : Q = C (a (Fin.last r))⁻¹ * reciprocalCharPoly a := by
      dsimp only [Q]
      rw [E.denomPoly_eq_reflect, hE_ord, charPoly_toLinearRecurrence hlast,
        Polynomial.reflect_C_mul, reciprocalCharPoly_eq_reflect]
    have hQ0 : Q.coeff 0 = 1 := E.denomPoly_coeff_zero
    have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ0
    have hQ_deg : Q.natDegree = r := by
      rw [hQ_eq, Polynomial.natDegree_C_mul (inv_ne_zero hlast), hhelp.2.2.1]
    have hQ_sep : Q.Separable := by
      rw [hQ_eq]
      exact (separable_C_mul_iff (inv_ne_zero hlast)).mpr hhelp.2.2.2.1
    have hP_deg : P.degree < r := by simpa [hE_ord] using E.degree_numeratorPoly_lt c
    have hmul : (Q : ℂ⟦X⟧) * ogf c = (P : ℂ⟦X⟧) := by
      rw [ogf_def]
      exact (E.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly c).mp hE_sol
    have hP_ne : P ≠ 0 := by
      intro hP0
      rw [hP0, Polynomial.coe_zero, mul_eq_zero] at hmul
      rcases hmul with hQ0' | hcg0
      · exact hQ_ne (Polynomial.coe_eq_zero_iff.mp hQ0')
      · apply hc
        ext n
        simpa using congrArg (PowerSeries.coeff n) hcg0
    have hcop : IsCoprime P Q := by
      classical
      by_contra hncop
      let D : ℂ[X] := EuclideanDomain.gcd P Q
      have hD_nunit : ¬ IsUnit D := by
        intro hDu
        obtain ⟨u, hu⟩ := hDu
        refine hncop ⟨EuclideanDomain.gcdA P Q * (↑u⁻¹ : ℂ[X]),
          EuclideanDomain.gcdB P Q * (↑u⁻¹ : ℂ[X]), ?_⟩
        calc
          EuclideanDomain.gcdA P Q * (↑u⁻¹ : ℂ[X]) * P +
              EuclideanDomain.gcdB P Q * (↑u⁻¹ : ℂ[X]) * Q
              = (P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q) *
                  (↑u⁻¹ : ℂ[X]) := by
                ring
          _ = D * (↑u⁻¹ : ℂ[X]) := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
          _ = (u : ℂ[X]) * (↑u⁻¹ : ℂ[X]) := by rw [hu]
          _ = 1 := Units.mul_inv u
      have hDP : D ∣ P := EuclideanDomain.gcd_dvd_left P Q
      have hDQ : D ∣ Q := EuclideanDomain.gcd_dvd_right P Q
      have hD_ne : D ≠ 0 := fun h0 ↦ hQ_ne (zero_dvd_iff.mp (h0 ▸ hDQ))
      have hD_pos : 0 < D.natDegree := by
        by_contra hle
        have hdeg0 : D.natDegree = 0 := Nat.eq_zero_of_not_pos hle
        have hDC : D = C (D.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
        have hDc0 : D.coeff 0 ≠ 0 := fun h0 ↦ hD_ne (by rw [hDC, h0, map_zero])
        exact hD_nunit (hDC ▸ isUnit_C.mpr hDc0.isUnit)
      obtain ⟨P', hP'⟩ := hDP
      obtain ⟨Q', hQ'⟩ := hDQ
      have hQ'_ne : Q' ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQ', h0, mul_zero])
      have hP'_ne : P' ≠ 0 := fun h0 ↦ hP_ne (by rw [hP', h0, mul_zero])
      have hQ'0 : Q'.coeff 0 ≠ 0 := fun h0 ↦ by
        have h0' := congrArg (fun f : ℂ[X] ↦ f.coeff 0) hQ'
        rw [hQ0, Polynomial.mul_coeff_zero, h0, mul_zero] at h0'
        exact one_ne_zero h0'
      let s : ℂ := (Q'.coeff 0)⁻¹
      let Q'' : ℂ[X] := C s * Q'
      let P'' : ℂ[X] := C s * P'
      have hQ''0 : Q''.coeff 0 = 1 := by
        rw [coeff_C_mul, inv_mul_cancel₀ hQ'0]
      have hmul'' : (Q'' : ℂ⟦X⟧) * PowerSeries.mk c = (P'' : ℂ⟦X⟧) := by
        have hD_ps : (D : ℂ⟦X⟧) ≠ 0 := fun h0 ↦ hD_ne (Polynomial.coe_eq_zero_iff.mp h0)
        refine mul_left_cancel₀ hD_ps ?_
        calc
          (D : ℂ⟦X⟧) * ((Q'' : ℂ⟦X⟧) * PowerSeries.mk c)
              = (C s : ℂ⟦X⟧) * ((Q : ℂ⟦X⟧) * ogf c) := by
                simp only [Q'', hQ', Polynomial.coe_mul, Polynomial.coe_C, ogf_def]
                ring
          _ = (C s : ℂ⟦X⟧) * (P : ℂ⟦X⟧) := by rw [hmul]
          _ = (D : ℂ⟦X⟧) * (P'' : ℂ⟦X⟧) := by
                simp only [P'', hP', Polynomial.coe_mul, Polynomial.coe_C]
                ring
      have hdeg_Q' : D.natDegree + Q'.natDegree = r := by
        rw [← natDegree_mul hD_ne hQ'_ne, ← hQ', hQ_deg]
      have hdeg_P' : D.natDegree + P'.natDegree < r := by
        rw [← natDegree_mul hD_ne hP'_ne, ← hP']
        exact natDegree_lt_iff_degree_lt hP_ne |>.mpr hP_deg
      let r' : ℕ := r - D.natDegree
      have hr'_pos : 0 < r' := by omega
      have hr'_lt : r' < r := by omega
      have hQ''_deg : Q''.natDegree ≤ r' := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero hQ'0)]
        omega
      have hP''_deg : P''.degree < r' := by
        refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
        rw [Polynomial.natDegree_C_mul (inv_ne_zero hQ'0)]
        omega
      have hE'_sol :=
        LinearRecurrence.isSolution_of_coe_mul_mk_eq_coe hQ''0 hQ''_deg hP''_deg hmul''
      exact (hasRecurrenceRank_iff.mp hrank).2.2 r' hr'_pos hr'_lt
        ⟨_, satisfiesRecurrence_charPoly_coeffs _ hE'_sol⟩
    exact isStrictlyProperSimplePoleSeries_iff.mpr ⟨P, Q, hQ0, hcop, hQ_sep, hQ_deg, hP_deg, hmul⟩
  · intro h5
    rcases isStrictlyProperSimplePoleSeries_iff.mp h5 with
      ⟨P, Q, hQ0, hcop, hQ_sep, hQ_deg, hP_deg, hmul⟩
    have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ0
    have hc : c ≠ 0 := by
      intro hc0
      have hP0 : P = 0 := by
        have hmk0 : PowerSeries.mk (0 : ℕ → ℂ) = 0 := by ext n; simp
        have h0 : (P : ℂ⟦X⟧) = 0 := by
          rw [← hmul, ogf_def, hc0, hmk0, mul_zero]
        exact Polynomial.coe_eq_zero_iff.mp h0
      rw [hP0, isCoprime_zero_left] at hcop
      obtain ⟨z, _, hzQ⟩ := Polynomial.isUnit_iff.mp hcop
      have hdeg0 : Q.natDegree = 0 := by rw [← hzQ, natDegree_C]
      omega
    let E : LinearRecurrence ℂ := ⟨r, fun i : Fin r ↦ -Q.coeff (r - (i : ℕ))⟩
    have hE_sol : E.IsSolution c :=
      LinearRecurrence.isSolution_of_coe_mul_mk_eq_coe hQ0 hQ_deg.le hP_deg
        (by simpa [ogf_def] using hmul)
    let a : Fin (r + 1) → ℂ := fun j ↦ E.charPoly.coeff (j : ℕ)
    have ha_rec : SatisfiesRecurrence r a c := satisfiesRecurrence_charPoly_coeffs E hE_sol
    have hE_deg : E.charPoly.natDegree = r :=
      natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
    have ha_eq (j : Fin (r + 1)) : a j = Q.coeff (r - (j : ℕ)) := by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with hjr | hjr
      · have hj_last : j = Fin.last r := Fin.ext hjr
        subst hj_last
        have hlead : E.charPoly.coeff r = 1 := by
          rw [← hE_deg]
          exact E.charPoly_monic.coeff_natDegree
        simp [a, Fin.last, hQ0, hlead]
      · simp only [a, LinearRecurrence.charPoly_coeff_of_lt (show (j : ℕ) < E.order from hjr),
          E, neg_neg]
    have ha0 : a 0 ≠ 0 := by
      rw [ha_eq 0, Fin.val_zero, Nat.sub_zero, ← hQ_deg]
      exact leadingCoeff_ne_zero.mpr hQ_ne
    have ha_last : a (Fin.last r) ≠ 0 := by
      rw [ha_eq (Fin.last r), Fin.val_last, Nat.sub_self, hQ0]
      exact one_ne_zero
    have hrec_Q : reciprocalCharPoly a = Q := by
      ext k
      by_cases hk : k ≤ r
      · rw [coeff_reciprocalCharPoly_of_le a hk, ha_eq, Fin.val_mk, Nat.sub_sub_self hk]
      · rw [coeff_reciprocalCharPoly_of_gt a (not_le.mp hk),
          coeff_eq_zero_of_natDegree_lt (hQ_deg.trans_lt (not_le.mp hk))]
    have ha_sep : (recurrenceCharPoly a).Separable := by
      rw [← separable_reciprocalCharPoly_iff ha0 ha_last, hrec_Q]
      exact hQ_sep
    have hcfin : LinearRecurrence.IsCFinite c := isCFinite_of_satisfiesRecurrence ha_rec
    let Emin := LinearRecurrence.minRecurrence c
    have hEmin_sol : Emin.IsSolution c := LinearRecurrence.isSolution_minRecurrence hcfin
    have hEmin_mul :
        (Emin.denomPoly : ℂ⟦X⟧) * ogf c = (Emin.numeratorPoly c : ℂ⟦X⟧) := by
      rw [ogf_def]
      exact (Emin.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly c).mp hEmin_sol
    have hpoly_eq : Emin.denomPoly * P = Q * Emin.numeratorPoly c := by
      apply Polynomial.coe_injective
      calc
        ((Emin.denomPoly * P : ℂ[X]) : ℂ⟦X⟧)
            = (Emin.denomPoly : ℂ⟦X⟧) * ((Q : ℂ⟦X⟧) * ogf c) := by
              rw [Polynomial.coe_mul, hmul]
        _ = (Q : ℂ⟦X⟧) * ((Emin.denomPoly : ℂ⟦X⟧) * ogf c) := by ring
        _ = ((Q * Emin.numeratorPoly c : ℂ[X]) : ℂ⟦X⟧) := by
              rw [hEmin_mul, Polynomial.coe_mul]
    have hQdvd : Q ∣ Emin.denomPoly :=
      hcop.symm.dvd_of_dvd_mul_right ⟨Emin.numeratorPoly c, hpoly_eq⟩
    have hEmin_dne : Emin.denomPoly ≠ 0 := fun h0 ↦ by
      have h := Emin.denomPoly_coeff_zero
      rw [h0, coeff_zero] at h
      exact zero_ne_one h
    have hdeg_ge : r ≤ (LinearRecurrence.minCharPoly c).natDegree := by
      calc
        r = Q.natDegree := hQ_deg.symm
        _ ≤ Emin.denomPoly.natDegree := natDegree_le_of_dvd hQdvd hEmin_dne
        _ ≤ Emin.order := Emin.denomPoly_natDegree_le
        _ = (LinearRecurrence.minCharPoly c).natDegree := LinearRecurrence.minRecurrence_order c
    have hdeg_le : (LinearRecurrence.minCharPoly c).natDegree ≤ r := by
      have hdvd := minCharPoly_dvd_recurrenceCharPoly_of_satisfiesRecurrence ha_rec
      have hne : recurrenceCharPoly a ≠ 0 :=
        recurrenceCharPoly_ne_zero_iff.mpr (satisfiesRecurrence_iff.mp ha_rec).1
      exact (natDegree_le_of_dvd hdvd hne).trans (natDegree_recurrenceCharPoly_le a)
    have hrank : HasRecurrenceRank c r := by
      simpa [le_antisymm hdeg_le hdeg_ge] using (rrank_eq_natDegree_minCharPoly hc hcfin).2
    refine ⟨hc, hrank, a, satisfiesSimpleRecurrence_iff.mpr ⟨ha_rec, ha_sep⟩, ?_⟩
    simpa [coeff_zero_recurrenceCharPoly] using ha0

private lemma isRadical_span_singleton_iff_separable {g : ℂ[X]} (hg : g ≠ 0) :
    (Ideal.span {g}).IsRadical ↔ g.Separable := by
  constructor
  · intro hrad
    rw [separable_iff_forall_rootMultiplicity_le_one hg]
    intro z
    by_contra hlt
    have hge : 2 ≤ g.rootMultiplicity z := by omega
    obtain ⟨v, hv⟩ := (pow_dvd_pow (X - C z) hge).trans (pow_rootMultiplicity_dvd g z)
    have hsq : ((X - C z) * v) ^ 2 ∈ Ideal.span {g} := by
      rw [Ideal.mem_span_singleton]
      refine ⟨v, ?_⟩
      calc
        ((X - C z) * v) ^ 2 = (X - C z) ^ 2 * v * v := by ring
        _ = g * v := by rw [← hv]
    have hmem : (X - C z) * v ∈ Ideal.span {g} :=
      hrad (Ideal.mem_radical_iff.mpr ⟨2, hsq⟩)
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨w, hw⟩ := hmem
    have hcancel : (X - C z) * v = (X - C z) * v * ((X - C z) * w) := by
      calc
        (X - C z) * v = g * w := hw
        _ = (X - C z) ^ 2 * v * w := by rw [hv]
        _ = (X - C z) * v * ((X - C z) * w) := by ring
    have hv_ne : (X - C z) * v ≠ 0 := by
      intro h0
      apply hg
      rw [hv, show (X - C z) ^ 2 * v = (X - C z) * ((X - C z) * v) by ring, h0, mul_zero]
    have h1 : 1 = (X - C z) * w := mul_left_cancel₀ hv_ne (by simpa [mul_one] using hcancel)
    have hdeg := congrArg Polynomial.natDegree h1
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; exact one_ne_zero h1
    rw [natDegree_one, natDegree_mul (X_sub_C_ne_zero z) hw_ne, natDegree_X_sub_C] at hdeg
    omega
  · intro hsep f hf
    rw [Ideal.mem_radical_iff] at hf
    rcases hf with ⟨n, hn⟩
    rw [Ideal.mem_span_singleton] at hn ⊢
    have hsplit : g.Splits := IsAlgClosed.splits g
    have hnodup : g.roots.Nodup := Polynomial.nodup_roots hsep
    let S : Finset ℂ := g.roots.toFinset
    have hS_val : S.val = g.roots :=
      (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hnodup)
    have hg_eq : g = C g.leadingCoeff * ∏ z ∈ S, (X - C z) := by
      calc
        g = C g.leadingCoeff * (g.roots.map fun z ↦ X - C z).prod := hsplit.eq_prod_roots
        _ = C g.leadingCoeff * (S.val.map fun z ↦ X - C z).prod := by rw [hS_val]
        _ = C g.leadingCoeff * ∏ z ∈ S, (X - C z) := rfl
    have hprod_dvd : (∏ z ∈ S, (X - C z)) ∣ f := by
      refine Finset.prod_dvd_of_coprime
        (fun x _ y _ hxy ↦ pairwise_coprime_X_sub_C Function.injective_id hxy) fun z hz ↦ ?_
      have hz_root : z ∈ g.roots := Multiset.mem_toFinset.mp hz
      have hzdvd : (X - C z) ∣ g := dvd_iff_isRoot.mpr ((mem_roots hg).mp hz_root)
      have hpow_dvd : (X - C z) ∣ f ^ n := hzdvd.trans hn
      exact (prime_X_sub_C z).dvd_of_dvd_pow hpow_dvd
    have hC_dvd : C g.leadingCoeff ∣ (1 : ℂ[X]) :=
      ⟨C g.leadingCoeff⁻¹, by rw [← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hg), map_one]⟩
    calc
      g = C g.leadingCoeff * ∏ z ∈ S, (X - C z) := hg_eq
      _ ∣ 1 * f := mul_dvd_mul hC_dvd hprod_dvd
      _ = f := one_mul f

/-- Minimal simple recurrence rank `r` (`0 < r`) with nonzero sequence and nonzero constant
characteristic term is equivalent to radicality of `recurrenceIdeal c`, minimal nonzero degree `r`,
and existence of a member with nonzero constant coefficient. -/
theorem hasMinimalSimpleRecurrenceNonzero_iff_hasRadicalRecurrenceIdealNonzero {c : ℕ → ℂ} {r : ℕ}
    (hr : 0 < r) :
    HasMinimalSimpleRecurrenceNonzero c r ↔ HasRadicalRecurrenceIdealNonzero c r := by
  rw [hasMinimalSimpleRecurrenceNonzero_iff_minCharPoly hr, hasRadicalRecurrenceIdealNonzero_iff]
  have hid : recurrenceIdeal c = Ideal.span {LinearRecurrence.minCharPoly c} := by
    rw [recurrenceIdeal_eq_annihilatorIdeal, LinearRecurrence.span_minCharPoly]
  constructor
  · rintro ⟨hdeg, hsep, hc0⟩
    have hmin_ne : LinearRecurrence.minCharPoly c ≠ 0 := fun h0 ↦ by
      rw [h0, natDegree_zero] at hdeg
      exact hr.ne hdeg
    have hmem : LinearRecurrence.minCharPoly c ∈ recurrenceIdeal c := by
      rw [hid, Ideal.mem_span_singleton]
    refine ⟨hid ▸ (isRadical_span_singleton_iff_separable hmin_ne).mpr hsep,
      ⟨LinearRecurrence.minCharPoly c, hmem, hmin_ne, hdeg⟩, ?_,
      ⟨LinearRecurrence.minCharPoly c, hmem, hc0⟩⟩
    intro p hp hp0
    rw [hid, Ideal.mem_span_singleton] at hp
    rw [← hdeg]
    exact natDegree_le_of_dvd hp hp0
  · rintro ⟨hrad, ⟨p, hp_mem, hp_ne, hp_deg⟩, hmin_deg, ⟨q, hq_mem, hq0⟩⟩
    have hbot : recurrenceIdeal c ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mem_bot] at hp_mem
      exact hp_ne hp_mem
    have hcfin : LinearRecurrence.IsCFinite c := by
      rwa [← LinearRecurrence.annihilatorIdeal_ne_bot_iff, ← recurrenceIdeal_eq_annihilatorIdeal]
    have hmin_ne : LinearRecurrence.minCharPoly c ≠ 0 :=
      (LinearRecurrence.minCharPoly_ne_zero_iff c).mpr hcfin
    have hmin_mem : LinearRecurrence.minCharPoly c ∈ recurrenceIdeal c := by
      rw [hid, Ideal.mem_span_singleton]
    have hdvd_p : LinearRecurrence.minCharPoly c ∣ p := by
      rwa [hid, Ideal.mem_span_singleton] at hp_mem
    have hdvd_q : LinearRecurrence.minCharPoly c ∣ q := by
      rwa [hid, Ideal.mem_span_singleton] at hq_mem
    have hdeg : (LinearRecurrence.minCharPoly c).natDegree = r :=
      le_antisymm ((natDegree_le_of_dvd hdvd_p hp_ne).trans hp_deg.le)
        (hmin_deg _ hmin_mem hmin_ne)
    have hsep : (LinearRecurrence.minCharPoly c).Separable :=
      (isRadical_span_singleton_iff_separable hmin_ne).mp (hid ▸ hrad)
    have hc0 : (LinearRecurrence.minCharPoly c).coeff 0 ≠ 0 := fun h0 ↦
      hq0 (X_dvd_iff.mp ((X_dvd_iff.mpr h0).trans hdvd_q))
    exact ⟨hdeg, hsep, hc0⟩

private lemma algCoeffs_eq_of_isMomentRepresentation {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r)
    {α β : Fin r → ℂ} (h : IsMomentRepresentation c r α β) :
    let a : Fin (r + 1) → ℂ := fun j ↦ (LinearRecurrence.minCharPoly c).coeff (j : ℕ)
    algCoeffs c r = a := by
  intro a
  have hmin : LinearRecurrence.minCharPoly c = ∏ i : Fin r, (X - C (β i)) :=
    minCharPoly_eq_prod_of_isMomentRepresentation h
  have hmon : (LinearRecurrence.minCharPoly c).Monic := by
    rw [hmin]
    exact monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (β i)
  have hdeg : (LinearRecurrence.minCharPoly c).natDegree = r := by
    rw [hmin, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (β i)]
    simp
  have ha_last : a (Fin.last r) = 1 := by
    have hlead : (LinearRecurrence.minCharPoly c).coeff r = 1 := by
      rw [← hdeg]
      exact hmon.coeff_natDegree
    simp [a, Fin.last, hlead]
  have hpoly : recurrenceCharPoly a = LinearRecurrence.minCharPoly c :=
    recurrenceCharPoly_coeff_fin hdeg.le
  have ha_mem : recurrenceCharPoly a ∈ recurrenceIdeal c := by
    rw [hpoly, recurrenceIdeal_eq_annihilatorIdeal,
      ← LinearRecurrence.minCharPoly_dvd_iff_mem_annihilatorIdeal]
  have hrec := recurrenceCharPoly_mem_recurrenceIdeal_iff.mp ha_mem
  have hmul : algHankel c r *ᵥ (fun j : Fin r ↦ a j.castSucc) = -initVec c r r := by
    ext t
    have ht := hrec (t : ℕ)
    rw [Fin.sum_univ_castSucc] at ht
    simp only [Fin.val_castSucc, Fin.val_last, ha_last, one_mul] at ht
    simp only [Matrix.mulVec, dotProduct, algHankel_apply, Pi.neg_apply, initVec_apply]
    have hsum :
        ∑ j : Fin r, c ((t : ℕ) + (j : ℕ)) * a j.castSucc =
          ∑ j : Fin r, a j.castSucc * c ((j : ℕ) + (t : ℕ)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, add_comm (t : ℕ) (j : ℕ)]
    rw [hsum]
    exact eq_neg_of_add_eq_zero_left ht
  have hdet := det_algHankel_ne_zero_of_isMomentRepresentation hr h
  have hinv : (fun j : Fin r ↦ a j.castSucc) = -((algHankel c r)⁻¹ *ᵥ initVec c r r) := by
    have h := congrArg ((algHankel c r)⁻¹ *ᵥ ·) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec,
      Matrix.mulVec_neg] at h
  ext j
  induction j using Fin.lastCases with
  | last => rw [algCoeffs_last, ha_last]
  | cast j =>
    rw [algCoeffs_castSucc]
    exact (congrFun hinv j).symm

private lemma mrankAlgPassesStep5_of_isMomentRepresentation {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r)
    {α β : Fin r → ℂ} (h : IsMomentRepresentation c r α β) : MrankAlgPassesStep5 c r := by
  have hdet := det_algHankel_ne_zero_of_isMomentRepresentation hr h
  have ha_eq := algCoeffs_eq_of_isMomentRepresentation hr h
  have hmin : LinearRecurrence.minCharPoly c = ∏ i : Fin r, (X - C (β i)) :=
    minCharPoly_eq_prod_of_isMomentRepresentation h
  have hdeg : (LinearRecurrence.minCharPoly c).natDegree = r := by
    rw [hmin, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (β i)]
    simp
  have hpoly : algPoly c r = LinearRecurrence.minCharPoly c := by
    rw [algPoly_def, ha_eq]
    exact recurrenceCharPoly_coeff_fin hdeg.le
  have hmem : recurrenceCharPoly (algCoeffs c r) ∈ recurrenceIdeal c := by
    rw [← algPoly_def, hpoly, recurrenceIdeal_eq_annihilatorIdeal,
      ← LinearRecurrence.minCharPoly_dvd_iff_mem_annihilatorIdeal]
  exact mrankAlgPassesStep5_iff.mpr
    ⟨hr, hdet, satisfiesRecurrence_iff.mpr
      ⟨⟨Fin.last r, by simp⟩, recurrenceCharPoly_mem_recurrenceIdeal_iff.mp hmem⟩⟩

/-- Step-7 $\boldsymbol{\alpha}$ specification: any `r`-term moment representation `(α, β)` with
`0 < r` makes $\textsc{mrank}(\mathcal{C})$ return `α`; conversely, if $\textsc{mrank}(\mathcal{C})$
returns `α` and `β` enumerates the distinct roots of `algPoly c r` with
`α = initVec c r 0 ᵥ* (modVandermonde β)⁻¹`, then `IsMomentRepresentation c r α β`. -/
theorem mrankAlgReturns_spec {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) {α β : Fin r → ℂ} :
    (IsMomentRepresentation c r α β → MrankAlgReturns c r α) ∧
      (MrankAlgReturns c r α → Function.Injective β → (∀ i, (algPoly c r).IsRoot (β i)) →
        α = initVec c r 0 ᵥ* (modVandermonde β)⁻¹ → IsMomentRepresentation c r α β) := by
  constructor
  · intro hrep
    have hβ0 : ∀ i, β i ≠ 0 := (isMomentRepresentation_iff.mp hrep).2.1
    have hβinj : Function.Injective β := (isMomentRepresentation_iff.mp hrep).2.2.1
    have hc_eq := (isMomentRepresentation_iff.mp hrep).2.2.2
    have hstep5 : MrankAlgPassesStep5 c r := mrankAlgPassesStep5_of_isMomentRepresentation hr hrep
    have hrank : HasRecurrenceRank c r :=
      (rrank_eq_mrank_of_hasMomentRank (hasMomentRank_of_isMomentRepresentation hr hrep)).1
    have hfirst : MrankAlgFirstStop c r := by
      refine mrankAlgFirstStop_iff.mpr ⟨hstep5, fun r' hr'0 hlt h5' ↦ ?_⟩
      exact (hasRecurrenceRank_iff.mp hrank).2.2 r' hr'0 hlt
        ⟨_, (mrankAlgPassesStep5_iff.mp h5').2.2⟩
    have ha_eq := algCoeffs_eq_of_isMomentRepresentation hr hrep
    have hmin : LinearRecurrence.minCharPoly c = ∏ i : Fin r, (X - C (β i)) :=
      minCharPoly_eq_prod_of_isMomentRepresentation hrep
    have hdeg : (LinearRecurrence.minCharPoly c).natDegree = r := by
      rw [hmin, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (β i)]
      simp
    have hpoly : algPoly c r = ∏ i : Fin r, (X - C (β i)) := by
      rw [algPoly_def, ha_eq, ← hmin]
      exact recurrenceCharPoly_coeff_fin hdeg.le
    have hsep : (algPoly c r).Separable := by
      rw [hpoly]
      exact separable_prod_X_sub_C_iff.mpr hβinj
    have hroots : ∀ i, (algPoly c r).IsRoot (β i) := fun i ↦ by
      rw [IsRoot, hpoly, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hunit : IsUnit (modVandermonde β) := isUnit_modVandermonde_iff.mpr ⟨hβ0, hβinj⟩
    have hdetV : IsUnit (modVandermonde β).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hvec : α ᵥ* modVandermonde β = initVec c r 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, modVandermonde_apply, initVec_apply, zero_add]
      rw [hc_eq (j : ℕ)]
    have hα : α = initVec c r 0 ᵥ* (modVandermonde β)⁻¹ := by
      have h := congrArg (· ᵥ* (modVandermonde β)⁻¹) hvec
      rwa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdetV, Matrix.vecMul_one] at h
    exact mrankAlgReturns_iff.mpr ⟨hfirst, hsep, β, hβinj, hroots, hunit, hα⟩
  · rintro hret hβinj hβroots hα
    rcases mrankAlgReturns_iff.mp hret with
      ⟨hfirst, hsep, β', hβ'inj, hβ'roots, hunit', _⟩
    have hβ'0 : ∀ j, β' j ≠ 0 := (isUnit_modVandermonde_iff.mp hunit').1
    have hprod' : algPoly c r = ∏ j : Fin r, (X - C (β' j)) :=
      eq_prod_X_sub_C_of_roots_injective (monic_algPoly c r) (natDegree_algPoly c r)
        hβ'inj hβ'roots
    have hβ0 : ∀ i, β i ≠ 0 := fun i ↦ by
      have hri := hβroots i
      rw [IsRoot, hprod', eval_prod, Finset.prod_eq_zero_iff] at hri
      rcases hri with ⟨j, _, hj⟩
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
      exact hj ▸ hβ'0 j
    have hunit : IsUnit (modVandermonde β) := isUnit_modVandermonde_iff.mpr ⟨hβ0, hβinj⟩
    have hdetV : IsUnit (modVandermonde β).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hprod : algPoly c r = ∏ i : Fin r, (X - C (β i)) :=
      eq_prod_X_sub_C_of_roots_injective (monic_algPoly c r) (natDegree_algPoly c r)
        hβinj hβroots
    let E : LinearRecurrence ℂ := toLinearRecurrence (algCoeffs c r)
    have hlast : algCoeffs c r (Fin.last r) ≠ 0 := by simp
    have hE_ord : E.order = r := toLinearRecurrence_order _
    have hstep5 := mrankAlgPassesStep5_iff.mp (mrankAlgFirstStop_iff.mp hfirst).1
    have hE_sol : E.IsSolution c :=
      (isSolution_toLinearRecurrence_iff hlast).mpr
        (satisfiesRecurrence_iff.mp hstep5.2.2).2
    have hE_char : E.charPoly = algPoly c r := by
      rw [charPoly_toLinearRecurrence hlast, algCoeffs_last, inv_one, map_one, one_mul,
        ← algPoly_def]
    let βE : Fin E.order → ℂ := fun i ↦ β ((finCongr hE_ord) i)
    have hβE_inj : Function.Injective βE := hβinj.comp (finCongr hE_ord).injective
    have hE_prod : E.charPoly = ∏ i : Fin E.order, (X - C (βE i)) := by
      rw [hE_char, hprod]
      exact (Equiv.prod_comp (finCongr hE_ord) (fun j : Fin r ↦ X - C (β j))).symm
    obtain ⟨A, hA⟩ :=
      (LinearRecurrence.isSolution_iff_exists_binetSeq hβE_inj hE_prod).mp hE_sol
    let α' : Fin r → ℂ := fun i ↦ A ((finCongr hE_ord).symm i) * (β i)⁻¹
    have hc_eq (n : ℕ) : c n = ∑ i : Fin r, α' i * β i ^ (n + 1) := by
      rw [hA n, LinearRecurrence.binetSeq_apply,
        ← Equiv.sum_comp (finCongr hE_ord).symm (fun j : Fin E.order ↦ A j * βE j ^ n)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [α', βE]
      rw [Equiv.apply_symm_apply, pow_succ', mul_assoc, ← mul_assoc (β i)⁻¹ (β i),
        inv_mul_cancel₀ (hβ0 i), one_mul]
    have hvec' : α' ᵥ* modVandermonde β = initVec c r 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, modVandermonde_apply, initVec_apply, zero_add]
      rw [hc_eq (j : ℕ)]
    have hα_eq_α' : α = α' := by
      have h := congrArg (· ᵥ* (modVandermonde β)⁻¹) hvec'
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdetV, Matrix.vecMul_one] at h
      rw [hα, h]
    have hc_eq' (n : ℕ) : c n = ∑ i : Fin r, α i * β i ^ (n + 1) := by
      rw [hα_eq_α']
      exact hc_eq n
    have hc : c ≠ 0 := by
      intro hc0
      have hM0 : algHankel c r = 0 := by ext i j; simp [hc0]
      have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      exact hstep5.2.1 (by rw [hM0, Matrix.det_zero])
    have hmin_r :
        ∀ r' : ℕ, 0 < r' → r' < r → ¬ ∃ α' β' : Fin r' → ℂ, IsMomentRepresentation c r' α' β' := by
      rintro r' hr'0 hlt ⟨α₁, β₁, hrep₁⟩
      exact (mrankAlgFirstStop_iff.mp hfirst).2 r' hr'0 hlt
        (mrankAlgPassesStep5_of_isMomentRepresentation hr'0 hrep₁)
    have hα0 := forall_weights_ne_zero_of_minimal hc hmin_r hβ0 hβinj hc_eq'
    exact isMomentRepresentation_iff.mpr ⟨hα0, hβ0, hβinj, hc_eq'⟩

/-- Moment rank `r` (`0 < r`) is equivalent to $\textsc{mrank}(\mathcal{C})$ returning `r` and
some coefficient vector `α : Fin r → ℂ`. -/
theorem hasMomentRank_iff_exists_mrankAlgReturns {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    HasMomentRank c r ↔ ∃ α : Fin r → ℂ, MrankAlgReturns c r α := by
  constructor
  · intro hm
    rcases (hasMomentRank_iff.mp hm).2.1 with ⟨α, β, hrep⟩
    exact ⟨α, (mrankAlgReturns_spec hr).1 hrep⟩
  · rintro ⟨α, hret⟩
    rcases (mrankAlgReturns_iff.mp hret).2.2 with ⟨β, hβinj, hβroots, _, hα⟩
    exact hasMomentRank_of_isMomentRepresentation hr
      ((mrankAlgReturns_spec hr).2 hret hβinj hβroots hα)

end Equivalences

end Papers.arxiv_2101_00302
