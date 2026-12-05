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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2101_00302.MomentRankAlgebra
public import Papers.arxiv_2101_00302.MomentRankAnalysis
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.TFAE
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Unitary Rank, Exponential Generating Transforms, and Vandermonde Gramians

This module formalizes Section 4 of Joshua Cooper and Grant Fickes, *Recurrence Ranks and Moment
Sequences* (`arXiv:2101.00302v1`), proving uniqueness and well-definedness of unitary rank, the
eight-way characterization of positive unitary rank, the repaired Hermitian Vandermonde Gramian
corollary for real sequences, and an explicit non-vacuity witness, isolated inside
`Papers.arxiv_2101_00302` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_00302.isUnitaryRepresentation_unique_perm`,
  `hasUnitaryRank_of_isUnitaryRepresentation`, `urank_eq_of_isUnitaryRepresentation`,
  `hasSum_ogfPos_of_isUnitaryRepresentation`: uniqueness of unitary representations up to index
  permutation, well-definedness of `urank`, and rational generating function convergence near `0`.
* `Papers.arxiv_2101_00302.HasMrankAlgNaturalWeights`,
  `HasSimpleRecurrenceNaturalWeights`, `HasPrependVandermondeFactorization`,
  `IsExpNegIntDivOgfPoly`, `HasShiftWaringNaturalWeights`: predicates for the unitary-rank
  characterization conditions.
* `Papers.arxiv_2101_00302.tfae_unitaryRank`, `urank_eq_coe_tfae`: eight-way (and nine-way with
  `urank c = (r : ℕ∞)`) equivalence theorem for positive unitary rank `0 < r`.
* `Papers.arxiv_2101_00302.forall_im_eq_zero_of_isUnitaryRepresentation_of_isInfPosSemidef`,
  `eRank_lt_top_of_hasVandermondeGramian`,
  `cor_real_seq_unitary_posSemidef_gramian`,
  `hasNondegenerateVandermondeGramian_prependConst_iff`,
  `cor_real_seq_exists_posSemidef_finiteRank_gramian`: repaired equivalences between
  positive-integer real atomic complex measures and finite-rank positive-semidefinite prepended
  infinite Hankel matrices with non-degenerate Hermitian Vandermonde Gramians.
* `Papers.arxiv_2101_00302.unitaryRank_nonvacuous_witness`: explicit witness
  `c n = 2 * 1 ^ n + 3 ^ n` of unitary rank `3` satisfying all characterizations simultaneously.

## Source correspondence

* `arXiv:2101.00302v1`, Section 4 (,  parts
  (1)–(8), and the final positive-semidefinite Vandermonde Gramian corollary).

## Formalization Notes

* In  part (3), the natural numbers summing to `r` are the Binet/moment
  multiplicity weights of `shiftSeq c` rather than the `r' + 1` recurrence coefficients, together
  with `HasMinimalSimpleRecurrenceNonzero (shiftSeq c) r'`.
* In  parts (4) and (5), non-vanishing Vandermonde generators `β i ≠ 0`
  are required because `0 ^ 0 = 1` whereas `0 ^ n = 0` for `n ≥ 1`.
* In  part (7), the binary catalecticant form is evaluated on `shiftSeq c`
  and the scale-invariant multiplicity weight recovered from Waring parameters `(α, β, lam)` is
  `lam j * α j ^ (2 * r' + 1) / β j = (k j : ℂ)` with positive naturals `k j` summing to `r`.
* In  part (8), all atoms of `μ` must be nonzero and moments match on
  `n ≥ 1` (`IsPosComplexMomentSeq μ c`).
* In Section 4's final corollary, "integer masses" on `ℂ` must be positive natural masses on
  nonzero real atoms (`IsRealNonzeroNatAtomicComplexMeasure μ r`), the Gramian factorization is
  the Hermitian non-degenerate Vandermonde Gramian `(infVandermonde β)ᴴ * infVandermonde β`, and
  reality of `(c n)_{n ≥ 1}` holds for `1 ≤ n`.
-/

public section

namespace Papers.arxiv_2101_00302

open MeasureTheory Polynomial
open scoped ComplexOrder Matrix PowerSeries

/-! ### 1. Characterization predicates for unitary rank -/

section Predicates

/-- Algorithm characterization for unitary rank `r`: $\textsc{mrank}(T[\mathcal{C}])$ returns some
`r'` and natural-number multiplicity weights summing to `r`. -/
def HasMrankAlgNaturalWeights (c : ℕ → ℂ) (r : ℕ) : Prop :=
  ∃ (r' : ℕ) (α : Fin r' → ℕ),
    MrankAlgReturns (shiftSeq c) r' (fun i ↦ (α i : ℂ)) ∧ (∑ i : Fin r', α i) = r

/-- Unfolding characterization for `HasMrankAlgNaturalWeights c r`. -/
@[grind =]
theorem hasMrankAlgNaturalWeights_iff {c : ℕ → ℂ} {r : ℕ} :
    HasMrankAlgNaturalWeights c r ↔
      ∃ (r' : ℕ) (α : Fin r' → ℕ),
        MrankAlgReturns (shiftSeq c) r' (fun i ↦ (α i : ℂ)) ∧ (∑ i : Fin r', α i) = r :=
  Iff.rfl

/-- Simple-recurrence and natural-multiplicity moment representation characterization for unitary
rank `r` on the shifted sequence `shiftSeq c`. -/
def HasSimpleRecurrenceNaturalWeights (c : ℕ → ℂ) (r : ℕ) : Prop :=
  ∃ (r' : ℕ) (α : Fin r' → ℕ) (β : Fin r' → ℂ),
    r' ≤ r ∧ HasMinimalSimpleRecurrenceNonzero (shiftSeq c) r' ∧
      IsMomentRepresentation (shiftSeq c) r' (fun i ↦ (α i : ℂ)) β ∧ (∑ i : Fin r', α i) = r

/-- Unfolding characterization for `HasSimpleRecurrenceNaturalWeights c r`. -/
@[grind =]
theorem hasSimpleRecurrenceNaturalWeights_iff {c : ℕ → ℂ} {r : ℕ} :
    HasSimpleRecurrenceNaturalWeights c r ↔
      ∃ (r' : ℕ) (α : Fin r' → ℕ) (β : Fin r' → ℂ),
        r' ≤ r ∧ HasMinimalSimpleRecurrenceNonzero (shiftSeq c) r' ∧
          IsMomentRepresentation (shiftSeq c) r' (fun i ↦ (α i : ℂ)) β ∧
            (∑ i : Fin r', α i) = r :=
  Iff.rfl

/-- Prepended Hankel–Vandermonde factorization `H'_{r - 1, t} = Vᵀ D^t V` with nonzero generators
`β : Fin r → ℂ` for `prependConst (r : ℂ) c`. -/
def HasPrependVandermondeFactorization (c : ℕ → ℂ) (r : ℕ) : Prop :=
  ∃ β : Fin r → ℂ, (∀ i, β i ≠ 0) ∧
    ∀ t : ℕ,
      hankelMatrix (prependConst (r : ℂ) c) (r - 1) t =
        (finVandermonde (n := r - 1 + 1) β)ᵀ * (Matrix.diagonal β) ^ t *
          finVandermonde (n := r - 1 + 1) β

/-- Unfolding characterization for `HasPrependVandermondeFactorization c r`. -/
@[grind =]
theorem hasPrependVandermondeFactorization_iff {c : ℕ → ℂ} {r : ℕ} :
    HasPrependVandermondeFactorization c r ↔
      ∃ β : Fin r → ℂ, (∀ i, β i ≠ 0) ∧
        ∀ t : ℕ,
          hankelMatrix (prependConst (r : ℂ) c) (r - 1) t =
            (finVandermonde (n := r - 1 + 1) β)ᵀ * (Matrix.diagonal β) ^ t *
              finVandermonde (n := r - 1 + 1) β :=
  Iff.rfl

/-- Exponential-integral generating-function condition: `expNegIntDivOgf c` is a polynomial of
degree `r` with only nonzero complex roots. -/
def IsExpNegIntDivOgfPoly (c : ℕ → ℂ) (r : ℕ) : Prop :=
  ∃ P : Polynomial ℂ,
    P.natDegree = r ∧ (∀ z : ℂ, P.IsRoot z → z ≠ 0) ∧ expNegIntDivOgf c = (P : ℂ⟦X⟧)

/-- Unfolding characterization for `IsExpNegIntDivOgfPoly c r`. -/
@[grind =]
theorem isExpNegIntDivOgfPoly_iff {c : ℕ → ℂ} {r : ℕ} :
    IsExpNegIntDivOgfPoly c r ↔
      ∃ P : Polynomial ℂ,
        P.natDegree = r ∧ (∀ z : ℂ, P.IsRoot z → z ≠ 0) ∧ expNegIntDivOgf c = (P : ℂ⟦X⟧) :=
  Iff.rfl

/-- Shifted binary Waring decomposition with positive natural multiplicity weights summing to
`r`. -/
def HasShiftWaringNaturalWeights (c : ℕ → ℂ) (r : ℕ) : Prop :=
  ∃ (r' : ℕ) (k : Fin r' → ℕ) (α β lam : Fin r' → ℂ),
    0 < r' ∧ (∀ j, 0 < k j) ∧ (∑ j : Fin r', k j) = r ∧
      (∀ j, α j ≠ 0) ∧ (∀ j, β j ≠ 0) ∧ (∀ j, lam j ≠ 0) ∧
        Function.Injective (fun j ↦ α j / β j) ∧
          (∀ j, lam j * α j ^ (2 * r' + 1) / β j = (k j : ℂ)) ∧
            ∀ t : ℕ, hankelBinaryForm (shiftSeq c) r' t = waringBinaryForm α β lam t

/-- Unfolding characterization for `HasShiftWaringNaturalWeights c r`. -/
@[grind =]
theorem hasShiftWaringNaturalWeights_iff {c : ℕ → ℂ} {r : ℕ} :
    HasShiftWaringNaturalWeights c r ↔
      ∃ (r' : ℕ) (k : Fin r' → ℕ) (α β lam : Fin r' → ℂ),
        0 < r' ∧ (∀ j, 0 < k j) ∧ (∑ j : Fin r', k j) = r ∧
          (∀ j, α j ≠ 0) ∧ (∀ j, β j ≠ 0) ∧ (∀ j, lam j ≠ 0) ∧
            Function.Injective (fun j ↦ α j / β j) ∧
              (∀ j, lam j * α j ^ (2 * r' + 1) / β j = (k j : ℂ)) ∧
                ∀ t : ℕ, hankelBinaryForm (shiftSeq c) r' t = waringBinaryForm α β lam t :=
  Iff.rfl

end Predicates

/-! ### 2. Uniqueness and well-definedness of unitary rank -/

section UnitaryRankUniqueness

/-- Grouping a unitary representation `β : Fin r → ℂ` by its distinct values yields a moment
representation of `shiftSeq c` with positive natural-number multiplicities summing to `r`. -/
private lemma group_isUnitaryRepresentation {c : ℕ → ℂ} {r : ℕ} {β : Fin r → ℂ}
    (h : IsUnitaryRepresentation c r β) :
    ∃ (r' : ℕ) (m : Fin r' → ℕ) (δ : Fin r' → ℂ),
      (∀ j, 0 < m j) ∧ (∑ j : Fin r', m j) = r ∧
        (∀ z : ℂ,
          (Finset.univ.filter fun i : Fin r ↦ β i = z).card =
            ∑ j : Fin r', if δ j = z then m j else 0) ∧
        IsMomentRepresentation (shiftSeq c) r' (fun j ↦ (m j : ℂ)) δ := by
  classical
  rcases isUnitaryRepresentation_iff.mp h with ⟨hβ0, hc⟩
  let S : Finset ℂ := Finset.univ.image β
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let δ : Fin S.card → ℂ := fun j ↦ (eS j : ℂ)
  have hδ_inj : Function.Injective δ := Subtype.coe_injective.comp eS.injective
  let m : Fin S.card → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin r ↦ β i = δ j).card
  have hm_pos : ∀ j : Fin S.card, 0 < m j := fun j ↦ by
    rcases Finset.mem_image.mp (eS j).2 with ⟨i, _, hi⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hδ0 : ∀ j : Fin S.card, δ j ≠ 0 := fun j ↦ by
    rcases Finset.mem_image.mp (eS j).2 with ⟨i, _, hi⟩
    change (eS j : ℂ) ≠ 0
    rw [← hi]
    exact hβ0 i
  have hm_sum : (∑ j : Fin S.card, m j) = r := by
    calc
      ∑ j : Fin S.card, m j
          = ∑ z : S, (Finset.univ.filter fun i : Fin r ↦ β i = (z : ℂ)).card :=
            Equiv.sum_comp eS fun z : S ↦
              (Finset.univ.filter fun i : Fin r ↦ β i = (z : ℂ)).card
      _ = ∑ z ∈ S, (Finset.univ.filter fun i : Fin r ↦ β i = z).card :=
            S.sum_coe_sort fun z ↦ (Finset.univ.filter fun i : Fin r ↦ β i = z).card
      _ = (Finset.univ : Finset (Fin r)).card :=
            (Finset.card_eq_sum_card_image β Finset.univ).symm
      _ = r := by simp
  have hfiber (z : ℂ) :
      (Finset.univ.filter fun i : Fin r ↦ β i = z).card =
        ∑ j : Fin S.card, if δ j = z then m j else 0 := by
    by_cases hz : z ∈ S
    · let j₀ : Fin S.card := eS.symm ⟨z, hz⟩
      have hj₀ : δ j₀ = z := by simp [δ, j₀]
      rw [Finset.sum_eq_single j₀
        (fun j _ hj ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (hδ_inj (heq.trans hj₀.symm)) hj)
        (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem)]
      simp [m, hj₀]
    · have hemp : (Finset.univ.filter fun i : Fin r ↦ β i = z) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        exact hz (Finset.mem_filter.mp hi |>.2 ▸ Finset.mem_image_of_mem β (Finset.mem_univ i))
      rw [hemp, Finset.card_empty, eq_comm]
      exact Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ (eS j).2) hz
  have hrep : IsMomentRepresentation (shiftSeq c) S.card (fun j ↦ (m j : ℂ)) δ := by
    refine isMomentRepresentation_iff.mpr
      ⟨fun j ↦ Nat.cast_ne_zero.mpr (hm_pos j).ne', hδ0, hδ_inj, fun n ↦ ?_⟩
    rw [shiftSeq_apply, hc (n + 1) (Nat.succ_pos n)]
    calc
      ∑ i : Fin r, β i ^ (n + 1)
          = ∑ i : Fin r, ∑ z ∈ S, if β i = z then z ^ (n + 1) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have him : β i ∈ S := Finset.mem_image_of_mem β (Finset.mem_univ i)
            rw [Finset.sum_ite_eq S (β i) (fun z ↦ z ^ (n + 1)),
              ite_eq_left_iff.mpr fun hnot ↦ absurd him hnot]
      _ = ∑ z ∈ S, ∑ i : Fin r, if β i = z then z ^ (n + 1) else 0 := Finset.sum_comm
      _ = ∑ z ∈ S, ((Finset.univ.filter fun i : Fin r ↦ β i = z).card : ℂ) * z ^ (n + 1) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j : Fin S.card, (m j : ℂ) * δ j ^ (n + 1) := by
            rw [← S.sum_coe_sort fun z ↦
                ((Finset.univ.filter fun i : Fin r ↦ β i = z).card : ℂ) * z ^ (n + 1),
              ← Equiv.sum_comp eS fun z : S ↦
                ((Finset.univ.filter fun i : Fin r ↦ β i = (z : ℂ)).card : ℂ) * (z : ℂ) ^ (n + 1)]
  exact ⟨S.card, m, δ, hm_pos, hm_sum, hfiber, hrep⟩

/-- Expanding natural-number multiplicities `α : Fin r' → ℕ` summing to `r` on nonzero generators
`δ : Fin r' → ℂ` yields an `r`-term unitary representation of `c` (preserving any predicate `P`
satisfied by all `δ j`). -/
private lemma exists_isUnitaryRepresentation_of_nat_weights {c : ℕ → ℂ} {r r' : ℕ}
    {α : Fin r' → ℕ} {δ : Fin r' → ℂ} {P : ℂ → Prop}
    (hδ0 : ∀ j, δ j ≠ 0) (hP : ∀ j, P (δ j)) (hsum : (∑ j : Fin r', α j) = r)
    (hc : ∀ n : ℕ, shiftSeq c n = ∑ j : Fin r', (α j : ℂ) * δ j ^ (n + 1)) :
    ∃ β : Fin r → ℂ, IsUnitaryRepresentation c r β ∧ ∀ i, P (β i) := by
  classical
  let B : Multiset ℂ := ∑ j : Fin r', Multiset.replicate (α j) (δ j)
  have hcard_finset (s : Finset (Fin r')) :
      (∑ j ∈ s, Multiset.replicate (α j) (δ j)).card = ∑ j ∈ s, α j := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hcard : Multiset.card B = r := (hcard_finset Finset.univ).trans hsum
  have hmem (z : ℂ) (hz : z ∈ B) : z ≠ 0 ∧ P z := by
    dsimp only [B] at hz
    rcases Multiset.mem_sum.mp hz with ⟨j, _, hj⟩
    have hzj : z = δ j := Multiset.eq_of_mem_replicate hj
    exact ⟨hzj ▸ hδ0 j, hzj ▸ hP j⟩
  have hmap_sum (n : ℕ) (s : Finset (Fin r')) :
      ((∑ j ∈ s, Multiset.replicate (α j) (δ j)).map (· ^ n)).sum =
        ∑ j ∈ s, (α j : ℂ) * δ j ^ n := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih, nsmul_eq_mul]
  have hpow (n : ℕ) (hn : 1 ≤ n) : c n = (B.map (· ^ n)).sum := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    have hck := hc k
    rw [shiftSeq_apply] at hck
    rw [hck, ← hmap_sum (k + 1) Finset.univ]
  let L : List ℂ := B.toList
  have hL_coe : (L : Multiset ℂ) = B := Multiset.coe_toList B
  have hlen : L.length = r := by simpa [L] using hcard
  let β : Fin r → ℂ := fun i ↦ L[i.1]'(by omega)
  have hβ_mem (i : Fin r) : β i ∈ B := by
    rw [← hL_coe, Multiset.mem_coe]
    exact List.getElem_mem _
  refine ⟨β, isUnitaryRepresentation_iff.mpr ⟨fun i ↦ (hmem _ (hβ_mem i)).1, fun n hn ↦ ?_⟩,
    fun i ↦ (hmem _ (hβ_mem i)).2⟩
  rw [hpow n hn, ← hL_coe]
  have hL_fn : L = List.ofFn β := by
    ext k z
    cases hlen
    simp [β]
  conv_lhs => rw [hL_fn]
  simp [Fin.sum_ofFn]

/-- Any two unitary representations `β : Fin r → ℂ` and `γ : Fin s → ℂ` of the same sequence `c`
have equal length `r = s` and agree up to a permutation of indices. -/
theorem isUnitaryRepresentation_unique_perm {c : ℕ → ℂ} {r s : ℕ} {β : Fin r → ℂ}
    {γ : Fin s → ℂ} (hβ : IsUnitaryRepresentation c r β)
    (hγ : IsUnitaryRepresentation c s γ) :
    r = s ∧ ∃ e : Fin r ≃ Fin s, ∀ i, β i = γ (e i) := by
  classical
  obtain ⟨r', m₁, δ₁, _, _, hfib₁, hrep₁⟩ := group_isUnitaryRepresentation hβ
  obtain ⟨s', m₂, δ₂, _, _, hfib₂, hrep₂⟩ := group_isUnitaryRepresentation hγ
  obtain ⟨_, e', hm_eq, hδ_eq⟩ := isMomentRepresentation_unique_perm hrep₁ hrep₂
  have hcard_eq (z : ℂ) :
      Fintype.card { i : Fin r // β i = z } = Fintype.card { k : Fin s // γ k = z } := by
    rw [Fintype.card_of_subtype (Finset.univ.filter fun i : Fin r ↦ β i = z) (by simp),
      Fintype.card_of_subtype (Finset.univ.filter fun k : Fin s ↦ γ k = z) (by simp),
      hfib₁ z, hfib₂ z, ← Equiv.sum_comp e' fun k : Fin s' ↦ if δ₂ k = z then m₂ k else 0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmj : m₁ j = m₂ (e' j) := Nat.cast_inj.mp (hm_eq j)
    rw [hδ_eq j, hmj]
  let efib : ∀ z : ℂ, { i : Fin r // β i = z } ≃ { k : Fin s // γ k = z } :=
    fun z ↦ Fintype.equivOfCardEq (hcard_eq z)
  let e : Fin r ≃ Fin s := Equiv.ofFiberEquiv efib
  refine ⟨by simpa using Fintype.card_congr e, e, fun i ↦ ?_⟩
  exact (Equiv.ofFiberEquiv_map efib i).symm

/-- Every `r`-term unitary representation (`0 < r`) witnesses unitary rank `r` (`urank` is
well-defined). -/
theorem hasUnitaryRank_of_isUnitaryRepresentation {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r)
    {β : Fin r → ℂ} (h : IsUnitaryRepresentation c r β) : HasUnitaryRank c r := by
  rw [hasUnitaryRank_iff]
  refine ⟨hr, ⟨β, h⟩, ?_⟩
  rintro r' _ hlt ⟨β', h'⟩
  exact hlt.ne (isUnitaryRepresentation_unique_perm h h').1.symm

/-- Every `r`-term unitary representation (`0 < r`) gives `urank c = (r : ℕ∞)`. -/
theorem urank_eq_of_isUnitaryRepresentation {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r)
    {β : Fin r → ℂ} (h : IsUnitaryRepresentation c r β) : urank c = (r : ℕ∞) :=
  urank_eq_coe_iff.mpr (hasUnitaryRank_of_isUnitaryRepresentation hr h)

/-- Convergent rational expansion of the positive-index ordinary generating function
`∑_{n ≥ 1} c n * z ^ n = ∑ i, (z * β i) / (1 - z * β i)` on the disc `‖β i‖ * ‖z‖ < 1`. -/
theorem hasSum_ogfPos_of_isUnitaryRepresentation {c : ℕ → ℂ} {r : ℕ} {β : Fin r → ℂ}
    (h : IsUnitaryRepresentation c r β) {z : ℂ} (hz : ∀ i, ‖β i‖ * ‖z‖ < 1) :
    HasSum (fun n ↦ (if n = 0 then 0 else c n) * z ^ n)
      (∑ i : Fin r, (z * β i) / (1 - z * β i)) := by
  rcases isUnitaryRepresentation_iff.mp h with ⟨_, hc⟩
  have hterm (i : Fin r) :
      HasSum (fun n : ℕ ↦ (if n = 0 then (0 : ℂ) else β i ^ n) * z ^ n)
        ((z * β i) / (1 - z * β i)) := by
    have hnorm : ‖z * β i‖ < 1 := by
      rw [norm_mul, mul_comm]
      exact hz i
    have hgeo := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (z * β i)
    rw [← div_eq_mul_inv] at hgeo
    have hsucc :
        HasSum (fun k : ℕ ↦ (if k + 1 = 0 then (0 : ℂ) else β i ^ (k + 1)) * z ^ (k + 1))
          ((z * β i) / (1 - z * β i)) := by
      refine hgeo.congr_fun fun k ↦ ?_
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      rw [mul_pow, pow_succ', pow_succ']
      ring
    rw [← hasSum_nat_add_iff' 1]
    simpa using hsucc
  have hsum := hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) ↦ hterm i
  refine hsum.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · simp only [hn0, ↓reduceIte, ← Finset.sum_mul]
    rw [hc n (Nat.one_le_iff_ne_zero.mpr hn0)]

end UnitaryRankUniqueness

/-! ### 3. Pairwise equivalences and the eight-way TFAE characterization -/

section Equivalences

/-- Equivalence `(1) ↔ (2)`: `HasUnitaryRank c r ↔ HasMrankAlgNaturalWeights c r` for `0 < r`. -/
theorem hasUnitaryRank_iff_hasMrankAlgNaturalWeights {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    HasUnitaryRank c r ↔ HasMrankAlgNaturalWeights c r := by
  rw [hasMrankAlgNaturalWeights_iff]
  constructor
  · intro hu
    rcases (hasUnitaryRank_iff.mp hu).2.1 with ⟨β, hβ⟩
    obtain ⟨r', m, δ, _, hm_sum, _, hrep⟩ := group_isUnitaryRepresentation hβ
    have hr' : 0 < r' := by
      by_contra hr'0
      have h0 : r' = 0 := Nat.eq_zero_of_not_pos hr'0
      subst h0
      simp at hm_sum
      omega
    exact ⟨r', m, (mrankAlgReturns_spec hr').1 hrep, hm_sum⟩
  · rintro ⟨r', α, hret, hsum⟩
    have hr' : 0 < r' := (mrankAlgPassesStep5_iff.mp
      (mrankAlgFirstStop_iff.mp (mrankAlgReturns_iff.mp hret).1).1).1
    rcases (mrankAlgReturns_iff.mp hret).2.2 with ⟨δ, hδinj, hδroots, _, hα_eq⟩
    have hrep := (mrankAlgReturns_spec hr').2 hret hδinj hδroots hα_eq
    rcases isMomentRepresentation_iff.mp hrep with ⟨_, hδ0, _, hshift⟩
    obtain ⟨β, hβ, _⟩ :=
      exists_isUnitaryRepresentation_of_nat_weights (P := fun _ ↦ True) hδ0 (fun _ ↦ trivial)
        hsum hshift
    exact hasUnitaryRank_of_isUnitaryRepresentation hr hβ

/-- Equivalence `(1) ↔ (3)`: `HasUnitaryRank c r ↔ HasSimpleRecurrenceNaturalWeights c r` for
`0 < r`. -/
theorem hasUnitaryRank_iff_hasSimpleRecurrenceNaturalWeights {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    HasUnitaryRank c r ↔ HasSimpleRecurrenceNaturalWeights c r := by
  rw [hasSimpleRecurrenceNaturalWeights_iff]
  constructor
  · intro hu
    rcases (hasUnitaryRank_iff.mp hu).2.1 with ⟨β, hβ⟩
    obtain ⟨r', m, δ, hm_pos, hm_sum, _, hrep⟩ := group_isUnitaryRepresentation hβ
    have hr'_le : r' ≤ r := by
      calc
        r' = ∑ _j : Fin r', 1 := by simp
        _ ≤ ∑ j : Fin r', m j := Finset.sum_le_sum fun j _ ↦ hm_pos j
        _ = r := hm_sum
    have hr' : 0 < r' := by
      by_contra hr'0
      have h0 : r' = 0 := Nat.eq_zero_of_not_pos hr'0
      subst h0
      simp at hm_sum
      omega
    have hmrank := hasMomentRank_of_isMomentRepresentation hr' hrep
    exact ⟨r', m, δ, hr'_le,
      (hasMomentRank_iff_hasMinimalSimpleRecurrenceNonzero hr').mp hmrank, hrep, hm_sum⟩
  · rintro ⟨r', α, δ, _, _, hrep, hsum⟩
    rcases isMomentRepresentation_iff.mp hrep with ⟨_, hδ0, _, hshift⟩
    obtain ⟨β, hβ, _⟩ :=
      exists_isUnitaryRepresentation_of_nat_weights (P := fun _ ↦ True) hδ0 (fun _ ↦ trivial)
        hsum hshift
    exact hasUnitaryRank_of_isUnitaryRepresentation hr hβ

private lemma prependConst_eq_sum_pow_of_isUnitaryRepresentation {c : ℕ → ℂ} {r : ℕ}
    {β : Fin r → ℂ} (h : IsUnitaryRepresentation c r β) (n : ℕ) :
    prependConst (r : ℂ) c n = ∑ i : Fin r, β i ^ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [prependConst_of_ne_zero _ _ hn0,
      (isUnitaryRepresentation_iff.mp h).2 n (Nat.one_le_iff_ne_zero.mpr hn0)]

/-- Equivalence `(1) ↔ (4')`: `HasUnitaryRank c r ↔ HasPrependVandermondeFactorization c r` for
`0 < r`. -/
theorem hasUnitaryRank_iff_hasPrependVandermondeFactorization {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    HasUnitaryRank c r ↔ HasPrependVandermondeFactorization c r := by
  rw [hasPrependVandermondeFactorization_iff]
  constructor
  · intro hu
    rcases (hasUnitaryRank_iff.mp hu).2.1 with ⟨β, hβ⟩
    refine ⟨β, (isUnitaryRepresentation_iff.mp hβ).1, fun t ↦ ?_⟩
    ext j k
    rw [hankelMatrix_apply, Matrix.diagonal_pow,
      finVandermonde_transpose_mul_diagonal_mul_finVandermonde,
      prependConst_eq_sum_pow_of_isUnitaryRepresentation hβ (t + (j : ℕ) + (k : ℕ))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.pow_apply, show t + (j : ℕ) + (k : ℕ) = t + ((j : ℕ) + (k : ℕ)) by omega, pow_add]
  · rintro ⟨β, hβ0, hfac⟩
    have hrep : IsUnitaryRepresentation c r β := by
      refine isUnitaryRepresentation_iff.mpr ⟨hβ0, fun n hn ↦ ?_⟩
      have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
      have hent := congrArg (fun M ↦ M 0 0) (hfac n)
      rw [hankelMatrix_apply, Matrix.diagonal_pow,
        finVandermonde_transpose_mul_diagonal_mul_finVandermonde] at hent
      simp only [Fin.val_zero, add_zero, pow_zero, mul_one, Pi.pow_apply,
        prependConst_of_ne_zero (r : ℂ) c hn0] at hent
      exact hent
    exact hasUnitaryRank_of_isUnitaryRepresentation hr hrep

/-- Equivalence `(1) ↔ (5')`: `HasUnitaryRank c r` iff `infHankelMatrix (prependConst (r : ℂ) c)`
admits a non-degenerate transpose Vandermonde Gramian representation (`0 < r`). -/
theorem hasUnitaryRank_iff_hasNondegenerateVandermondeTransposeGramian {c : ℕ → ℂ} {r : ℕ}
    (hr : 0 < r) :
    HasUnitaryRank c r ↔
      HasNondegenerateVandermondeTransposeGramian (infHankelMatrix (prependConst (r : ℂ) c)) := by
  rw [hasNondegenerateVandermondeTransposeGramian_iff]
  constructor
  · intro hu
    rcases (hasUnitaryRank_iff.mp hu).2.1 with ⟨β, hβ⟩
    refine ⟨r, β, (isUnitaryRepresentation_iff.mp hβ).1, ?_⟩
    ext j k
    rw [infHankelMatrix_apply, prependConst_eq_sum_pow_of_isUnitaryRepresentation hβ (j + k),
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, infVandermonde_apply, infVandermonde_apply, ← pow_add]
  · rintro ⟨s, β, hβ0, heq⟩
    have hrs : r = s := by
      have h00 := congrArg (fun M : Matrix ℕ ℕ ℂ ↦ M 0 0) heq
      simp only [infHankelMatrix_apply, add_zero, prependConst_zero, Matrix.mul_apply,
        Matrix.transpose_apply, infVandermonde_apply, pow_zero, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_one] at h00
      exact Nat.cast_inj.mp h00
    subst hrs
    have hrep : IsUnitaryRepresentation c r β := by
      refine isUnitaryRepresentation_iff.mpr ⟨hβ0, fun n hn ↦ ?_⟩
      have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
      have hn_ent := congrArg (fun M : Matrix ℕ ℕ ℂ ↦ M n 0) heq
      simp only [infHankelMatrix_apply, add_zero, prependConst_of_ne_zero (r : ℂ) c hn0,
        Matrix.mul_apply, Matrix.transpose_apply, infVandermonde_apply, pow_zero,
        mul_one] at hn_ent
      exact hn_ent
    exact hasUnitaryRank_of_isUnitaryRepresentation hr hrep

private lemma constantCoeff_finset_prod_eq_one {ι : Type*} (s : Finset ι) (f : ι → ℂ⟦X⟧)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1) :
    PowerSeries.constantCoeff (∏ i ∈ s, f i) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, hf a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), one_mul]

private lemma logOf_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ⟦X⟧)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1) :
    PowerSeries.logOf (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.logOf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha1 : PowerSeries.constantCoeff (f a) = 1 := hf a (Finset.mem_insert_self a s)
    have hs1 : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1 :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha,
      PowerSeries.logOf_mul ha1 (constantCoeff_finset_prod_eq_one s f hs1),
      ih hs1, Finset.sum_insert ha]

private lemma logOf_prod_one_sub_C_mul_X_coeff_succ {r : ℕ} (β : Fin r → ℂ) (n : ℕ) :
    PowerSeries.coeff (n + 1)
        (PowerSeries.logOf ((∏ i : Fin r, (1 - C (β i) * X) : ℂ[X]) : ℂ⟦X⟧)) =
      -((∑ i : Fin r, β i ^ (n + 1)) / ((n + 1 : ℕ) : ℂ)) := by
  have hcoe :
      ((∏ i : Fin r, (1 - C (β i) * X) : ℂ[X]) : ℂ⟦X⟧) =
        ∏ i : Fin r, (1 - PowerSeries.C (β i) * PowerSeries.X) := by
    change Polynomial.coeToPowerSeries.ringHom (∏ i : Fin r, (1 - C (β i) * X)) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hcoe, logOf_finset_prod _ _ (fun i _ ↦ by simp), map_sum]
  simp_rw [PowerSeries.logOf_one_sub_C_mul_X, PowerSeries.coeff_mk, Algebra.smul_def, map_inv₀,
    map_natCast]
  rw [Finset.sum_div]
  simp [div_eq_inv_mul]

/-- Equivalence `(1) ↔ (6)`: `HasUnitaryRank c r ↔ IsExpNegIntDivOgfPoly c r` for `0 < r`. -/
theorem hasUnitaryRank_iff_isExpNegIntDivOgfPoly {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    HasUnitaryRank c r ↔ IsExpNegIntDivOgfPoly c r := by
  rw [isExpNegIntDivOgfPoly_iff]
  constructor
  · intro hu
    rcases (hasUnitaryRank_iff.mp hu).2.1 with ⟨β, hβ⟩
    rcases isUnitaryRepresentation_iff.mp hβ with ⟨hβ0, hc⟩
    let P : ℂ[X] := ∏ i : Fin r, (1 - C (β i) * X)
    have hfac_deg (i : Fin r) : (1 - C (β i) * X).natDegree = 1 := by
      have hlin : (1 - C (β i) * X : ℂ[X]) = C (-β i) * X + C 1 := by
        simp only [map_neg, map_one]
        ring
      rw [hlin]
      exact natDegree_linear (neg_ne_zero.mpr (hβ0 i))
    have hfac_ne (i : Fin r) : (1 - C (β i) * X : ℂ[X]) ≠ 0 := fun h0 ↦ by
      have hdeg0 := congrArg Polynomial.natDegree h0
      rw [hfac_deg i, natDegree_zero] at hdeg0
      exact one_ne_zero hdeg0
    have hP_deg : P.natDegree = r := by
      dsimp only [P]
      rw [natDegree_prod _ _ fun i _ ↦ hfac_ne i]
      simp [hfac_deg]
    have hP0 : P.eval 0 = 1 := by
      dsimp only [P]
      rw [eval_prod]
      simp
    have hP_roots : ∀ z : ℂ, P.IsRoot z → z ≠ 0 := by
      intro z hz h0
      rw [h0, IsRoot, hP0] at hz
      exact one_ne_zero hz
    have hP_cc : PowerSeries.constantCoeff (P : ℂ⟦X⟧) = 1 := by
      rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, hP0]
    have hlog : negIntDivOgf c = PowerSeries.logOf (P : ℂ⟦X⟧) := by
      ext (_ | n)
      · rw [coeff_negIntDivOgf_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.constantCoeff_logOf hP_cc]
      · rw [coeff_negIntDivOgf_succ, hc (n + 1) (Nat.succ_pos n)]
        exact (logOf_prod_one_sub_C_mul_X_coeff_succ β n).symm
    refine ⟨P, hP_deg, hP_roots, ?_⟩
    rw [expNegIntDivOgf_def, hlog, PowerSeries.subst_exp_logOf hP_cc]
  · rintro ⟨P, hdeg, hroots, hexp⟩
    have hP_c0 : P.coeff 0 = 1 := by
      have hcc := congrArg PowerSeries.constantCoeff hexp
      rwa [constantCoeff_expNegIntDivOgf, Polynomial.constantCoeff_coe, eq_comm] at hcc
    have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP_c0
    have hsplit : P.Splits := IsAlgClosed.splits P
    have hcard : P.roots.card = r := by
      rw [← hdeg]
      exact hsplit.natDegree_eq_card_roots.symm
    let L : List ℂ := P.roots.toList
    have hL_coe : (L : Multiset ℂ) = P.roots := Multiset.coe_toList P.roots
    have hlen : L.length = r := by simpa [L] using hcard
    let z : Fin r → ℂ := fun i ↦ L[i.1]'(by omega)
    have hz_mem (i : Fin r) : z i ∈ P.roots := by
      rw [← hL_coe, Multiset.mem_coe]
      exact List.getElem_mem _
    have hz0 (i : Fin r) : z i ≠ 0 := hroots (z i) ((mem_roots hP_ne).mp (hz_mem i))
    let β : Fin r → ℂ := fun i ↦ (z i)⁻¹
    have hβ0 : ∀ i : Fin r, β i ≠ 0 := fun i ↦ inv_ne_zero (hz0 i)
    have hP_prod_z : P = C P.leadingCoeff * ∏ i : Fin r, (X - C (z i)) := by
      have hL_fn : L = List.ofFn z := by
        ext k w
        cases hlen
        simp [z]
      calc
        P = C P.leadingCoeff * (P.roots.map fun w ↦ X - C w).prod := hsplit.eq_prod_roots
        _ = C P.leadingCoeff * ((L : Multiset ℂ).map fun w ↦ X - C w).prod := by rw [hL_coe]
        _ = C P.leadingCoeff * ∏ i : Fin r, (X - C (z i)) := by
              conv_lhs => rw [hL_fn]
              simp [Fin.prod_ofFn]
    let Q : ℂ[X] := ∏ i : Fin r, (1 - C (β i) * X)
    have hQ_prod_z : Q = C (∏ i : Fin r, -β i) * ∏ i : Fin r, (X - C (z i)) := by
      have hlin (i : Fin r) : (1 - C (β i) * X : ℂ[X]) = C (-β i) * (X - C (z i)) := by
        have hmul : (-β i) * z i = -1 := by
          dsimp only [β]
          rw [neg_mul, inv_mul_cancel₀ (hz0 i)]
        symm
        rw [mul_sub, ← map_mul, hmul, map_neg, map_neg, map_one]
        ring
      calc
        Q = ∏ i : Fin r, (C (-β i) * (X - C (z i))) := Finset.prod_congr rfl fun i _ ↦ hlin i
        _ = (∏ i : Fin r, C (-β i)) * ∏ i : Fin r, (X - C (z i)) := Finset.prod_mul_distrib
        _ = C (∏ i : Fin r, -β i) * ∏ i : Fin r, (X - C (z i)) := by rw [map_prod]
    have hPQ : P = Q := by
      have hevP : P.eval 0 = P.leadingCoeff * ∏ i : Fin r, (-z i) := by
        conv_lhs => rw [hP_prod_z]
        rw [eval_mul, eval_C, eval_prod]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by simp
      have hevQ : Q.eval 0 = (∏ i : Fin r, -β i) * ∏ i : Fin r, (-z i) := by
        conv_lhs => rw [hQ_prod_z]
        rw [eval_mul, eval_C, eval_prod]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by simp
      have hQ0 : Q.eval 0 = 1 := by
        dsimp only [Q]
        rw [eval_prod]
        simp
      have hP0 : P.eval 0 = 1 := by rwa [← coeff_zero_eq_eval_zero]
      have hprod_z_ne : (∏ i : Fin r, -z i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ neg_ne_zero.mpr (hz0 i)
      have hlead : P.leadingCoeff = ∏ i : Fin r, -β i :=
        mul_right_cancel₀ hprod_z_ne (by rw [← hevP, ← hevQ, hP0, hQ0])
      rw [hP_prod_z, hQ_prod_z, hlead]
    have hlog : negIntDivOgf c = PowerSeries.logOf (Q : ℂ⟦X⟧) := by
      have h := congrArg PowerSeries.logOf hexp
      rwa [expNegIntDivOgf_def, PowerSeries.logOf_subst_exp (constantCoeff_negIntDivOgf c),
        hPQ] at h
    have hrep : IsUnitaryRepresentation c r β := by
      refine isUnitaryRepresentation_iff.mpr ⟨hβ0, fun m hm ↦ ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
      have hcn := congrArg (PowerSeries.coeff (n + 1)) hlog
      rw [coeff_negIntDivOgf_succ, logOf_prod_one_sub_C_mul_X_coeff_succ β n, neg_inj] at hcn
      have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      exact (div_left_inj₀ hn_ne).mp hcn
    exact hasUnitaryRank_of_isUnitaryRepresentation hr hrep

/-- Equivalence `(1) ↔ (7')`: `HasUnitaryRank c r ↔ HasShiftWaringNaturalWeights c r` for
`0 < r`. -/
theorem hasUnitaryRank_iff_hasShiftWaringNaturalWeights {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    HasUnitaryRank c r ↔ HasShiftWaringNaturalWeights c r := by
  rw [hasShiftWaringNaturalWeights_iff]
  constructor
  · intro hu
    rcases (hasUnitaryRank_iff.mp hu).2.1 with ⟨β₀, hβ₀⟩
    obtain ⟨r', k, δ, hk_pos, hk_sum, _, hrep⟩ := group_isUnitaryRepresentation hβ₀
    have hr' : 0 < r' := by
      by_contra hr'0
      have h0 : r' = 0 := Nat.eq_zero_of_not_pos hr'0
      subst h0
      simp at hk_sum
      omega
    rcases isMomentRepresentation_iff.mp hrep with ⟨hk0, hδ0, hδinj, hshift⟩
    refine ⟨r', k, fun _ ↦ 1, δ, fun j ↦ (k j : ℂ) * δ j, hr', hk_pos, hk_sum,
      fun _ ↦ one_ne_zero, hδ0, fun j ↦ mul_ne_zero (hk0 j) (hδ0 j), ?_, ?_, fun t ↦ ?_⟩
    · intro i j hij
      exact hδinj (inv_injective (by simpa using hij))
    · intro j
      rw [one_pow, mul_one, mul_div_cancel_right₀ _ (hδ0 j)]
    · rw [hankelBinaryForm_eq_waringBinaryForm_iff]
      intro m _
      rw [hshift (m + t)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [div_one, one_pow, mul_one]
      rw [show m + t + 1 = 1 + t + m by omega, pow_add, pow_add, pow_one]
      ring
  · rintro ⟨r', k, α, β, lam, _, _, hk_sum, hα0, hβ0, _, _, hwt, heq⟩
    let δ : Fin r' → ℂ := fun j ↦ β j / α j
    have hδ0 : ∀ j : Fin r', δ j ≠ 0 := fun j ↦ div_ne_zero (hβ0 j) (hα0 j)
    have hshift (n : ℕ) : shiftSeq c n = ∑ j : Fin r', (k j : ℂ) * δ j ^ (n + 1) := by
      have hn := (hankelBinaryForm_eq_waringBinaryForm_iff.mp (heq n)) 0 (Nat.zero_le _)
      rw [zero_add, Nat.sub_zero] at hn
      rw [hn]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hwt j]
      dsimp only [δ]
      rw [pow_zero, mul_one, pow_succ (α j) (2 * r'), div_pow, div_pow]
      have hαj : α j ≠ 0 := hα0 j
      have hβj : β j ≠ 0 := hβ0 j
      field_simp [hαj, hβj]
      ring
    obtain ⟨γ, hγ, _⟩ :=
      exists_isUnitaryRepresentation_of_nat_weights (P := fun _ ↦ True) hδ0 (fun _ ↦ trivial)
        hk_sum hshift
    exact hasUnitaryRank_of_isUnitaryRepresentation hr hγ

private lemma finsetSum_vectorMeasure_apply {ι : Type*} (s : Finset ι)
    (ν : ι → ComplexMeasure ℂ) (B : Set ℂ) : (∑ i ∈ s, ν i) B = ∑ i ∈ s, ν i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma complexMeasure_eq_sum_dirac_of_null_compl {μ : ComplexMeasure ℂ} {A : Finset ℂ}
    (hnull : ∀ B : Set ℂ, MeasurableSet B → B ⊆ (A : Set ℂ)ᶜ → μ B = 0) :
    μ = ∑ x ∈ A, VectorMeasure.dirac x (μ {x}) := by
  classical
  ext B hB
  rw [finsetSum_vectorMeasure_apply]
  have hA_meas : MeasurableSet (A : Set ℂ) := A.measurableSet
  have hdisj : Disjoint (B ∩ (A : Set ℂ)) (B \ (A : Set ℂ)) :=
    Set.disjoint_of_subset_left Set.inter_subset_right disjoint_sdiff_self_right
  have hB_eq : μ B = μ (B ∩ (A : Set ℂ)) := by
    conv_lhs => rw [(Set.inter_union_sdiff B (A : Set ℂ)).symm]
    rw [μ.of_union hdisj (hB.inter hA_meas) (hB.diff hA_meas),
      hnull _ (hB.diff hA_meas) (fun _ hx ↦ hx.2), add_zero]
  have hbiUnion : B ∩ (A : Set ℂ) = ⋃ x ∈ A.filter (· ∈ B), ({x} : Set ℂ) := by
    ext z; simp [and_comm]
  have hpwd : Set.PairwiseDisjoint (↑(A.filter (· ∈ B)) : Set ℂ) (fun x : ℂ ↦ ({x} : Set ℂ)) :=
    fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
  rw [hB_eq, hbiUnion, μ.of_biUnion_finset hpwd (fun x _ ↦ measurableSet_singleton x),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxB : x ∈ B <;> simp [hxB, hB]

/-- Equivalence `(1) ↔ (8')`: `HasUnitaryRank c r` iff `c` is the positive-index moment sequence
of a nonzero finite-atomic Borel complex measure with positive natural masses summing to `r`
(`0 < r`). -/
theorem hasUnitaryRank_iff_exists_nonzeroNatAtomicComplexMeasure {c : ℕ → ℂ} {r : ℕ}
    (hr : 0 < r) :
    HasUnitaryRank c r ↔
      ∃ μ : ComplexMeasure ℂ,
        IsNonzeroNatAtomicComplexMeasure μ r ∧ IsPosComplexMomentSeq μ c := by
  classical
  constructor
  · intro hu
    rcases (hasUnitaryRank_iff.mp hu).2.1 with ⟨β, hβ⟩
    obtain ⟨r', m, δ, hm_pos, hm_sum, _, hrep⟩ := group_isUnitaryRepresentation hβ
    rcases isMomentRepresentation_iff.mp hrep with ⟨_, hδ0, hδinj, hshift⟩
    let μ : ComplexMeasure ℂ := ∑ j : Fin r', VectorMeasure.dirac (δ j) (m j : ℂ)
    let A : Finset ℂ := Finset.univ.image δ
    let k : ℂ → ℕ := fun x ↦ ∑ j : Fin r', if δ j = x then m j else 0
    have hk_at (j : Fin r') : k (δ j) = m j := by
      dsimp only [k]
      rw [Finset.sum_eq_single j
        (fun i _ hi ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (hδinj heq) hi)
        (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
      simp
    have hμ_sing (j : Fin r') : μ {δ j} = (m j : ℂ) := by
      dsimp only [μ]
      rw [finsetSum_vectorMeasure_apply, Finset.sum_eq_single j]
      · exact VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) (Set.mem_singleton _)
      · intro i _ hi
        exact VectorMeasure.dirac_apply_of_notMem fun hmem ↦
          hi (hδinj (Set.mem_singleton_iff.mp hmem))
      · exact fun hmem ↦ absurd (Finset.mem_univ j) hmem
    have hμ_nat : IsNonzeroNatAtomicComplexMeasure μ r := by
      rw [isNonzeroNatAtomicComplexMeasure_iff]
      refine ⟨A, k, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        rw [hk_at j, hμ_sing j]
        exact ⟨hδ0 j, hm_pos j, rfl⟩
      · dsimp only [A]
        rw [Finset.sum_image fun i _ j _ hij ↦ hδinj hij]
        simp_rw [hk_at]
        exact hm_sum
      · intro B _ hsub
        dsimp only [μ]
        rw [finsetSum_vectorMeasure_apply]
        exact Finset.sum_eq_zero fun j _ ↦
          VectorMeasure.dirac_apply_of_notMem fun hmem ↦
            hsub hmem (Finset.mem_coe.mpr (Finset.mem_image_of_mem δ (Finset.mem_univ j)))
    have hμ_seq : IsPosComplexMomentSeq μ c := by
      rw [isPosComplexMomentSeq_iff]
      intro n hn
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      have ht := hshift t
      rw [shiftSeq_apply] at ht
      dsimp only [μ]
      rw [complexMoment_sum_dirac, ht]
    exact ⟨μ, hμ_nat, hμ_seq⟩
  · rintro ⟨μ, hμ, hseq⟩
    rw [isNonzeroNatAtomicComplexMeasure_iff] at hμ
    rw [isPosComplexMomentSeq_iff] at hseq
    rcases hμ with ⟨A, k, hA, hk_sum, hnull⟩
    have hμ_eq := complexMeasure_eq_sum_dirac_of_null_compl hnull
    let e : Fin A.card ≃ A := A.equivFin.symm
    let δ : Fin A.card → ℂ := fun j ↦ (e j : ℂ)
    let m : Fin A.card → ℕ := fun j ↦ k (δ j)
    have hδ0 : ∀ j : Fin A.card, δ j ≠ 0 := fun j ↦ (hA (δ j) (e j).2).1
    have hm_sum : (∑ j : Fin A.card, m j) = r := by
      dsimp only [m, δ]
      rw [Equiv.sum_comp e fun x : A ↦ k (x : ℂ), A.sum_coe_sort k, hk_sum]
    have hshift (n : ℕ) : shiftSeq c n = ∑ j : Fin A.card, (m j : ℂ) * δ j ^ (n + 1) := by
      rw [shiftSeq_apply, hseq (n + 1) (Nat.succ_pos n), hμ_eq, complexMoment_sum_dirac,
        ← A.sum_coe_sort fun x ↦ μ {x} * x ^ (n + 1),
        ← Equiv.sum_comp e fun x : A ↦ μ {(x : ℂ)} * (x : ℂ) ^ (n + 1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hA (δ j) (e j).2).2.2]
    obtain ⟨β, hβ, _⟩ :=
      exists_isUnitaryRepresentation_of_nat_weights (P := fun _ ↦ True) hδ0 (fun _ ↦ trivial)
        hm_sum hshift
    exact hasUnitaryRank_of_isUnitaryRepresentation hr hβ

/-- Eight-way equivalence characterizing positive unitary rank `r` (`0 < r`). -/
theorem tfae_unitaryRank {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    [HasUnitaryRank c r,
      HasMrankAlgNaturalWeights c r,
      HasSimpleRecurrenceNaturalWeights c r,
      HasPrependVandermondeFactorization c r,
      HasNondegenerateVandermondeTransposeGramian (infHankelMatrix (prependConst (r : ℂ) c)),
      IsExpNegIntDivOgfPoly c r,
      HasShiftWaringNaturalWeights c r,
      ∃ μ : ComplexMeasure ℂ,
        IsNonzeroNatAtomicComplexMeasure μ r ∧ IsPosComplexMomentSeq μ c].TFAE := by
  tfae_have 1 ↔ 2 := hasUnitaryRank_iff_hasMrankAlgNaturalWeights hr
  tfae_have 1 ↔ 3 := hasUnitaryRank_iff_hasSimpleRecurrenceNaturalWeights hr
  tfae_have 1 ↔ 4 := hasUnitaryRank_iff_hasPrependVandermondeFactorization hr
  tfae_have 1 ↔ 5 := hasUnitaryRank_iff_hasNondegenerateVandermondeTransposeGramian hr
  tfae_have 1 ↔ 6 := hasUnitaryRank_iff_isExpNegIntDivOgfPoly hr
  tfae_have 1 ↔ 7 := hasUnitaryRank_iff_hasShiftWaringNaturalWeights hr
  tfae_have 1 ↔ 8 := hasUnitaryRank_iff_exists_nonzeroNatAtomicComplexMeasure hr
  tfae_finish

/-- Nine-way equivalence including `urank c = (r : ℕ∞)` for `0 < r`. -/
theorem urank_eq_coe_tfae {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    [urank c = (r : ℕ∞),
      HasUnitaryRank c r,
      HasMrankAlgNaturalWeights c r,
      HasSimpleRecurrenceNaturalWeights c r,
      HasPrependVandermondeFactorization c r,
      HasNondegenerateVandermondeTransposeGramian (infHankelMatrix (prependConst (r : ℂ) c)),
      IsExpNegIntDivOgfPoly c r,
      HasShiftWaringNaturalWeights c r,
      ∃ μ : ComplexMeasure ℂ,
        IsNonzeroNatAtomicComplexMeasure μ r ∧ IsPosComplexMomentSeq μ c].TFAE := by
  tfae_have 1 ↔ 2 := urank_eq_coe_iff
  tfae_have 2 ↔ 3 := hasUnitaryRank_iff_hasMrankAlgNaturalWeights hr
  tfae_have 2 ↔ 4 := hasUnitaryRank_iff_hasSimpleRecurrenceNaturalWeights hr
  tfae_have 2 ↔ 5 := hasUnitaryRank_iff_hasPrependVandermondeFactorization hr
  tfae_have 2 ↔ 6 := hasUnitaryRank_iff_hasNondegenerateVandermondeTransposeGramian hr
  tfae_have 2 ↔ 7 := hasUnitaryRank_iff_isExpNegIntDivOgfPoly hr
  tfae_have 2 ↔ 8 := hasUnitaryRank_iff_hasShiftWaringNaturalWeights hr
  tfae_have 2 ↔ 9 := hasUnitaryRank_iff_exists_nonzeroNatAtomicComplexMeasure hr
  tfae_finish

end Equivalences

/-! ### 4. Positive-semidefinite prepended Hankel matrices and Hermitian Vandermonde Gramians -/

section RealGramianCorollary

/-- If `c` has an `r`-term unitary representation `β` and
`infHankelMatrix (prependConst (r : ℂ) c)` is positive semidefinite, then every generator `β i` is
real (`(β i).im = 0`). -/
theorem forall_im_eq_zero_of_isUnitaryRepresentation_of_isInfPosSemidef {c : ℕ → ℂ} {r : ℕ}
    {β : Fin r → ℂ} (hβ : IsUnitaryRepresentation c r β)
    (hpsd : IsInfPosSemidef (infHankelMatrix (prependConst (r : ℂ) c))) :
    ∀ i : Fin r, (β i).im = 0 := by
  classical
  obtain ⟨s, m, γ, hm_pos, hm_sum, hfib, hrep⟩ := group_isUnitaryRepresentation hβ
  rcases isMomentRepresentation_iff.mp hrep with ⟨_, _, hγinj, hshift⟩
  have hprep (n : ℕ) : prependConst (r : ℂ) c n = ∑ j : Fin s, (m j : ℂ) * γ j ^ n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [← hm_sum]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      simpa using hshift k
  intro i₀
  by_contra him0
  have hmem_img : β i₀ ∈ Finset.univ.image γ := by
    by_contra hnot
    have hpos : 0 < (Finset.univ.filter fun i : Fin r ↦ β i = β i₀).card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
    have hzero : (∑ j : Fin s, if γ j = β i₀ then m j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (heq ▸ Finset.mem_image_of_mem γ (Finset.mem_univ j)) hnot
    rw [hfib (β i₀), hzero] at hpos
    exact lt_irrefl 0 hpos
  rcases Finset.mem_image.mp hmem_img with ⟨j₀, _, hj₀_eq⟩
  have hγ_im : (γ j₀).im ≠ 0 := hj₀_eq ▸ him0
  let z₀ : ℂ := γ j₀
  let z₁ : ℂ := star z₀
  have hz_ne : z₀ ≠ z₁ := fun heq ↦ hγ_im <| by
    have him := congrArg Complex.im heq
    simp only [z₁, Complex.star_def, Complex.conj_im] at him
    linarith
  let T : Finset ℂ := (Finset.univ.image γ) \ ({z₀, z₁} : Finset ℂ)
  let Q : ℂ[X] := ∏ w ∈ T, (X - C w)
  have hu₀ : Q.eval z₀ ≠ 0 := by
    dsimp only [Q]
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun w hw ↦ ?_
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr fun h ↦ (Finset.mem_sdiff.mp hw).2 (by simp [h])
  have hu₁ : Q.eval z₁ ≠ 0 := by
    dsimp only [Q]
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun w hw ↦ ?_
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr fun h ↦ (Finset.mem_sdiff.mp hw).2 (by simp [h])
  let R : ℂ[X] :=
    C (Complex.I / (Q.eval z₀ * (z₀ - z₁))) * (X - C z₁) +
      C (-Complex.I / (Q.eval z₁ * (z₁ - z₀))) * (X - C z₀)
  let P : ℂ[X] := Q * R
  have hPz₀ : P.eval z₀ = Complex.I := by
    dsimp only [P, R]
    simp only [eval_mul, eval_add, eval_C, eval_sub, eval_X, sub_self, mul_zero, add_zero]
    have hden : Q.eval z₀ * (z₀ - z₁) ≠ 0 := mul_ne_zero hu₀ (sub_ne_zero.mpr hz_ne)
    calc
      Q.eval z₀ * (Complex.I / (Q.eval z₀ * (z₀ - z₁)) * (z₀ - z₁))
          = Complex.I / (Q.eval z₀ * (z₀ - z₁)) * (Q.eval z₀ * (z₀ - z₁)) := by ring
      _ = Complex.I := div_mul_cancel₀ _ hden
  have hPz₁ : P.eval z₁ = -Complex.I := by
    dsimp only [P, R]
    simp only [eval_mul, eval_add, eval_C, eval_sub, eval_X, sub_self, mul_zero, zero_add]
    have hden : Q.eval z₁ * (z₁ - z₀) ≠ 0 := mul_ne_zero hu₁ (sub_ne_zero.mpr hz_ne.symm)
    calc
      Q.eval z₁ * (-Complex.I / (Q.eval z₁ * (z₁ - z₀)) * (z₁ - z₀))
          = -Complex.I / (Q.eval z₁ * (z₁ - z₀)) * (Q.eval z₁ * (z₁ - z₀)) := by ring
      _ = -Complex.I := div_mul_cancel₀ _ hden
  have hPj (j : Fin s) (hj0 : j ≠ j₀) (hj1 : γ j ≠ z₁) : P.eval (γ j) = 0 := by
    have hjz0 : γ j ≠ z₀ := fun h ↦ hj0 (hγinj h)
    have hmemT : γ j ∈ T := Finset.mem_sdiff.mpr
      ⟨Finset.mem_image_of_mem γ (Finset.mem_univ j), by simp [hjz0, hj1]⟩
    dsimp only [P, Q]
    rw [eval_mul, eval_prod, Finset.prod_eq_zero hmemT (by simp), zero_mul]
  let M : ℕ := P.natDegree + 1
  let v : Fin M → ℂ := fun k ↦ P.coeff (k : ℕ)
  have hv_eval (w : ℂ) : ∑ k : Fin M, v k * w ^ (k : ℕ) = P.eval w := by
    rw [eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have hv_star (w : ℂ) : ∑ k : Fin M, star (v k) * w ^ (k : ℕ) = star (P.eval (star w)) := by
    rw [← hv_eval (star w)]
    change _ = starRingEnd ℂ (∑ k : Fin M, v k * (star w) ^ (k : ℕ))
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  let HM := (infHankelMatrix (prependConst (r : ℂ) c)).submatrix
    (Fin.val : Fin M → ℕ) (Fin.val : Fin M → ℕ)
  have hHM_psd : HM.PosSemidef := (isInfPosSemidef_iff.mp hpsd) M
  have hquad_nonneg : 0 ≤ star v ⬝ᵥ (HM *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hHM_psd).2 v
  have hre_nonneg : 0 ≤ (star v ⬝ᵥ (HM *ᵥ v)).re := (Complex.nonneg_iff.mp hquad_nonneg).1
  have hquad_eq :
      star v ⬝ᵥ (HM *ᵥ v) =
        ∑ j : Fin s, (m j : ℂ) * star (P.eval (star (γ j))) * P.eval (γ j) := by
    simp only [dotProduct, Matrix.mulVec, HM, Matrix.submatrix_apply, infHankelMatrix_apply,
      Pi.star_apply]
    simp_rw [hprep, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext k
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hv_star (γ j), ← hv_eval (γ j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pow_add]
    ring
  let term : Fin s → ℝ := fun j ↦
    ((m j : ℂ) * star (P.eval (star (γ j))) * P.eval (γ j)).re
  have hterm_j0 : term j₀ = -(m j₀ : ℝ) := by
    dsimp only [term]
    change ((m j₀ : ℂ) * star (P.eval z₁) * P.eval z₀).re = _
    rw [hPz₁, hPz₀]
    simp
  have hterm_nonpos (j : Fin s) : term j ≤ 0 := by
    by_cases hj0 : j = j₀
    · rw [hj0, hterm_j0]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)
    · by_cases hj1 : γ j = z₁
      · dsimp only [term]
        have hsz : star (γ j) = z₀ := by rw [hj1]; exact star_star z₀
        rw [hsz, hj1, hPz₀, hPz₁]
        simp
      · dsimp only [term]
        rw [hPj j hj0 hj1]
        simp
  have hre_sum : (star v ⬝ᵥ (HM *ᵥ v)).re = ∑ j : Fin s, term j := by
    rw [hquad_eq, Complex.re_sum]
  have hsum_le : ∑ j : Fin s, term j ≤ term j₀ :=
    Finset.single_le_sum (f := fun j ↦ -term j)
      (fun j _ ↦ neg_nonneg.mpr (hterm_nonpos j)) (Finset.mem_univ j₀) |>
      fun h ↦ by simpa using neg_le_neg h
  have hm_j0_pos : (0 : ℝ) < (m j₀ : ℝ) := Nat.cast_pos.mpr (hm_pos j₀)
  linarith

private lemma im_eq_zero_of_infHankel_eq_vandermonde_gramian {c' : ℕ → ℂ} {s : ℕ}
    {β : Fin s → ℂ} (heq : infHankelMatrix c' = (infVandermonde β)ᴴ * infVandermonde β) :
    ∀ i : Fin s, (β i).im = 0 := by
  have h20 := congrArg (fun M : Matrix ℕ ℕ ℂ ↦ M 2 0) heq
  have h11 := congrArg (fun M : Matrix ℕ ℕ ℂ ↦ M 1 1) heq
  simp only [infHankelMatrix_apply, add_zero, Matrix.mul_apply, Matrix.conjTranspose_apply,
    infVandermonde_apply, pow_zero, mul_one, pow_one] at h20 h11
  have hre_eq :
      (∑ i : Fin s, star (β i ^ 2)).re = (∑ i : Fin s, star (β i) * β i).re :=
    congrArg Complex.re (h20.symm.trans h11)
  simp only [Complex.re_sum] at hre_eq
  have hsq (z : ℂ) : (star (z ^ 2)).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq]
    simp [Complex.mul_re]
    ring
  have hnorm (z : ℂ) : (star z * z).re = z.re ^ 2 + z.im ^ 2 := by
    simp [Complex.mul_re]
    ring
  simp_rw [hsq, hnorm, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hre_eq
  have him_sum : ∑ i : Fin s, (β i).im ^ 2 = 0 := by linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ((β i).im)).mp him_sum
  exact fun i ↦ sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))

/-- Any infinite matrix admitting a Hermitian Vandermonde Gramian representation has finite rank
(`H.eRank < ⊤`). -/
theorem eRank_lt_top_of_hasVandermondeGramian {H : Matrix ℕ ℕ ℂ}
    (h : HasVandermondeGramian H) : H.eRank < ⊤ := by
  rcases hasVandermondeGramian_iff.mp h with ⟨s, β, heq⟩
  let v : Fin s → (ℕ → ℂ) := fun i k ↦ star (β i ^ k)
  have hcol_mem (j : ℕ) : H.col j ∈ Submodule.span ℂ (Set.range v) := by
    have hcol : H.col j = ∑ i : Fin s, (β i ^ j) • v i := by
      ext k
      simp only [heq, Matrix.col_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        infVandermonde_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, mul_comm]
    rw [hcol]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hle_cRank : H.cRank ≤ (s : Cardinal) := by
    rw [Matrix.cRank]
    have hsub : Submodule.span ℂ (Set.range H.col) ≤ Submodule.span ℂ (Set.range v) :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hcol_mem j)
    exact (Submodule.rank_mono hsub).trans
      ((rank_span_le _).trans (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fin s)))
  have hle : H.eRank ≤ (s : ℕ∞) := by
    rw [Matrix.eRank, Cardinal.toENat_le_natCast]
    exact hle_cRank
  exact hle.trans_lt (ENat.natCast_lt_top s)

/-- Repaired real-sequence Vandermonde Gramian corollary: for `0 < r`, `c` is the positive-index
moment sequence of a finite-atomic Borel complex measure on nonzero real atoms with positive
natural masses summing to `r` if and only if `(c n)_{n ≥ 1}` is real, has unitary rank `r`, and
`infHankelMatrix (prependConst (r : ℂ) c)` is positive semidefinite, has finite rank (`eRank < ⊤`),
and admits a non-degenerate Hermitian Vandermonde Gramian representation. -/
theorem cor_real_seq_unitary_posSemidef_gramian {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    (∃ μ : ComplexMeasure ℂ,
        IsRealNonzeroNatAtomicComplexMeasure μ r ∧ IsPosComplexMomentSeq μ c) ↔
      (∀ n : ℕ, 1 ≤ n → (c n).im = 0) ∧
        HasUnitaryRank c r ∧
        IsInfPosSemidef (infHankelMatrix (prependConst (r : ℂ) c)) ∧
        (infHankelMatrix (prependConst (r : ℂ) c)).eRank < ⊤ ∧
        HasNondegenerateVandermondeGramian (infHankelMatrix (prependConst (r : ℂ) c)) := by
  classical
  constructor
  · rintro ⟨μ, hμ, hseq⟩
    rw [isRealNonzeroNatAtomicComplexMeasure_iff] at hμ
    rcases hμ with ⟨A, k, hA, hk_sum, hnull⟩
    have hμ_nat : IsNonzeroNatAtomicComplexMeasure μ r :=
      isNonzeroNatAtomicComplexMeasure_iff.mpr
        ⟨A, k, fun x hx ↦ ⟨(hA x hx).1, (hA x hx).2.2⟩, hk_sum, hnull⟩
    have hu : HasUnitaryRank c r :=
      (hasUnitaryRank_iff_exists_nonzeroNatAtomicComplexMeasure hr).mpr ⟨μ, hμ_nat, hseq⟩
    have hμ_eq := complexMeasure_eq_sum_dirac_of_null_compl hnull
    let e : Fin A.card ≃ A := A.equivFin.symm
    let δ : Fin A.card → ℂ := fun j ↦ (e j : ℂ)
    let m : Fin A.card → ℕ := fun j ↦ k (δ j)
    have hδ0 : ∀ j : Fin A.card, δ j ≠ 0 := fun j ↦ (hA (δ j) (e j).2).1
    have hδ_im : ∀ j : Fin A.card, (δ j).im = 0 := fun j ↦ (hA (δ j) (e j).2).2.1
    have hm_sum : (∑ j : Fin A.card, m j) = r := by
      dsimp only [m, δ]
      rw [Equiv.sum_comp e fun x : A ↦ k (x : ℂ), A.sum_coe_sort k, hk_sum]
    have hshift (n : ℕ) : shiftSeq c n = ∑ j : Fin A.card, (m j : ℂ) * δ j ^ (n + 1) := by
      rw [shiftSeq_apply, (isPosComplexMomentSeq_iff.mp hseq) (n + 1) (Nat.succ_pos n), hμ_eq,
        complexMoment_sum_dirac, ← A.sum_coe_sort fun x ↦ μ {x} * x ^ (n + 1),
        ← Equiv.sum_comp e fun x : A ↦ μ {(x : ℂ)} * (x : ℂ) ^ (n + 1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hA (δ j) (e j).2).2.2.2]
    obtain ⟨β, hβ, hβ_im⟩ :=
      exists_isUnitaryRepresentation_of_nat_weights (P := fun z ↦ z.im = 0)
        hδ0 hδ_im hm_sum hshift
    have hstar_β (i : Fin r) : star (β i) = β i := Complex.conj_eq_iff_im.mpr (hβ_im i)
    have hc_real : ∀ n : ℕ, 1 ≤ n → (c n).im = 0 := by
      intro n hn
      rw [(isUnitaryRepresentation_iff.mp hβ).2 n hn, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hre : β i = ((β i).re : ℂ) := (Complex.ext_iff.mpr ⟨rfl, by simp [hβ_im i]⟩)
      rw [hre, ← Complex.ofReal_pow, Complex.ofReal_im]
    have hgram_eq :
        infHankelMatrix (prependConst (r : ℂ) c) = (infVandermonde β)ᴴ * infVandermonde β := by
      ext j k
      rw [infHankelMatrix_apply, prependConst_eq_sum_pow_of_isUnitaryRepresentation hβ (j + k),
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.conjTranspose_apply, infVandermonde_apply, infVandermonde_apply, star_pow,
        hstar_β i, ← pow_add]
    have hpsd : IsInfPosSemidef (infHankelMatrix (prependConst (r : ℂ) c)) := by
      rw [isInfPosSemidef_iff]
      intro M
      have hsub :
          (infHankelMatrix (prependConst (r : ℂ) c)).submatrix
              (Fin.val : Fin M → ℕ) (Fin.val : Fin M → ℕ) =
            (finVandermonde (n := M) β)ᴴ * finVandermonde (n := M) β := by
        ext j k
        rw [Matrix.submatrix_apply, hgram_eq, Matrix.mul_apply, Matrix.mul_apply]
        simp [Matrix.conjTranspose_apply]
      rw [hsub]
      exact Matrix.posSemidef_conjTranspose_mul_self (finVandermonde (n := M) β)
    have hfinrank : (infHankelMatrix (prependConst (r : ℂ) c)).eRank < ⊤ :=
      eRank_lt_top_of_hasVandermondeGramian (hasVandermondeGramian_iff.mpr ⟨r, β, hgram_eq⟩)
    exact ⟨hc_real, hu, hpsd, hfinrank,
      hasNondegenerateVandermondeGramian_iff.mpr ⟨r, β, (isUnitaryRepresentation_iff.mp hβ).1,
        hgram_eq⟩⟩
  · rintro ⟨_, hu, hpsd, _, _⟩
    rcases (hasUnitaryRank_iff.mp hu).2.1 with ⟨β, hβ⟩
    have hβ_im : ∀ i : Fin r, (β i).im = 0 :=
      forall_im_eq_zero_of_isUnitaryRepresentation_of_isInfPosSemidef hβ hpsd
    obtain ⟨r', m, δ, hm_pos, hm_sum, hfib, hrep⟩ := group_isUnitaryRepresentation hβ
    rcases isMomentRepresentation_iff.mp hrep with ⟨_, hδ0, hδinj, hshift⟩
    have hδ_im : ∀ j : Fin r', (δ j).im = 0 := fun j ↦ by
      have hpos : 0 < (Finset.univ.filter fun i : Fin r ↦ β i = δ j).card := by
        rw [hfib (δ j), Finset.sum_eq_single j
          (fun i _ hi ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (hδinj heq) hi)
          (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
        simpa using hm_pos j
      rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
      rw [← (Finset.mem_filter.mp hi).2]
      exact hβ_im i
    let μ : ComplexMeasure ℂ := ∑ j : Fin r', VectorMeasure.dirac (δ j) (m j : ℂ)
    let A : Finset ℂ := Finset.univ.image δ
    let k : ℂ → ℕ := fun x ↦ ∑ j : Fin r', if δ j = x then m j else 0
    have hk_at (j : Fin r') : k (δ j) = m j := by
      dsimp only [k]
      rw [Finset.sum_eq_single j
        (fun i _ hi ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (hδinj heq) hi)
        (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
      simp
    have hμ_sing (j : Fin r') : μ {δ j} = (m j : ℂ) := by
      dsimp only [μ]
      rw [finsetSum_vectorMeasure_apply, Finset.sum_eq_single j]
      · exact VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) (Set.mem_singleton _)
      · intro i _ hi
        exact VectorMeasure.dirac_apply_of_notMem fun hmem ↦
          hi (hδinj (Set.mem_singleton_iff.mp hmem))
      · exact fun hmem ↦ absurd (Finset.mem_univ j) hmem
    refine ⟨μ, isRealNonzeroNatAtomicComplexMeasure_iff.mpr ⟨A, k, ?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [hk_at j, hμ_sing j]
      exact ⟨hδ0 j, hδ_im j, hm_pos j, rfl⟩
    · dsimp only [A]
      rw [Finset.sum_image fun i _ j _ hij ↦ hδinj hij]
      simp_rw [hk_at]
      exact hm_sum
    · intro B _ hsub
      dsimp only [μ]
      rw [finsetSum_vectorMeasure_apply]
      exact Finset.sum_eq_zero fun j _ ↦
        VectorMeasure.dirac_apply_of_notMem fun hmem ↦
          hsub hmem (Finset.mem_coe.mpr (Finset.mem_image_of_mem δ (Finset.mem_univ j)))
    · rw [isPosComplexMomentSeq_iff]
      intro n hn
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      have ht := hshift t
      rw [shiftSeq_apply] at ht
      dsimp only [μ]
      rw [complexMoment_sum_dirac, ht]

/-- A prepended infinite Hankel matrix `infHankelMatrix (prependConst (r : ℂ) c)` (`0 < r`) admits
a non-degenerate Hermitian Vandermonde Gramian representation if and only if `c` is the
positive-index moment sequence of a real nonzero natural-mass atomic complex measure summing to
`r`. -/
theorem hasNondegenerateVandermondeGramian_prependConst_iff {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    HasNondegenerateVandermondeGramian (infHankelMatrix (prependConst (r : ℂ) c)) ↔
      ∃ μ : ComplexMeasure ℂ,
        IsRealNonzeroNatAtomicComplexMeasure μ r ∧ IsPosComplexMomentSeq μ c := by
  refine ⟨fun hgram ↦ ?_, fun hμ ↦ ((cor_real_seq_unitary_posSemidef_gramian hr).mp hμ).2.2.2.2⟩
  rcases hasNondegenerateVandermondeGramian_iff.mp hgram with ⟨s, β, hβ0, heq⟩
  have hβ_im : ∀ i : Fin s, (β i).im = 0 := im_eq_zero_of_infHankel_eq_vandermonde_gramian heq
  have hstar_β (i : Fin s) : star (β i) = β i := Complex.conj_eq_iff_im.mpr (hβ_im i)
  have htrans :
      infHankelMatrix (prependConst (r : ℂ) c) = (infVandermonde β)ᵀ * infVandermonde β := by
    rw [heq]
    ext j k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      infVandermonde_apply, star_pow, hstar_β]
  have hu : HasUnitaryRank c r :=
    (hasUnitaryRank_iff_hasNondegenerateVandermondeTransposeGramian hr).mpr
      (hasNondegenerateVandermondeTransposeGramian_iff.mpr ⟨s, β, hβ0, htrans⟩)
  have hpsd : IsInfPosSemidef (infHankelMatrix (prependConst (r : ℂ) c)) := by
    rw [isInfPosSemidef_iff]
    intro M
    have hsub :
        (infHankelMatrix (prependConst (r : ℂ) c)).submatrix
            (Fin.val : Fin M → ℕ) (Fin.val : Fin M → ℕ) =
          (finVandermonde (n := M) β)ᴴ * finVandermonde (n := M) β := by
      ext j k
      rw [Matrix.submatrix_apply, heq, Matrix.mul_apply, Matrix.mul_apply]
      simp [Matrix.conjTranspose_apply]
    rw [hsub]
    exact Matrix.posSemidef_conjTranspose_mul_self (finVandermonde (n := M) β)
  have hfinrank : (infHankelMatrix (prependConst (r : ℂ) c)).eRank < ⊤ :=
    eRank_lt_top_of_hasVandermondeGramian (hasVandermondeGramian_iff.mpr ⟨s, β, heq⟩)
  have hrs : r = s := by
    have h00 := congrArg (fun M : Matrix ℕ ℕ ℂ ↦ M 0 0) htrans
    simp only [infHankelMatrix_apply, add_zero, prependConst_zero, Matrix.mul_apply,
      Matrix.transpose_apply, infVandermonde_apply, pow_zero, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_one] at h00
    exact Nat.cast_inj.mp h00
  subst hrs
  have hc_real : ∀ n : ℕ, 1 ≤ n → (c n).im = 0 := by
    intro n hn
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    have hn_ent := congrArg (fun M : Matrix ℕ ℕ ℂ ↦ M n 0) htrans
    simp only [infHankelMatrix_apply, add_zero, prependConst_of_ne_zero (r : ℂ) c hn0,
      Matrix.mul_apply, Matrix.transpose_apply, infVandermonde_apply, pow_zero, mul_one] at hn_ent
    rw [hn_ent, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hre : β i = ((β i).re : ℂ) := Complex.ext_iff.mpr ⟨rfl, by simp [hβ_im i]⟩
    rw [hre, ← Complex.ofReal_pow, Complex.ofReal_im]
  exact (cor_real_seq_unitary_posSemidef_gramian hr).mpr ⟨hc_real, hu, hpsd, hfinrank, hgram⟩

/-- Existential-`r` formulation of Section 4's real-sequence Gramian corollary: `(c n)_{n ≥ 1}` is
real and arises as the positive-index moment sequence of a finite-atomic Borel complex measure on
nonzero real atoms with positive natural masses (summing to some `r > 0`) if and only if for some
`r > 0` the prepended infinite Hankel matrix `infHankelMatrix (prependConst (r : ℂ) c)` is
positive semidefinite, has finite rank (`eRank < ⊤`), and admits a non-degenerate Hermitian
Vandermonde Gramian representation. -/
theorem cor_real_seq_exists_posSemidef_finiteRank_gramian {c : ℕ → ℂ} :
    ((∀ n : ℕ, 1 ≤ n → (c n).im = 0) ∧
      ∃ r > 0, ∃ μ : ComplexMeasure ℂ,
        IsRealNonzeroNatAtomicComplexMeasure μ r ∧ IsPosComplexMomentSeq μ c) ↔
      ∃ r : ℕ, 0 < r ∧
        IsInfPosSemidef (infHankelMatrix (prependConst (r : ℂ) c)) ∧
        (infHankelMatrix (prependConst (r : ℂ) c)).eRank < ⊤ ∧
        HasNondegenerateVandermondeGramian (infHankelMatrix (prependConst (r : ℂ) c)) := by
  constructor
  · rintro ⟨_, r, hr, hμ⟩
    have hcor := (cor_real_seq_unitary_posSemidef_gramian hr).mp hμ
    exact ⟨r, hr, hcor.2.2.1, hcor.2.2.2.1, hcor.2.2.2.2⟩
  · rintro ⟨r, hr, _, _, hgram⟩
    have hμ := (hasNondegenerateVandermondeGramian_prependConst_iff hr).mp hgram
    exact ⟨((cor_real_seq_unitary_posSemidef_gramian hr).mp hμ).1, r, hr, hμ⟩

end RealGramianCorollary

/-! ### 5. Non-vacuity witness on an intended-domain real unitary-rank-3 sequence -/

section NonVacuity

/-- Intended-domain non-vacuity witness: the sequence `c n = 2 * 1 ^ n + 3 ^ n` has unitary rank
`3` (`urank c = 3`), satisfies all eight characterizations of `tfae_unitaryRank`, and satisfies
the real positive-semidefinite finite-rank Hermitian Vandermonde Gramian characterization. -/
theorem unitaryRank_nonvacuous_witness :
    let c : ℕ → ℂ := fun n ↦ 2 * (1 : ℂ) ^ n + (3 : ℂ) ^ n
    HasUnitaryRank c 3 ∧
      urank c = 3 ∧
      HasMrankAlgNaturalWeights c 3 ∧
      HasSimpleRecurrenceNaturalWeights c 3 ∧
      HasPrependVandermondeFactorization c 3 ∧
      HasNondegenerateVandermondeTransposeGramian (infHankelMatrix (prependConst (3 : ℂ) c)) ∧
      IsExpNegIntDivOgfPoly c 3 ∧
      HasShiftWaringNaturalWeights c 3 ∧
      (∃ μ : ComplexMeasure ℂ,
        IsNonzeroNatAtomicComplexMeasure μ 3 ∧ IsPosComplexMomentSeq μ c) ∧
      (∀ n : ℕ, (c n).im = 0) ∧
      IsInfPosSemidef (infHankelMatrix (prependConst (3 : ℂ) c)) ∧
      (infHankelMatrix (prependConst (3 : ℂ) c)).eRank < ⊤ ∧
      HasNondegenerateVandermondeGramian (infHankelMatrix (prependConst (3 : ℂ) c)) ∧
      (∃ μ : ComplexMeasure ℂ,
        IsRealNonzeroNatAtomicComplexMeasure μ 3 ∧ IsPosComplexMomentSeq μ c) := by
  intro c
  let β : Fin 3 → ℂ := ![1, 1, 3]
  have hβ0 : ∀ i : Fin 3, β i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [β]
  have hβ_im : ∀ i : Fin 3, (β i).im = 0 := by
    intro i
    fin_cases i <;> simp [β]
  have hc_sum (n : ℕ) : c n = ∑ i : Fin 3, β i ^ n := by
    have h0 : β 0 = 1 := rfl
    have h1 : β 1 = 1 := rfl
    have h2 : β 2 = 3 := rfl
    rw [Fin.sum_univ_three, h0, h1, h2]
    dsimp only [c]
    ring
  have hrep : IsUnitaryRepresentation c 3 β :=
    isUnitaryRepresentation_iff.mpr ⟨hβ0, fun n _ ↦ hc_sum n⟩
  have hr : 0 < (3 : ℕ) := by decide
  have hu : HasUnitaryRank c 3 := hasUnitaryRank_of_isUnitaryRepresentation hr hrep
  have hurank : urank c = 3 := urank_eq_of_isUnitaryRepresentation hr hrep
  have h2 := (hasUnitaryRank_iff_hasMrankAlgNaturalWeights hr).mp hu
  have h3 := (hasUnitaryRank_iff_hasSimpleRecurrenceNaturalWeights hr).mp hu
  have h4 := (hasUnitaryRank_iff_hasPrependVandermondeFactorization hr).mp hu
  have h5 :
      HasNondegenerateVandermondeTransposeGramian (infHankelMatrix (prependConst (3 : ℂ) c)) := by
    simpa using (hasUnitaryRank_iff_hasNondegenerateVandermondeTransposeGramian hr).mp hu
  have h6 := (hasUnitaryRank_iff_isExpNegIntDivOgfPoly hr).mp hu
  have h7 := (hasUnitaryRank_iff_hasShiftWaringNaturalWeights hr).mp hu
  have h8 := (hasUnitaryRank_iff_exists_nonzeroNatAtomicComplexMeasure hr).mp hu
  have hc_real_all (n : ℕ) : (c n).im = 0 := by
    have hre : c n = ((2 * (1 : ℝ) ^ n + (3 : ℝ) ^ n : ℝ) : ℂ) := by
      dsimp only [c]
      push_cast
      rfl
    rw [hre, Complex.ofReal_im]
  have hgram : HasNondegenerateVandermondeGramian (infHankelMatrix (prependConst (3 : ℂ) c)) := by
    refine hasNondegenerateVandermondeGramian_iff.mpr ⟨3, β, hβ0, ?_⟩
    ext j k : 2
    have hprep_jk : prependConst (3 : ℂ) c (j + k) = ∑ i : Fin 3, β i ^ (j + k) := by
      simpa using prependConst_eq_sum_pow_of_isUnitaryRepresentation hrep (j + k)
    rw [infHankelMatrix_apply, hprep_jk, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstar : star (β i) = β i := Complex.conj_eq_iff_im.mpr (hβ_im i)
    rw [Matrix.conjTranspose_apply, infVandermonde_apply, infVandermonde_apply, star_pow, hstar,
      ← pow_add]
  have hgram' :
      HasNondegenerateVandermondeGramian (infHankelMatrix (prependConst ((3 : ℕ) : ℂ) c)) := by
    simpa using hgram
  have hreal_μ := (hasNondegenerateVandermondeGramian_prependConst_iff hr).mp hgram'
  have hcor := (cor_real_seq_unitary_posSemidef_gramian hr).mp hreal_μ
  have hpsd : IsInfPosSemidef (infHankelMatrix (prependConst (3 : ℂ) c)) := by
    simpa using hcor.2.2.1
  have hfinrank : (infHankelMatrix (prependConst (3 : ℂ) c)).eRank < ⊤ := by
    simpa using hcor.2.2.2.1
  exact ⟨hu, hurank, h2, h3, h4, h5, h6, h7, h8, hc_real_all, hpsd, hfinrank, hgram, hreal_μ⟩

end NonVacuity

end Papers.arxiv_2101_00302
