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

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2101_00302.HankelDefs
public import Papers.arxiv_2101_00302.RecurrenceDefs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Preliminaries on Recurrence Ranks, Moment Ranks, Discriminant Varieties, and Hankel Matrices

This module proves the foundational results from Section 2 of Joshua Cooper and Grant Fickes,
*Recurrence Ranks and Moment Sequences* (`arXiv:2101.00302v1`), isolated inside
`Papers.arxiv_2101_00302` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_00302.isMomentRepresentation_unique_perm`,
  `hasMomentRank_of_isMomentRepresentation`, `mrank_eq_of_isMomentRepresentation`,
  `hasSum_ogf_of_isMomentRepresentation`: uniqueness and well-definedness of moment rank and
  rational generating function expansion near the origin.
* `Papers.arxiv_2101_00302.mem_recurrenceIdeal_iff_exists_recurrenceCharPoly`,
  `rrank_eq_natDegree_minCharPoly`, `minCharPoly_separable_of_satisfiesSimpleRecurrence`,
  `separable_of_span_eq_recurrenceIdeal_of_satisfiesSimpleRecurrence`,
  `not_satisfiesSimpleRecurrence_of_repeated_root_generator`,
  `rrank_eq_mrank_of_hasMomentRank`, `rrank_eq_mrank_of_mrank_lt_top`:
  recurrence ideal generation, separability for simple recurrences, and $\mathrm{rrank} =
  \mathrm{mrank}$ for sequences of finite moment rank.
* `Papers.arxiv_2101_00302.hasRecurrenceRank_of_minimal_simpleRecurrence`,
  `last_coeff_ne_zero_of_hasRecurrenceRank`, `last_coeff_ne_zero_of_minimal_simpleRecurrence`,
  `isRoot_reciprocalCharPoly_iff`, `separable_reciprocalCharPoly_iff`,
  `simple_help_roots_and_reciprocal`, `simple_help_of_minimal_simpleRecurrence`,
  `unique_minimal_recurrence`: nonzero leading and reciprocal root structure for minimal simple
  recurrences with nonzero constant term, and uniqueness of minimal-order recurrences up to
  nonzero scaling.
* `Papers.arxiv_2101_00302.not_mem_discriminantVariety_of_separable`,
  `separable_of_ne_zero_of_not_mem_discriminantVariety`: resultant characterization and closure
  properties of the affine discriminant variety $\nabla_r$.
* `Papers.arxiv_2101_00302.finVandermonde_eq_rectVandermonde`,
  `finVandermonde_transpose_mul_diagonal_mul_finVandermonde`,
  `infVandermonde_transpose_mul_diagonal_mul_infVandermonde`: Hankel structure of finite and
  infinite Vandermonde congruence products $V^{\mathsf{T}} D V$.

## Source correspondence

* `arXiv:2101.00302v1`, Section 2 (, ,
  , , discriminant variety $\nabla_r$, and
  ).

## Formalization Notes

* In , nonzero roots of the minimal characteristic polynomial require the
  explicit hypothesis `(recurrenceCharPoly a).coeff 0 ≠ 0` (excluding sequences such as
  `(1, 0, 0, ...)` whose minimal simple recurrence has characteristic polynomial $X$).
* In , uniqueness of a minimal order-$r$ recurrence up to nonzero
  scaling requires $c \ne 0$ and holds on the full coefficient tuple `(a₀, ..., aᵣ)` rather than
  only `(a₁, ..., aᵣ)`.
-/

public section

namespace Papers.arxiv_2101_00302

open Polynomial
open scoped Matrix

/-! ### 1. Uniqueness and well-definedness of moment rank -/

section MomentRankUniqueness

/-- Two finite exponential-power moment representations of the same sequence `c : ℕ → ℂ` have the
same length `r = s` and agree up to a permutation of indices. -/
theorem isMomentRepresentation_unique_perm {c : ℕ → ℂ} {r s : ℕ} {α β : Fin r → ℂ}
    {α' β' : Fin s → ℂ} (h : IsMomentRepresentation c r α β)
    (h' : IsMomentRepresentation c s α' β') :
    r = s ∧ ∃ e : Fin r ≃ Fin s, (∀ i, α i = α' (e i)) ∧ (∀ i, β i = β' (e i)) := by
  classical
  rw [isMomentRepresentation_iff] at h h'
  rcases h with ⟨hα0, hβ0, hβinj, hc⟩
  rcases h' with ⟨hα'0, hβ'0, hβ'inj, hc'⟩
  let S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β'
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let f : Fin S.card → ℂ := fun k ↦ (eS k : ℂ)
  have hf : Function.Injective f := Subtype.coe_injective.comp eS.injective
  let wt {k : ℕ} (γ δ : Fin k → ℂ) (z : ℂ) : ℂ := ∑ i : Fin k, if δ i = z then γ i * δ i else 0
  have hwt_sum {k : ℕ} (γ δ : Fin k → ℂ) (hsub : ∀ i, δ i ∈ S) (n : ℕ) :
      ∑ p : Fin S.card, wt γ δ (f p) * f p ^ n = ∑ i : Fin k, γ i * δ i ^ (n + 1) := by
    calc
      ∑ p : Fin S.card, wt γ δ (f p) * f p ^ n
          = ∑ z ∈ S, ∑ i : Fin k, (if δ i = z then γ i * δ i * z ^ n else 0) := by
            rw [Equiv.sum_comp eS (fun z : S ↦ wt γ δ z * (z : ℂ) ^ n),
              S.sum_coe_sort (fun z ↦ wt γ δ z * z ^ n)]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            simp only [wt, Finset.sum_mul, ite_mul, zero_mul]
      _ = ∑ i : Fin k, ∑ z ∈ S, (if δ i = z then γ i * δ i * z ^ n else 0) := Finset.sum_comm
      _ = ∑ i : Fin k, γ i * δ i ^ (n + 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_ite_eq S (δ i) (fun z ↦ γ i * δ i * z ^ n),
              ite_eq_left_iff.mpr fun hnot ↦ absurd (hsub i) hnot, pow_succ', mul_assoc]
  have hmemL (i : Fin r) : β i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hmemR (j : Fin s) : β' j ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hpow (n : ℕ) : ∑ p : Fin S.card, (wt α β (f p) - wt α' β' (f p)) * f p ^ n = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hwt_sum α β hmemL n, hwt_sum α' β' hmemR n, ← hc n,
      ← hc' n, sub_self]
  have hv0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf (fun i ↦ hpow i)
  have hAB : ∀ z ∈ S, wt α β z = wt α' β' z := fun z hz ↦ by
    simpa [f] using sub_eq_zero.mp (congrFun hv0 (eS.symm ⟨z, hz⟩))
  have hwt_at {k : ℕ} {γ δ : Fin k → ℂ} (hδ : Function.Injective δ) (i : Fin k) :
      wt γ δ (δ i) = γ i * δ i := by
    dsimp only [wt]
    rw [Finset.sum_eq_single i]
    · exact ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
    · exact fun j _ hj ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (hδ heq) hj
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have hex_of_ne {k : ℕ} {γ δ : Fin k → ℂ} {z : ℂ} (hne : wt γ δ z ≠ 0) :
      ∃ i : Fin k, δ i = z := by
    by_contra hnone
    push Not at hnone
    exact hne (Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq (hnone i))
  have hex_j (i : Fin r) : ∃ j : Fin s, β' j = β i :=
    hex_of_ne (by rw [← hAB (β i) (hmemL i), hwt_at hβinj i]; exact mul_ne_zero (hα0 i) (hβ0 i))
  have hex_i (j : Fin s) : ∃ i : Fin r, β i = β' j :=
    hex_of_ne (by rw [hAB (β' j) (hmemR j), hwt_at hβ'inj j]; exact mul_ne_zero (hα'0 j) (hβ'0 j))
  let toFun : Fin r → Fin s := fun i ↦ Classical.choose (hex_j i)
  let invFun : Fin s → Fin r := fun j ↦ Classical.choose (hex_i j)
  have hto (i : Fin r) : β' (toFun i) = β i := Classical.choose_spec (hex_j i)
  have hinv (j : Fin s) : β (invFun j) = β' j := Classical.choose_spec (hex_i j)
  let e : Fin r ≃ Fin s :=
    ⟨toFun, invFun, fun i ↦ hβinj (by rw [hinv, hto]), fun j ↦ hβ'inj (by rw [hto, hinv])⟩
  refine ⟨by simpa using Fintype.card_congr e, e, fun i ↦ ?_, fun i ↦ (hto i).symm⟩
  have hmul : α i * β i = α' (toFun i) * β' (toFun i) := by
    rw [← hwt_at hβinj i, hAB (β i) (hmemL i), ← hto i, hwt_at hβ'inj (toFun i)]
  rw [hto i] at hmul
  exact mul_right_cancel₀ (hβ0 i) hmul

/-- A sequence with an `r`-term moment representation (`0 < r`) has moment rank `r`. -/
theorem hasMomentRank_of_isMomentRepresentation {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r)
    {α β : Fin r → ℂ} (h : IsMomentRepresentation c r α β) : HasMomentRank c r := by
  rw [hasMomentRank_iff]
  refine ⟨hr, ⟨α, β, h⟩, ?_⟩
  rintro r' _ hlt ⟨α', β', h'⟩
  exact hlt.ne (isMomentRepresentation_unique_perm h h').1.symm

/-- A sequence with an `r`-term moment representation (`0 < r`) satisfies `mrank c = r`. -/
theorem mrank_eq_of_isMomentRepresentation {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r)
    {α β : Fin r → ℂ} (h : IsMomentRepresentation c r α β) : mrank c = (r : ℕ∞) :=
  mrank_eq_coe_iff.mpr (hasMomentRank_of_isMomentRepresentation hr h)

/-- An `r`-term moment sequence has ordinary generating function converging inside the disc
`‖β i‖ * ‖z‖ < 1` to `∑ i, (α i * β i) / (1 - β i * z)`. -/
theorem hasSum_ogf_of_isMomentRepresentation {c : ℕ → ℂ} {r : ℕ} {α β : Fin r → ℂ}
    (h : IsMomentRepresentation c r α β) {z : ℂ} (hz : ∀ i, ‖β i‖ * ‖z‖ < 1) :
    HasSum (fun n ↦ c n * z ^ n) (∑ i : Fin r, (α i * β i) / (1 - β i * z)) := by
  rw [isMomentRepresentation_iff] at h
  have hterm (i : Fin r) :
      HasSum (fun n : ℕ ↦ α i * β i ^ (n + 1) * z ^ n) ((α i * β i) / (1 - β i * z)) := by
    have hgeo := hasSum_geometric_of_norm_lt_one (ξ := β i * z) (by rw [norm_mul]; exact hz i)
    have hmul := hgeo.mul_left (α i * β i)
    rw [← div_eq_mul_inv] at hmul
    exact hmul.congr_fun fun n ↦ by rw [mul_pow, pow_succ]; ring
  have hsum := hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) ↦ hterm i
  exact hsum.congr_fun fun n ↦ by rw [← Finset.sum_mul, h.2.2.2 n]

/-- A sequence admitting a positive-length moment representation is nonzero. -/
theorem ne_zero_of_isMomentRepresentation {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) {α β : Fin r → ℂ}
    (h : IsMomentRepresentation c r α β) : c ≠ 0 := by
  rw [isMomentRepresentation_iff] at h
  intro hc0
  have hpow : ∀ j : Fin r, (∑ i : Fin r, (α i * β i) * β i ^ (j : ℕ)) = 0 := fun j ↦ by
    have hcj : c (j : ℕ) = 0 := congrFun hc0 (j : ℕ)
    rw [h.2.2.2 (j : ℕ)] at hcj
    simpa only [pow_succ', mul_assoc] using hcj
  have hv0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero h.2.2.1 hpow
  exact mul_ne_zero (h.1 ⟨0, hr⟩) (h.2.1 ⟨0, hr⟩) (congrFun hv0 ⟨0, hr⟩)

/-- A sequence with a finite moment rank is nonzero. -/
theorem ne_zero_of_hasMomentRank {c : ℕ → ℂ} {r : ℕ} (h : HasMomentRank c r) : c ≠ 0 := by
  rw [hasMomentRank_iff] at h
  rcases h with ⟨hr, ⟨α, β, hm⟩, _⟩
  exact ne_zero_of_isMomentRepresentation hr hm

end MomentRankUniqueness

/-! ### 2. Recurrence ideal, generator, and simple recurrences -/

section RecurrenceIdealTheory

/-- A sequence satisfying a nontrivial linear recurrence `a` is C-finite. -/
theorem isCFinite_of_satisfiesRecurrence {K : Type*} [Field K] {r : ℕ} {a : Fin (r + 1) → K}
    {c : ℕ → K} (ha : SatisfiesRecurrence r a c) : LinearRecurrence.IsCFinite c := by
  rw [satisfiesRecurrence_iff] at ha
  rw [← LinearRecurrence.annihilatorIdeal_ne_bot_iff]
  intro hbot
  have hmem : recurrenceCharPoly a ∈ LinearRecurrence.annihilatorIdeal c := by
    rw [← recurrenceIdeal_eq_annihilatorIdeal, recurrenceCharPoly_mem_recurrenceIdeal_iff]
    exact ha.2
  rw [hbot, Ideal.mem_bot] at hmem
  exact (recurrenceCharPoly_ne_zero_iff.mpr ha.1) hmem

/-- For any nontrivial recurrence `a` satisfied by `c`, `LinearRecurrence.minCharPoly c` divides
`recurrenceCharPoly a`. -/
theorem minCharPoly_dvd_recurrenceCharPoly_of_satisfiesRecurrence {K : Type*} [Field K] {r : ℕ}
    {a : Fin (r + 1) → K} {c : ℕ → K} (ha : SatisfiesRecurrence r a c) :
    LinearRecurrence.minCharPoly c ∣ recurrenceCharPoly a := by
  rw [satisfiesRecurrence_iff] at ha
  rw [LinearRecurrence.minCharPoly_dvd_iff_mem_annihilatorIdeal,
    ← recurrenceIdeal_eq_annihilatorIdeal, recurrenceCharPoly_mem_recurrenceIdeal_iff]
  exact ha.2

/-- For a nonzero C-finite sequence `c`, `LinearRecurrence.minCharPoly c` has positive degree and
equals the recurrence rank of `c`. -/
theorem rrank_eq_natDegree_minCharPoly {K : Type*} [Field K] {c : ℕ → K} (hc : c ≠ 0)
    (hcfin : LinearRecurrence.IsCFinite c) :
    0 < (LinearRecurrence.minCharPoly c).natDegree ∧
      HasRecurrenceRank c (LinearRecurrence.minCharPoly c).natDegree := by
  set p := LinearRecurrence.minCharPoly c
  have hmon : p.Monic := LinearRecurrence.monic_minCharPoly hcfin
  have hpos : 0 < p.natDegree := by
    by_contra hle
    have hp1 : p = 1 := eq_one_of_monic_natDegree_zero hmon (Nat.eq_zero_of_not_pos hle)
    have hmem : (1 : K[X]) ∈ recurrenceIdeal c := by
      rw [recurrenceIdeal_eq_annihilatorIdeal, ← hp1,
        ← LinearRecurrence.minCharPoly_dvd_iff_mem_annihilatorIdeal]
    rw [mem_recurrenceIdeal_iff] at hmem
    exact hc (funext fun t ↦ by simpa using hmem t)
  refine ⟨hpos, hasRecurrenceRank_iff.mpr ⟨hpos, ?_, ?_⟩⟩
  · let a : Fin (p.natDegree + 1) → K := fun j ↦ p.coeff (j : ℕ)
    have hpoly : recurrenceCharPoly a = p := by
      ext k
      by_cases hk : k ≤ p.natDegree
      · simp [a, coeff_recurrenceCharPoly_of_le a hk]
      · rw [coeff_recurrenceCharPoly_of_gt a (not_le.mp hk),
          coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
    have ha_last : a (Fin.last p.natDegree) ≠ 0 := by
      have hlead : p.coeff p.natDegree ≠ 0 := by
        rw [← Polynomial.leadingCoeff, hmon.leadingCoeff]
        exact one_ne_zero
      simpa [a, Fin.last] using hlead
    have ha_mem : recurrenceCharPoly a ∈ recurrenceIdeal c := by
      rw [hpoly, recurrenceIdeal_eq_annihilatorIdeal,
        ← LinearRecurrence.minCharPoly_dvd_iff_mem_annihilatorIdeal]
    exact ⟨a, satisfiesRecurrence_iff.mpr
      ⟨⟨Fin.last p.natDegree, ha_last⟩, recurrenceCharPoly_mem_recurrenceIdeal_iff.mp ha_mem⟩⟩
  · rintro r' _ hlt ⟨a', ha'⟩
    have hne : recurrenceCharPoly a' ≠ 0 :=
      recurrenceCharPoly_ne_zero_iff.mpr (satisfiesRecurrence_iff.mp ha').1
    have hle :=
      (natDegree_le_of_dvd (minCharPoly_dvd_recurrenceCharPoly_of_satisfiesRecurrence ha')
        hne).trans (natDegree_recurrenceCharPoly_le a')
    exact hlt.not_ge hle

/-- For a nonzero C-finite sequence `c`,
`rrank c = (LinearRecurrence.minCharPoly c).natDegree`. -/
theorem rrank_eq_coe_natDegree_minCharPoly {K : Type*} [Field K] {c : ℕ → K} (hc : c ≠ 0)
    (hcfin : LinearRecurrence.IsCFinite c) :
    rrank c = ((LinearRecurrence.minCharPoly c).natDegree : ℕ∞) :=
  rrank_eq_coe_iff.mpr (rrank_eq_natDegree_minCharPoly hc hcfin).2

/-- If `c` satisfies a simple recurrence `a`, then `LinearRecurrence.minCharPoly c` is
separable. -/
theorem minCharPoly_separable_of_satisfiesSimpleRecurrence {r : ℕ} {a : Fin (r + 1) → ℂ}
    {c : ℕ → ℂ} (ha : SatisfiesSimpleRecurrence r a c) :
    (LinearRecurrence.minCharPoly c).Separable := by
  rw [satisfiesSimpleRecurrence_iff] at ha
  exact ha.2.of_dvd (minCharPoly_dvd_recurrenceCharPoly_of_satisfiesRecurrence ha.1)

/-- For any moment representation `(α, β)` of `c`, `LinearRecurrence.minCharPoly c` equals
`∏ i, (X - C (β i))`. -/
theorem minCharPoly_eq_prod_of_isMomentRepresentation {c : ℕ → ℂ} {r : ℕ} {α β : Fin r → ℂ}
    (h : IsMomentRepresentation c r α β) :
    LinearRecurrence.minCharPoly c = ∏ i : Fin r, (X - C (β i)) := by
  rw [isMomentRepresentation_iff] at h
  rcases h with ⟨hα0, hβ0, hβinj, hc⟩
  let Q : ℂ[X] := ∏ i : Fin r, (X - C (β i))
  have hQ_mon : Q.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (β i)
  have hsum (p : ℂ[X]) (t : ℕ) :
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * c (j + t) =
        ∑ i : Fin r, (α i * β i * p.eval (β i)) * β i ^ t := by
    simp_rw [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∀ j, p.coeff j * (α i * β i ^ (j + t + 1)) =
        (α i * β i ^ (t + 1)) * (p.coeff j * β i ^ j) := fun j ↦ by
      rw [show j + t + 1 = (t + 1) + j by omega, pow_add]; ring
    simp_rw [hterm, ← Finset.mul_sum, ← eval_eq_sum_range, pow_succ']
    ring
  have hQ_mem : Q ∈ LinearRecurrence.annihilatorIdeal c := by
    rw [← recurrenceIdeal_eq_annihilatorIdeal, mem_recurrenceIdeal_iff]
    intro t
    rw [hsum Q t]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hroot : Q.eval (β i) = 0 := by
        dsimp only [Q]
        rw [eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      simp [hroot]
  have hQ_dvd_p : Q ∣ LinearRecurrence.minCharPoly c := by
    have hp_mem : LinearRecurrence.minCharPoly c ∈ recurrenceIdeal c := by
      rw [recurrenceIdeal_eq_annihilatorIdeal,
        ← LinearRecurrence.minCharPoly_dvd_iff_mem_annihilatorIdeal]
    have hpow : ∀ t : Fin r,
        ∑ i : Fin r, (α i * β i * (LinearRecurrence.minCharPoly c).eval (β i)) *
          β i ^ (t : ℕ) = 0 := fun t ↦ by
      rw [← hsum _ (t : ℕ)]
      exact (mem_recurrenceIdeal_iff.mp hp_mem) (t : ℕ)
    have hv0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hβinj hpow
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ pairwise_coprime_X_sub_C hβinj hij) ?_
    intro i _
    have hi := congrFun hv0 i
    simp only [Pi.zero_apply, mul_eq_zero, hα0 i, hβ0 i, false_or] at hi
    exact dvd_iff_isRoot.mpr hi
  have hcfin : LinearRecurrence.IsCFinite c :=
    (LinearRecurrence.annihilatorIdeal_ne_bot_iff c).mp fun hbot ↦
      hQ_mon.ne_zero (by rwa [hbot, Ideal.mem_bot] at hQ_mem)
  exact eq_of_monic_of_associated (LinearRecurrence.monic_minCharPoly hcfin) hQ_mon
    (associated_of_dvd_dvd (LinearRecurrence.minCharPoly_dvd_iff_mem_annihilatorIdeal.mpr hQ_mem)
      hQ_dvd_p)

/-- Set-builder characterization of `recurrenceIdeal c` as all polynomials of the form
`recurrenceCharPoly a` annihilating every shift of `c`. -/
theorem mem_recurrenceIdeal_iff_exists_recurrenceCharPoly {R : Type*} [CommRing R] {c : ℕ → R}
    {p : R[X]} :
    p ∈ recurrenceIdeal c ↔
      ∃ (r : ℕ) (a : Fin (r + 1) → R),
        p = recurrenceCharPoly a ∧ ∀ t : ℕ, ∑ j : Fin (r + 1), a j * c (j + t) = 0 := by
  constructor
  · intro hp
    let a : Fin (p.natDegree + 1) → R := fun j ↦ p.coeff (j : ℕ)
    have hp_eq : p = recurrenceCharPoly a := by
      ext k
      by_cases hk : k ≤ p.natDegree
      · simp [a, coeff_recurrenceCharPoly_of_le a hk]
      · rw [coeff_recurrenceCharPoly_of_gt a (not_le.mp hk),
          coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
    exact ⟨p.natDegree, a, hp_eq,
      recurrenceCharPoly_mem_recurrenceIdeal_iff.mp (hp_eq ▸ hp)⟩
  · rintro ⟨r, a, rfl, ha⟩
    exact recurrenceCharPoly_mem_recurrenceIdeal_iff.mpr ha

/-- Any generator `p` of `recurrenceIdeal c` is nonzero and separable when `c` satisfies a simple
linear recurrence. -/
theorem separable_of_span_eq_recurrenceIdeal_of_satisfiesSimpleRecurrence {p : ℂ[X]} {r : ℕ}
    {a : Fin (r + 1) → ℂ} {c : ℕ → ℂ} (hspan : recurrenceIdeal c = Ideal.span {p})
    (ha : SatisfiesSimpleRecurrence r a c) : p ≠ 0 ∧ p.Separable := by
  rcases satisfiesSimpleRecurrence_iff.mp ha with ⟨hrec, hsep⟩
  have hmem : recurrenceCharPoly a ∈ Ideal.span {p} := by
    rw [← hspan, recurrenceCharPoly_mem_recurrenceIdeal_iff]
    exact (satisfiesRecurrence_iff.mp hrec).2
  have hdvd : p ∣ recurrenceCharPoly a := Ideal.mem_span_singleton.mp hmem
  have ha_ne : recurrenceCharPoly a ≠ 0 :=
    recurrenceCharPoly_ne_zero_iff.mpr (satisfiesRecurrence_iff.mp hrec).1
  exact ⟨fun hp0 ↦ ha_ne (zero_dvd_iff.mp (hp0 ▸ hdvd)), hsep.of_dvd hdvd⟩

/-- If a generator `p` of `recurrenceIdeal c` has a repeated complex root, then `c` satisfies no
simple linear recurrence of any order. -/
theorem not_satisfiesSimpleRecurrence_of_repeated_root_generator {p : ℂ[X]} {c : ℕ → ℂ}
    (hspan : recurrenceIdeal c = Ideal.span {p}) (hrep : ∃ z : ℂ, 2 ≤ p.rootMultiplicity z)
    (r : ℕ) (a : Fin (r + 1) → ℂ) : ¬ SatisfiesSimpleRecurrence r a c := by
  intro ha
  obtain ⟨hp_ne, hsep⟩ :=
    separable_of_span_eq_recurrenceIdeal_of_satisfiesSimpleRecurrence hspan ha
  rcases hrep with ⟨z, hz⟩
  have hle := (separable_iff_forall_rootMultiplicity_le_one hp_ne).mp hsep z
  omega

/-- If `c` has moment rank `r`, then `c` has recurrence rank `r` and `rrank c = mrank c`. -/
theorem rrank_eq_mrank_of_hasMomentRank {c : ℕ → ℂ} {r : ℕ} (h : HasMomentRank c r) :
    HasRecurrenceRank c r ∧ rrank c = mrank c := by
  have hm := h
  rw [hasMomentRank_iff] at h
  rcases h with ⟨hr, ⟨α, β, hmrep⟩, _⟩
  have hmin : LinearRecurrence.minCharPoly c = ∏ i : Fin r, (X - C (β i)) :=
    minCharPoly_eq_prod_of_isMomentRepresentation hmrep
  have hcfin : LinearRecurrence.IsCFinite c := by
    rw [← LinearRecurrence.minCharPoly_ne_zero_iff, hmin]
    exact (monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (β i)).ne_zero
  have hdeg : (LinearRecurrence.minCharPoly c).natDegree = r := by
    rw [hmin, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (β i)]
    simp
  have hrank : HasRecurrenceRank c r := by
    simpa [hdeg] using
      (rrank_eq_natDegree_minCharPoly (ne_zero_of_isMomentRepresentation hr hmrep) hcfin).2
  exact ⟨hrank, by rw [rrank_eq_coe_iff.mpr hrank, mrank_eq_coe_iff.mpr hm]⟩

/-- Whenever `mrank c < ⊤`, the recurrence rank and moment rank of `c` coincide. -/
theorem rrank_eq_mrank_of_mrank_lt_top {c : ℕ → ℂ} (h : mrank c < ⊤) :
    rrank c = mrank c := by
  obtain ⟨r, hr_eq⟩ := ENat.ne_top_iff_exists.mp h.ne
  exact (rrank_eq_mrank_of_hasMomentRank (mrank_eq_coe_iff.mp hr_eq.symm)).2

end RecurrenceIdealTheory

/-! ### 3. Repaired simple-recurrence helper and reciprocal characteristic polynomial API -/

section SimpleHelpAndReciprocal

/-- Minimal-order recurrences of a nonzero sequence `c` have nonzero leading coefficient. -/
theorem last_coeff_ne_zero_of_hasRecurrenceRank {R : Type*} [CommRing R] [IsDomain R]
    {c : ℕ → R} {r : ℕ} {a : Fin (r + 1) → R} (hc : c ≠ 0) (hrank : HasRecurrenceRank c r)
    (ha : SatisfiesRecurrence r a c) : a (Fin.last r) ≠ 0 := by
  rw [hasRecurrenceRank_iff] at hrank
  rw [satisfiesRecurrence_iff] at ha
  rcases hrank with ⟨hrpos, _, hmin⟩
  rcases ha with ⟨⟨j0, hj0⟩, hrec⟩
  intro hlast
  rcases Nat.exists_eq_succ_of_ne_zero hrpos.ne' with ⟨m, rfl⟩
  let a' : Fin (m + 1) → R := fun j ↦ a j.castSucc
  have ha'0 : ∃ j : Fin (m + 1), a' j ≠ 0 := by
    induction j0 using Fin.lastCases with
    | last => exact absurd hlast hj0
    | cast j => exact ⟨j, hj0⟩
  have hrec' (t : ℕ) : ∑ j : Fin (m + 1), a' j * c ((j : ℕ) + t) = 0 := by
    have ht := hrec t
    rw [Fin.sum_univ_castSucc] at ht
    change (∑ j : Fin (m + 1), a' j * c ((j : ℕ) + t)) +
      a (Fin.last (m + 1)) * c ((Fin.last (m + 1) : ℕ) + t) = 0 at ht
    rw [hlast, zero_mul, add_zero] at ht
    exact ht
  rcases m with _ | m'
  · apply hc
    ext t
    have h0 := hrec' t
    rw [Fin.sum_univ_one] at h0
    simp only [Fin.val_zero, zero_add] at h0
    rcases ha'0 with ⟨j, hj⟩
    rw [Fin.eq_zero j] at hj
    exact (mul_eq_zero.mp h0).resolve_left hj
  · exact hmin (m' + 1) (Nat.succ_pos m') (Nat.lt_succ_self (m' + 1))
      ⟨a', satisfiesRecurrence_iff.mpr ⟨ha'0, hrec'⟩⟩

/-- Minimal-order recurrences of a nonzero sequence `c` have characteristic polynomial of exact
degree `r`. -/
theorem natDegree_recurrenceCharPoly_eq_of_hasRecurrenceRank {R : Type*} [CommRing R] [IsDomain R]
    {c : ℕ → R} {r : ℕ} {a : Fin (r + 1) → R} (hc : c ≠ 0) (hrank : HasRecurrenceRank c r)
    (ha : SatisfiesRecurrence r a c) : (recurrenceCharPoly a).natDegree = r :=
  natDegree_recurrenceCharPoly_eq_of_ne_zero
    (last_coeff_ne_zero_of_hasRecurrenceRank hc hrank ha)

/-- The constant coefficient of `recurrenceCharPoly a` is `a 0`. -/
theorem coeff_zero_recurrenceCharPoly {R : Type*} [CommRing R] {r : ℕ} (a : Fin (r + 1) → R) :
    (recurrenceCharPoly a).coeff 0 = a 0 := by
  simp

/-- The constant coefficient of `reciprocalCharPoly a` is `a (Fin.last r)`. -/
theorem coeff_zero_reciprocalCharPoly {R : Type*} [CommRing R] {r : ℕ} (a : Fin (r + 1) → R) :
    (reciprocalCharPoly a).coeff 0 = a (Fin.last r) := by
  simp [Fin.last]

/-- When `a 0 ≠ 0`, `reciprocalCharPoly a` has exact natural degree `r`. -/
theorem natDegree_reciprocalCharPoly_eq_of_ne_zero {R : Type*} [CommRing R] {r : ℕ}
    {a : Fin (r + 1) → R} (ha0 : a 0 ≠ 0) : (reciprocalCharPoly a).natDegree = r := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_reciprocalCharPoly_of_gt a hk
  · simpa using ha0

/-- When `a (Fin.last r) ≠ 0`, `reciprocalCharPoly a` coincides with
`(recurrenceCharPoly a).reverse`. -/
theorem reciprocalCharPoly_eq_reverse {R : Type*} [CommRing R] {r : ℕ} {a : Fin (r + 1) → R}
    (har : a (Fin.last r) ≠ 0) : reciprocalCharPoly a = (recurrenceCharPoly a).reverse := by
  rw [reciprocalCharPoly_eq_reflect, Polynomial.reverse,
    natDegree_recurrenceCharPoly_eq_of_ne_zero har]

/-- Nonzero roots of `reciprocalCharPoly a` are precisely the reciprocals of nonzero roots of
`recurrenceCharPoly a`. -/
theorem isRoot_reciprocalCharPoly_iff {K : Type*} [Field K] {r : ℕ} {a : Fin (r + 1) → K}
    {z : K} (hz : z ≠ 0) :
    (reciprocalCharPoly a).IsRoot z ↔ (recurrenceCharPoly a).IsRoot z⁻¹ := by
  have hinv := invertibleOfNonzero (inv_ne_zero hz)
  have hiff := eval₂_reflect_eq_zero_iff (RingHom.id K) z⁻¹ r (recurrenceCharPoly a)
    (natDegree_recurrenceCharPoly_le a)
  rw [show ⅟z⁻¹ = z by rw [invOf_eq_inv, inv_inv]] at hiff
  rw [Polynomial.IsRoot, Polynomial.IsRoot, reciprocalCharPoly_eq_reflect,
    ← Polynomial.eval₂_id, ← Polynomial.eval₂_id]
  exact hiff

private lemma reverse_multiset_prod {L : Type*} [Field L] (s : Multiset L[X]) :
    s.prod.reverse = (s.map Polynomial.reverse).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.reverse]
  | cons p s ih => simp [ih]

/-- When `a 0 ≠ 0` and `a (Fin.last r) ≠ 0`, `reciprocalCharPoly a` is separable iff
`recurrenceCharPoly a` is separable. -/
theorem separable_reciprocalCharPoly_iff {K : Type*} [Field K] {r : ℕ} {a : Fin (r + 1) → K}
    (ha0 : a 0 ≠ 0) (har : a (Fin.last r) ≠ 0) :
    (reciprocalCharPoly a).Separable ↔ (recurrenceCharPoly a).Separable := by
  let L := AlgebraicClosure K
  let φ : K →+* L := algebraMap K L
  let p : L[X] := (recurrenceCharPoly a).map φ
  let q : L[X] := (reciprocalCharPoly a).map φ
  have hp_ne : p ≠ 0 :=
    Polynomial.map_ne_zero (recurrenceCharPoly_ne_zero_iff.mpr ⟨Fin.last r, har⟩)
  have hq_ne : q ≠ 0 := fun hq0 ↦ har <| by
    simpa [q, coeff_zero_reciprocalCharPoly, Fin.last] using
      congrArg (fun f : L[X] ↦ f.coeff 0) hq0
  have hdeg_p : p.natDegree = r := by
    rw [natDegree_map_eq_of_injective φ.injective,
      natDegree_recurrenceCharPoly_eq_of_ne_zero har]
  have hq_rev : q = p.reverse := by
    simp only [q, p, reciprocalCharPoly_eq_reflect, Polynomial.reverse, hdeg_p, reflect_map]
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hq_splits : q.Splits := IsAlgClosed.splits q
  have hp_zero : (0 : L) ∉ p.roots := by
    rw [mem_roots hp_ne, IsRoot, ← coeff_zero_eq_eval_zero, coeff_map,
      coeff_zero_recurrenceCharPoly, map_eq_zero]
    exact ha0
  have hroots : q.roots = p.roots.map Inv.inv := by
    have hq_fact : q = C p.leadingCoeff *
        ((p.roots.map fun w ↦ C (-w) * (X - C w⁻¹))).prod := by
      conv_lhs => rw [hq_rev, hp_splits.eq_prod_roots]
      rw [reverse_mul_of_domain, reverse_C, reverse_multiset_prod, Multiset.map_map]
      congr 2
      refine Multiset.map_congr rfl fun w hw ↦ ?_
      have hw0 : w ≠ 0 := fun h0 ↦ hp_zero (h0 ▸ hw)
      dsimp only [Function.comp_apply]
      rw [Polynomial.reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one]
      have hmul_inv : C (-w) * (X - C w⁻¹) = 1 - C w * X := by
        rw [mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ hw0]
        simp only [map_neg, map_one]
        ring
      exact hmul_inv.symm
    have hprod : (p.roots.map fun w ↦ C (-w) * (X - C w⁻¹)).prod =
        C (p.roots.map fun w ↦ -w).prod * (p.roots.map fun w ↦ X - C w⁻¹).prod := by
      induction p.roots using Multiset.induction_on with
      | empty => simp
      | cons w s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.prod_cons,
          Multiset.map_cons, Multiset.prod_cons, map_mul]
        ring
    have hc_ne : p.leadingCoeff * (p.roots.map fun w ↦ -w).prod ≠ 0 := by
      refine mul_ne_zero (leadingCoeff_ne_zero.mpr hp_ne) (Multiset.prod_ne_zero fun hw ↦ ?_)
      obtain ⟨w, hw_mem, hw_neg⟩ := Multiset.mem_map.mp hw
      exact hp_zero (neg_eq_zero.mp hw_neg ▸ hw_mem)
    have hinv_map : (p.roots.map fun w ↦ X - C w⁻¹) =
        (p.roots.map Inv.inv).map fun u ↦ X - C u := by
      rw [Multiset.map_map]
      rfl
    rw [hq_fact, hprod, ← mul_assoc, ← map_mul, hinv_map, roots_C_mul _ hc_ne,
      roots_multiset_prod_X_sub_C]
  rw [← Polynomial.separable_map φ, ← Polynomial.separable_map φ,
    ← nodup_roots_iff_of_splits hq_ne hq_splits,
    ← nodup_roots_iff_of_splits hp_ne hp_splits, hroots]
  exact Multiset.nodup_map_iff_of_injective inv_injective

/-- Repaired simple-recurrence helper: for a nonzero sequence `c` of recurrence rank `r`
satisfying a simple order-`r` recurrence `a` with nonzero constant coefficient
`(recurrenceCharPoly a).coeff 0 ≠ 0`, `a (Fin.last r) ≠ 0`, all roots of `recurrenceCharPoly a`
are nonzero, and `reciprocalCharPoly a` has degree `r`, is separable, has nonzero constant
coefficient, and has only nonzero roots. -/
theorem simple_help_roots_and_reciprocal {c : ℕ → ℂ} {r : ℕ} {a : Fin (r + 1) → ℂ} (hc : c ≠ 0)
    (hrank : HasRecurrenceRank c r) (ha : SatisfiesSimpleRecurrence r a c)
    (ha0 : (recurrenceCharPoly a).coeff 0 ≠ 0) :
    a (Fin.last r) ≠ 0 ∧
      (∀ z : ℂ, (recurrenceCharPoly a).IsRoot z → z ≠ 0) ∧
        (reciprocalCharPoly a).natDegree = r ∧ (reciprocalCharPoly a).Separable ∧
          (reciprocalCharPoly a).coeff 0 ≠ 0 ∧
            ∀ z : ℂ, (reciprocalCharPoly a).IsRoot z → z ≠ 0 := by
  rw [satisfiesSimpleRecurrence_iff] at ha
  have hlast : a (Fin.last r) ≠ 0 :=
    last_coeff_ne_zero_of_hasRecurrenceRank hc hrank ha.1
  have ha0' : a 0 ≠ 0 := by simpa [coeff_zero_recurrenceCharPoly] using ha0
  have hq0 : (reciprocalCharPoly a).coeff 0 ≠ 0 := by rwa [coeff_zero_reciprocalCharPoly]
  refine ⟨hlast, ?_, natDegree_reciprocalCharPoly_eq_of_ne_zero ha0',
    (separable_reciprocalCharPoly_iff ha0' hlast).mpr ha.2, hq0, ?_⟩
  · exact fun z hz h0 ↦ ha0 (by rwa [h0, IsRoot, ← coeff_zero_eq_eval_zero] at hz)
  · exact fun z hz h0 ↦ hq0 (by rwa [h0, IsRoot, ← coeff_zero_eq_eval_zero] at hz)

/-- If `c ≠ 0` satisfies a simple order-`r` recurrence and no smaller positive order admits a
simple recurrence, then `c` has recurrence rank `r`. -/
theorem hasRecurrenceRank_of_minimal_simpleRecurrence {c : ℕ → ℂ} {r : ℕ}
    {a : Fin (r + 1) → ℂ} (hc : c ≠ 0) (ha : SatisfiesSimpleRecurrence r a c)
    (hmin : ∀ r' : ℕ, 0 < r' → r' < r →
      ¬ ∃ a' : Fin (r' + 1) → ℂ, SatisfiesSimpleRecurrence r' a' c) :
    HasRecurrenceRank c r := by
  have ha_rec := (satisfiesSimpleRecurrence_iff.mp ha).1
  have hcfin : LinearRecurrence.IsCFinite c := isCFinite_of_satisfiesRecurrence ha_rec
  obtain ⟨hr₀, hrank₀⟩ := rrank_eq_natDegree_minCharPoly hc hcfin
  set r₀ := (LinearRecurrence.minCharPoly c).natDegree
  have hle : r₀ ≤ r := by
    have hne : recurrenceCharPoly a ≠ 0 :=
      recurrenceCharPoly_ne_zero_iff.mpr (satisfiesRecurrence_iff.mp ha_rec).1
    exact (natDegree_le_of_dvd (minCharPoly_dvd_recurrenceCharPoly_of_satisfiesRecurrence ha_rec)
      hne).trans (natDegree_recurrenceCharPoly_le a)
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq ▸ hrank₀
  · exfalso
    let p := LinearRecurrence.minCharPoly c
    let a₀ : Fin (r₀ + 1) → ℂ := fun j ↦ p.coeff (j : ℕ)
    have hpoly : recurrenceCharPoly a₀ = p := by
      ext k
      by_cases hk : k ≤ r₀
      · simp [a₀, coeff_recurrenceCharPoly_of_le a₀ hk]
      · rw [coeff_recurrenceCharPoly_of_gt a₀ (not_le.mp hk),
          coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
    have hmon : p.Monic := LinearRecurrence.monic_minCharPoly hcfin
    have ha₀_last : a₀ (Fin.last r₀) ≠ 0 := by
      have hlead : p.coeff r₀ ≠ 0 := by
        rw [← Polynomial.leadingCoeff, hmon.leadingCoeff]
        exact one_ne_zero
      simpa [a₀, Fin.last] using hlead
    have ha₀_mem : recurrenceCharPoly a₀ ∈ recurrenceIdeal c := by
      rw [hpoly, recurrenceIdeal_eq_annihilatorIdeal,
        ← LinearRecurrence.minCharPoly_dvd_iff_mem_annihilatorIdeal]
    have ha₀_rec : SatisfiesRecurrence r₀ a₀ c :=
      satisfiesRecurrence_iff.mpr
        ⟨⟨Fin.last r₀, ha₀_last⟩, recurrenceCharPoly_mem_recurrenceIdeal_iff.mp ha₀_mem⟩
    have ha₀_simp : SatisfiesSimpleRecurrence r₀ a₀ c :=
      satisfiesSimpleRecurrence_iff.mpr
        ⟨ha₀_rec, hpoly ▸ minCharPoly_separable_of_satisfiesSimpleRecurrence ha⟩
    exact hmin r₀ hr₀ hlt ⟨a₀, ha₀_simp⟩

/-- For a nonzero sequence `c`, any simple recurrence `a` of minimal simple order `r` has nonzero
leading coefficient `a (Fin.last r) ≠ 0`. -/
theorem last_coeff_ne_zero_of_minimal_simpleRecurrence {c : ℕ → ℂ} {r : ℕ}
    {a : Fin (r + 1) → ℂ} (hc : c ≠ 0) (ha : SatisfiesSimpleRecurrence r a c)
    (hmin : ∀ r' : ℕ, 0 < r' → r' < r →
      ¬ ∃ a' : Fin (r' + 1) → ℂ, SatisfiesSimpleRecurrence r' a' c) :
    a (Fin.last r) ≠ 0 :=
  last_coeff_ne_zero_of_hasRecurrenceRank hc
    (hasRecurrenceRank_of_minimal_simpleRecurrence hc ha hmin)
    (satisfiesSimpleRecurrence_iff.mp ha).1

/-- Repaired simple-recurrence helper stated directly under minimality of `r` among positive
simple-recurrence orders. -/
theorem simple_help_of_minimal_simpleRecurrence {c : ℕ → ℂ} {r : ℕ} {a : Fin (r + 1) → ℂ}
    (hc : c ≠ 0) (ha : SatisfiesSimpleRecurrence r a c)
    (hmin : ∀ r' : ℕ, 0 < r' → r' < r →
      ¬ ∃ a' : Fin (r' + 1) → ℂ, SatisfiesSimpleRecurrence r' a' c)
    (ha0 : (recurrenceCharPoly a).coeff 0 ≠ 0) :
    a (Fin.last r) ≠ 0 ∧
      (∀ z : ℂ, (recurrenceCharPoly a).IsRoot z → z ≠ 0) ∧
        (reciprocalCharPoly a).natDegree = r ∧ (reciprocalCharPoly a).Separable ∧
          (reciprocalCharPoly a).coeff 0 ≠ 0 ∧
            ∀ z : ℂ, (reciprocalCharPoly a).IsRoot z → z ≠ 0 :=
  simple_help_roots_and_reciprocal hc
    (hasRecurrenceRank_of_minimal_simpleRecurrence hc ha hmin) ha ha0

end SimpleHelpAndReciprocal

/-! ### 4. Repaired uniqueness of minimal recurrences -/

section UniqueRecurrence

/-- Any two order-`r` recurrences satisfied by a nonzero sequence `c` of recurrence rank `r` agree
up to multiplication by a nonzero scalar. -/
theorem unique_minimal_recurrence {K : Type*} [Field K] {c : ℕ → K} {r : ℕ}
    {a b : Fin (r + 1) → K} (hc : c ≠ 0) (hrank : HasRecurrenceRank c r)
    (ha : SatisfiesRecurrence r a c) (hb : SatisfiesRecurrence r b c) :
    ∃ lam : K, lam ≠ 0 ∧ a = lam • b := by
  have hcfin : LinearRecurrence.IsCFinite c := isCFinite_of_satisfiesRecurrence ha
  have hdeg_min : (LinearRecurrence.minCharPoly c).natDegree = r :=
    (hrank.unique (rrank_eq_natDegree_minCharPoly hc hcfin).2).symm
  have hmin_ne : LinearRecurrence.minCharPoly c ≠ 0 :=
    (LinearRecurrence.minCharPoly_ne_zero_iff c).mpr hcfin
  have extract_C {d : Fin (r + 1) → K} (hd : SatisfiesRecurrence r d c) :
      ∃ cd : K, cd ≠ 0 ∧ recurrenceCharPoly d = LinearRecurrence.minCharPoly c * C cd := by
    obtain ⟨u, hu⟩ := minCharPoly_dvd_recurrenceCharPoly_of_satisfiesRecurrence hd
    have hd_ne : recurrenceCharPoly d ≠ 0 :=
      recurrenceCharPoly_ne_zero_iff.mpr (satisfiesRecurrence_iff.mp hd).1
    have hu_ne : u ≠ 0 := fun h0 ↦ hd_ne (by rw [hu, h0, mul_zero])
    have hu_deg : u.natDegree = 0 := by
      have hmul := natDegree_mul hmin_ne hu_ne
      rw [← hu, natDegree_recurrenceCharPoly_eq_of_hasRecurrenceRank hc hrank hd,
        hdeg_min] at hmul
      omega
    obtain ⟨cd, hcd⟩ := natDegree_eq_zero.mp hu_deg
    exact ⟨cd, fun h0 ↦ hu_ne (by rw [← hcd, h0, map_zero]), by rw [hu, hcd]⟩
  obtain ⟨ca, hca_ne, hua⟩ := extract_C ha
  obtain ⟨cb, hcb_ne, hub⟩ := extract_C hb
  refine ⟨ca * cb⁻¹, mul_ne_zero hca_ne (inv_ne_zero hcb_ne), ?_⟩
  have hinv : C (ca * cb⁻¹) * C cb = C ca := by
    rw [← map_mul, mul_assoc, inv_mul_cancel₀ hcb_ne, mul_one]
  have hpoly : recurrenceCharPoly a = recurrenceCharPoly ((ca * cb⁻¹) • b) := by
    rw [recurrenceCharPoly_smul, hua, hub, mul_left_comm, hinv]
  ext j
  have hcoeff := congrArg (fun p : K[X] ↦ p.coeff (j : ℕ)) hpoly
  simpa [coeff_recurrenceCharPoly_of_le _ (Nat.le_of_lt_succ j.isLt)] using hcoeff

end UniqueRecurrence

/-! ### 5. Discriminant variety $\nabla_r$ and resultant closure -/

section DiscriminantVarietyResultant

private noncomputable def charPolySylvesterResultant (r : ℕ) (v : Fin (r + 1) → ℂ) : ℂ :=
  Polynomial.resultant (recurrenceCharPoly v) (Polynomial.derivative (recurrenceCharPoly v))
    r (r - 1)

private lemma continuous_charPolySylvesterResultant (r : ℕ) :
    Continuous (charPolySylvesterResultant r) := by
  unfold charPolySylvesterResultant Polynomial.resultant
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  have hcoeff (k : ℕ) :
      Continuous (fun v : Fin (r + 1) → ℂ ↦ (recurrenceCharPoly v).coeff k) := by
    by_cases hk : k ≤ r
    · simp_rw [coeff_recurrenceCharPoly_of_le _ hk]
      exact continuous_apply (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (r + 1))
    · simp_rw [coeff_recurrenceCharPoly_of_gt _ (not_le.mp hk)]
      exact continuous_const
  have hdcoeff (k : ℕ) :
      Continuous (fun v : Fin (r + 1) → ℂ ↦
        (Polynomial.derivative (recurrenceCharPoly v)).coeff k) := by
    simp_rw [coeff_derivative]
    exact (hcoeff (k + 1)).mul continuous_const
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    by_cases hmem : (i : ℕ) ∈ Set.Icc (j₁ : ℕ) (j₁ + (r - 1))
    · simp only [hmem, ↓reduceIte]; exact hdcoeff ((i : ℕ) - (j₁ : ℕ))
    · simp only [hmem, ↓reduceIte]; exact continuous_const
  | right j₁ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    by_cases hmem : (i : ℕ) ∈ Set.Icc (j₁ : ℕ) (j₁ + r)
    · simp only [hmem, ↓reduceIte]; exact hcoeff ((i : ℕ) - (j₁ : ℕ))
    · simp only [hmem, ↓reduceIte]; exact continuous_const

private lemma charPolySylvesterResultant_eq_zero_of_mem_repeatedRootLocus {r : ℕ}
    {v : Fin (r + 1) → ℂ} (hv : v ∈ repeatedRootLocus r) :
    charPolySylvesterResultant r v = 0 := by
  rw [mem_repeatedRootLocus_iff] at hv
  rcases hv with ⟨z, hz⟩
  let f : ℂ[X] := recurrenceCharPoly v
  let g : ℂ[X] := Polynomial.derivative f
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have hf0' : recurrenceCharPoly v = 0 := hf0
    rw [hf0', rootMultiplicity_zero] at hz
    omega
  obtain ⟨h, hh⟩ := (pow_dvd_pow (X - C z) hz).trans (pow_rootMultiplicity_dvd f z)
  have hh_ne : h ≠ 0 := fun h0 ↦ hf_ne (by rw [hh, h0, mul_zero])
  have hf_deg : f.natDegree ≤ r := natDegree_recurrenceCharPoly_le v
  have hf_eq_deg : f.natDegree = 2 + h.natDegree := by
    rw [hh, natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero z)) hh_ne]
    simp
  have hh_deg : h.natDegree + 2 ≤ r := by omega
  let q₁ : ℂ[X] := (X - C z) * h
  let q₂ : ℂ[X] := 2 * h + (X - C z) * Polynomial.derivative h
  have hq₁_ne : q₁ ≠ 0 := mul_ne_zero (X_sub_C_ne_zero z) hh_ne
  have hg_eq : g = (X - C z) * q₂ := by
    dsimp only [g, q₂]
    rw [hh, derivative_mul, derivative_pow, derivative_X_sub_C, mul_one]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_ofNat]
    ring
  have hq₁_mem : q₁ ∈ Polynomial.degreeLT ℂ r := by
    rw [Polynomial.mem_degreeLT]
    refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
    dsimp only [q₁]
    rw [natDegree_mul (X_sub_C_ne_zero z) hh_ne, natDegree_X_sub_C]
    omega
  have hq₂_mem : -q₂ ∈ Polynomial.degreeLT ℂ (r - 1) := by
    rw [Polynomial.mem_degreeLT, degree_neg]
    by_cases hq₂0 : q₂ = 0
    · simp only [hq₂0, degree_zero]; exact WithBot.bot_lt_coe (r - 1)
    · refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
      have h1 : (2 * h).natDegree ≤ h.natDegree := natDegree_mul_le.trans (by simp)
      have h2 : ((X - C z) * Polynomial.derivative h).natDegree ≤ h.natDegree := by
        by_cases hdh : Polynomial.derivative h = 0
        · simp [hdh]
        · have hd_lt := natDegree_derivative_lt fun hh0 ↦ hdh (derivative_of_natDegree_zero hh0)
          rw [natDegree_mul (X_sub_C_ne_zero z) hdh, natDegree_X_sub_C]
          omega
      have hdeg_q₂ : q₂.natDegree ≤ h.natDegree := (natDegree_add_le _ _).trans (max_le h1 h2)
      omega
  have hg_deg : g.natDegree ≤ r - 1 :=
    (natDegree_derivative_le f).trans (Nat.sub_le_sub_right hf_deg 1)
  have hker := congrArg (fun φ ↦ (φ ⟨⟨q₁, hq₁_mem⟩, ⟨-q₂, hq₂_mem⟩⟩).1.1)
    (Polynomial.adjSylvester_comp_sylvesterMap f g hf_deg hg_deg)
  have hsyl0 : Polynomial.sylvesterMap f g hf_deg hg_deg ⟨⟨q₁, hq₁_mem⟩, ⟨-q₂, hq₂_mem⟩⟩ = 0 := by
    ext1
    have hf_eq : f = (X - C z) * q₁ := by dsimp only [q₁]; rw [hh, sq, mul_assoc]
    simp only [Polynomial.sylvesterMap_apply_coe, ZeroMemClass.coe_zero, hf_eq, hg_eq]
    ring
  simp only [LinearMap.comp_apply, hsyl0, map_zero, LinearMap.smul_apply, LinearMap.id_apply,
    Prod.smul_fst, SetLike.val_smul, Prod.fst_zero, ZeroMemClass.coe_zero] at hker
  rw [eq_comm, smul_eq_zero] at hker
  exact hker.resolve_right hq₁_ne

/-- If `(recurrenceCharPoly b).natDegree = r` and `recurrenceCharPoly b` is separable, then
`b ∉ discriminantVariety r`. -/
theorem not_mem_discriminantVariety_of_separable {r : ℕ} {b : Fin (r + 1) → ℂ}
    (hdeg : (recurrenceCharPoly b).natDegree = r) (hsep : (recurrenceCharPoly b).Separable) :
    b ∉ discriminantVariety r := by
  intro hb
  have hsub : discriminantVariety r ⊆ charPolySylvesterResultant r ⁻¹' {0} := by
    rw [discriminantVariety_def]
    exact closure_minimal
      (fun _ hv ↦ charPolySylvesterResultant_eq_zero_of_mem_repeatedRootLocus hv)
      (isClosed_singleton.preimage (continuous_charPolySylvesterResultant r))
  have hg_deg : (Polynomial.derivative (recurrenceCharPoly b)).natDegree = r - 1 := by
    rw [Polynomial.natDegree_derivative, hdeg]
  have hres_eq : charPolySylvesterResultant r b =
      (recurrenceCharPoly b).resultant (Polynomial.derivative (recurrenceCharPoly b)) := by
    dsimp only [charPolySylvesterResultant]
    exact congrArg₂
      (fun m n ↦ (recurrenceCharPoly b).resultant (Polynomial.derivative (recurrenceCharPoly b))
        m n)
      hdeg.symm hg_deg.symm
  exact Polynomial.resultant_ne_zero _ _ hsep (hres_eq ▸ hsub hb)

/-- If `b (Fin.last r) ≠ 0` and `recurrenceCharPoly b` is separable, then
`b ∉ discriminantVariety r`. -/
theorem not_mem_discriminantVariety_of_last_ne_zero {r : ℕ} {b : Fin (r + 1) → ℂ}
    (hlast : b (Fin.last r) ≠ 0) (hsep : (recurrenceCharPoly b).Separable) :
    b ∉ discriminantVariety r :=
  not_mem_discriminantVariety_of_separable (natDegree_recurrenceCharPoly_eq_of_ne_zero hlast)
    hsep

/-- If `b ∉ discriminantVariety r` and `recurrenceCharPoly b ≠ 0`, then `recurrenceCharPoly b` is
separable. -/
theorem separable_of_ne_zero_of_not_mem_discriminantVariety {r : ℕ} {b : Fin (r + 1) → ℂ}
    (hb : b ∉ discriminantVariety r) (hpoly : recurrenceCharPoly b ≠ 0) :
    (recurrenceCharPoly b).Separable := by
  rw [separable_iff_forall_rootMultiplicity_le_one hpoly]
  intro z
  by_contra hlt
  have hge : 2 ≤ (recurrenceCharPoly b).rootMultiplicity z := by omega
  exact hb (repeatedRootLocus_subset_discriminantVariety r
    (mem_repeatedRootLocus_iff.mpr ⟨z, hge⟩))

end DiscriminantVarietyResultant

/-! ### 6. Vandermonde–Hankel congruence decompositions -/

section VandermondeHankel

variable {R : Type*} [CommSemiring R]

/-- Rectangular `finVandermonde (n := n) a` coincides with `Matrix.rectVandermonde a 1 n`. -/
theorem finVandermonde_eq_rectVandermonde {R' : Type*} [CommRing R'] {r n : ℕ} (a : Fin r → R') :
    finVandermonde (n := n) a = Matrix.rectVandermonde a 1 n := by
  ext i j
  simp [Matrix.rectVandermonde_apply]

/-- Entry formula for the finite Vandermonde congruence product `Vᵀ * D * V`. -/
theorem finVandermonde_transpose_mul_diagonal_mul_finVandermonde {r n : ℕ} (a b : Fin r → R)
    (j k : Fin n) :
    ((finVandermonde (n := n) a)ᵀ * Matrix.diagonal b * finVandermonde (n := n) a) j k =
      ∑ i : Fin r, b i * a i ^ ((j : ℕ) + (k : ℕ)) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, finVandermonde_apply, Matrix.diagonal_mul,
    finVandermonde_apply, pow_add]
  ring

/-- Every finite Vandermonde congruence product `Vᵀ * D * V` is a finite Hankel matrix. -/
theorem isFinHankel_finVandermonde_transpose_mul_diagonal_mul_finVandermonde {r n : ℕ}
    (a b : Fin r → R) :
    IsFinHankel
      ((finVandermonde (n := n) a)ᵀ * Matrix.diagonal b * finVandermonde (n := n) a) := by
  rw [isFinHankel_iff]
  intro j₁ k₁ j₂ k₂ hjk
  rw [finVandermonde_transpose_mul_diagonal_mul_finVandermonde,
    finVandermonde_transpose_mul_diagonal_mul_finVandermonde, hjk]

/-- `Vᵀ * D * V` equals `algHankel (fun k ↦ ∑ i, b i * a i ^ k) n`. -/
theorem finVandermonde_transpose_mul_diagonal_mul_finVandermonde_eq_algHankel {r n : ℕ}
    (a b : Fin r → R) :
    (finVandermonde (n := n) a)ᵀ * Matrix.diagonal b * finVandermonde (n := n) a =
      algHankel (fun k ↦ ∑ i : Fin r, b i * a i ^ k) n := by
  ext j k
  rw [finVandermonde_transpose_mul_diagonal_mul_finVandermonde, algHankel_apply]

/-- For dimension `m + 1`, `Vᵀ * D * V` equals `hankelMatrix (fun k ↦ ∑ i, b i * a i ^ k) m 0`. -/
theorem finVandermonde_transpose_mul_diagonal_mul_finVandermonde_eq_hankelMatrix {r m : ℕ}
    (a b : Fin r → R) :
    (finVandermonde (n := m + 1) a)ᵀ * Matrix.diagonal b * finVandermonde (n := m + 1) a =
      hankelMatrix (fun k ↦ ∑ i : Fin r, b i * a i ^ k) m 0 := by
  rw [finVandermonde_transpose_mul_diagonal_mul_finVandermonde_eq_algHankel,
    algHankel_succ_eq_hankelMatrix]

/-- Entry formula for the infinite Vandermonde congruence product `Vᵀ * D * V`. -/
theorem infVandermonde_transpose_mul_diagonal_mul_infVandermonde_apply {r : ℕ} (a b : Fin r → R)
    (j k : ℕ) :
    ((infVandermonde a)ᵀ * Matrix.diagonal b * infVandermonde a) j k =
      ∑ i : Fin r, b i * a i ^ (j + k) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, infVandermonde_apply, Matrix.diagonal_mul,
    infVandermonde_apply, pow_add]
  ring

/-- The infinite Vandermonde congruence product `Vᵀ * D * V` equals
`infHankelMatrix (fun k ↦ ∑ i, b i * a i ^ k)`. -/
theorem infVandermonde_transpose_mul_diagonal_mul_infVandermonde {r : ℕ} (a b : Fin r → R) :
    (infVandermonde a)ᵀ * Matrix.diagonal b * infVandermonde a =
      infHankelMatrix (fun k ↦ ∑ i : Fin r, b i * a i ^ k) := by
  ext j k
  rw [infVandermonde_transpose_mul_diagonal_mul_infVandermonde_apply, infHankelMatrix_apply]

/-- Every infinite Vandermonde congruence product `Vᵀ * D * V` is an infinite Hankel matrix. -/
theorem isInfHankel_infVandermonde_transpose_mul_diagonal_mul_infVandermonde {r : ℕ}
    (a b : Fin r → R) :
    IsInfHankel ((infVandermonde a)ᵀ * Matrix.diagonal b * infVandermonde a) := by
  rw [isInfHankel_iff]
  intro j₁ k₁ j₂ k₂ hjk
  rw [infVandermonde_transpose_mul_diagonal_mul_infVandermonde_apply,
    infVandermonde_transpose_mul_diagonal_mul_infVandermonde_apply, hjk]

end VandermondeHankel

end Papers.arxiv_2101_00302
