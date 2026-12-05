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
import Mathlib.Tactic.TFAE

/-!
# Main Moment-Rank Equivalence, Weight Recovery, and Hankel Nullity

This module assembles the nine-way moment-rank characterization theorem, the modified Vandermonde
weight-recovery corollaries for the template algorithm $\textsc{mrank}(\mathcal{C})$, the repaired
finite Hankel nullity corollary, and a concrete non-vacuity witness on a two-atom exponential
moment sequence from Section 3 of Joshua Cooper and Grant Fickes, *Recurrence Ranks and Moment
Sequences* (`arXiv:2101.00302v1`), isolated inside `Papers.arxiv_2101_00302` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2101_00302.tfae_momentRank`,
  `Papers.arxiv_2101_00302.mrank_eq_coe_tfae`: the nine-way `List.TFAE` equivalence for positive
  moment rank `HasMomentRank c r` (and `mrank c = (r : ℕ∞)`) across moment representations,
  minimal simple linear recurrences, Hankel determinants/kernels/discriminant variety, binary
  Waring decompositions, strictly proper simple-pole ordinary generating functions, infinite
  Hankel rank with non-degenerate Vandermonde decompositions, radical recurrence ideals, nonzero
  $r$-atomic Borel complex measures, and $\textsc{mrank}(\mathcal{C})$ termination.
* `Papers.arxiv_2101_00302.mrankAlg_weight_recovery`,
  `Papers.arxiv_2101_00302.mrank_ne_top_iff_exists_mrankAlgReturns`,
  `Papers.arxiv_2101_00302.mrankAlg_returns_order_and_weights_of_mrank_ne_top`: soundness,
  completeness, and unique modified-Vandermonde weight recovery
  `initVec c r 0 ᵥ* (modVandermonde β')⁻¹` when `mrank c` is finite.
* `Papers.arxiv_2101_00302.cor_hankel_nullity`,
  `Papers.arxiv_2101_00302.cor_hankel_nullity_of_simpleRecurrence`: repaired finite Hankel rank
  and nullity formulas for `r - 1 ≤ m` and whenever `(hankelMatrix c m t).det ≠ 0`.
* `Papers.arxiv_2101_00302.momentRank_nonvacuous_witness`: simultaneous verification of all nine
  characterizations, explicit weight recovery, and Hankel nullities on the two-atom sequence
  `c n = 1 + 2 * 3 ^ n` (`r = 2`, atoms `1` and `3`, weights `1` and `2 / 3`).

## Source correspondence

* `arXiv:2101.00302v1`, Section 3 (, the post-proof weight-recovery
  analysis for $\textsc{mrank}(\mathcal{C})$, and the concluding Hankel nullity corollary).

## Formalization Notes

*  implicitly assumes positive integer order `0 < r` (as witnessed by
  $H_{r-1, t}$ and the phrase "smallest positive integer") together with nonzero constant
  characteristic terms / nonzero atoms / strict properness in conditions (2), (5), (7), (8), and
  (9), excluding degenerate zero-atom or zero sequences such as `(1, 0, 0, ...)` and `c = 0`.
* In the weight-recovery prose following , the text writes
  $\mathrm{VDM}(\boldsymbol{\beta})^{-1}$ while displaying the entries $\beta_j^k$
  ($1 \le k \le r$) of the modified Vandermonde transpose
  $\mathrm{VDM}'(\boldsymbol{\beta})^{\mathsf{T}}$ matching Step 7 of
  $\textsc{mrank}(\mathcal{C})$; `mrankAlg_weight_recovery` uses `modVandermonde`.
* In Section 3's Hankel nullity corollary, $\mathrm{nul}(H_{m, t}) = \max\{0, m - r + 1\}$ holds
  for all `m ≥ r - 1` and whenever $\det(H_{m, t}) \ne 0$, whereas for `m < r - 1` a smaller
  leading submatrix of the invertible complex symmetric matrix $H_{r-1, t}$ can be singular.
-/

public section

namespace Papers.arxiv_2101_00302

open MeasureTheory Polynomial
open scoped Matrix

/-! ### 1. Main nine-way moment-rank equivalence -/

section MainTFAE

/-- Nine-way equivalence characterizing positive finite moment rank `HasMomentRank c r` (`0 < r`)
across exponential-power moment representations, minimal simple linear recurrences, finite Hankel
determinants/kernels and the discriminant variety, binary Waring decompositions, strictly proper
simple-pole ordinary generating functions, infinite Hankel rank and non-degenerate Vandermonde
decompositions, radical recurrence ideals, nonzero `r`-atomic Borel complex measures, and the
template algorithm $\textsc{mrank}(\mathcal{C})$. -/
theorem tfae_momentRank {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    List.TFAE
      [ HasMomentRank c r,
        HasMinimalSimpleRecurrenceNonzero c r,
        HasHankelKernelCond c r,
        HasWaringBinaryDecomp c r,
        IsStrictlyProperSimplePoleSeries (ogf c) r,
        (infHankelMatrix c).eRank = (r : ℕ∞) ∧
          HasNondegenerateVandermondeDecomp (infHankelMatrix c),
        HasRadicalRecurrenceIdealNonzero c r,
        ∃ μ : ComplexMeasure ℂ, IsNonzeroAtomicComplexMeasure μ r ∧ IsComplexMomentSeq μ c,
        ∃ α : Fin r → ℂ, MrankAlgReturns c r α ] := by
  tfae_have 1 ↔ 2 := hasMomentRank_iff_hasMinimalSimpleRecurrenceNonzero hr
  tfae_have 1 ↔ 3 := hasMomentRank_iff_hasHankelKernelCond hr
  tfae_have 1 ↔ 4 := hasMomentRank_iff_hasWaringBinaryDecomp hr
  tfae_have 2 ↔ 5 := hasMinimalSimpleRecurrenceNonzero_iff_isStrictlyProperSimplePoleSeries hr
  tfae_have 1 ↔ 6 := hasMomentRank_iff_eRank_and_vandermonde hr
  tfae_have 2 ↔ 7 := hasMinimalSimpleRecurrenceNonzero_iff_hasRadicalRecurrenceIdealNonzero hr
  tfae_have 1 ↔ 8 := hasMomentRank_iff_exists_nonzeroAtomicComplexMeasure hr
  tfae_have 1 ↔ 9 := hasMomentRank_iff_exists_mrankAlgReturns hr
  tfae_finish

/-- Nine-way equivalence characterizing `mrank c = (r : ℕ∞)` for positive `r : ℕ`. -/
theorem mrank_eq_coe_tfae {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    List.TFAE
      [ mrank c = (r : ℕ∞),
        HasMinimalSimpleRecurrenceNonzero c r,
        HasHankelKernelCond c r,
        HasWaringBinaryDecomp c r,
        IsStrictlyProperSimplePoleSeries (ogf c) r,
        (infHankelMatrix c).eRank = (r : ℕ∞) ∧
          HasNondegenerateVandermondeDecomp (infHankelMatrix c),
        HasRadicalRecurrenceIdealNonzero c r,
        ∃ μ : ComplexMeasure ℂ, IsNonzeroAtomicComplexMeasure μ r ∧ IsComplexMomentSeq μ c,
        ∃ α : Fin r → ℂ, MrankAlgReturns c r α ] := by
  have ht := tfae_momentRank (c := c) hr
  tfae_have 1 ↔ 2 := mrank_eq_coe_iff.trans (ht.out 1 2)
  tfae_have 1 ↔ 3 := mrank_eq_coe_iff.trans (ht.out 1 3)
  tfae_have 1 ↔ 4 := mrank_eq_coe_iff.trans (ht.out 1 4)
  tfae_have 1 ↔ 5 := mrank_eq_coe_iff.trans (ht.out 1 5)
  tfae_have 1 ↔ 6 := mrank_eq_coe_iff.trans (ht.out 1 6)
  tfae_have 1 ↔ 7 := mrank_eq_coe_iff.trans (ht.out 1 7)
  tfae_have 1 ↔ 8 := mrank_eq_coe_iff.trans (ht.out 1 8)
  tfae_have 1 ↔ 9 := mrank_eq_coe_iff.trans (ht.out 1 9)
  tfae_finish

end MainTFAE

/-! ### 2. Weight recovery for the moment-rank algorithm -/

section WeightRecovery

private lemma eq_prod_X_sub_C_of_monic_natDegree_roots {p : ℂ[X]} {r : ℕ} (hmon : p.Monic)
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
  rw [hU, eq_one_of_monic_natDegree_zero hU_mon hU_deg, mul_one]

/-- Weight-recovery corollary for $\textsc{mrank}(\mathcal{C})$: whenever `0 < r` and
`IsMomentRepresentation c r α β` holds, $\textsc{mrank}(\mathcal{C})$ returns `(r, α)` with
`modVandermonde β` invertible and `α = initVec c r 0 ᵥ* (modVandermonde β)⁻¹`; moreover, for any
distinct roots `β' : Fin r → ℂ` of `algPoly c r`, `modVandermonde β'` is invertible,
`initVec c r 0 ᵥ* (modVandermonde β')⁻¹` is returned by $\textsc{mrank}(\mathcal{C})$, and it is
the unique weight vector `α'` satisfying `IsMomentRepresentation c r α' β'`. -/
theorem mrankAlg_weight_recovery {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) {α β : Fin r → ℂ}
    (h : IsMomentRepresentation c r α β) :
    MrankAlgReturns c r α ∧
      (IsUnit (modVandermonde β) ∧ α = initVec c r 0 ᵥ* (modVandermonde β)⁻¹) ∧
      ∀ β' : Fin r → ℂ, Function.Injective β' → (∀ i, (algPoly c r).IsRoot (β' i)) →
        IsUnit (modVandermonde β') ∧
          MrankAlgReturns c r (initVec c r 0 ᵥ* (modVandermonde β')⁻¹) ∧
            ∀ α' : Fin r → ℂ,
              IsMomentRepresentation c r α' β' ↔
                α' = initVec c r 0 ᵥ* (modVandermonde β')⁻¹ := by
  have hret : MrankAlgReturns c r α := (mrankAlgReturns_spec hr).1 h
  have hrep := isMomentRepresentation_iff.mp h
  have hunitβ : IsUnit (modVandermonde β) := isUnit_modVandermonde_iff.mpr ⟨hrep.2.1, hrep.2.2.1⟩
  have hdetβ : IsUnit (modVandermonde β).det := (Matrix.isUnit_iff_isUnit_det _).mp hunitβ
  have hvecβ : α ᵥ* modVandermonde β = initVec c r 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, modVandermonde_apply, initVec_apply, zero_add]
    rw [hrep.2.2.2 (j : ℕ)]
  have hα_eq : α = initVec c r 0 ᵥ* (modVandermonde β)⁻¹ := by
    have hmul := congrArg (· ᵥ* (modVandermonde β)⁻¹) hvecβ
    rwa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdetβ, Matrix.vecMul_one] at hmul
  refine ⟨hret, ⟨hunitβ, hα_eq⟩, fun β' hβ'inj hβ'roots ↦ ?_⟩
  rcases mrankAlgReturns_iff.mp hret with ⟨hfirst, hsep, β₀, hβ₀inj, hβ₀roots, hunit₀, _⟩
  have hβ₀0 : ∀ j, β₀ j ≠ 0 := (isUnit_modVandermonde_iff.mp hunit₀).1
  have hprod₀ : algPoly c r = ∏ j : Fin r, (X - C (β₀ j)) :=
    eq_prod_X_sub_C_of_monic_natDegree_roots (monic_algPoly c r) (natDegree_algPoly c r)
      hβ₀inj hβ₀roots
  have hβ'0 : ∀ i, β' i ≠ 0 := fun i ↦ by
    have hri := hβ'roots i
    rw [IsRoot, hprod₀, eval_prod, Finset.prod_eq_zero_iff] at hri
    rcases hri with ⟨j, _, hj⟩
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    exact hj ▸ hβ₀0 j
  have hunit' : IsUnit (modVandermonde β') := isUnit_modVandermonde_iff.mpr ⟨hβ'0, hβ'inj⟩
  have hdet' : IsUnit (modVandermonde β').det := (Matrix.isUnit_iff_isUnit_det _).mp hunit'
  let α₀ : Fin r → ℂ := initVec c r 0 ᵥ* (modVandermonde β')⁻¹
  have hret' : MrankAlgReturns c r α₀ :=
    mrankAlgReturns_iff.mpr ⟨hfirst, hsep, β', hβ'inj, hβ'roots, hunit', rfl⟩
  refine ⟨hunit', hret', fun α' ↦ ⟨fun h' ↦ ?_, fun hα' ↦ ?_⟩⟩
  · have hc' := (isMomentRepresentation_iff.mp h').2.2.2
    have hvec' : α' ᵥ* modVandermonde β' = initVec c r 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, modVandermonde_apply, initVec_apply, zero_add]
      rw [hc' (j : ℕ)]
    have hmul := congrArg (· ᵥ* (modVandermonde β')⁻¹) hvec'
    rwa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet', Matrix.vecMul_one] at hmul
  · rw [hα']
    exact (mrankAlgReturns_spec hr).2 hret' hβ'inj hβ'roots rfl

/-- A sequence `c : ℕ → ℂ` has finite moment rank `mrank c ≠ ⊤` if and only if the template
algorithm $\textsc{mrank}(\mathcal{C})$ halts and returns some `(r, α)`. -/
theorem mrank_ne_top_iff_exists_mrankAlgReturns {c : ℕ → ℂ} :
    mrank c ≠ ⊤ ↔ ∃ (r : ℕ) (α : Fin r → ℂ), MrankAlgReturns c r α := by
  constructor
  · intro hne
    obtain ⟨r, hr_eq⟩ := ENat.ne_top_iff_exists.mp hne
    have hr0 : r ≠ 0 := fun h0 ↦ mrank_ne_zero c (by rw [← hr_eq, h0]; rfl)
    have hr : 0 < r := Nat.pos_of_ne_zero hr0
    have hm : HasMomentRank c r := mrank_eq_coe_iff.mp hr_eq.symm
    obtain ⟨α, hret⟩ := (hasMomentRank_iff_exists_mrankAlgReturns hr).mp hm
    exact ⟨r, α, hret⟩
  · rintro ⟨r, α, hret⟩
    have hr : 0 < r :=
      (mrankAlgPassesStep5_iff.mp (mrankAlgFirstStop_iff.mp (mrankAlgReturns_iff.mp hret).1).1).1
    have hm : HasMomentRank c r := (hasMomentRank_iff_exists_mrankAlgReturns hr).mpr ⟨α, hret⟩
    rw [mrank_eq_coe_iff.mpr hm]
    exact ENat.natCast_ne_top r

/-- When `mrank c ≠ ⊤`, `rrank c = mrank c` and $\textsc{mrank}(\mathcal{C})$ returns the
minimal recurrence order `r` together with the unique moment weights
`initVec c r 0 ᵥ* (modVandermonde β')⁻¹` associated to any enumeration `β'` of the distinct
roots of `algPoly c r`. -/
theorem mrankAlg_returns_order_and_weights_of_mrank_ne_top {c : ℕ → ℂ} (hne : mrank c ≠ ⊤) :
    rrank c = mrank c ∧
      ∃ r : ℕ, 0 < r ∧ mrank c = (r : ℕ∞) ∧ rrank c = (r : ℕ∞) ∧
        (∃ α : Fin r → ℂ, MrankAlgReturns c r α) ∧
        ∀ β' : Fin r → ℂ, Function.Injective β' → (∀ i, (algPoly c r).IsRoot (β' i)) →
          IsUnit (modVandermonde β') ∧
            ∀ α' : Fin r → ℂ,
              IsMomentRepresentation c r α' β' ↔
                α' = initVec c r 0 ᵥ* (modVandermonde β')⁻¹ := by
  obtain ⟨r, hr_eq⟩ := ENat.ne_top_iff_exists.mp hne
  have hr : 0 < r :=
    Nat.pos_of_ne_zero fun h0 ↦ mrank_ne_zero c (by rw [← hr_eq, h0]; rfl)
  have hm : HasMomentRank c r := mrank_eq_coe_iff.mp hr_eq.symm
  have hrr := rrank_eq_mrank_of_hasMomentRank hm
  rcases (hasMomentRank_iff.mp hm).2.1 with ⟨α, β, hrep⟩
  have hrec := mrankAlg_weight_recovery hr hrep
  refine ⟨hrr.2, r, hr, hr_eq.symm, rrank_eq_coe_iff.mpr hrr.1, ⟨α, hrec.1⟩, ?_⟩
  intro β' hβ'inj hβ'roots
  have hβ' := hrec.2.2 β' hβ'inj hβ'roots
  exact ⟨hβ'.1, hβ'.2.2⟩

end WeightRecovery

/-! ### 3. Repaired finite Hankel nullity corollary -/

section HankelNullity

/-- Repaired finite Hankel rank and nullity formulas for a sequence `c` of moment rank `r`:
for every `m ≥ r - 1` and `t : ℕ`, `hankelMatrix c m t` has rank `r` and nullity `m + 1 - r`
(equal to `max 0 ((m : ℤ) - (r : ℤ) + 1)` in `ℤ`), while for every `m t : ℕ` with
`(hankelMatrix c m t).det ≠ 0`, `m ≤ r - 1`, `hankelMatrix c m t` has full rank `m + 1` and
nullity `0` (also equal to `max 0 ((m : ℤ) - (r : ℤ) + 1)` in `ℤ`). -/
theorem cor_hankel_nullity {c : ℕ → ℂ} {r : ℕ} (h : HasMomentRank c r) :
    (∀ m t : ℕ, r - 1 ≤ m →
      (hankelMatrix c m t).rank = r ∧
        Module.finrank ℂ (LinearMap.ker (hankelMatrix c m t).mulVecLin) = m + 1 - r ∧
          (Module.finrank ℂ (LinearMap.ker (hankelMatrix c m t).mulVecLin) : ℤ) =
            max 0 ((m : ℤ) - (r : ℤ) + 1)) ∧
    (∀ m t : ℕ, (hankelMatrix c m t).det ≠ 0 →
      m ≤ r - 1 ∧
        (hankelMatrix c m t).rank = m + 1 ∧
          Module.finrank ℂ (LinearMap.ker (hankelMatrix c m t).mulVecLin) = 0 ∧
            (Module.finrank ℂ (LinearMap.ker (hankelMatrix c m t).mulVecLin) : ℤ) =
              max 0 ((m : ℤ) - (r : ℤ) + 1)) := by
  have hr : 0 < r := (hasMomentRank_iff.mp h).1
  refine ⟨fun m t hm ↦ ?_, fun m t hdet ↦ ?_⟩
  · have hrank := hankelMatrix_rank_eq_of_ge h hm t
    have hnull := hankelMatrix_nullity_eq_of_ge h hm t
    refine ⟨hrank, hnull, ?_⟩
    rw [hnull]
    omega
  · have hnull0 := hankelMatrix_nullity_eq_of_det_ne_zero hdet
    have hm_le : m ≤ r - 1 := by
      by_contra hgt
      have hge : r - 1 ≤ m := by omega
      have hnull := hankelMatrix_nullity_eq_of_ge h hge t
      rw [hnull0] at hnull
      omega
    have hrank : (hankelMatrix c m t).rank = m + 1 := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    refine ⟨hm_le, hrank, hnull0, ?_⟩
    rw [hnull0]
    omega

/-- Repaired finite Hankel rank and nullity corollary stated directly under the minimal simple
linear recurrence hypothesis `HasMinimalSimpleRecurrenceNonzero c r`. -/
theorem cor_hankel_nullity_of_simpleRecurrence {c : ℕ → ℂ} {r : ℕ}
    (h : HasMinimalSimpleRecurrenceNonzero c r) :
    (∀ m t : ℕ, r - 1 ≤ m →
      (hankelMatrix c m t).rank = r ∧
        Module.finrank ℂ (LinearMap.ker (hankelMatrix c m t).mulVecLin) = m + 1 - r ∧
          (Module.finrank ℂ (LinearMap.ker (hankelMatrix c m t).mulVecLin) : ℤ) =
            max 0 ((m : ℤ) - (r : ℤ) + 1)) ∧
    (∀ m t : ℕ, (hankelMatrix c m t).det ≠ 0 →
      m ≤ r - 1 ∧
        (hankelMatrix c m t).rank = m + 1 ∧
          Module.finrank ℂ (LinearMap.ker (hankelMatrix c m t).mulVecLin) = 0 ∧
            (Module.finrank ℂ (LinearMap.ker (hankelMatrix c m t).mulVecLin) : ℤ) =
              max 0 ((m : ℤ) - (r : ℤ) + 1)) := by
  have hr : 0 < r := (hasRecurrenceRank_iff.mp (hasMinimalSimpleRecurrenceNonzero_iff.mp h).2.1).1
  exact cor_hankel_nullity ((hasMomentRank_iff_hasMinimalSimpleRecurrenceNonzero hr).mpr h)

end HankelNullity

/-! ### 4. Concrete intended-domain non-vacuity witness -/

section NonVacuity

private lemma isMomentRepresentation_twoAtomWitness :
    IsMomentRepresentation (fun n : ℕ ↦ 1 + 2 * (3 : ℂ) ^ n) 2 ![1, 2 / 3] ![1, 3] := by
  rw [isMomentRepresentation_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
    Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, ?_, fun n ↦ ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun h ↦ ?_⟩,
      Fin.forall_fin_two.mpr ⟨fun h ↦ ?_, fun _ ↦ rfl⟩⟩
    · norm_num at h
    · norm_num at h
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow,
      mul_one, pow_succ]
    ring

/-- Concrete non-vacuity witness on the two-atom moment sequence `c n = 1 + 2 * 3 ^ n`
(`r = 2`, distinct nonzero atoms `1` and `3`, nonzero moment weights `1` and `2 / 3`),
simultaneously verifying `HasMomentRank c 2`, `mrank c = 2`, all nine equivalent conditions of
`tfae_momentRank`, explicit algorithm return `MrankAlgReturns c 2 ![1, 2 / 3]` with weight
recovery `initVec c 2 0 ᵥ* (modVandermonde ![1, 3])⁻¹ = ![1, 2 / 3]`, and Hankel nullities
`finrank ker H_{3, 0} = 2` and `finrank ker H_{1, 0} = 0`. -/
theorem momentRank_nonvacuous_witness :
    let c : ℕ → ℂ := fun n ↦ 1 + 2 * (3 : ℂ) ^ n
    HasMomentRank c 2 ∧
      mrank c = 2 ∧
      HasMinimalSimpleRecurrenceNonzero c 2 ∧
      HasHankelKernelCond c 2 ∧
      HasWaringBinaryDecomp c 2 ∧
      HasMinimalWaringBinaryDecomp c 2 ∧
      IsStrictlyProperSimplePoleSeries (ogf c) 2 ∧
      (infHankelMatrix c).eRank = (2 : ℕ∞) ∧
      HasNondegenerateVandermondeDecomp (infHankelMatrix c) ∧
      HasRadicalRecurrenceIdealNonzero c 2 ∧
      (∃ μ : ComplexMeasure ℂ, IsNonzeroAtomicComplexMeasure μ 2 ∧ IsComplexMomentSeq μ c) ∧
      MrankAlgReturns c 2 ![1, 2 / 3] ∧
      (∃ α : Fin 2 → ℂ, MrankAlgReturns c 2 α) ∧
      initVec c 2 0 ᵥ* (modVandermonde (![1, 3] : Fin 2 → ℂ))⁻¹ = ![1, 2 / 3] ∧
      Module.finrank ℂ (LinearMap.ker (hankelMatrix c 3 0).mulVecLin) = 2 ∧
      Module.finrank ℂ (LinearMap.ker (hankelMatrix c 1 0).mulVecLin) = 0 := by
  intro c
  have hr : 0 < (2 : ℕ) := by decide
  have hrep : IsMomentRepresentation c 2 ![1, 2 / 3] ![1, 3] :=
    isMomentRepresentation_twoAtomWitness
  have hm : HasMomentRank c 2 := hasMomentRank_of_isMomentRepresentation hr hrep
  have hmrank : mrank c = 2 := mrank_eq_of_isMomentRepresentation hr hrep
  have ht := tfae_momentRank (c := c) hr
  have h2 : HasMinimalSimpleRecurrenceNonzero c 2 := (ht.out 1 2).mp hm
  have h3 : HasHankelKernelCond c 2 := (ht.out 1 3).mp hm
  have h4 : HasWaringBinaryDecomp c 2 := (ht.out 1 4).mp hm
  have h4min : HasMinimalWaringBinaryDecomp c 2 :=
    hasMomentRank_iff_hasMinimalWaringBinaryDecomp.mp hm
  have h5 : IsStrictlyProperSimplePoleSeries (ogf c) 2 := (ht.out 1 5).mp hm
  have h6 := (ht.out 1 6).mp hm
  have h7 : HasRadicalRecurrenceIdealNonzero c 2 := (ht.out 1 7).mp hm
  have h8 := (ht.out 1 8).mp hm
  have h9 := (ht.out 1 9).mp hm
  have hrec := mrankAlg_weight_recovery hr hrep
  have hcor := cor_hankel_nullity hm
  have hnull3 : Module.finrank ℂ (LinearMap.ker (hankelMatrix c 3 0).mulVecLin) = 2 :=
    (hcor.1 3 0 (by decide)).2.1
  have hnull1 : Module.finrank ℂ (LinearMap.ker (hankelMatrix c 1 0).mulVecLin) = 0 :=
    (hcor.1 1 0 (by decide)).2.1
  exact ⟨hm, hmrank, h2, h3, h4, h4min, h5, h6.1, h6.2, h7, h8, hrec.1, h9, hrec.2.1.2.symm,
    hnull3, hnull1⟩

end NonVacuity

end Papers.arxiv_2101_00302
