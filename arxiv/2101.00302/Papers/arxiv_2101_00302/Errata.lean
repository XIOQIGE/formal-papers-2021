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

public import Papers.arxiv_2101_00302.HankelDefs
public import Papers.arxiv_2101_00302.MeasureSeriesDefs
public import Papers.arxiv_2101_00302.RecurrenceDefs

/-!
# Counterexamples to Unrepaired Statements in Cooper–Fickes

This module compiles formal counterexamples on genuine `ℕ → ℂ` sequences and `ComplexMeasure ℂ`
measures for every statement discrepancy in Joshua Cooper and Grant Fickes, *Recurrence Ranks and
Moment Sequences* (`arXiv:2101.00302v1`), proved under standard Lean axioms inside
`Papers.arxiv_2101_00302`.

## Main declarations

* `Papers.arxiv_2101_00302.errata_simpleHelp_zero_seq`, `errata_simpleHelp_zero_root_delta0`,
  `errata_simpleHelp_zero_root_with_leading`, `errata_uniqueRecurrence_zero_seq`:
  counterexamples to the unguarded leading-coefficient, nonzero-root, reciprocal-degree, and
  uniqueness claims.
* `Papers.arxiv_2101_00302.errata_tfaeGDC_part2_zero_seq_counterexample`,
  `errata_tfaeGDC_part2_part7_step6_counterexample`,
  `errata_tfaeGDC_part5_improper_counterexample`, `errata_tfaeGDC_part8_zero_atom_counterexample`,
  `errata_mrankAlg_weight_recovery_ordinary_vdm`,
  `errata_hankelNullity_counterexample`, `errata_hankelNullity_small_m_counterexample`:
  counterexamples to the unguarded moment-rank characterizations, ordinary-Vandermonde weight
  formula, and Hankel nullity formula.
* `Papers.arxiv_2101_00302.errata_tfaeDC_part3_literal_coeffs_counterexample`,
  `errata_tfaeDC_part4_and_part5_zero_beta_counterexample`,
  `errata_tfaeDC_part7_literal_counterexample`, `errata_tfaeDC_part8_zero_atom_counterexample`,
  `errata_unitaryRank_final_cor_nonreal_atoms`, `errata_unitaryRank_final_cor_negative_mass`:
  counterexamples to the unguarded unitary-rank characterizations and the real-sequence Hankel
  Gramian corollary.

## Source correspondence

* `arXiv:2101.00302v1`: Section 2 (, ),
  Section 3 ( parts (2), (5), (7), (8), (9), weight recovery, and Hankel
  nullity), and Section 4 ( parts (3), (4), (5), (7), (8) and the final
  corollary).

## Formalization Notes

* : part (1) fails for `c = 0` (`a (Fin.last 1) = 0`); parts (2)–(3) fail
  for `δ₀` and `2 · δ₀ + 2^n` since `0` can be a root of `recurrenceCharPoly a` even when `c ≠ 0`
  and `a (Fin.last r) ≠ 0`, dropping `natDegree (reciprocalCharPoly a)` below `r`.
* : fails for `c = 0` (`a = ![1, 0]`, `b = ![0, 1]`, refuting both
  `a = λ • b` and `a₁ = λ b₁` for `λ ≠ 0`).
* : part (2) fails for `c = 0` (`a = ![1, 1]`) and parts (2), (7), and
  Step 6 of `mrank` hold for `δ₀` while `mrank δ₀ = ⊤`; part (5) holds for `(2 - 2X)/(1 - 2X)`
  while `mrank = ⊤`; part (8) holds for `δ₀` while `mrank = ⊤`; ordinary `VDM(β)` differs from
  `VDM'(β)` in weight recovery; and Hankel nullity fails both on `H_{0, 1}(δ₀)` and on
  `H_{0, 0}(1^{n+1} + (-1)^{n+1})` (`m = 0 < r - 1 = 1`, `nul = 1 ≠ 0`).
* : part (3) conflates recurrence coefficients with Binet multiplicity
  weights; parts (4)–(5) fail when `0 ∈ β`; part (7) conflates the linear-form coefficient `αⱼ`
  with the moment weight `λⱼ αⱼ^(2r'+1) / βⱼ`; part (8) allows `0` as an atom (`δ₀ + δ₂`); and
  the final corollary fails for conjugate nonreal atoms `δ_{2i} + δ_{-2i}` (`c₂ = -8 < 0`) and
  negative integer masses `-δ₁` (`c₂ = -1 < 0`).
-/

public section

namespace Papers.arxiv_2101_00302

open MeasureTheory Polynomial
open scoped ComplexOrder Matrix PowerSeries

private noncomputable def deltaZeroSeq : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0

private lemma deltaZeroSeq_zero : deltaZeroSeq 0 = 1 := rfl

private lemma deltaZeroSeq_of_ne_zero {n : ℕ} (hn : n ≠ 0) : deltaZeroSeq n = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hn

private lemma eq_zero_of_vandermonde_transpose_mulVec {r : ℕ} {β v : Fin r → ℂ}
    (hβ : Function.Injective β) (hv : ∀ k : Fin r, ∑ i : Fin r, β i ^ (k : ℕ) * v i = 0) :
    v = 0 := by
  have hmul : (Matrix.vandermonde β)ᵀ *ᵥ v = 0 := by
    ext k; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]; exact hv k
  have hdet : IsUnit ((Matrix.vandermonde β)ᵀ).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hβ
  have hinv := congrArg (((Matrix.vandermonde β)ᵀ)⁻¹ *ᵥ ·) hmul
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv

private lemma deltaZero_hasRecurrenceRank : HasRecurrenceRank deltaZeroSeq 1 :=
  hasRecurrenceRank_iff.mpr ⟨Nat.one_pos, ⟨![0, 1], satisfiesRecurrence_iff.mpr
    ⟨⟨1, by simp⟩, fun t ↦ by simp [Fin.sum_univ_two, deltaZeroSeq_of_ne_zero]⟩⟩,
    fun r' hr' hlt ↦ by omega⟩

private lemma deltaZero_satisfiesSimple :
    SatisfiesSimpleRecurrence 1 (![0, 1] : Fin 2 → ℂ) deltaZeroSeq := by
  rw [satisfiesSimpleRecurrence_iff, satisfiesRecurrence_iff]
  refine ⟨⟨⟨1, by simp⟩, fun t ↦ by simp [Fin.sum_univ_two, deltaZeroSeq_of_ne_zero]⟩, ?_⟩
  rw [show recurrenceCharPoly (![0, 1] : Fin 2 → ℂ) = X by
    rw [recurrenceCharPoly_def, Fin.sum_univ_two]; simp]
  exact Polynomial.separable_X

private lemma deltaZero_mrank_eq_top : mrank deltaZeroSeq = ⊤ := by
  rw [mrank_eq_top_iff]
  rintro r hr ⟨α, β, hrep⟩
  rcases isMomentRepresentation_iff.mp hrep with ⟨hα, hβ0, hβinj, hc⟩
  have hv : ∀ k : Fin r, ∑ i : Fin r, β i ^ (k : ℕ) * (α i * β i ^ 2) = 0 := fun k ↦ by
    have hck := hc ((k : ℕ) + 1)
    rw [deltaZeroSeq_of_ne_zero (Nat.succ_ne_zero _)] at hck
    rw [Finset.sum_congr rfl fun i _ ↦ (by ring :
      β i ^ (k : ℕ) * (α i * β i ^ 2) = α i * β i ^ ((k : ℕ) + 1 + 1)), ← hck]
  have hi0 := congrFun (eq_zero_of_vandermonde_transpose_mulVec hβinj hv) ⟨0, hr⟩
  simp only [Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at hi0
  exact hi0.elim (hα ⟨0, hr⟩) (hβ0 ⟨0, hr⟩)

private lemma twoPow_hasUnitaryRank : HasUnitaryRank (fun n : ℕ ↦ (2 : ℂ) ^ n) 1 :=
  hasUnitaryRank_iff.mpr ⟨Nat.one_pos, ⟨![2], isUnitaryRepresentation_iff.mpr
    ⟨fun _ ↦ by norm_num, fun n _ ↦ by simp⟩⟩, fun r' hr' hlt ↦ by omega⟩

private lemma dirac_pair_apply {x y : ℂ} (hne : x ≠ y) :
    let μ : ComplexMeasure ℂ := VectorMeasure.dirac x 1 + VectorMeasure.dirac y 1
    μ {x} = 1 ∧ μ {y} = 1 ∧
      ∀ B : Set ℂ, MeasurableSet B → B ⊆ (({x, y} : Finset ℂ) : Set ℂ)ᶜ → μ B = 0 := by
  dsimp only
  refine ⟨?_, ?_, fun B _ hB ↦ ?_⟩
  · rw [add_apply,
      VectorMeasure.dirac_apply_of_mem (measurableSet_singleton x) (Set.mem_singleton x),
      VectorMeasure.dirac_apply_of_notMem (fun h ↦ hne (Set.mem_singleton_iff.mp h).symm),
      add_zero]
  · rw [add_apply, VectorMeasure.dirac_apply_of_notMem (fun h ↦ hne (Set.mem_singleton_iff.mp h)),
      VectorMeasure.dirac_apply_of_mem (measurableSet_singleton y) (Set.mem_singleton y),
      zero_add]
  · rw [add_apply, VectorMeasure.dirac_apply_of_notMem (fun hx ↦ hB hx (by simp)),
      VectorMeasure.dirac_apply_of_notMem (fun hy ↦ hB hy (by simp)), add_zero]

/-! ### 1. Counterexamples for Section 2 (`Lem:SimpleHelp`, `Lem:UniqueRecurrence`) -/

/-- Counterexample showing minimal simple-recurrence order does not imply a nonzero leading
coefficient when the sequence is identically zero. -/
theorem errata_simpleHelp_zero_seq :
    let c : ℕ → ℂ := 0
    let a : Fin 2 → ℂ := ![1, 0]
    HasRecurrenceRank c 1 ∧ SatisfiesSimpleRecurrence 1 a c ∧ a (Fin.last 1) = 0 := by
  dsimp only
  have hrec : SatisfiesRecurrence 1 (![1, 0] : Fin 2 → ℂ) (0 : ℕ → ℂ) :=
    satisfiesRecurrence_iff.mpr ⟨⟨0, by simp⟩, fun _ ↦ by simp⟩
  have hr : HasRecurrenceRank (0 : ℕ → ℂ) 1 :=
    hasRecurrenceRank_iff.mpr ⟨Nat.one_pos, ⟨![1, 0], hrec⟩, fun _ _ hlt ↦ by omega⟩
  have hsimp : SatisfiesSimpleRecurrence 1 (![1, 0] : Fin 2 → ℂ) (0 : ℕ → ℂ) := by
    rw [satisfiesSimpleRecurrence_iff]
    refine ⟨hrec, ?_⟩
    rw [show recurrenceCharPoly (![1, 0] : Fin 2 → ℂ) = 1 by
      rw [recurrenceCharPoly_def, Fin.sum_univ_two]; simp]
    exact Polynomial.separable_one
  exact ⟨hr, hsimp, by simp [Fin.last]⟩

/-- Counterexample showing a nonzero sequence of minimal simple-recurrence order `1` can still
have `0` as a root of its characteristic polynomial, causing the reciprocal polynomial to have
strictly smaller degree. -/
theorem errata_simpleHelp_zero_root_delta0 :
    let c : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
    let a : Fin 2 → ℂ := ![0, 1]
    c ≠ 0 ∧ HasRecurrenceRank c 1 ∧ SatisfiesSimpleRecurrence 1 a c ∧
      (recurrenceCharPoly a).IsRoot 0 ∧ (reciprocalCharPoly a).natDegree ≠ 1 := by
  dsimp only
  have hcne : deltaZeroSeq ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp [deltaZeroSeq_zero] at h0
  have hroot : (recurrenceCharPoly (![0, 1] : Fin 2 → ℂ)).IsRoot 0 := by
    rw [Polynomial.IsRoot, recurrenceCharPoly_def, Fin.sum_univ_two]; simp
  have hdeg : (reciprocalCharPoly (![0, 1] : Fin 2 → ℂ)).natDegree ≠ 1 := by
    rw [show reciprocalCharPoly (![0, 1] : Fin 2 → ℂ) = 1 by
      rw [reciprocalCharPoly_def, Fin.sum_univ_two]; simp, Polynomial.natDegree_one]
    exact zero_ne_one
  exact ⟨hcne, deltaZero_hasRecurrenceRank, deltaZero_satisfiesSimple, hroot, hdeg⟩

/-- Counterexample showing a nonzero sequence of minimal simple-recurrence order `2` with
nonzero leading coefficient `a (Fin.last 2) ≠ 0` can still have `0` as a root of its
characteristic polynomial. -/
theorem errata_simpleHelp_zero_root_with_leading :
    let c : ℕ → ℂ := fun n ↦ if n = 0 then 2 else (2 : ℂ) ^ n
    let a : Fin 3 → ℂ := ![0, -2, 1]
    c ≠ 0 ∧ HasRecurrenceRank c 2 ∧ SatisfiesSimpleRecurrence 2 a c ∧
      a (Fin.last 2) ≠ 0 ∧ (recurrenceCharPoly a).IsRoot 0 := by
  dsimp only
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 2 else (2 : ℂ) ^ n
  let a : Fin 3 → ℂ := ![0, -2, 1]
  have hcne : c ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [c] at h0
  have hrec : SatisfiesRecurrence 2 a c := satisfiesRecurrence_iff.mpr
    ⟨⟨2, by simp [a]⟩, fun t ↦ by rw [Fin.sum_univ_three]; simp [a, c]; ring⟩
  have hr : HasRecurrenceRank c 2 := by
    rw [hasRecurrenceRank_iff]
    refine ⟨by norm_num, ⟨a, hrec⟩, fun r' hr' hlt ↦ ?_⟩
    obtain rfl : r' = 1 := by omega
    rintro ⟨a', ha'⟩
    rcases satisfiesRecurrence_iff.mp ha' with ⟨⟨j, hj⟩, hsum⟩
    have h0 := hsum 0; have h1 := hsum 1
    rw [Fin.sum_univ_two] at h0 h1
    simp only [Fin.isValue, Fin.val_zero, zero_add, Fin.val_one, add_zero, c] at h0 h1
    norm_num at h0 h1
    have ha1 : a' 1 = 0 := by linear_combination (h1 - h0) / 2
    have ha0 : a' 0 = 0 := by linear_combination (h0 - 2 * ha1) / 2
    fin_cases j <;> contradiction
  have hsep : (recurrenceCharPoly a).Separable := by
    rw [show recurrenceCharPoly a = X * (X - C 2) by
      rw [recurrenceCharPoly_def, Fin.sum_univ_three]; simp [a]; ring]
    refine Polynomial.separable_X.mul Polynomial.separable_X_sub_C ⟨C (1 / 2), -C (1 / 2), ?_⟩
    calc C (1 / 2 : ℂ) * X + -C (1 / 2) * (X - C 2) = C (1 / 2) * C 2 := by ring
      _ = C ((1 / 2 : ℂ) * 2) := (map_mul _ _ _).symm
      _ = 1 := by rw [show (1 / 2 : ℂ) * 2 = 1 by norm_num, map_one]
  have hroot : (recurrenceCharPoly a).IsRoot 0 := by
    rw [Polynomial.IsRoot, recurrenceCharPoly_def, Fin.sum_univ_three]; simp [a]
  exact ⟨hcne, hr, satisfiesSimpleRecurrence_iff.mpr ⟨hrec, hsep⟩, by simp [Fin.last], hroot⟩

/-- Counterexample showing minimal-order linear recurrences need not be scalar multiples of one
another (neither on all coordinates nor on positive-index coordinates with `lam ≠ 0`) when the
sequence is identically zero. -/
theorem errata_uniqueRecurrence_zero_seq :
    let c : ℕ → ℂ := 0
    let a : Fin 2 → ℂ := ![1, 0]
    let b : Fin 2 → ℂ := ![0, 1]
    HasRecurrenceRank c 1 ∧ SatisfiesRecurrence 1 a c ∧ SatisfiesRecurrence 1 b c ∧
      (¬ ∃ lam : ℂ, a = lam • b) ∧
      (¬ ∃ lam : ℂ, lam ≠ 0 ∧ ∀ j : Fin 1, a j.succ = lam * b j.succ) := by
  dsimp only
  have ha : SatisfiesRecurrence 1 (![1, 0] : Fin 2 → ℂ) (0 : ℕ → ℂ) :=
    satisfiesRecurrence_iff.mpr ⟨⟨0, by simp⟩, fun _ ↦ by simp⟩
  have hb : SatisfiesRecurrence 1 (![0, 1] : Fin 2 → ℂ) (0 : ℕ → ℂ) :=
    satisfiesRecurrence_iff.mpr ⟨⟨1, by simp⟩, fun _ ↦ by simp⟩
  have hr : HasRecurrenceRank (0 : ℕ → ℂ) 1 :=
    hasRecurrenceRank_iff.mpr ⟨Nat.one_pos, ⟨![1, 0], ha⟩, fun _ _ hlt ↦ by omega⟩
  refine ⟨hr, ha, hb, fun ⟨lam, hlam⟩ ↦ ?_, fun ⟨lam, hne, hsucc⟩ ↦ ?_⟩
  · have h0 := congrFun hlam 0
    simp at h0
  · have h1 := hsucc 0
    simp at h1
    exact hne h1.symm

/-! ### 2. Counterexamples for Section 3 (`Thm:TFAEforGDC` and Hankel nullity) -/

/-- Counterexample showing the identically zero sequence satisfies the minimal simple order-`1`
recurrence `c_t + c_{t+1} = 0` with nonzero constant and leading coefficients, yet has no finite
moment representation (`mrank 0 = ⊤`). -/
theorem errata_tfaeGDC_part2_zero_seq_counterexample :
    let c : ℕ → ℂ := 0
    let a : Fin 2 → ℂ := ![1, 1]
    HasRecurrenceRank c 1 ∧ SatisfiesSimpleRecurrence 1 a c ∧
      (recurrenceCharPoly a).coeff 0 ≠ 0 ∧ a (Fin.last 1) ≠ 0 ∧
      ¬ HasMomentRank c 1 ∧ mrank c = ⊤ := by
  dsimp only
  have ha : SatisfiesRecurrence 1 (![1, 1] : Fin 2 → ℂ) (0 : ℕ → ℂ) :=
    satisfiesRecurrence_iff.mpr ⟨⟨0, by simp⟩, fun _ ↦ by simp⟩
  have hr : HasRecurrenceRank (0 : ℕ → ℂ) 1 :=
    hasRecurrenceRank_iff.mpr ⟨Nat.one_pos, ⟨![1, 1], ha⟩, fun _ _ hlt ↦ by omega⟩
  have hpoly : recurrenceCharPoly (![1, 1] : Fin 2 → ℂ) = X - C (-1) := by
    rw [recurrenceCharPoly_def, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, map_one, Fin.val_zero, pow_zero, mul_one,
      Matrix.cons_val_one, Fin.val_one, pow_one, one_mul, map_neg]
    ring
  have hsimp : SatisfiesSimpleRecurrence 1 (![1, 1] : Fin 2 → ℂ) (0 : ℕ → ℂ) :=
    satisfiesSimpleRecurrence_iff.mpr ⟨ha, hpoly ▸ Polynomial.separable_X_sub_C⟩
  have hmtop : mrank (0 : ℕ → ℂ) = ⊤ := by
    rw [mrank_eq_top_iff]
    rintro r hrpos ⟨α, β, hrep⟩
    rcases isMomentRepresentation_iff.mp hrep with ⟨hα, hβ0, hβinj, hc⟩
    have hv : ∀ k : Fin r, ∑ i : Fin r, β i ^ (k : ℕ) * (α i * β i) = 0 := fun k ↦ by
      have hck := hc (k : ℕ)
      simp only [Pi.zero_apply] at hck
      rw [Finset.sum_congr rfl fun i _ ↦ (by ring :
        β i ^ (k : ℕ) * (α i * β i) = α i * β i ^ ((k : ℕ) + 1)), ← hck]
    have hi0 := congrFun (eq_zero_of_vandermonde_transpose_mulVec hβinj hv) ⟨0, hrpos⟩
    exact mul_ne_zero (hα ⟨0, hrpos⟩) (hβ0 ⟨0, hrpos⟩) hi0
  have hnotm : ¬ HasMomentRank (0 : ℕ → ℂ) 1 := by
    rw [← mrank_eq_coe_iff, hmtop]; simp
  exact ⟨hr, hsimp, by simp [coeff_recurrenceCharPoly_of_le], by simp [Fin.last], hnotm, hmtop⟩

/-- Counterexample showing simple minimal recurrence rank, radicality of the recurrence ideal with
minimal nonzero degree `1`, and passing Step 6 of the moment-rank algorithm all hold for `δ₀`,
yet `δ₀` has no finite moment representation (`mrank = ⊤`). -/
theorem errata_tfaeGDC_part2_part7_step6_counterexample :
    let c : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
    HasRecurrenceRank c 1 ∧ SatisfiesSimpleRecurrence 1 (![0, 1]) c ∧
      (recurrenceIdeal c).IsRadical ∧
      (∃ p ∈ recurrenceIdeal c, p ≠ 0 ∧ p.natDegree = 1) ∧
      (∀ p ∈ recurrenceIdeal c, p ≠ 0 → 1 ≤ p.natDegree) ∧
      MrankAlgPassesStep6 c 1 ∧ ¬ HasMomentRank c 1 ∧ mrank c = ⊤ := by
  dsimp only
  have hideal : recurrenceIdeal deltaZeroSeq = Ideal.span {X} := by
    ext p; rw [mem_recurrenceIdeal_iff, Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
    refine ⟨fun hp ↦ ?_, fun hp0 t ↦ Finset.sum_eq_zero fun j _ ↦ ?_⟩
    · have hp0 := hp 0
      have hterm (j : ℕ) : p.coeff j * deltaZeroSeq (j + 0) = if j = 0 then p.coeff 0 else 0 := by
        rcases eq_or_ne j 0 with rfl | hj
        · simp [deltaZeroSeq_zero]
        · simp [deltaZeroSeq_of_ne_zero (by omega), hj]
      simp_rw [hterm] at hp0
      simpa only [Finset.sum_ite_eq', Finset.mem_range, Nat.succ_pos, ↓reduceIte] using hp0
    · rcases eq_or_ne (j + t) 0 with hjt | hjt
      · rw [show j = 0 by omega, hp0, zero_mul]
      · rw [deltaZeroSeq_of_ne_zero hjt, mul_zero]
  have hrad : (recurrenceIdeal deltaZeroSeq).IsRadical := by
    rw [hideal]
    exact ((Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X).isRadical
  have hex : ∃ p ∈ recurrenceIdeal deltaZeroSeq, p ≠ 0 ∧ p.natDegree = 1 :=
    ⟨X, by rw [hideal, Ideal.mem_span_singleton], Polynomial.X_ne_zero, Polynomial.natDegree_X⟩
  have hmin : ∀ p ∈ recurrenceIdeal deltaZeroSeq, p ≠ 0 → 1 ≤ p.natDegree := fun p hp hpne ↦ by
    rw [hideal, Ideal.mem_span_singleton] at hp
    simpa [Polynomial.natDegree_X] using Polynomial.natDegree_le_of_dvd hp hpne
  have halgHankel : algHankel deltaZeroSeq 1 = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [algHankel_apply, deltaZeroSeq_zero]
  have hinit : initVec deltaZeroSeq 1 1 = 0 := by
    ext j; fin_cases j; simp [initVec_apply, deltaZeroSeq_of_ne_zero]
  have hcoeffs : algCoeffs deltaZeroSeq 1 = ![0, 1] := by
    ext j; fin_cases j
    · change algCoeffs deltaZeroSeq 1 (0 : Fin 1).castSucc = (![0, 1] : Fin 2 → ℂ) 0
      rw [algCoeffs_castSucc, hinit, Matrix.mulVec_zero]; simp
    · change algCoeffs deltaZeroSeq 1 (Fin.last 1) = (![0, 1] : Fin 2 → ℂ) 1
      rw [algCoeffs_last]; rfl
  have hstep6 : MrankAlgPassesStep6 deltaZeroSeq 1 := by
    rw [mrankAlgPassesStep6_iff, mrankAlgFirstStop_iff, mrankAlgPassesStep5_iff]
    refine ⟨⟨⟨Nat.one_pos, ?_, ?_⟩, fun r' hr' hlt ↦ by omega⟩, ?_⟩
    · rw [halgHankel, Matrix.det_one]; exact one_ne_zero
    · rw [hcoeffs]; exact (satisfiesSimpleRecurrence_iff.mp deltaZero_satisfiesSimple).1
    · rw [algPoly_def, hcoeffs]
      exact (satisfiesSimpleRecurrence_iff.mp deltaZero_satisfiesSimple).2
  have hnotm : ¬ HasMomentRank deltaZeroSeq 1 := by
    rw [← mrank_eq_coe_iff, deltaZero_mrank_eq_top]; simp
  exact ⟨deltaZero_hasRecurrenceRank, deltaZero_satisfiesSimple, hrad, hex, hmin, hstep6,
    hnotm, deltaZero_mrank_eq_top⟩

/-- Counterexample showing a sequence whose ordinary generating function is a reduced rational
function `(2 - 2X)/(1 - 2X)` with `1` simple pole (but not strictly proper) can fail to have
finite moment rank (`mrank = ⊤`). -/
theorem errata_tfaeGDC_part5_improper_counterexample :
    let c : ℕ → ℂ := fun n ↦ if n = 0 then 2 else (2 : ℂ) ^ n
    let P : ℂ[X] := 2 - 2 * X
    let Q : ℂ[X] := 1 - 2 * X
    Q.coeff 0 = 1 ∧ IsCoprime P Q ∧ Q.Separable ∧ Q.natDegree = 1 ∧
      (Q : ℂ⟦X⟧) * ogf c = (P : ℂ⟦X⟧) ∧
      IsRationalSeriesWithSimplePoles (ogf c) 1 ∧ ¬ HasMomentRank c 1 ∧ mrank c = ⊤ := by
  dsimp only
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 2 else (2 : ℂ) ^ n
  let P : ℂ[X] := 2 - 2 * X
  let Q : ℂ[X] := 1 - 2 * X
  have hQ0 : Q.coeff 0 = 1 := by simp [Q]
  have hcop : IsCoprime P Q := ⟨1, -1, by simp [P, Q]; ring⟩
  have hQeq : Q = C 1 - C 2 * X := by simp only [Q, map_one, map_ofNat]
  have hPeq : P = C 2 - C 2 * X := by simp only [P, map_ofNat]
  have hsep : Q.Separable := by
    rw [Polynomial.Separable]
    refine ⟨0, -C (1 / 2 : ℂ), ?_⟩
    rw [show Polynomial.derivative Q = -C 2 by rw [hQeq]; simp, zero_mul, zero_add,
      neg_mul_neg, ← map_mul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, map_one]
  have hdeg : Q.natDegree = 1 := by
    rw [show Q = C (-2 : ℂ) * X + C 1 by rw [hQeq, map_neg]; ring, Polynomial.natDegree_add_C,
      Polynomial.natDegree_C_mul_X (-2) (by norm_num)]
  have hmul : (Q : ℂ⟦X⟧) * ogf c = (P : ℂ⟦X⟧) := by
    ext n
    have hQcoe : (Q : ℂ⟦X⟧) = 1 - PowerSeries.C (2 : ℂ) * PowerSeries.X := by
      rw [hQeq]; simp [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    have hPcoe : (P : ℂ⟦X⟧) = PowerSeries.C (2 : ℂ) - PowerSeries.C (2 : ℂ) * PowerSeries.X := by
      rw [hPeq]; simp [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    have hXmul (m : ℕ) : PowerSeries.coeff (m + 1) (PowerSeries.X * ogf c) = c m := by
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, m)]
      · simp [PowerSeries.coeff_X]
      · intro p hp hpne
        have hp1 : p.1 ≠ 1 := fun h ↦ hpne (by
          have hpm := Finset.mem_antidiagonal.mp hp; ext <;> omega)
        simp [PowerSeries.coeff_X, hp1]
      · intro hm; exact (hm (Finset.mem_antidiagonal.mpr (by omega))).elim
    rw [hQcoe, hPcoe, sub_mul, one_mul, mul_assoc, map_sub, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C, PowerSeries.coeff_C_mul]
    rcases n with _ | _ | k
    · simp [PowerSeries.coeff_mul, PowerSeries.coeff_X, c]
    · rw [coeff_ogf, hXmul 0, PowerSeries.coeff_X]; simp [c]; norm_num
    · rw [coeff_ogf, hXmul (k + 1), PowerSeries.coeff_X]; simp [c, pow_succ']
  have hrat : IsRationalSeriesWithSimplePoles (ogf c) 1 :=
    isRationalSeriesWithSimplePoles_iff.mpr ⟨P, Q, hQ0, hcop, hsep, hdeg, hmul⟩
  have hmtop : mrank c = ⊤ := by
    rw [mrank_eq_top_iff]
    rintro r hr ⟨α, β, hrep⟩
    rcases isMomentRepresentation_iff.mp hrep with ⟨hα, hβ0, hβinj, hc⟩
    have hv : ∀ k : Fin r, ∑ i : Fin r, β i ^ (k : ℕ) * (α i * β i ^ 2 * (β i - 2)) = 0 := by
      intro k; have hk1 := hc ((k : ℕ) + 1); have hk2 := hc ((k : ℕ) + 2)
      simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show ¬ (k : ℕ) + 2 = 0 by omega] at hk1 hk2
      rw [show ∑ i : Fin r, β i ^ (k : ℕ) * (α i * β i ^ 2 * (β i - 2)) =
          (∑ i : Fin r, α i * β i ^ ((k : ℕ) + 2 + 1)) -
            2 * ∑ i : Fin r, α i * β i ^ ((k : ℕ) + 1 + 1) by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring, ← hk2, ← hk1, pow_succ']; ring
    have hv0 := eq_zero_of_vandermonde_transpose_mulVec hβinj hv
    have hβ2 : ∀ i : Fin r, β i = 2 := fun i ↦ by
      have hi := congrFun hv0 i
      simp only [Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
        sub_eq_zero] at hi
      exact hi.elim (fun h ↦ h.elim (absurd · (hα i)) (absurd · (hβ0 i))) id
    have i0 : Fin r := ⟨0, hr⟩
    have hc0 := hc 0; have hc1 := hc 1
    rw [Finset.sum_eq_single i0 (fun i _ hi ↦ (hi (hβinj ((hβ2 i).trans (hβ2 i0).symm))).elim)
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)] at hc0 hc1
    rw [hβ2 i0] at hc0 hc1
    simp only [c, ↓reduceIte, one_ne_zero, zero_add, pow_one, Nat.reduceAdd] at hc0 hc1
    have h20 : (2 : ℂ) = 0 := by linear_combination 2 * hc0 - hc1
    norm_num at h20
  have hnotm : ¬ HasMomentRank c 1 := by rw [← mrank_eq_coe_iff, hmtop]; simp
  exact ⟨hQ0, hcop, hsep, hdeg, hmul, hrat, hnotm, hmtop⟩

/-- Counterexample showing a `1`-atomic complex measure supported at `0` has `δ₀` as its full
complex moment sequence, even though `mrank δ₀ = ⊤`. -/
theorem errata_tfaeGDC_part8_zero_atom_counterexample :
    let μ : ComplexMeasure ℂ := VectorMeasure.dirac 0 1
    let c : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
    IsAtomicComplexMeasure μ 1 ∧ IsComplexMomentSeq μ c ∧ ¬ HasMomentRank c 1 ∧ mrank c = ⊤ := by
  dsimp only
  have hatom : IsAtomicComplexMeasure (VectorMeasure.dirac (0 : ℂ) 1) 1 := by
    rw [isAtomicComplexMeasure_iff]
    refine ⟨{0}, Finset.card_singleton 0, fun x hx ↦ ?_, fun B _ hB ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hx,
        VectorMeasure.dirac_apply_of_mem (measurableSet_singleton 0) (Set.mem_singleton 0)]
      exact one_ne_zero
    · exact VectorMeasure.dirac_apply_of_notMem fun h0 ↦
        hB h0 (Finset.mem_coe.mpr (Finset.mem_singleton_self 0))
  have hmom : IsComplexMomentSeq (VectorMeasure.dirac (0 : ℂ) 1) deltaZeroSeq := by
    rw [isComplexMomentSeq_iff]
    intro t; rw [complexMoment_dirac]
    cases t with
    | zero => simp [deltaZeroSeq_zero]
    | succ k => simp [deltaZeroSeq_of_ne_zero (Nat.succ_ne_zero k)]
  have hnotm : ¬ HasMomentRank deltaZeroSeq 1 := by
    rw [← mrank_eq_coe_iff, deltaZero_mrank_eq_top]; simp
  exact ⟨hatom, hmom, hnotm, deltaZero_mrank_eq_top⟩

/-- Counterexample showing the Hankel nullity formula `nul H_{m, t} = max 0 (m - r + 1)` fails
for `δ₀` at `m = 0, t = 1` because `H_{0, 1}` is the `1 × 1` zero matrix with nullity `1`. -/
theorem errata_hankelNullity_counterexample :
    let c : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
    HasRecurrenceRank c 1 ∧ SatisfiesSimpleRecurrence 1 (![0, 1]) c ∧
      Module.finrank ℂ (LinearMap.ker (hankelMatrix c 0 1).mulVecLin) = 1 ∧
      (Module.finrank ℂ (LinearMap.ker (hankelMatrix c 0 1).mulVecLin) : ℤ) ≠
        max 0 ((0 : ℤ) - 1 + 1) := by
  dsimp only
  have hH0 : hankelMatrix deltaZeroSeq 0 1 = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [hankelMatrix_apply, deltaZeroSeq_of_ne_zero]
  have hfin : Module.finrank ℂ (LinearMap.ker (hankelMatrix deltaZeroSeq 0 1).mulVecLin) = 1 := by
    rw [hH0, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
  refine ⟨deltaZero_hasRecurrenceRank, deltaZero_satisfiesSimple, hfin, ?_⟩
  change (Module.finrank ℂ (LinearMap.ker (hankelMatrix deltaZeroSeq 0 1).mulVecLin) : ℤ) ≠ _
  rw [hfin]; norm_num

/-- Counterexample showing ordinary `Matrix.vandermonde β` differs from `modVandermonde β` in
weight recovery: for `c n = 2 ^ (n + 1)` (`r = 1`, `α = ![1]`, `β = ![2]`), `modVandermonde β`
recovers `α`, whereas `Matrix.vandermonde β` yields `![2] ≠ α`. -/
theorem errata_mrankAlg_weight_recovery_ordinary_vdm :
    let c : ℕ → ℂ := fun n ↦ (2 : ℂ) ^ (n + 1)
    let α : Fin 1 → ℂ := ![1]
    let β : Fin 1 → ℂ := ![2]
    IsMomentRepresentation c 1 α β ∧
      initVec c 1 0 ᵥ* (modVandermonde β)⁻¹ = α ∧
      initVec c 1 0 ᵥ* (Matrix.vandermonde β)⁻¹ ≠ α := by
  dsimp only
  let c : ℕ → ℂ := fun n ↦ (2 : ℂ) ^ (n + 1)
  let α : Fin 1 → ℂ := ![1]
  let β : Fin 1 → ℂ := ![2]
  have hrep : IsMomentRepresentation c 1 α β :=
    isMomentRepresentation_iff.mpr
      ⟨fun i ↦ by fin_cases i; exact one_ne_zero,
        fun i ↦ by fin_cases i; norm_num [β], Function.injective_of_subsingleton _,
        fun n ↦ by simp [c, α, β]⟩
  have hmod_inv : (modVandermonde β)⁻¹ = Matrix.of (fun _ _ : Fin 1 ↦ (1 / 2 : ℂ)) := by
    have hmul : modVandermonde β * Matrix.of (fun _ _ : Fin 1 ↦ (1 / 2 : ℂ)) = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, modVandermonde_apply, β]
    exact Matrix.inv_eq_right_inv hmul
  have hvdm_one : Matrix.vandermonde β = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.vandermonde_apply]
  have hmod_rec : initVec c 1 0 ᵥ* (modVandermonde β)⁻¹ = α := by
    ext i; fin_cases i
    rw [hmod_inv]
    simp [Matrix.vecMul, dotProduct, initVec_apply, c, α]
  have hvdm_ne : initVec c 1 0 ᵥ* (Matrix.vandermonde β)⁻¹ ≠ α := by
    rw [hvdm_one, inv_one, Matrix.vecMul_one]
    intro h
    have h0 := congrFun h 0
    simp [initVec_apply, c, α] at h0
  exact ⟨hrep, hmod_rec, hvdm_ne⟩

/-- Counterexample showing that even for a sequence of positive moment rank `2` (satisfying a
minimal simple order-`2` recurrence with nonzero roots), the Hankel nullity formula
`nul H_{m, t} = max 0 (m - r + 1)` fails at `m = 0 < r - 1` and `t = 0` because `H_{0, 0}` is
the `1 × 1` zero matrix with nullity `1`. -/
theorem errata_hankelNullity_small_m_counterexample :
    let c : ℕ → ℂ := fun n ↦ (1 : ℂ) ^ (n + 1) + (-1 : ℂ) ^ (n + 1)
    HasMomentRank c 2 ∧
      HasRecurrenceRank c 2 ∧
      SatisfiesSimpleRecurrence 2 (![-1, 0, 1]) c ∧
      Module.finrank ℂ (LinearMap.ker (hankelMatrix c 0 0).mulVecLin) = 1 ∧
      (Module.finrank ℂ (LinearMap.ker (hankelMatrix c 0 0).mulVecLin) : ℤ) ≠
        max 0 ((0 : ℤ) - 2 + 1) := by
  dsimp only
  let c : ℕ → ℂ := fun n ↦ (1 : ℂ) ^ (n + 1) + (-1 : ℂ) ^ (n + 1)
  let a : Fin 3 → ℂ := ![-1, 0, 1]
  have ha0 : a 0 = -1 := rfl
  have ha1 : a 1 = 0 := rfl
  have ha2 : a 2 = 1 := rfl
  have hrep : IsMomentRepresentation c 2 ![1, 1] ![1, -1] := by
    rw [isMomentRepresentation_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨one_ne_zero, one_ne_zero⟩,
      Fin.forall_fin_two.mpr ⟨one_ne_zero, by norm_num⟩, ?_, fun n ↦ ?_⟩
    · refine Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun h ↦ by norm_num at h⟩,
          Fin.forall_fin_two.mpr ⟨fun h ↦ by norm_num at h, fun _ ↦ rfl⟩⟩
    · rw [Fin.sum_univ_two]; simp [c]
  have hnot1 :
      ∀ r' : ℕ, 0 < r' → r' < 2 → ¬ ∃ a' : Fin (r' + 1) → ℂ, SatisfiesRecurrence r' a' c := by
    intro r' hr' hlt
    obtain rfl : r' = 1 := by omega
    rintro ⟨a', ha'⟩
    rcases satisfiesRecurrence_iff.mp ha' with ⟨⟨j, hj⟩, hsum⟩
    have h0 := hsum 0; have h1 := hsum 1
    rw [Fin.sum_univ_two] at h0 h1
    simp only [Fin.isValue, Fin.val_zero, zero_add, Fin.val_one, add_zero, c] at h0 h1
    norm_num at h0 h1
    fin_cases j <;> simp_all
  have hrec2 : SatisfiesRecurrence 2 a c :=
    satisfiesRecurrence_iff.mpr ⟨⟨2, by simp [a]⟩, fun t ↦ by
      rw [Fin.sum_univ_three, ha0, ha1, ha2]
      simp only [Fin.val_zero, zero_add, Fin.val_one, Fin.val_two, zero_mul, add_zero, one_mul, c,
        one_pow]
      rw [show 2 + t + 1 = (t + 1) + 2 by omega, pow_add (-1 : ℂ) (t + 1) 2,
        show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one]
      ring⟩
  have hrr2 : HasRecurrenceRank c 2 :=
    hasRecurrenceRank_iff.mpr ⟨by norm_num, ⟨a, hrec2⟩, hnot1⟩
  have hm2 : HasMomentRank c 2 := by
    rw [hasMomentRank_iff]
    refine ⟨by norm_num, ⟨![1, 1], ![1, -1], hrep⟩, fun r' hr' hlt ⟨α', β', hrep'⟩ ↦ ?_⟩
    obtain rfl : r' = 1 := by omega
    rcases isMomentRepresentation_iff.mp hrep' with ⟨hα', hβ', _, hc'⟩
    have hc0 := hc' 0
    simp only [Fin.sum_univ_one, zero_add, pow_one, c] at hc0
    norm_num at hc0
    exact hc0.elim (hα' 0) (hβ' 0)
  have hsep : (recurrenceCharPoly a).Separable := by
    have hpoly : recurrenceCharPoly a = (X - C 1) * (X - C (-1)) := by
      rw [recurrenceCharPoly_def, Fin.sum_univ_three, ha0, ha1, ha2]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two, map_neg,
        map_one, map_zero, zero_mul, add_zero, one_mul]
      ring
    rw [hpoly]
    refine Polynomial.separable_X_sub_C.mul Polynomial.separable_X_sub_C ⟨-C (1 / 2), C (1 / 2), ?_⟩
    calc -C (1 / 2 : ℂ) * (X - C 1) + C (1 / 2) * (X - C (-1))
        = C (1 / 2 : ℂ) * C 2 := by simp only [map_neg, map_one, map_ofNat]; ring
      _ = C ((1 / 2 : ℂ) * 2) := (map_mul _ _ _).symm
      _ = 1 := by rw [show (1 / 2 : ℂ) * 2 = 1 by norm_num, map_one]
  have hH0 : hankelMatrix c 0 0 = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp only [hankelMatrix_apply, add_zero, Matrix.zero_apply, c]
    norm_num
  have hfin : Module.finrank ℂ (LinearMap.ker (hankelMatrix c 0 0).mulVecLin) = 1 := by
    rw [hH0, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
  refine ⟨hm2, hrr2, satisfiesSimpleRecurrence_iff.mpr ⟨hrec2, hsep⟩, hfin, ?_⟩
  rw [hfin]; norm_num

/-! ### 3. Counterexamples for Section 4 (`Thm:TFAEforDC` and real-sequence corollary) -/

/-- Counterexample showing the literal recurrence-coefficient reading of Section 4's simple
recurrence characterization fails: `c n = (-2) ^ n` has unitary rank `1` (not `2`), yet
`shiftSeq c` satisfies the simple order-`1` recurrence `2 c_{n+1} + c_{n+2} = 0` whose non-leading
coefficient is the positive natural `2` summing to `2`. -/
theorem errata_tfaeDC_part3_literal_coeffs_counterexample :
    let c : ℕ → ℂ := fun n ↦ (-2 : ℂ) ^ n
    let a : Fin 2 → ℂ := ![2, 1]
    HasUnitaryRank c 1 ∧ ¬ HasUnitaryRank c 2 ∧
      SatisfiesSimpleRecurrence 1 a (shiftSeq c) ∧
      a 0 = ((2 : ℕ) : ℂ) ∧ (∑ _i : Fin 1, (2 : ℕ)) = 2 := by
  dsimp only
  let c : ℕ → ℂ := fun n ↦ (-2 : ℂ) ^ n
  let a : Fin 2 → ℂ := ![2, 1]
  have ha0 : a 0 = 2 := rfl
  have ha1 : a 1 = 1 := rfl
  have hur1 : HasUnitaryRank c 1 :=
    hasUnitaryRank_iff.mpr ⟨Nat.one_pos,
      ⟨![-2], isUnitaryRepresentation_iff.mpr ⟨fun _ ↦ by norm_num, fun n _ ↦ by simp [c]⟩⟩,
      fun r' hr' hlt ↦ by omega⟩
  have hnot2 : ¬ HasUnitaryRank c 2 := fun h2 ↦ by have heq := hur1.unique h2; omega
  have hrec : SatisfiesRecurrence 1 a (shiftSeq c) :=
    satisfiesRecurrence_iff.mpr ⟨⟨1, by simp [a]⟩, fun t ↦ by
      rw [Fin.sum_univ_two, ha0, ha1]
      simp only [Fin.val_zero, zero_add, shiftSeq_apply, Fin.val_one, one_mul, c]
      rw [show 1 + t + 1 = (t + 1) + 1 by omega, pow_succ]
      ring⟩
  have hpoly : recurrenceCharPoly a = X - C (-2) := by
    rw [recurrenceCharPoly_def, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, map_ofNat, Fin.val_zero, pow_zero, mul_one,
      Matrix.cons_val_one, map_one, Fin.val_one, pow_one, one_mul, map_neg, a]
    ring
  exact ⟨hur1, hnot2,
    satisfiesSimpleRecurrence_iff.mpr ⟨hrec, hpoly ▸ Polynomial.separable_X_sub_C⟩,
    rfl, by simp⟩

/-- Counterexample showing the finite and infinite Vandermonde factorizations for `c'` fail to
enforce unitary rank `2` when zero entries are permitted in `β`. -/
theorem errata_tfaeDC_part4_and_part5_zero_beta_counterexample :
    let c : ℕ → ℂ := fun n ↦ (2 : ℂ) ^ n
    let c' : ℕ → ℂ := prependConst 2 c
    let β : Fin 2 → ℂ := ![2, 0]
    HasUnitaryRank c 1 ∧ ¬ HasUnitaryRank c 2 ∧
      (∀ t : ℕ, hankelMatrix c' 1 t =
        (finVandermonde (n := 2) β)ᵀ * (Matrix.diagonal β) ^ t * finVandermonde (n := 2) β) ∧
      infHankelMatrix c' = (infVandermonde β)ᵀ * infVandermonde β ∧
      HasVandermondeTransposeGramian (infHankelMatrix c') := by
  dsimp only
  let c : ℕ → ℂ := fun n ↦ (2 : ℂ) ^ n
  let c' : ℕ → ℂ := prependConst 2 c
  let β : Fin 2 → ℂ := ![2, 0]
  have hnot2 : ¬ HasUnitaryRank c 2 := fun h2 ↦ by
    have heq := twoPow_hasUnitaryRank.unique h2; omega
  have hfin : ∀ t : ℕ, hankelMatrix c' 1 t =
      (finVandermonde (n := 2) β)ᵀ * (Matrix.diagonal β) ^ t * finVandermonde (n := 2) β := by
    intro t; ext i j
    rw [hankelMatrix_apply, Matrix.mul_apply]
    simp only [Matrix.diagonal_pow, Matrix.mul_apply, Matrix.transpose_apply,
      finVandermonde_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, β, Matrix.cons_val_zero, Matrix.cons_val_one]
    fin_cases i <;> fin_cases j <;> rcases t with _ | t <;>
      simp [c', c, prependConst_zero, prependConst_succ] <;> ring
  have hinf : infHankelMatrix c' = (infVandermonde β)ᵀ * infVandermonde β := by
    ext i j
    rw [infHankelMatrix_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, infVandermonde_apply, Fin.sum_univ_two, Fin.isValue,
      β, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases i with _ | i <;> rcases j with _ | j
    · simp [c', c, prependConst_zero]; norm_num
    · simp [c', c, prependConst_succ]
    · simp [c', c, prependConst_succ]
    · dsimp only [c']; rw [prependConst_of_ne_zero _ _ (by omega)]
      simp only [c, zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero]; ring
  exact ⟨twoPow_hasUnitaryRank, hnot2, hfin, hinf,
    hasVandermondeTransposeGramian_iff.mpr ⟨2, β, hinf⟩⟩

/-- Counterexample showing the literal Waring condition for unitary rank conflates the linear-form
coefficient `αⱼ` with the moment weight `λⱼ αⱼ^(2r')`. -/
theorem errata_tfaeDC_part7_literal_counterexample :
    let c : ℕ → ℂ := fun n ↦ (3 : ℂ) ^ n
    let α : Fin 1 → ℂ := ![2]
    let β : Fin 1 → ℂ := ![6]
    let lam : Fin 1 → ℂ := ![1 / 4]
    HasUnitaryRank c 1 ∧ ¬ HasUnitaryRank c 2 ∧
      (∀ t : ℕ, hankelBinaryForm c 1 t = waringBinaryForm α β lam t) ∧
      α 0 = ((2 : ℕ) : ℂ) ∧ (∑ _j : Fin 1, (2 : ℕ)) = 2 := by
  dsimp only
  let c : ℕ → ℂ := fun n ↦ (3 : ℂ) ^ n
  let α : Fin 1 → ℂ := ![2]
  let β : Fin 1 → ℂ := ![6]
  let lam : Fin 1 → ℂ := ![1 / 4]
  have hur1 : HasUnitaryRank c 1 := hasUnitaryRank_iff.mpr ⟨Nat.one_pos,
    ⟨![3], isUnitaryRepresentation_iff.mpr ⟨fun _ ↦ by norm_num, fun n _ ↦ by simp [c]⟩⟩,
    fun r' hr' hlt ↦ by omega⟩
  have hnot2 : ¬ HasUnitaryRank c 2 := fun h2 ↦ by have heq := hur1.unique h2; omega
  have hpoly : ∀ t : ℕ, hankelBinaryForm c 1 t = waringBinaryForm α β lam t := by
    intro t
    rw [hankelBinaryForm_def, waringBinaryForm_def, Fin.sum_univ_one]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one, Nat.choose_one_right,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, Nat.choose_self, Nat.sub_self, Fin.isValue, α, β,
      lam, Matrix.cons_val_zero, c]
    rw [show (6 : ℂ) / 2 = 3 by norm_num, show (3 : ℂ) ^ (1 + t) = 3 * 3 ^ t by
      rw [add_comm, pow_succ]; ring, show (3 : ℂ) ^ (2 + t) = 9 * 3 ^ t by
      rw [add_comm, pow_add]; norm_num; ring]
    simp only [map_mul]
    have h4 : (MvPolynomial.C (1 / 4 : ℂ) : MvPolynomial (Fin 2) ℂ) * MvPolynomial.C 4 = 1 := by
      rw [← map_mul]; norm_num
    have h6 : (MvPolynomial.C (1 / 4 : ℂ) : MvPolynomial (Fin 2) ℂ) * MvPolynomial.C 24 =
        MvPolynomial.C 6 := by rw [← map_mul]; norm_num
    have h9 : (MvPolynomial.C (1 / 4 : ℂ) : MvPolynomial (Fin 2) ℂ) * MvPolynomial.C 36 =
        MvPolynomial.C 9 := by rw [← map_mul]; norm_num
    have hsq : (MvPolynomial.C (1 / 4 : ℂ) : MvPolynomial (Fin 2) ℂ) *
        (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.C 6 * MvPolynomial.X 1) ^ 2 =
        MvPolynomial.X 0 ^ 2 + MvPolynomial.C 6 * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C 9 * MvPolynomial.X 1 ^ 2 := by
      rw [show (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.C 6 * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) ℂ) ^ 2 = MvPolynomial.C 4 * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C 24 * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C 36 * MvPolynomial.X 1 ^ 2 by simp only [map_ofNat]; ring]
      linear_combination MvPolynomial.X 0 ^ 2 * h4 + MvPolynomial.X 0 * MvPolynomial.X 1 * h6 +
        MvPolynomial.X 1 ^ 2 * h9
    have hC6 : (MvPolynomial.C 2 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.C 3 =
        MvPolynomial.C 6 := by rw [← map_mul]; norm_num
    linear_combination MvPolynomial.C ((3 : ℂ) ^ t) * hsq.symm +
      MvPolynomial.C ((3 : ℂ) ^ t) * MvPolynomial.X 0 * MvPolynomial.X 1 * hC6
  exact ⟨hur1, hnot2, hpoly, by simp, by simp⟩

/-- Counterexample showing a `2`-atomic complex measure with positive natural masses summing to
`2` can represent a sequence of unitary rank `1` when one of the atoms is `0`. -/
theorem errata_tfaeDC_part8_zero_atom_counterexample :
    let μ : ComplexMeasure ℂ := VectorMeasure.dirac 0 1 + VectorMeasure.dirac 2 1
    let c : ℕ → ℂ := fun n ↦ (2 : ℂ) ^ n
    IsPosComplexMomentSeq μ c ∧ IsAtomicComplexMeasure μ 2 ∧
      (∃ (A : Finset ℂ) (k : ℂ → ℕ), A.card = 2 ∧
        (∀ x ∈ A, 0 < k x ∧ μ {x} = (k x : ℂ)) ∧ (∑ x ∈ A, k x = 2) ∧
        ∀ B : Set ℂ, MeasurableSet B → B ⊆ (A : Set ℂ)ᶜ → μ B = 0) ∧
      HasUnitaryRank c 1 ∧ ¬ HasUnitaryRank c 2 := by
  dsimp only
  let μ : ComplexMeasure ℂ := VectorMeasure.dirac 0 1 + VectorMeasure.dirac 2 1
  let c : ℕ → ℂ := fun n ↦ (2 : ℂ) ^ n
  have hne : (0 : ℂ) ≠ 2 := by norm_num
  obtain ⟨h0, h2, hnull⟩ := dirac_pair_apply hne
  have hμsum : μ = ∑ x ∈ ({0, 2} : Finset ℂ), VectorMeasure.dirac x 1 := by
    rw [Finset.sum_pair hne]
  have hmom : IsPosComplexMomentSeq μ c := isPosComplexMomentSeq_iff.mpr fun n hn ↦ by
    rw [hμsum, complexMoment_sum_dirac, Finset.sum_pair hne]
    simp [c, zero_pow (by omega : n ≠ 0)]
  have hatom : IsAtomicComplexMeasure μ 2 := by
    rw [isAtomicComplexMeasure_iff]
    refine ⟨{0, 2}, Finset.card_pair hne, fun x hx ↦ ?_, hnull⟩
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · rw [show μ {0} = 1 from h0]; exact one_ne_zero
    · rw [Finset.mem_singleton.mp hx2, show μ {2} = 1 from h2]; exact one_ne_zero
  have hnat : ∃ (A : Finset ℂ) (k : ℂ → ℕ), A.card = 2 ∧
      (∀ x ∈ A, 0 < k x ∧ μ {x} = (k x : ℂ)) ∧ (∑ x ∈ A, k x = 2) ∧
      ∀ B : Set ℂ, MeasurableSet B → B ⊆ (A : Set ℂ)ᶜ → μ B = 0 := by
    refine ⟨{0, 2}, fun _ ↦ 1, Finset.card_pair hne, fun x hx ↦ ?_, by simp [hne], hnull⟩
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact ⟨Nat.one_pos, by rw [Nat.cast_one]; exact h0⟩
    · rw [Finset.mem_singleton.mp hx2]; exact ⟨Nat.one_pos, by rw [Nat.cast_one]; exact h2⟩
  exact ⟨hmom, hatom, hnat, twoPow_hasUnitaryRank,
    fun h2 ↦ by have heq := twoPow_hasUnitaryRank.unique h2; omega⟩

/-- Counterexample showing a real-valued positive-integer moment sequence with nonzero nonreal
conjugate atoms `2i` and `-2i` has unitary rank `2`, yet its prepended infinite Hankel matrix
fails to be positive semidefinite and admits no Hermitian Vandermonde Gramian representation. -/
theorem errata_unitaryRank_final_cor_nonreal_atoms :
    let μ : ComplexMeasure ℂ :=
      VectorMeasure.dirac (2 * Complex.I) 1 + VectorMeasure.dirac (-2 * Complex.I) 1
    let c : ℕ → ℂ := fun n ↦ (2 * Complex.I) ^ n + (-2 * Complex.I) ^ n
    (∀ n : ℕ, (c n).im = 0) ∧ IsPosComplexMomentSeq μ c ∧
      IsNonzeroNatAtomicComplexMeasure μ 2 ∧ HasUnitaryRank c 2 ∧
      ¬ IsInfPosSemidef (infHankelMatrix (prependConst 2 c)) ∧
      ¬ HasVandermondeGramian (infHankelMatrix (prependConst 2 c)) := by
  dsimp only
  let μ : ComplexMeasure ℂ :=
    VectorMeasure.dirac (2 * Complex.I) 1 + VectorMeasure.dirac (-2 * Complex.I) 1
  let c : ℕ → ℂ := fun n ↦ (2 * Complex.I) ^ n + (-2 * Complex.I) ^ n
  have hne : (2 * Complex.I : ℂ) ≠ (-2 * Complex.I) := by
    intro h; have him := congrArg Complex.im h; norm_num at him
  obtain ⟨hpos, hneg, hnull⟩ := dirac_pair_apply hne
  have him : ∀ n : ℕ, (c n).im = 0 := fun n ↦ by
    have hconj : (-2 * Complex.I : ℂ) = star (2 * Complex.I) := by apply Complex.ext <;> simp
    have hpow : (-2 * Complex.I : ℂ) ^ n = star ((2 * Complex.I) ^ n) := by rw [hconj, star_pow]
    dsimp only [c]; rw [hpow, Complex.add_im, Complex.star_def, Complex.conj_im, add_neg_cancel]
  have hμsum : μ = ∑ x ∈ ({2 * Complex.I, -2 * Complex.I} : Finset ℂ),
      VectorMeasure.dirac x 1 := by rw [Finset.sum_pair hne]
  have hmom : IsPosComplexMomentSeq μ c := isPosComplexMomentSeq_iff.mpr fun n _ ↦ by
    rw [hμsum, complexMoment_sum_dirac, Finset.sum_pair hne]; simp [c]
  have hatom : IsNonzeroNatAtomicComplexMeasure μ 2 := by
    rw [isNonzeroNatAtomicComplexMeasure_iff]
    refine ⟨{2 * Complex.I, -2 * Complex.I}, fun _ ↦ 1, fun x hx ↦ ?_,
      by rw [Finset.sum_pair hne], hnull⟩
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact ⟨by simp, Nat.one_pos, by rw [Nat.cast_one]; exact hpos⟩
    · rw [Finset.mem_singleton.mp hx2]
      exact ⟨by simp, Nat.one_pos, by rw [Nat.cast_one]; exact hneg⟩
  have hur2 : HasUnitaryRank c 2 := by
    rw [hasUnitaryRank_iff]
    refine ⟨by norm_num, ⟨![2 * Complex.I, -2 * Complex.I], ?_⟩, fun r' hr' hlt ↦ ?_⟩
    · exact isUnitaryRepresentation_iff.mpr
        ⟨fun i ↦ by fin_cases i <;> simp, fun n _ ↦ by simp [Fin.sum_univ_two, c]⟩
    · obtain rfl : r' = 1 := by omega
      rintro ⟨β', hβ'⟩
      have h1 := (isUnitaryRepresentation_iff.mp hβ').2 1 le_rfl
      simp only [Fin.sum_univ_one, pow_one, c] at h1
      rw [show (2 * Complex.I) + (-2 * Complex.I) = 0 by ring] at h1
      exact (isUnitaryRepresentation_iff.mp hβ').1 0 h1.symm
  have hc2 : c 2 = -8 := by
    simp only [c]
    calc (2 * Complex.I) ^ 2 + (-2 * Complex.I) ^ 2
        = 4 * Complex.I ^ 2 + 4 * Complex.I ^ 2 := by ring
      _ = 4 * (-1) + 4 * (-1) := by rw [Complex.I_sq]
      _ = -8 := by norm_num
  have h11 : infHankelMatrix (prependConst 2 c) 1 1 = -8 := by
    rw [infHankelMatrix_apply, prependConst_of_ne_zero _ _ (by omega), hc2]
  have hnpsd : ¬ IsInfPosSemidef (infHankelMatrix (prependConst 2 c)) := by
    intro hpsd; have hdiag := hpsd.diag_nonneg 1
    rw [h11, Complex.nonneg_iff] at hdiag; norm_num at hdiag
  have hngram : ¬ HasVandermondeGramian (infHankelMatrix (prependConst 2 c)) := by
    rw [hasVandermondeGramian_iff]
    rintro ⟨r, β, hgram⟩
    have hent := congrFun (congrFun hgram 1) 1
    rw [h11, Matrix.mul_apply] at hent
    simp only [Matrix.conjTranspose_apply, infVandermonde_apply, pow_one] at hent
    have hre := congrArg Complex.re hent
    have hrhs : (∑ j : Fin r, star (β j) * β j).re = ∑ j : Fin r, ‖β j‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hrhs] at hre
    have hnonneg : 0 ≤ ∑ j : Fin r, ‖β j‖ ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖β j‖
    norm_num at hre; linarith
  exact ⟨him, hmom, hatom, hur2, hnpsd, hngram⟩

/-- Counterexample showing signed integer masses fail the positive-semidefinite Hankel Gramian
corollary even on nonzero real atoms: `μ = -δ₁` has integer mass `-1` on the real atom `1` and
real moment sequence `c n = -1`, yet `infHankelMatrix (prependConst c₀ c)` fails to be positive
semidefinite for every prepended `c₀ : ℂ`. -/
theorem errata_unitaryRank_final_cor_negative_mass :
    let μ : ComplexMeasure ℂ := VectorMeasure.dirac 1 (-1)
    let c : ℕ → ℂ := fun _ ↦ -1
    (∀ n : ℕ, (c n).im = 0) ∧ IsComplexMomentSeq μ c ∧ IsPosComplexMomentSeq μ c ∧
      IsNonzeroAtomicComplexMeasure μ 1 ∧ μ {1} = ((-1 : ℤ) : ℂ) ∧
      ∀ c₀ : ℂ, ¬ IsInfPosSemidef (infHankelMatrix (prependConst c₀ c)) := by
  dsimp only
  let μ : ComplexMeasure ℂ := VectorMeasure.dirac 1 (-1)
  let c : ℕ → ℂ := fun _ ↦ -1
  have hmom : IsComplexMomentSeq μ c := isComplexMomentSeq_iff.mpr fun t ↦ by
    simp [μ, c]
  have hpmom : IsPosComplexMomentSeq μ c :=
    isPosComplexMomentSeq_iff.mpr fun n _ ↦ (isComplexMomentSeq_iff.mp hmom) n
  have hatom : IsNonzeroAtomicComplexMeasure μ 1 := by
    rw [isNonzeroAtomicComplexMeasure_iff]
    refine ⟨{1}, Finset.card_singleton 1, fun x hx ↦ ?_, fun B _ hB ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hx,
        VectorMeasure.dirac_apply_of_mem (measurableSet_singleton 1) (Set.mem_singleton 1)]
      exact ⟨one_ne_zero, by norm_num⟩
    · exact VectorMeasure.dirac_apply_of_notMem fun h1 ↦
        hB h1 (Finset.mem_coe.mpr (Finset.mem_singleton_self 1))
  have hmass : μ {1} = ((-1 : ℤ) : ℂ) := by simp [μ]
  refine ⟨fun _ ↦ by simp, hmom, hpmom, hatom, hmass, fun c₀ hpsd ↦ ?_⟩
  have hdiag := hpsd.diag_nonneg 1
  rw [infHankelMatrix_apply, prependConst_of_ne_zero _ _ (by omega)] at hdiag
  change 0 ≤ (-1 : ℂ) at hdiag
  simp only [Complex.nonneg_iff] at hdiag
  norm_num at hdiag

end Papers.arxiv_2101_00302
