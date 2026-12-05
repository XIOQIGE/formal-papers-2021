module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rosen, Adnan M. Abu-Mahfouz, Ling
   Cheng, "A Note on Slepian-Wolf Bounds for Several Node Grouping Configurations",
   arXiv:2104.09925 (v1), https://arxiv.org/abs/2104.09925. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09925.CategorisedGrouping
public import Papers.arxiv_2104_09925.DisjointMarkovGrouping

/-!
# Base-2 (Bits/Symbol) Slepian–Wolf Rate Bounds for Section V

Formalization of base-2 (bits/symbol) total rate bounds, corner-point achievability, and
thresholded weak-correlation strict-gap witnesses for Section V (``) of
Rosen, Abu-Mahfouz, and Cheng (`arXiv:2104.09925v1`).

## Main declarations

- Theorem 3 (base-2 bit-rate form):
  `graphCorrTotalRateBoundBits`, `graphCorrTotalRateBoundBits_eq`,
  `shannonEntropyRVBits_le_graphCorrTotalRateBoundBits`,
  `graphCorrTotalRateBoundBits_le_totalRate`,
  `exists_isSlepianWolfAdmissible_bits_of_graphCorrTotalRateBoundBits_le`,
  `exists_thresholdCorrMatrix_strict_gap_bits`.
- Theorem 4 (``, repaired additive base-2 bit-rate form):
  `disjointTotalRateBoundBits`, `disjointTotalRateBoundBits_eq`,
  `disjointTotalRateBoundBits_le_totalRate`,
  `exists_isSlepianWolfAdmissible_bits_of_disjointTotalRateBoundBits_le`.
- Lemma 2 (``, repaired additive base-2 bit-rate form):
  `disjointMarkovTotalRateBoundBits`, `disjointMarkovTotalRateBoundBits_eq`,
  `disjointMarkovTotalRateBoundBits_le_totalRate`,
  `exists_isSlepianWolfAdmissible_bits_of_disjointMarkovTotalRateBoundBits_le`.

## Source correspondence

In `bounds_paper.tex` (`arXiv:2104.09925v1`), Section V
(``):
- Theorem 3 (base-2 bit-rate form): `graphCorrTotalRateBoundBits`,
  `shannonEntropyRVBits_le_graphCorrTotalRateBoundBits`,
  `graphCorrTotalRateBoundBits_le_totalRate`,
  `exists_isSlepianWolfAdmissible_bits_of_graphCorrTotalRateBoundBits_le`,
  `exists_thresholdCorrMatrix_strict_gap_bits`.
- Theorem 4 (``, repaired additive base-2 bit-rate form):
  `disjointTotalRateBoundBits`, `disjointTotalRateBoundBits_le_totalRate`,
  `exists_isSlepianWolfAdmissible_bits_of_disjointTotalRateBoundBits_le`.
- Lemma 2 (``, repaired additive base-2 bit-rate form):
  `disjointMarkovTotalRateBoundBits`, `disjointMarkovTotalRateBoundBits_le_totalRate`,
  `exists_isSlepianWolfAdmissible_bits_of_disjointMarkovTotalRateBoundBits_le`.

## Formalization Notes

See `Papers/arxiv_2104_09925/ErrataCounterexamples.lean` and `README.md#formalization-notes` for
counterexamples to the literal printed multiplicative expressions in Theorem 4 and Lemma 2.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Function
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2104_09925

/-! ### Theorem 3 in base-2 bits/symbol -/

/-- Correlation-graph total rate bound in bits (base-2 logarithm),
$H_{P,\mathrm{bits}}(X_0) + \sum_{i \ne 0} H_{P,\mathrm{bits}}(X_i \mid X_{S_i})$. -/
def graphCorrTotalRateBoundBits {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (C : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  shannonEntropyRVBits (X 0) P +
    ∑ i ∈ Finset.univ.erase (0 : Fin N),
      condEntropyRVBits (X i) (coordBlock X (lowerCorrNeighbors C i)) P

/-- Definitional unfolding of `graphCorrTotalRateBoundBits`. -/
lemma graphCorrTotalRateBoundBits_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (C : Matrix (Fin N) (Fin N) ℝ) :
    graphCorrTotalRateBoundBits X P C =
      shannonEntropyRVBits (X 0) P +
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVBits (X i) (coordBlock X (lowerCorrNeighbors C i)) P := by rfl

/-- Evaluation of `graphCorrTotalRateBoundBits`. -/
@[simp, grind =] theorem graphCorrTotalRateBoundBits_apply {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (C : Matrix (Fin N) (Fin N) ℝ) :
    graphCorrTotalRateBoundBits X P C =
      shannonEntropyRVBits (X 0) P +
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVBits (X i) (coordBlock X (lowerCorrNeighbors C i)) P := by rfl

/-- Scaling relation `graphCorrTotalRateBoundBits X P C =
(Real.log 2)⁻¹ * graphCorrTotalRateBound X P C`. -/
theorem graphCorrTotalRateBoundBits_eq {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (C : Matrix (Fin N) (Fin N) ℝ) :
    graphCorrTotalRateBoundBits X P C = (Real.log 2)⁻¹ * graphCorrTotalRateBound X P C := by
  simp only [graphCorrTotalRateBoundBits_apply, graphCorrTotalRateBound_apply,
    shannonEntropyRVBits_apply, condEntropyRVBits_apply, Finset.mul_sum, mul_add]

/-- The joint Shannon entropy in bits is at most `graphCorrTotalRateBoundBits X P C`. -/
theorem shannonEntropyRVBits_le_graphCorrTotalRateBoundBits {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (C : Matrix (Fin N) (Fin N) ℝ) :
    shannonEntropyRVBits (fun ω i ↦ X i ω) P ≤ graphCorrTotalRateBoundBits X P C := by
  rw [shannonEntropyRVBits_apply, graphCorrTotalRateBoundBits_eq]
  exact mul_le_mul_of_nonneg_left
    (shannonEntropyRVReal_le_graphCorrTotalRateBound X P hX C)
    (inv_nonneg.mpr (le_of_lt (Real.log_pos one_lt_two)))

/-- Under `HasGraphCondIndep X P C`, every Slepian–Wolf admissible bit-rate allocation `R`
satisfies `graphCorrTotalRateBoundBits X P C ≤ totalRate R`. -/
theorem graphCorrTotalRateBoundBits_le_totalRate {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (C : Matrix (Fin N) (Fin N) ℝ)
    (hCI : HasGraphCondIndep X P C) (R : Fin N → ℝ)
    (hR : IsSlepianWolfAdmissible X P (Real.log 2 • R)) :
    graphCorrTotalRateBoundBits X P C ≤ totalRate R := by
  have h := graphCorrTotalRateBound_le_totalRate X P hX C hCI (Real.log 2 • R) hR
  rw [totalRate_smul] at h
  rw [graphCorrTotalRateBoundBits_eq, inv_mul_le_iff₀ (Real.log_pos one_lt_two)]
  exact h

/-- Any base-2 bit total rate `R_T ≥ graphCorrTotalRateBoundBits X P C` is realized by a
Slepian–Wolf admissible bit-rate allocation. -/
theorem exists_isSlepianWolfAdmissible_bits_of_graphCorrTotalRateBoundBits_le {Ω : Type*}
    [MeasurableSpace Ω] {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (C : Matrix (Fin N) (Fin N) ℝ)
    (R_T : ℝ) (hRT : graphCorrTotalRateBoundBits X P C ≤ R_T) :
    ∃ R : Fin N → ℝ, IsSlepianWolfAdmissible X P (Real.log 2 • R) ∧ totalRate R = R_T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [graphCorrTotalRateBoundBits_eq, inv_mul_le_iff₀ hlog2] at hRT
  obtain ⟨R', hR', htot'⟩ :=
    exists_isSlepianWolfAdmissible_of_graphCorrTotalRateBound_le X P hX C (Real.log 2 * R_T) hRT
  refine ⟨(Real.log 2)⁻¹ • R', ?_, ?_⟩
  · have hsmul : Real.log 2 • ((Real.log 2)⁻¹ • R') = R' := by
      ext i; simp [smul_eq_mul, mul_inv_cancel_left₀ hlog2.ne']
    rwa [hsmul]
  · rw [totalRate_smul, htot', inv_mul_cancel_left₀ hlog2.ne']

/-- Base-2 (bits/symbol) strict-gap witness under thresholded weak correlation: there exists an
admissible bit-rate allocation achieving total rate strictly below
`graphCorrTotalRateBoundBits`. -/
theorem exists_thresholdCorrMatrix_strict_gap_bits :
    ∃ (P : Measure (Fin 4)) (X : ∀ _ : Fin 2, Fin 4 → Bool)
      (fC : Fin 2 → Fin 2 → ℝ) (τ : ℝ),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧
      0 < fC 1 0 ∧ fC 1 0 < τ ∧
      shannonEntropyRVBits (fun ω i ↦ X i ω) P <
        graphCorrTotalRateBoundBits X P (thresholdCorrMatrix fC τ) ∧
      ∃ R : Fin 2 → ℝ, IsSlepianWolfAdmissible X P (Real.log 2 • R) ∧
        totalRate R < graphCorrTotalRateBoundBits X P (thresholdCorrMatrix fC τ) := by
  obtain ⟨P, X, fC, τ, hP, hX, hfC_pos, hfC_lt, hgap, R, hR_adm, hR_tot⟩ :=
    exists_thresholdCorrMatrix_strict_gap
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinv_pos : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hlog2
  refine ⟨P, X, fC, τ, hP, hX, hfC_pos, hfC_lt, ?_, (Real.log 2)⁻¹ • R, ?_, ?_⟩
  · rw [shannonEntropyRVBits_apply, graphCorrTotalRateBoundBits_eq]
    exact mul_lt_mul_of_pos_left hgap hinv_pos
  · have hsmul : Real.log 2 • ((Real.log 2)⁻¹ • R) = R := by
      ext i; simp [smul_eq_mul, mul_inv_cancel_left₀ hlog2.ne']
    rwa [hsmul]
  · rw [totalRate_smul, graphCorrTotalRateBoundBits_eq]
    exact mul_lt_mul_of_pos_left hR_tot hinv_pos

/-! ### Repaired Theorem 4 in base-2 bits/symbol -/

/-- Repaired disjoint node grouping total rate bound in bits (base-2 logarithm),
$\sum_{i=1}^k \left(H_{P,\mathrm{bits}}(X_{i,1}) + \sum_{j=2}^{|T_i|}
H_{P,\mathrm{bits}}(X_{i,j} \mid X_{i,j-1}, \dots, X_{i,1})\right)$. -/
def disjointTotalRateBoundBits {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*}
    [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m)
    (P : Measure Ω) (T : Fin k → Finset (Fin N)) (hT : ∀ i : Fin k, (T i).Nonempty) : ℝ :=
  ∑ i : Fin k,
    (shannonEntropyRVBits (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P +
      ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
        condEntropyRVBits (groupSources X (T i) j)
          (coordBlock (groupSources X (T i)) (Finset.Iio j)) P)

/-- Definitional unfolding of `disjointTotalRateBoundBits`. -/
lemma disjointTotalRateBoundBits_def {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    disjointTotalRateBoundBits X P T hT =
      ∑ i : Fin k,
        (shannonEntropyRVBits (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P +
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVBits (groupSources X (T i) j)
              (coordBlock (groupSources X (T i)) (Finset.Iio j)) P) := by rfl

/-- Evaluation of `disjointTotalRateBoundBits`. -/
@[simp, grind =] theorem disjointTotalRateBoundBits_apply {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    disjointTotalRateBoundBits X P T hT =
      ∑ i : Fin k,
        (shannonEntropyRVBits (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P +
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVBits (groupSources X (T i) j)
              (coordBlock (groupSources X (T i)) (Finset.Iio j)) P) := by rfl

/-- Scaling relation `disjointTotalRateBoundBits X P T hT =
(Real.log 2)⁻¹ * disjointTotalRateBound X P T hT`. -/
theorem disjointTotalRateBoundBits_eq {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    disjointTotalRateBoundBits X P T hT = (Real.log 2)⁻¹ * disjointTotalRateBound X P T hT := by
  simp only [disjointTotalRateBoundBits_apply, disjointTotalRateBound_apply,
    shannonEntropyRVBits_apply, condEntropyRVBits_apply, Finset.mul_sum, mul_add]

/-- Under `IsDisjointGrouping X P T`, every Slepian–Wolf admissible bit-rate allocation `R`
satisfies `disjointTotalRateBoundBits X P T hG.nonempty ≤ totalRate R`. -/
theorem disjointTotalRateBoundBits_le_totalRate {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} [NeZero N] {α : Fin N → Type*} [∀ m, Fintype (α m)]
    [∀ m, MeasurableSpace (α m)] [∀ m, MeasurableSingletonClass (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ m, Measurable (X m)) (T : Fin k → Finset (Fin N))
    (hG : IsDisjointGrouping X P T) (R : Fin N → ℝ)
    (hR : IsSlepianWolfAdmissible X P (Real.log 2 • R)) :
    disjointTotalRateBoundBits X P T hG.nonempty ≤ totalRate R := by
  have h := disjointTotalRateBound_le_totalRate X P hX T hG (Real.log 2 • R) hR
  rw [totalRate_smul] at h
  rw [disjointTotalRateBoundBits_eq, inv_mul_le_iff₀ (Real.log_pos one_lt_two)]
  exact h

/-- Any base-2 bit total rate `R_T ≥ disjointTotalRateBoundBits X P T hT` is realized by an
admissible Slepian–Wolf bit-rate allocation. -/
theorem exists_isSlepianWolfAdmissible_bits_of_disjointTotalRateBoundBits_le {Ω : Type*}
    [MeasurableSpace Ω] {N k : ℕ} [NeZero N] {α : Fin N → Type*} [∀ m, Fintype (α m)]
    [∀ m, MeasurableSpace (α m)] [∀ m, MeasurableSingletonClass (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ m, AEMeasurable (X m) P) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) (hdisj : Pairwise (Disjoint on T))
    (hcov : Finset.univ.biUnion T = Finset.univ) (R_T : ℝ)
    (hRT : disjointTotalRateBoundBits X P T hT ≤ R_T) :
    ∃ R : Fin N → ℝ, IsSlepianWolfAdmissible X P (Real.log 2 • R) ∧ totalRate R = R_T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [disjointTotalRateBoundBits_eq, inv_mul_le_iff₀ hlog2] at hRT
  obtain ⟨R', hR', htot'⟩ :=
    exists_isSlepianWolfAdmissible_of_disjointTotalRateBound_le X P hX T hT hdisj hcov
      (Real.log 2 * R_T) hRT
  refine ⟨(Real.log 2)⁻¹ • R', ?_, ?_⟩
  · have hsmul : Real.log 2 • ((Real.log 2)⁻¹ • R') = R' := by
      ext i; simp [smul_eq_mul, mul_inv_cancel_left₀ hlog2.ne']
    rwa [hsmul]
  · rw [totalRate_smul, htot', inv_mul_cancel_left₀ hlog2.ne']

/-! ### Repaired Lemma 2 in base-2 bits/symbol -/

/-- Repaired disjoint Markov node grouping total rate bound in bits (base-2 logarithm),
$\sum_{i=1}^k \left(H_{P,\mathrm{bits}}(X_{i,1}) + \sum_{j=2}^{|T_i|}
H_{P,\mathrm{bits}}(X_{i,j} \mid X_{i,j-1})\right)$. -/
def disjointMarkovTotalRateBoundBits {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) : ℝ :=
  ∑ i : Fin k,
    (shannonEntropyRVBits (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P +
      ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
        condEntropyRVBits (groupSources X (T i) j)
          (groupSources X (T i) ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P)

/-- Definitional unfolding of `disjointMarkovTotalRateBoundBits`. -/
lemma disjointMarkovTotalRateBoundBits_def {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    disjointMarkovTotalRateBoundBits X P T hT =
      ∑ i : Fin k,
        (shannonEntropyRVBits (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P +
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVBits (groupSources X (T i) j)
              (groupSources X (T i)
                ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P) := by rfl

/-- Evaluation of `disjointMarkovTotalRateBoundBits`. -/
@[simp, grind =] theorem disjointMarkovTotalRateBoundBits_apply {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    disjointMarkovTotalRateBoundBits X P T hT =
      ∑ i : Fin k,
        (shannonEntropyRVBits (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P +
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVBits (groupSources X (T i) j)
              (groupSources X (T i)
                ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P) := by rfl

/-- Scaling relation `disjointMarkovTotalRateBoundBits X P T hT =
(Real.log 2)⁻¹ * disjointMarkovTotalRateBound X P T hT`. -/
theorem disjointMarkovTotalRateBoundBits_eq {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    disjointMarkovTotalRateBoundBits X P T hT =
      (Real.log 2)⁻¹ * disjointMarkovTotalRateBound X P T hT := by
  simp only [disjointMarkovTotalRateBoundBits_apply, disjointMarkovTotalRateBound_apply,
    shannonEntropyRVBits_apply, condEntropyRVBits_apply, Finset.mul_sum, mul_add]

/-- Under `IsDisjointMarkovGrouping X P T`, every Slepian–Wolf admissible bit-rate allocation `R`
satisfies `disjointMarkovTotalRateBoundBits X P T hGM.isDisjointGrouping.nonempty ≤ totalRate R`.
-/
theorem disjointMarkovTotalRateBoundBits_le_totalRate {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} [NeZero N] {α : Fin N → Type*} [∀ m, Fintype (α m)]
    [∀ m, MeasurableSpace (α m)] [∀ m, MeasurableSingletonClass (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ m, Measurable (X m)) (T : Fin k → Finset (Fin N))
    (hGM : IsDisjointMarkovGrouping X P T) (R : Fin N → ℝ)
    (hR : IsSlepianWolfAdmissible X P (Real.log 2 • R)) :
    disjointMarkovTotalRateBoundBits X P T hGM.isDisjointGrouping.nonempty ≤ totalRate R := by
  have h := disjointMarkovTotalRateBound_le_totalRate X P hX T hGM (Real.log 2 • R) hR
  rw [totalRate_smul] at h
  rw [disjointMarkovTotalRateBoundBits_eq, inv_mul_le_iff₀ (Real.log_pos one_lt_two)]
  exact h

/-- Any base-2 bit total rate `R_T ≥ disjointMarkovTotalRateBoundBits X P T hT` is realized by
an admissible Slepian–Wolf bit-rate allocation. -/
theorem exists_isSlepianWolfAdmissible_bits_of_disjointMarkovTotalRateBoundBits_le {Ω : Type*}
    [MeasurableSpace Ω] {N k : ℕ} [NeZero N] {α : Fin N → Type*} [∀ m, Fintype (α m)]
    [∀ m, MeasurableSpace (α m)] [∀ m, MeasurableSingletonClass (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ m, AEMeasurable (X m) P) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) (hdisj : Pairwise (Disjoint on T))
    (hcov : Finset.univ.biUnion T = Finset.univ) (R_T : ℝ)
    (hRT : disjointMarkovTotalRateBoundBits X P T hT ≤ R_T) :
    ∃ R : Fin N → ℝ, IsSlepianWolfAdmissible X P (Real.log 2 • R) ∧ totalRate R = R_T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [disjointMarkovTotalRateBoundBits_eq, inv_mul_le_iff₀ hlog2] at hRT
  obtain ⟨R', hR', htot'⟩ :=
    exists_isSlepianWolfAdmissible_of_disjointMarkovTotalRateBound_le X P hX T hT hdisj hcov
      (Real.log 2 * R_T) hRT
  refine ⟨(Real.log 2)⁻¹ • R', ?_, ?_⟩
  · have hsmul : Real.log 2 • ((Real.log 2)⁻¹ • R') = R' := by
      ext i; simp [smul_eq_mul, mul_inv_cancel_left₀ hlog2.ne']
    rwa [hsmul]
  · rw [totalRate_smul, htot', inv_mul_cancel_left₀ hlog2.ne']

end Papers.arxiv_2104_09925

end
