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

public import Papers.arxiv_2104_09925.SingleGrouping

/-!
# Combined Regular and Markov Correlation Total Rate Bound

Formalization of Theorem 2 (``) in Section IV (``) of
Rosen, Abu-Mahfouz, and Cheng (`arXiv:2104.09925v1`): index blocks (`regPrefixIdx`, `markovMidIdx`,
`regSuffixIdx`, `suffixWindow`), the combined regular-and-Markov conditional independence predicate
(`IsCombinedRegularMarkov`), the combined total rate bound (`combinedRegularMarkovBound`),
corner-point achievability (`combinedRegularMarkovCornerPoint`), and base-2 bit-rate scaling (for
the connected five-node witness, see `Papers/arxiv_2104_09925/CombinedGroupingWitness.lean`).

## Main declarations

- `regPrefixIdx`, `markovMidIdx`, `regSuffixIdx`, `suffixWindow`,
  `combinedRegularMarkovBound`, `IsCombinedRegularMarkov`,
  `idealTotalRateBound_le_combinedRegularMarkovBound`,
  `combinedRegularMarkovBound_eq_idealTotalRateBound`,
  `combinedRegularMarkovBound_le_totalRate`,
  `combinedRegularMarkovCornerPoint`,
  `isSlepianWolfAdmissible_combinedRegularMarkovCornerPoint`,
  `totalRate_combinedRegularMarkovCornerPoint`,
  `exists_isSlepianWolfAdmissible_of_combinedRegularMarkovBound_le`,
  `combinedRegularMarkovBoundBits`, `combinedRegularMarkovBoundBits_le_totalRate`,
  `exists_isSlepianWolfAdmissible_bits_of_combinedRegularMarkovBoundBits_le`.

## Source correspondence

In `bounds_paper.tex` (`arXiv:2104.09925v1`), Section IV
(``):
- Theorem 2 (``): `regPrefixIdx`, `markovMidIdx`, `regSuffixIdx`,
  `suffixWindow`, `combinedRegularMarkovBound`, `IsCombinedRegularMarkov`,
  `idealTotalRateBound_le_combinedRegularMarkovBound`,
  `combinedRegularMarkovBound_eq_idealTotalRateBound`, `combinedRegularMarkovBound_le_totalRate`,
  `combinedRegularMarkovCornerPoint`, `isSlepianWolfAdmissible_combinedRegularMarkovCornerPoint`,
  `totalRate_combinedRegularMarkovCornerPoint`,
  `exists_isSlepianWolfAdmissible_of_combinedRegularMarkovBound_le`,
  `combinedRegularMarkovBoundBits`, `combinedRegularMarkovBoundBits_le_totalRate`,
  `exists_isSlepianWolfAdmissible_bits_of_combinedRegularMarkovBoundBits_le` (five-node witness in
  `CombinedGroupingWitness.lean`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2104_09925

/-! ### Combined regular and Markov correlation total rate bound (Theorem 2) -/

/-- Index subset `{i : Fin N | 0 < i.val ∧ i.val < k}` of the initial regular-correlation block. -/
def regPrefixIdx (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ 0 < i.val ∧ i.val < k

/-- Definitional unfolding of `regPrefixIdx`. -/
lemma regPrefixIdx_def (N k : ℕ) :
    regPrefixIdx N k = Finset.univ.filter fun i : Fin N ↦ 0 < i.val ∧ i.val < k := by rfl

/-- Membership characterization of `regPrefixIdx`. -/
@[simp, grind =] theorem mem_regPrefixIdx_iff (N k : ℕ) (i : Fin N) :
    i ∈ regPrefixIdx N k ↔ 0 < i.val ∧ i.val < k := by
  simp [regPrefixIdx_def]

/-- Index subset `{j : Fin N | k ≤ j.val ∧ j.val ≤ k + r}` of the Markov-chain middle block. -/
def markovMidIdx (N k r : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ k ≤ j.val ∧ j.val ≤ k + r

/-- Definitional unfolding of `markovMidIdx`. -/
lemma markovMidIdx_def (N k r : ℕ) :
    markovMidIdx N k r = Finset.univ.filter fun j : Fin N ↦ k ≤ j.val ∧ j.val ≤ k + r := by rfl

/-- Membership characterization of `markovMidIdx`. -/
@[simp, grind =] theorem mem_markovMidIdx_iff (N k r : ℕ) (j : Fin N) :
    j ∈ markovMidIdx N k r ↔ k ≤ j.val ∧ j.val ≤ k + r := by
  simp [markovMidIdx_def]

/-- Index subset `{i : Fin N | k + r < i.val}` of the trailing regular-correlation block. -/
def regSuffixIdx (N k r : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ k + r < i.val

/-- Definitional unfolding of `regSuffixIdx`. -/
lemma regSuffixIdx_def (N k r : ℕ) :
    regSuffixIdx N k r = Finset.univ.filter fun i : Fin N ↦ k + r < i.val := by rfl

/-- Membership characterization of `regSuffixIdx`. -/
@[simp, grind =] theorem mem_regSuffixIdx_iff (N k r : ℕ) (i : Fin N) :
    i ∈ regSuffixIdx N k r ↔ k + r < i.val := by
  simp [regSuffixIdx_def]

/-- Conditioning window `{m : Fin N | k + r - 1 ≤ m.val ∧ m.val < i.val}` for node `i` in the
trailing regular-correlation block. -/
def suffixWindow (N k r : ℕ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun m : Fin N ↦ k + r - 1 ≤ m.val ∧ m.val < i.val

/-- Definitional unfolding of `suffixWindow`. -/
lemma suffixWindow_def (N k r : ℕ) (i : Fin N) :
    suffixWindow N k r i =
      Finset.univ.filter fun m : Fin N ↦ k + r - 1 ≤ m.val ∧ m.val < i.val := by rfl

/-- Membership characterization of `suffixWindow`. -/
@[simp, grind =] theorem mem_suffixWindow_iff (N k r : ℕ) (i m : Fin N) :
    m ∈ suffixWindow N k r i ↔ k + r - 1 ≤ m.val ∧ m.val < i.val := by
  simp [suffixWindow_def]

/-- Combined regular-and-Markov Slepian–Wolf total rate bound for `N` sources with parameters
`1 ≤ k` and `k + r + 1 < N`. -/
def combinedRegularMarkovBound {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (k r : ℕ)
    (_hk : 1 ≤ k) (_hkr : k + r + 1 < N) : ℝ :=
  shannonEntropyRVReal (X 0) P +
    (∑ i ∈ regPrefixIdx N k, condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P) +
    (∑ j ∈ markovMidIdx N k r,
      condEntropyRVReal (X j)
        (X ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P) +
    (∑ i ∈ regSuffixIdx N k r,
      condEntropyRVReal (X i) (coordBlock X (suffixWindow N k r i)) P)

/-- Definitional unfolding of `combinedRegularMarkovBound`. -/
lemma combinedRegularMarkovBound_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (k r : ℕ) (hk : 1 ≤ k) (hkr : k + r + 1 < N) :
    combinedRegularMarkovBound X P k r hk hkr =
      shannonEntropyRVReal (X 0) P +
        (∑ i ∈ regPrefixIdx N k, condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P) +
        (∑ j ∈ markovMidIdx N k r,
          condEntropyRVReal (X j)
            (X ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P) +
        (∑ i ∈ regSuffixIdx N k r,
          condEntropyRVReal (X i) (coordBlock X (suffixWindow N k r i)) P) := by rfl

/-- Evaluation of `combinedRegularMarkovBound`. -/
@[simp, grind =] theorem combinedRegularMarkovBound_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (k r : ℕ) (hk : 1 ≤ k) (hkr : k + r + 1 < N) :
    combinedRegularMarkovBound X P k r hk hkr =
      shannonEntropyRVReal (X 0) P +
        (∑ i ∈ regPrefixIdx N k, condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P) +
        (∑ j ∈ markovMidIdx N k r,
          condEntropyRVReal (X j)
            (X ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P) +
        (∑ i ∈ regSuffixIdx N k r,
          condEntropyRVReal (X i) (coordBlock X (suffixWindow N k r i)) P) := by rfl

/-- Combined regular-and-Markov conditional independence structure on `X` with parameters `(k, r)`:
every node `m` with `k - 1 ≤ m ≤ k + r - 1` separates the strict future `{i | m < i}` from
the strict past `{j | j < m}`. -/
def IsCombinedRegularMarkov {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    (k r : ℕ) : Prop :=
  ∀ m : ℕ, k - 1 ≤ m → m ≤ k + r - 1 → ∀ hm : m < N,
    blockCondIndep X P
      ((Finset.univ.filter fun i : Fin N ↦ m < i.val : Finset (Fin N)) : Set (Fin N))
      ((Finset.univ.filter fun j : Fin N ↦ j.val < m : Finset (Fin N)) : Set (Fin N))
      {⟨m, hm⟩}

/-- Definitional unfolding of `IsCombinedRegularMarkov`. -/
lemma isCombinedRegularMarkov_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    (k r : ℕ) :
    IsCombinedRegularMarkov X P k r =
      (∀ m : ℕ, k - 1 ≤ m → m ≤ k + r - 1 → ∀ hm : m < N,
        blockCondIndep X P
          ((Finset.univ.filter fun i : Fin N ↦ m < i.val : Finset (Fin N)) : Set (Fin N))
          ((Finset.univ.filter fun j : Fin N ↦ j.val < m : Finset (Fin N)) : Set (Fin N))
          {⟨m, hm⟩}) := by rfl

/-- Characterization of `IsCombinedRegularMarkov`. -/
@[simp, grind =] theorem isCombinedRegularMarkov_iff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, MeasurableSpace (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    (k r : ℕ) :
    IsCombinedRegularMarkov X P k r ↔
      ∀ m : ℕ, k - 1 ≤ m → m ≤ k + r - 1 → ∀ hm : m < N,
        blockCondIndep X P
          ((Finset.univ.filter fun i : Fin N ↦ m < i.val : Finset (Fin N)) : Set (Fin N))
          ((Finset.univ.filter fun j : Fin N ↦ j.val < m : Finset (Fin N)) : Set (Fin N))
          {⟨m, hm⟩} := by
  rw [isCombinedRegularMarkov_def]

private lemma fin_ne_zero_iff_val_pos {N : ℕ} [NeZero N] (i : Fin N) :
    i ≠ 0 ↔ 0 < i.val :=
  ⟨fun h ↦ Nat.pos_of_ne_zero fun hv ↦ h (Fin.ext hv), fun h heq ↦ by subst heq; simp at h⟩

private lemma sum_erase_zero_eq_three_parts {N : ℕ} [NeZero N] (k r : ℕ) (hk : 1 ≤ k)
    (f : Fin N → ℝ) :
    (∑ i ∈ Finset.univ.erase (0 : Fin N), f i) =
      (∑ i ∈ regPrefixIdx N k, f i) + (∑ j ∈ markovMidIdx N k r, f j) +
        (∑ i ∈ regSuffixIdx N k r, f i) := by
  have hdisj12 : Disjoint (regPrefixIdx N k) (markovMidIdx N k r) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [mem_regPrefixIdx_iff] at hi1
    rw [mem_markovMidIdx_iff] at hi2
    omega
  have hdisj123 : Disjoint (regPrefixIdx N k ∪ markovMidIdx N k r) (regSuffixIdx N k r) := by
    rw [Finset.disjoint_left]
    intro i hi12 hi3
    rw [mem_regSuffixIdx_iff] at hi3
    rcases Finset.mem_union.mp hi12 with hi1 | hi2
    · rw [mem_regPrefixIdx_iff] at hi1; omega
    · rw [mem_markovMidIdx_iff] at hi2; omega
  have hunion :
      regPrefixIdx N k ∪ markovMidIdx N k r ∪ regSuffixIdx N k r =
        Finset.univ.erase (0 : Fin N) := by
    ext i
    simp only [Finset.mem_union, mem_regPrefixIdx_iff, mem_markovMidIdx_iff, mem_regSuffixIdx_iff,
      Finset.mem_erase, Finset.mem_univ, and_true, fin_ne_zero_iff_val_pos]
    omega
  rw [← hunion, Finset.sum_union hdisj123, Finset.sum_union hdisj12]

private lemma suffixWindow_subset_Iio (N k r : ℕ) (i : Fin N) :
    suffixWindow N k r i ⊆ Finset.Iio i := by
  intro m hm
  rw [mem_suffixWindow_iff] at hm
  exact Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr hm.2)

/-- Unconditional ordering `idealTotalRateBound X P ≤ combinedRegularMarkovBound X P k r hk hkr`. -/
theorem idealTotalRateBound_le_combinedRegularMarkovBound {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (k r : ℕ) (hk : 1 ≤ k)
    (hkr : k + r + 1 < N) :
    idealTotalRateBound X P ≤ combinedRegularMarkovBound X P k r hk hkr := by
  rw [idealTotalRateBound_apply, combinedRegularMarkovBound_apply,
    sum_erase_zero_eq_three_parts k r hk]
  have hmid :
      (∑ j ∈ markovMidIdx N k r, condEntropyRVReal (X j) (coordBlock X (Finset.Iio j)) P) ≤
        ∑ j ∈ markovMidIdx N k r,
          condEntropyRVReal (X j)
            (X ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [mem_markovMidIdx_iff] at hj
    exact condEntropyRVReal_Iio_le_pred X P hX ((fin_ne_zero_iff_val_pos j).mpr (by omega))
  have hsuf :
      (∑ i ∈ regSuffixIdx N k r, condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P) ≤
        ∑ i ∈ regSuffixIdx N k r,
          condEntropyRVReal (X i) (coordBlock X (suffixWindow N k r i)) P :=
    Finset.sum_le_sum fun i _ ↦
      condEntropyRVReal_coordBlock_mono_right (hX i) hX (suffixWindow_subset_Iio N k r i)
  linarith

private lemma condEntropyRVReal_Iio_eq_pred_of_combinedRegularMarkov {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (k r : ℕ) (hk : 1 ≤ k)
    (hCRM : IsCombinedRegularMarkov X P k r) {j : Fin N} (hj : j ∈ markovMidIdx N k r) :
    condEntropyRVReal (X j) (coordBlock X (Finset.Iio j)) P =
      condEntropyRVReal (X j)
        (X ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P := by
  rw [isCombinedRegularMarkov_iff] at hCRM
  rw [mem_markovMidIdx_iff] at hj
  let m : ℕ := j.val - 1
  have hm_lt : m < N := Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt
  let jPred : Fin N := ⟨m, hm_lt⟩
  have hstep := hCRM m (by omega) (by omega) hm_lt
  have hj_mem :
      j ∈ ((Finset.univ.filter fun i : Fin N ↦ m < i.val : Finset (Fin N)) : Set (Fin N)) := by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, m]
    omega
  have hsingle := (isSemiGraphoid_blockCondIndep (μ := P) hX).mono_left
    (Set.singleton_subset_iff.mpr hj_mem) hstep
  have hpast :
      ((Finset.univ.filter fun p : Fin N ↦ p.val < m : Finset (Fin N)) : Set (Fin N)) =
        ((Finset.Iio j \ {jPred} : Finset (Fin N)) : Set (Fin N)) := by
    ext p
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_Iio, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, jPred, m]
    omega
  have hcoe : (({jPred} : Finset (Fin N)) : Set (Fin N)) = {jPred} := Finset.coe_singleton jPred
  have hsub : ({jPred} : Finset (Fin N)) ⊆ Finset.Iio j := by
    rw [Finset.singleton_subset_iff, Finset.mem_Iio, Fin.lt_def]
    simp only [jPred, m]
    omega
  rw [hpast, ← hcoe] at hsingle
  rw [condEntropyRVReal_coordBlock_eq_of_blockCondIndep hX j hsub hsingle,
    condEntropyRVReal_coordBlock_singleton X jPred (hX j).aemeasurable (hX jPred).aemeasurable]

private lemma condEntropyRVReal_Iio_eq_suffixWindow_of_combinedRegularMarkov {Ω : Type*}
    [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (k r : ℕ) (hk : 1 ≤ k)
    (hCRM : IsCombinedRegularMarkov X P k r) {i : Fin N} (hi : i ∈ regSuffixIdx N k r) :
    condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P =
      condEntropyRVReal (X i) (coordBlock X (suffixWindow N k r i)) P := by
  rw [isCombinedRegularMarkov_iff] at hCRM
  rw [mem_regSuffixIdx_iff] at hi
  let m : ℕ := k + r - 1
  have hm_lt : m < N := by omega
  let sep : Fin N := ⟨m, hm_lt⟩
  have hstep := hCRM m (by omega) le_rfl hm_lt
  let mid : Finset (Fin N) := Finset.univ.filter fun u : Fin N ↦ m < u.val ∧ u.val < i.val
  have hsub_fut :
      ({i} ∪ (mid : Set (Fin N))) ⊆
        ((Finset.univ.filter fun u : Fin N ↦ m < u.val : Finset (Fin N)) : Set (Fin N)) := by
    intro u hu
    simp only [Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, mid] at hu ⊢
    rcases hu with rfl | ⟨hmu, _⟩
    · omega
    · exact hmu
  have hsemi := isSemiGraphoid_blockCondIndep (μ := P) hX
  have hwu := hsemi.symm (hsemi.weak_union (hsemi.symm (hsemi.mono_left hsub_fut hstep)))
  have hpast :
      ((Finset.univ.filter fun v : Fin N ↦ v.val < m : Finset (Fin N)) : Set (Fin N)) =
        ((Finset.Iio i \ suffixWindow N k r i : Finset (Fin N)) : Set (Fin N)) := by
    ext v
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_Iio, mem_suffixWindow_iff, Fin.lt_def, m]
    omega
  have hwin :
      ({sep} ∪ (mid : Set (Fin N))) =
        ((suffixWindow N k r i : Finset (Fin N)) : Set (Fin N)) := by
    ext u
    simp only [Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_suffixWindow_iff, Fin.ext_iff, sep, mid, m]
    omega
  rw [hpast, hwin] at hwu
  exact condEntropyRVReal_coordBlock_eq_of_blockCondIndep hX i (suffixWindow_subset_Iio N k r i) hwu

/-- **Combined regular-and-Markov chain-rule equivalence**: under `IsCombinedRegularMarkov X P k r`
with `1 ≤ k` and `k + r + 1 < N`, `combinedRegularMarkovBound X P k r hk hkr` equals
`idealTotalRateBound X P`. -/
theorem combinedRegularMarkovBound_eq_idealTotalRateBound {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (k r : ℕ) (hk : 1 ≤ k)
    (hkr : k + r + 1 < N) (hCRM : IsCombinedRegularMarkov X P k r) :
    combinedRegularMarkovBound X P k r hk hkr = idealTotalRateBound X P := by
  rw [combinedRegularMarkovBound_apply, idealTotalRateBound_apply,
    sum_erase_zero_eq_three_parts k r hk]
  have hmid :
      (∑ j ∈ markovMidIdx N k r,
        condEntropyRVReal (X j)
          (X ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P) =
        ∑ j ∈ markovMidIdx N k r, condEntropyRVReal (X j) (coordBlock X (Finset.Iio j)) P :=
    Finset.sum_congr rfl fun j hj ↦
      (condEntropyRVReal_Iio_eq_pred_of_combinedRegularMarkov X P hX k r hk hCRM hj).symm
  have hsuf :
      (∑ i ∈ regSuffixIdx N k r,
        condEntropyRVReal (X i) (coordBlock X (suffixWindow N k r i)) P) =
        ∑ i ∈ regSuffixIdx N k r, condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P :=
    Finset.sum_congr rfl fun i hi ↦
      (condEntropyRVReal_Iio_eq_suffixWindow_of_combinedRegularMarkov X P hX k r hk hCRM hi).symm
  rw [hmid, hsuf]
  ring

/-- **Combined regular-and-Markov Slepian–Wolf total rate lower bound**: under
`IsCombinedRegularMarkov X P k r` with `1 ≤ k` and `k + r + 1 < N`, every Slepian–Wolf admissible
rate allocation `R` satisfies `combinedRegularMarkovBound X P k r hk hkr ≤ totalRate R`. -/
theorem combinedRegularMarkovBound_le_totalRate {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (k r : ℕ) (hk : 1 ≤ k)
    (hkr : k + r + 1 < N) (hCRM : IsCombinedRegularMarkov X P k r) (R : Fin N → ℝ)
    (hR : IsSlepianWolfAdmissible X P R) :
    combinedRegularMarkovBound X P k r hk hkr ≤ totalRate R := by
  rw [combinedRegularMarkovBound_eq_idealTotalRateBound X P hX k r hk hkr hCRM]
  exact idealTotalRateBound_le_totalRate X P (fun i ↦ (hX i).aemeasurable) R hR

/-- Corner-point rate allocation achieving `combinedRegularMarkovBound X P k r hk hkr`. -/
def combinedRegularMarkovCornerPoint {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (k r : ℕ) (i : Fin N) : ℝ :=
  if i = 0 then shannonEntropyRVReal (X 0) P
  else if i.val < k then condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P
  else if i.val ≤ k + r then
    condEntropyRVReal (X i)
      (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P
  else condEntropyRVReal (X i) (coordBlock X (suffixWindow N k r i)) P

/-- Definitional unfolding of `combinedRegularMarkovCornerPoint`. -/
lemma combinedRegularMarkovCornerPoint_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (k r : ℕ) (i : Fin N) :
    combinedRegularMarkovCornerPoint X P k r i =
      if i = 0 then shannonEntropyRVReal (X 0) P
      else if i.val < k then condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P
      else if i.val ≤ k + r then
        condEntropyRVReal (X i)
          (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P
      else condEntropyRVReal (X i) (coordBlock X (suffixWindow N k r i)) P := by rfl

/-- Pointwise evaluation of `combinedRegularMarkovCornerPoint`. -/
@[simp, grind =] theorem combinedRegularMarkovCornerPoint_apply {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (k r : ℕ) (i : Fin N) :
    combinedRegularMarkovCornerPoint X P k r i =
      if i = 0 then shannonEntropyRVReal (X 0) P
      else if i.val < k then condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P
      else if i.val ≤ k + r then
        condEntropyRVReal (X i)
          (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P
      else condEntropyRVReal (X i) (coordBlock X (suffixWindow N k r i)) P := by rfl

private def combinedPrefixSubset (N : ℕ) [NeZero N] (k r : ℕ) (i : Fin N) : Finset (Fin N) :=
  if i = 0 then ∅
  else if i.val < k then Finset.Iio i
  else if i.val ≤ k + r then {⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩}
  else suffixWindow N k r i

private lemma combinedPrefixSubset_def (N : ℕ) [NeZero N] (k r : ℕ) (i : Fin N) :
    combinedPrefixSubset N k r i =
      if i = 0 then (∅ : Finset (Fin N))
      else if i.val < k then Finset.Iio i
      else if i.val ≤ k + r then {⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩}
      else suffixWindow N k r i := by rfl

private lemma combinedPrefixSubset_zero (N : ℕ) [NeZero N] (k r : ℕ) :
    combinedPrefixSubset N k r 0 = ∅ := by
  rw [combinedPrefixSubset_def, ite_eq_left_iff]
  intro h
  exact False.elim (h rfl)

private lemma combinedPrefixSubset_prefix {N : ℕ} [NeZero N] {k r : ℕ} {i : Fin N}
    (hi : i ∈ regPrefixIdx N k) :
    combinedPrefixSubset N k r i = Finset.Iio i := by
  rw [mem_regPrefixIdx_iff] at hi
  rw [combinedPrefixSubset_def,
    ite_eq_right_iff.mpr (fun h ↦ False.elim ((fin_ne_zero_iff_val_pos i).mpr hi.1 h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi.2))]

private lemma combinedPrefixSubset_mid {N : ℕ} [NeZero N] {k r : ℕ} (hk : 1 ≤ k) {j : Fin N}
    (hj : j ∈ markovMidIdx N k r) :
    combinedPrefixSubset N k r j =
      {⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩} := by
  rw [mem_markovMidIdx_iff] at hj
  rw [combinedPrefixSubset_def,
    ite_eq_right_iff.mpr (fun h ↦ False.elim ((fin_ne_zero_iff_val_pos j).mpr (by omega) h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj.2))]

private lemma combinedPrefixSubset_suffix {N : ℕ} [NeZero N] {k r : ℕ} (hk : 1 ≤ k) {i : Fin N}
    (hi : i ∈ regSuffixIdx N k r) :
    combinedPrefixSubset N k r i = suffixWindow N k r i := by
  rw [mem_regSuffixIdx_iff] at hi
  rw [combinedPrefixSubset_def,
    ite_eq_right_iff.mpr (fun h ↦ False.elim ((fin_ne_zero_iff_val_pos i).mpr (by omega) h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]

private lemma combinedPrefixSubset_subset_Iio (N : ℕ) [NeZero N] (k r : ℕ) (i : Fin N) :
    combinedPrefixSubset N k r i ⊆ Finset.Iio i := by
  rw [combinedPrefixSubset_def]
  split_ifs with h0 hk hkr
  · simp
  · exact Finset.Subset.rfl
  · rw [Finset.singleton_subset_iff, Finset.mem_Iio, Fin.lt_def]
    exact Nat.sub_lt (Nat.pos_of_ne_zero (Fin.val_zero N ▸ Fin.val_ne_of_ne h0)) one_pos
  · exact suffixWindow_subset_Iio N k r i

/-- Unconditional Slepian–Wolf admissibility of `combinedRegularMarkovCornerPoint X P k r`. -/
theorem isSlepianWolfAdmissible_combinedRegularMarkovCornerPoint {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (k r : ℕ) :
    IsSlepianWolfAdmissible X P (combinedRegularMarkovCornerPoint X P k r) := by
  refine isSlepianWolfAdmissible_of_subset_prefix_le X P hX (combinedPrefixSubset N k r)
    (combinedPrefixSubset_subset_Iio N k r) (combinedRegularMarkovCornerPoint X P k r) fun i ↦ ?_
  by_cases h0 : i = 0
  · subst h0
    rw [combinedPrefixSubset_zero, combinedRegularMarkovCornerPoint_apply,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      condEntropyRVReal_coordBlock_empty X (hX 0)]
  · rw [combinedPrefixSubset_def,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h)),
      combinedRegularMarkovCornerPoint_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h))]
    by_cases hk : i.val < k
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h))]
      by_cases hkr : i.val ≤ k + r
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkr)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkr)),
          condEntropyRVReal_coordBlock_singleton X _ (hX i) (hX _)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hkr h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hkr h))]

/-- Total rate of `combinedRegularMarkovCornerPoint X P k r` equals
`combinedRegularMarkovBound X P k r hk hkr`. -/
theorem totalRate_combinedRegularMarkovCornerPoint {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (k r : ℕ) (hk : 1 ≤ k) (hkr : k + r + 1 < N) :
    totalRate (combinedRegularMarkovCornerPoint X P k r) =
      combinedRegularMarkovBound X P k r hk hkr := by
  rw [totalRate_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N)),
    sum_erase_zero_eq_three_parts k r hk, combinedRegularMarkovBound_apply]
  have h0 : combinedRegularMarkovCornerPoint X P k r 0 = shannonEntropyRVReal (X 0) P := by
    rw [combinedRegularMarkovCornerPoint_apply, ite_eq_left_iff]
    intro h
    exact False.elim (h rfl)
  have hpre :
      (∑ i ∈ regPrefixIdx N k, combinedRegularMarkovCornerPoint X P k r i) =
        ∑ i ∈ regPrefixIdx N k, condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mem_regPrefixIdx_iff] at hi
    rw [combinedRegularMarkovCornerPoint_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim ((fin_ne_zero_iff_val_pos i).mpr hi.1 h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi.2))]
  have hmid :
      (∑ j ∈ markovMidIdx N k r, combinedRegularMarkovCornerPoint X P k r j) =
        ∑ j ∈ markovMidIdx N k r,
          condEntropyRVReal (X j)
            (X ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_markovMidIdx_iff] at hj
    rw [combinedRegularMarkovCornerPoint_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim ((fin_ne_zero_iff_val_pos j).mpr (by omega) h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj.2))]
  have hsuf :
      (∑ i ∈ regSuffixIdx N k r, combinedRegularMarkovCornerPoint X P k r i) =
        ∑ i ∈ regSuffixIdx N k r,
          condEntropyRVReal (X i) (coordBlock X (suffixWindow N k r i)) P := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mem_regSuffixIdx_iff] at hi
    rw [combinedRegularMarkovCornerPoint_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim ((fin_ne_zero_iff_val_pos i).mpr (by omega) h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
  rw [h0, hpre, hmid, hsuf]
  ring

/-- Unconditional achievability of any total rate
`R_T ≥ combinedRegularMarkovBound X P k r hk hkr`. -/
theorem exists_isSlepianWolfAdmissible_of_combinedRegularMarkovBound_le {Ω : Type*}
    [MeasurableSpace Ω] {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (k r : ℕ) (hk : 1 ≤ k) (hkr : k + r + 1 < N) (R_T : ℝ)
    (hRT : combinedRegularMarkovBound X P k r hk hkr ≤ R_T) :
    ∃ R : Fin N → ℝ, IsSlepianWolfAdmissible X P R ∧ totalRate R = R_T := by
  refine exists_isSlepianWolfAdmissible_of_subset_prefix_bound_le X P hX
    (combinedPrefixSubset N k r) (combinedPrefixSubset_subset_Iio N k r) R_T ?_
  rw [sum_erase_zero_eq_three_parts k r hk]
  have hpre :
      (∑ i ∈ regPrefixIdx N k,
        condEntropyRVReal (X i) (coordBlock X (combinedPrefixSubset N k r i)) P) =
        ∑ i ∈ regPrefixIdx N k, condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P :=
    Finset.sum_congr rfl fun i hi ↦
      condEntropyRVReal_coordBlock_congr X P (hX i) hX (combinedPrefixSubset_prefix hi)
  have hmid :
      (∑ j ∈ markovMidIdx N k r,
        condEntropyRVReal (X j) (coordBlock X (combinedPrefixSubset N k r j)) P) =
        ∑ j ∈ markovMidIdx N k r,
          condEntropyRVReal (X j)
            (X ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [condEntropyRVReal_coordBlock_congr X P (hX j) hX (combinedPrefixSubset_mid hk hj),
      condEntropyRVReal_coordBlock_singleton X _ (hX j) (hX _)]
  have hsuf :
      (∑ i ∈ regSuffixIdx N k r,
        condEntropyRVReal (X i) (coordBlock X (combinedPrefixSubset N k r i)) P) =
        ∑ i ∈ regSuffixIdx N k r,
          condEntropyRVReal (X i) (coordBlock X (suffixWindow N k r i)) P :=
    Finset.sum_congr rfl fun i hi ↦
      condEntropyRVReal_coordBlock_congr X P (hX i) hX (combinedPrefixSubset_suffix hk hi)
  rw [hpre, hmid, hsuf]
  rw [combinedRegularMarkovBound_apply] at hRT
  linarith

/-- Base-2 (bits/symbol) combined regular-and-Markov total rate bound. -/
def combinedRegularMarkovBoundBits {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (k r : ℕ)
    (_hk : 1 ≤ k) (_hkr : k + r + 1 < N) : ℝ :=
  shannonEntropyRVBits (X 0) P +
    (∑ i ∈ regPrefixIdx N k, condEntropyRVBits (X i) (coordBlock X (Finset.Iio i)) P) +
    (∑ j ∈ markovMidIdx N k r,
      condEntropyRVBits (X j)
        (X ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P) +
    (∑ i ∈ regSuffixIdx N k r,
      condEntropyRVBits (X i) (coordBlock X (suffixWindow N k r i)) P)

/-- Definitional unfolding of `combinedRegularMarkovBoundBits`. -/
lemma combinedRegularMarkovBoundBits_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (k r : ℕ) (hk : 1 ≤ k) (hkr : k + r + 1 < N) :
    combinedRegularMarkovBoundBits X P k r hk hkr =
      shannonEntropyRVBits (X 0) P +
        (∑ i ∈ regPrefixIdx N k, condEntropyRVBits (X i) (coordBlock X (Finset.Iio i)) P) +
        (∑ j ∈ markovMidIdx N k r,
          condEntropyRVBits (X j)
            (X ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P) +
        (∑ i ∈ regSuffixIdx N k r,
          condEntropyRVBits (X i) (coordBlock X (suffixWindow N k r i)) P) := by rfl

/-- Evaluation of `combinedRegularMarkovBoundBits`. -/
@[simp, grind =] theorem combinedRegularMarkovBoundBits_apply {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (k r : ℕ) (hk : 1 ≤ k) (hkr : k + r + 1 < N) :
    combinedRegularMarkovBoundBits X P k r hk hkr =
      shannonEntropyRVBits (X 0) P +
        (∑ i ∈ regPrefixIdx N k, condEntropyRVBits (X i) (coordBlock X (Finset.Iio i)) P) +
        (∑ j ∈ markovMidIdx N k r,
          condEntropyRVBits (X j)
            (X ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P) +
        (∑ i ∈ regSuffixIdx N k r,
          condEntropyRVBits (X i) (coordBlock X (suffixWindow N k r i)) P) := by rfl

/-- Scaling relation between `combinedRegularMarkovBoundBits` and
`combinedRegularMarkovBound`. -/
theorem combinedRegularMarkovBoundBits_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (k r : ℕ) (hk : 1 ≤ k) (hkr : k + r + 1 < N) :
    combinedRegularMarkovBoundBits X P k r hk hkr =
      (Real.log 2)⁻¹ * combinedRegularMarkovBound X P k r hk hkr := by
  simp only [combinedRegularMarkovBoundBits_apply, combinedRegularMarkovBound_apply,
    shannonEntropyRVBits_apply, condEntropyRVBits_apply, Finset.mul_sum, mul_add]

/-- Base-2 (bits/symbol) combined regular-and-Markov total rate lower bound for Slepian–Wolf
admissible bit-rate allocations. -/
theorem combinedRegularMarkovBoundBits_le_totalRate {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (k r : ℕ) (hk : 1 ≤ k)
    (hkr : k + r + 1 < N) (hCRM : IsCombinedRegularMarkov X P k r) (R : Fin N → ℝ)
    (hR : IsSlepianWolfAdmissible X P (Real.log 2 • R)) :
    combinedRegularMarkovBoundBits X P k r hk hkr ≤ totalRate R := by
  have h := combinedRegularMarkovBound_le_totalRate X P hX k r hk hkr hCRM (Real.log 2 • R) hR
  rw [totalRate_smul] at h
  rw [combinedRegularMarkovBoundBits_eq, inv_mul_le_iff₀ (Real.log_pos one_lt_two)]
  exact h

/-- Unconditional achievability of any base-2 bit total rate
`R_T ≥ combinedRegularMarkovBoundBits X P k r hk hkr`. -/
theorem exists_isSlepianWolfAdmissible_bits_of_combinedRegularMarkovBoundBits_le {Ω : Type*}
    [MeasurableSpace Ω] {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (k r : ℕ) (hk : 1 ≤ k) (hkr : k + r + 1 < N) (R_T : ℝ)
    (hRT : combinedRegularMarkovBoundBits X P k r hk hkr ≤ R_T) :
    ∃ R : Fin N → ℝ, IsSlepianWolfAdmissible X P (Real.log 2 • R) ∧ totalRate R = R_T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [combinedRegularMarkovBoundBits_eq, inv_mul_le_iff₀ hlog2] at hRT
  obtain ⟨R', hR', htot'⟩ :=
    exists_isSlepianWolfAdmissible_of_combinedRegularMarkovBound_le X P hX k r hk hkr
      (Real.log 2 * R_T) hRT
  refine ⟨(Real.log 2)⁻¹ • R', ?_, ?_⟩
  · have hsmul : Real.log 2 • ((Real.log 2)⁻¹ • R') = R' := by
      ext i; simp [smul_eq_mul, mul_inv_cancel_left₀ hlog2.ne']
    rwa [hsmul]
  · rw [totalRate_smul, htot', inv_mul_cancel_left₀ hlog2.ne']

end Papers.arxiv_2104_09925

end
