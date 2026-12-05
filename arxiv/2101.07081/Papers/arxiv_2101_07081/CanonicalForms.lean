module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fufa Beyene, Roberto Mantaci, "Merging-Free
   Partitions and Run-Sorted Permutations", arXiv:2101.07081, https://arxiv.org/abs/2101.07081.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2101_07081.Basic
import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Order.Partition.Finpartition

/-!
# Canonical Forms of Merging-Free Partitions

Characterization of restricted growth functions corresponding to merging-free set partitions,
the bijections `α` and `β` between restricted growth functions of length `n` and merging-free
canonical forms of length `n + 1`, enumeration of merging-free partitions by shifted Bell numbers,
and the recurrence for restricted growth functions with identically zero `u`-sequence, from Fufa
Beyene and Roberto Mantaci, *Merging-Free Partitions and Run-Sorted Permutations*
(`arXiv:2101.07081v2`).

## Main declarations

* `Papers.arxiv_2101_07081.mem_lrMax_canonicalForm_iff`, `IsMergingFreeRGF`, and
  `mergingFreeEquivMergingFreeRGF`: canonical forms of merging-free partitions (`T_n`).
* `Papers.arxiv_2101_07081.IsUniqueLetter`, `IsNonStrictLrMax`,
  `isNonStrictLrMax_iff_exists_lt`, `uSeq`, `deltaSeq`, `alphaTail`, `alphaMap`, `vSeq`,
  `deltaPrimeSeq`, `betaMap`, `lrMax_subset_weakLrMax_alphaTail`,
  `lrMax_eq_weakLrMax_alphaTail`, `succ_mem_weakLrMax_alphaMap_iff`, `weakLrMax_alphaMap`,
  `alphaMap_isMergingFreeRGF`, `rgfEquivMergingFreeRGFSucc`, and
  `restrictedGrowthSeqEquivMergingFreeRGFSucc`.
* `Papers.arxiv_2101_07081.card_mergingFree_succ`: merging-free partitions of `Fin (n + 1)`
  have cardinality `Nat.bell n`.
* `Papers.arxiv_2101_07081.zeroUCount`, `zeroUCount_recurrence`, and `exampleZeroU4`:
  enumeration for `u = 0` and worked `Fin 4` witness.

## Source correspondence

* Section 1.1 (`MFPRSP.tex`, lines 155–160, `arXiv:2101.07081v2`): Proposition 11 (``).
* Section 2 (`MFPRSP.tex`, lines 165–239, `arXiv:2101.07081v2`): Remark 13, Proposition 14
  (``), Definition 15, Example 16, Lemma 17 (``), Lemma 18,
  Proposition 19, Corollary 20 (``), and Theorem 21 (``).

## Formalization notes

* Section 2 (`MFPRSP.tex`, lines 215–222, `arXiv:2101.07081v2`): `β(1 · g)` states `v_i, δ'_i` on
  `g` rather than `1 · g` (cf. line 212), differing when `g_1 = 1`
  (`betaMap_tail_counterexample`); evaluating `vSeq` and `deltaPrimeSeq` on `1 · g` at `i.succ`
  (`betaMap`) inverts `alphaMap`.
* Theorem 21 (`MFPRSP.tex`, line 234, `arXiv:2101.07081v2`): the sum at `n = 1` is empty (`0 ≠ 1`,
  `zeroUCount_one_ne_sum`); the recurrence holds for `2 ≤ n` (`zeroUCount_recurrence`).
-/

namespace Papers.arxiv_2101_07081

open Finset

public section

private lemma rgf_zero {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f) (hn : 0 < n) :
    f ⟨0, hn⟩ = 0 := (isRestrictedGrowth_iff.1 hf).1 hn

private lemma rgf_zero_succ {n : ℕ} {h : Fin (n + 1) → ℕ} (hh : IsRestrictedGrowth h) :
    h 0 = 0 := rgf_zero hh (Nat.succ_pos n)

private lemma rgf_prev {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f) {i : Fin n} {m : ℕ}
    (hm : m < f i) : ∃ j < i, f j = m := (isRestrictedGrowth_iff.1 hf).2 i m hm

private lemma card_filter_lt_orderIso_mk {n : ℕ} (S : Finset (Fin n)) (m : ℕ) (hm : m < #S) :
    #{r ∈ S | r < (S.orderIsoOfFin rfl ⟨m, hm⟩).1} = m := by
  let φ := S.orderIsoOfFin rfl
  let a : Fin #S := ⟨m, hm⟩
  have himg : (univ.filter (· < a)).image (fun b : Fin #S => (φ b).1) =
      {r ∈ S | r < (φ a).1} := by
    ext r; simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨b, hba, hr⟩ => hr ▸ ⟨(φ b).2, φ.lt_iff_lt.2 hba⟩, fun ⟨hrS, hlt⟩ => ?_⟩
    refine ⟨φ.symm ⟨r, hrS⟩, ?_, congrArg Subtype.val (φ.apply_symm_apply ⟨r, hrS⟩)⟩
    rw [← φ.lt_iff_lt, φ.apply_symm_apply]; exact hlt
  have hinj : Function.Injective (fun b : Fin #S => (φ b).1) :=
    fun _ _ h => φ.injective (Subtype.ext h)
  have hfin : (univ.filter (· < a)).image Fin.val = range m := by
    ext k; simp only [a, mem_image, mem_filter, mem_univ, true_and, mem_range, Fin.lt_def]
    exact ⟨fun ⟨b, hb, hk⟩ => hk ▸ hb, fun hk => ⟨⟨k, lt_trans hk hm⟩, hk, rfl⟩⟩
  rw [← himg, card_image_of_injective _ hinj,
    ← card_image_of_injective _ Fin.val_injective, hfin, card_range]

private lemma minPart_eq_self_iff {n : ℕ} (P : SetPartition n) (i : Fin n) :
    (P.part i).min' (P.part_nonempty.2 (mem_univ i)) = i ↔ i ∈ blockMins P := by
  refine ⟨fun h => h ▸ partMin_mem_blockMins P i, fun hi => ?_⟩
  rw [mem_blockMins_iff] at hi
  exact le_antisymm (min'_le _ i (P.mem_part_self.2 (mem_univ i))) (le_min' _ _ _ hi)

private lemma canonicalForm_lt_iff {n : ℕ} (P : SetPartition n) (i j : Fin n) :
    canonicalForm P i < canonicalForm P j ↔
      (P.part i).min' (P.part_nonempty.2 (mem_univ i)) <
        (P.part j).min' (P.part_nonempty.2 (mem_univ j)) := by
  set a := (P.part i).min' (P.part_nonempty.2 (mem_univ i))
  set b := (P.part j).min' (P.part_nonempty.2 (mem_univ j))
  rw [canonicalForm_def, canonicalForm_def]
  refine ⟨fun hlt => ?_, fun hab => ?_⟩
  · by_contra hge; push Not at hge
    have hle : {m ∈ blockMins P | m < b} ⊆ {m ∈ blockMins P | m < a} := fun m hm =>
      mem_filter.2 ⟨(mem_filter.1 hm).1, lt_of_lt_of_le (mem_filter.1 hm).2 hge⟩
    exact not_lt_of_ge (card_le_card hle) hlt
  · apply card_lt_card
    rw [ssubset_iff_of_subset (fun m hm =>
      mem_filter.2 ⟨(mem_filter.1 hm).1, lt_trans (mem_filter.1 hm).2 hab⟩)]
    exact ⟨a, mem_filter.2 ⟨partMin_mem_blockMins P i, hab⟩,
      fun h => lt_irrefl a (mem_filter.1 h).2⟩

/-- Strict left-to-right maxima of `canonicalForm P` coincide with `blockMins P`. -/
lemma mem_lrMax_canonicalForm_iff {n : ℕ} (P : SetPartition n) (i : Fin n) :
    i ∈ lrMax (canonicalForm P) ↔ i ∈ blockMins P := by
  rw [mem_lrMax_iff, ← minPart_eq_self_iff]
  refine ⟨fun h => ?_, fun hmin j hj => ?_⟩
  · set m := (P.part i).min' (P.part_nonempty.2 (mem_univ i))
    rcases eq_or_lt_of_le (min'_le _ i (P.mem_part_self.2 (mem_univ i))) with heq | hlt
    · exact heq
    · have hpart : P.part m = P.part i :=
        P.eq_of_mem_parts (P.part_mem.2 (mem_univ m)) (P.part_mem.2 (mem_univ i))
          (P.mem_part_self.2 (mem_univ m)) (min'_mem _ _)
      exact (ne_of_lt (h m hlt) ((canonicalForm_eq_iff P m i).2 hpart)).elim
  · rw [canonicalForm_lt_iff, hmin]
    exact lt_of_le_of_lt (min'_le _ j (P.mem_part_self.2 (mem_univ j))) hj

/-- A restricted growth function `f` belongs to `T_n` if every strict left-to-right maximum `i`
with `0 < f i` has an occurrence of `f i - 1` strictly to its right. -/
def IsMergingFreeRGF {n : ℕ} (f : Fin n → ℕ) : Prop :=
  IsRestrictedGrowth f ∧ ∀ i ∈ lrMax f, 0 < f i → ∃ j > i, f j = f i - 1

lemma isMergingFreeRGF_iff {n : ℕ} {f : Fin n → ℕ} :
    IsMergingFreeRGF f ↔
      IsRestrictedGrowth f ∧ ∀ i ∈ lrMax f, 0 < f i → ∃ j > i, f j = f i - 1 := by
  rw [IsMergingFreeRGF]

/-- Decidability of `IsMergingFreeRGF`. -/
instance instDecidableIsMergingFreeRGF {n : ℕ} : DecidablePred (@IsMergingFreeRGF n) :=
  fun _ => decidable_of_iff' _ isMergingFreeRGF_iff

/-- A set partition `P` is merging-free if and only if `canonicalForm P` satisfies
`IsMergingFreeRGF`. -/
lemma isMergingFree_iff_isMergingFreeRGF_canonicalForm {n : ℕ} (P : SetPartition n) :
    IsMergingFree P ↔ IsMergingFreeRGF (canonicalForm P) := by
  rw [isMergingFree_iff, isMergingFreeRGF_iff]
  constructor
  · intro hP
    refine ⟨canonicalForm_isRestrictedGrowth P, fun m₂ hm₂ hpos => ?_⟩
    rw [mem_lrMax_canonicalForm_iff] at hm₂
    set S := {m ∈ blockMins P | m < m₂}
    have hcf_m₂ : canonicalForm P m₂ = #S := by
      rw [canonicalForm_def, (minPart_eq_self_iff P m₂).2 hm₂]
    have hSne : S.Nonempty := card_pos.1 (hcf_m₂ ▸ hpos)
    set m₁ := S.max' hSne
    have hm₁S : m₁ ∈ S := max'_mem S hSne
    have hm₁_bm : m₁ ∈ blockMins P := (mem_filter.1 hm₁S).1
    have hm₁_lt : m₁ < m₂ := (mem_filter.1 hm₁S).2
    have hcons : ∀ m ∈ blockMins P, m ≤ m₁ ∨ m₂ ≤ m := fun m hm =>
      (lt_or_ge m m₂).imp (fun hlt => le_max' S m (mem_filter.2 ⟨hm, hlt⟩)) id
    have herase : {m ∈ blockMins P | m < m₁} = S.erase m₁ := by
      ext m; simp only [S, mem_filter, mem_erase]
      exact ⟨fun ⟨hm, hlt⟩ => ⟨ne_of_lt hlt, hm, lt_trans hlt hm₁_lt⟩,
        fun ⟨hne, hm, hlt⟩ => ⟨hm, lt_of_le_of_ne (le_max' S m (mem_filter.2 ⟨hm, hlt⟩)) hne⟩⟩
    have hcf_m₁ : canonicalForm P m₁ = canonicalForm P m₂ - 1 := by
      rw [canonicalForm_def, (minPart_eq_self_iff P m₁).2 hm₁_bm, herase,
        card_erase_of_mem hm₁S, hcf_m₂]
    set j := (P.part m₁).max' (P.part_nonempty.2 (mem_univ m₁))
    have hj_part : P.part j = P.part m₁ :=
      P.eq_of_mem_parts (P.part_mem.2 (mem_univ j)) (P.part_mem.2 (mem_univ m₁))
        (P.mem_part_self.2 (mem_univ j)) (max'_mem _ _)
    exact ⟨j, hP m₁ hm₁_bm m₂ hm₂ hm₁_lt hcons,
      ((canonicalForm_eq_iff P j m₁).2 hj_part).trans hcf_m₁⟩
  · rintro ⟨_, hcf⟩ m₁ hm₁ m₂ hm₂ hm₁₂ hcons
    have hins : {m ∈ blockMins P | m < m₂} = insert m₁ {m ∈ blockMins P | m < m₁} := by
      ext m; simp only [mem_filter, mem_insert]
      refine ⟨fun ⟨hm, hlt⟩ => ?_, fun h => h.elim (fun heq => heq ▸ ⟨hm₁, hm₁₂⟩)
        fun ⟨hm, hlt⟩ => ⟨hm, lt_trans hlt hm₁₂⟩⟩
      exact (hcons m hm).elim (fun hle => (eq_or_lt_of_le hle).imp_right fun hlt' => ⟨hm, hlt'⟩)
        fun hge => (not_lt_of_ge hge hlt).elim
    have hm₁_notMem : m₁ ∉ {m ∈ blockMins P | m < m₁} := fun h => lt_irrefl m₁ (mem_filter.1 h).2
    have hcf_succ : canonicalForm P m₂ = canonicalForm P m₁ + 1 := by
      rw [canonicalForm_def, (minPart_eq_self_iff P m₂).2 hm₂, hins,
        card_insert_of_notMem hm₁_notMem, canonicalForm_def, (minPart_eq_self_iff P m₁).2 hm₁]
    rcases hcf m₂ ((mem_lrMax_canonicalForm_iff P m₂).2 hm₂) (by omega) with ⟨j, hj_gt, _⟩
    have hj_mem : j ∈ P.part m₁ := by
      rw [← (canonicalForm_eq_iff P j m₁).1 (by omega)]
      exact P.mem_part_self.2 (mem_univ j)
    exact lt_of_lt_of_le hj_gt (le_max' _ j hj_mem)

private lemma partitionOfWord_canonicalForm {n : ℕ} (P : SetPartition n) :
    partitionOfWord (canonicalForm P) = P := by
  refine Finpartition.ext_of_part fun a _ => ?_
  rw [part_partitionOfWord]; ext b
  simp only [mem_filter, mem_univ, true_and, canonicalForm_eq_iff]
  exact ⟨fun h => h ▸ P.mem_part_self.2 (mem_univ b), fun hb =>
    P.eq_of_mem_parts (P.part_mem.2 (mem_univ b)) (P.part_mem.2 (mem_univ a))
      (P.mem_part_self.2 (mem_univ b)) hb⟩

/-- Bijection between merging-free set partitions of `Fin n` and `T_n`. -/
def mergingFreeEquivMergingFreeRGF (n : ℕ) :
    {P : SetPartition n // IsMergingFree P} ≃ {f : Fin n → ℕ // IsMergingFreeRGF f} where
  toFun P := ⟨canonicalForm P.1, (isMergingFree_iff_isMergingFreeRGF_canonicalForm P.1).1 P.2⟩
  invFun f := ⟨partitionOfWord f.1, by
    have hrgf : IsRestrictedGrowth f.1 := (isMergingFreeRGF_iff.1 f.2).1
    rw [isMergingFree_iff_isMergingFreeRGF_canonicalForm, canonicalForm_partitionOfWord hrgf]
    exact f.2⟩
  left_inv P := Subtype.ext (partitionOfWord_canonicalForm P.1)
  right_inv f := Subtype.ext (canonicalForm_partitionOfWord (isMergingFreeRGF_iff.1 f.2).1)

@[simp]
lemma mergingFreeEquivMergingFreeRGF_apply_coe {n : ℕ}
    (P : {P : SetPartition n // IsMergingFree P}) :
    (mergingFreeEquivMergingFreeRGF n P).1 = canonicalForm P.1 := by
  simp [mergingFreeEquivMergingFreeRGF]

@[simp]
lemma mergingFreeEquivMergingFreeRGF_symm_apply_coe {n : ℕ}
    (f : {f : Fin n → ℕ // IsMergingFreeRGF f}) :
    ((mergingFreeEquivMergingFreeRGF n).symm f).1 = partitionOfWord f.1 := by
  simp [mergingFreeEquivMergingFreeRGF]

/-- Finite type structure on restricted growth functions of length `n`. -/
instance instFintypeRGF (n : ℕ) : Fintype {f : Fin n → ℕ // IsRestrictedGrowth f} :=
  Fintype.ofEquiv (SetPartition n) (setPartitionEquivRGF n)

/-- Finite type structure on merging-free restricted growth functions of length `n`. -/
instance instFintypeMergingFreeRGF (n : ℕ) : Fintype {f : Fin n → ℕ // IsMergingFreeRGF f} :=
  Fintype.ofEquiv {P : SetPartition n // IsMergingFree P} (mergingFreeEquivMergingFreeRGF n)

/-- Position `i` carries a unique letter in `f` if `f j = f i` implies `j = i`. -/
def IsUniqueLetter {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : Prop :=
  ∀ j : Fin n, f j = f i → j = i

lemma isUniqueLetter_iff {n : ℕ} {f : Fin n → ℕ} {i : Fin n} :
    IsUniqueLetter f i ↔ ∀ j : Fin n, f j = f i → j = i := by rw [IsUniqueLetter]

/-- Decidability of `IsUniqueLetter f`. -/
instance instDecidableIsUniqueLetter {n : ℕ} (f : Fin n → ℕ) :
    DecidablePred (IsUniqueLetter f) := fun _ => decidable_of_iff' _ isUniqueLetter_iff

/-- A letter of `canonicalForm P` at `i` is unique if and only if `i` forms a singleton block. -/
theorem isUniqueLetter_canonicalForm_iff {n : ℕ} (P : SetPartition n) (i : Fin n) :
    IsUniqueLetter (canonicalForm P) i ↔ P.part i = {i} := by
  rw [isUniqueLetter_iff]
  refine ⟨fun hu => ?_, fun hs j hfj => ?_⟩
  · ext j; simp only [mem_singleton]
    refine ⟨fun hj => ?_, fun hji => hji.symm ▸ P.mem_part_self.2 (mem_univ i)⟩
    have hp : P.part j = P.part i :=
      P.eq_of_mem_parts (P.part_mem.2 (mem_univ j)) (P.part_mem.2 (mem_univ i))
        (P.mem_part_self.2 (mem_univ j)) hj
    exact hu j ((canonicalForm_eq_iff P j i).2 hp)
  · have hmem : j ∈ P.part i :=
      (canonicalForm_eq_iff P j i).1 hfj ▸ P.mem_part_self.2 (mem_univ j)
    exact mem_singleton.1 (hs ▸ hmem)

/-- Position `i` is a non-strict left-to-right maximum of `f`. -/
def IsNonStrictLrMax {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : Prop :=
  i ∈ weakLrMax f ∧ i ∉ lrMax f

lemma isNonStrictLrMax_iff {n : ℕ} {f : Fin n → ℕ} {i : Fin n} :
    IsNonStrictLrMax f i ↔ i ∈ weakLrMax f ∧ i ∉ lrMax f := by rw [IsNonStrictLrMax]

/-- Decidability of `IsNonStrictLrMax f`. -/
instance instDecidableIsNonStrictLrMax {n : ℕ} (f : Fin n → ℕ) :
    DecidablePred (IsNonStrictLrMax f) := fun _ => decidable_of_iff' _ isNonStrictLrMax_iff

/-- Position `i` is a non-strict left-to-right maximum of `f` if and only if `i` is a weak
left-to-right maximum of `f` and `f j = f i` for some `j < i`. -/
theorem isNonStrictLrMax_iff_exists_lt {n : ℕ} {f : Fin n → ℕ} {i : Fin n} :
    IsNonStrictLrMax f i ↔ i ∈ weakLrMax f ∧ ∃ j < i, f j = f i := by
  rw [isNonStrictLrMax_iff, mem_lrMax_iff]
  push Not
  refine and_congr_right fun hi => ⟨fun ⟨j, hj, hle⟩ => ⟨j, hj, le_antisymm ?_ hle⟩,
    fun ⟨j, hj, heq⟩ => ⟨j, hj, le_of_eq heq.symm⟩⟩
  exact (mem_weakLrMax_iff.1 hi) j hj

/-- Number `u_i` of unique strict left-to-right maxima before `i` strictly smaller than `f i`. -/
def uSeq {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : ℕ :=
  #{j : Fin n | j < i ∧ j ∈ lrMax f ∧ IsUniqueLetter f j ∧ f j < f i}

lemma uSeq_def {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    uSeq f i = #{j : Fin n | j < i ∧ j ∈ lrMax f ∧ IsUniqueLetter f j ∧ f j < f i} := by rw [uSeq]

/-- Indicator `δ_i` equal to `1` when `i` is a non-unique strict left-to-right maximum of `f`. -/
def deltaSeq {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : ℕ :=
  if i ∈ lrMax f ∧ ¬IsUniqueLetter f i then 1 else 0

lemma deltaSeq_def {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    deltaSeq f i = if i ∈ lrMax f ∧ ¬IsUniqueLetter f i then 1 else 0 := by rw [deltaSeq]

/-- The transformed tail word `f' = f - u + δ` used in defining `α`. -/
def alphaTail {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : ℕ :=
  f i - uSeq f i + deltaSeq f i

lemma alphaTail_def {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    alphaTail f i = f i - uSeq f i + deltaSeq f i := by rw [alphaTail]

/-- The map `α : RGF(n) → T_{n+1}` prepending `0` (1-indexed `1`) to `alphaTail f`. -/
def alphaMap {n : ℕ} (f : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.cases 0 (alphaTail f)

lemma alphaMap_def {n : ℕ} (f : Fin n → ℕ) :
    alphaMap f = Fin.cases 0 fun i => alphaTail f i := by
  ext k; rw [alphaMap]

@[simp]
lemma alphaMap_zero {n : ℕ} (f : Fin n → ℕ) : alphaMap f 0 = 0 := by rw [alphaMap]; rfl

@[simp]
lemma alphaMap_succ {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    alphaMap f i.succ = alphaTail f i := by rw [alphaMap]; rfl

/-- Verification on `0102013` (1-indexed `1213124`), mapping to `01202012` (`12313123`). -/
theorem alphaMap_example :
    alphaMap ![0, 1, 0, 2, 0, 1, 3] = ![0, 1, 2, 0, 2, 0, 1, 2] := by
  ext i
  simp only [alphaMap_def, alphaTail_def, uSeq_def, deltaSeq_def, isUniqueLetter_iff, lrMax_def]
  fin_cases i <;> decide

/-- Number `v_i` of non-strict left-to-right maxima before `i` with value `≤ g i`. -/
def vSeq {n : ℕ} (g : Fin n → ℕ) (i : Fin n) : ℕ :=
  #{j : Fin n | j < i ∧ IsNonStrictLrMax g j ∧ g j ≤ g i}

lemma vSeq_def {n : ℕ} (g : Fin n → ℕ) (i : Fin n) :
    vSeq g i = #{j : Fin n | j < i ∧ IsNonStrictLrMax g j ∧ g j ≤ g i} := by rw [vSeq]

/-- Indicator `δ'_i` equal to `1` when `i` is a strict left-to-right maximum of `g`. -/
def deltaPrimeSeq {n : ℕ} (g : Fin n → ℕ) (i : Fin n) : ℕ :=
  if i ∈ lrMax g then 1 else 0

lemma deltaPrimeSeq_def {n : ℕ} (g : Fin n → ℕ) (i : Fin n) :
    deltaPrimeSeq g i = if i ∈ lrMax g then 1 else 0 := by rw [deltaPrimeSeq]

/-- The inverse map `β : T_{n+1} → RGF(n)` evaluating `vSeq` and `deltaPrimeSeq` on `g` at
`i.succ`. -/
def betaMap {n : ℕ} (g : Fin (n + 1) → ℕ) (i : Fin n) : ℕ :=
  g i.succ + vSeq g i.succ - deltaPrimeSeq g i.succ

lemma betaMap_def {n : ℕ} (g : Fin (n + 1) → ℕ) (i : Fin n) :
    betaMap g i = g i.succ + vSeq g i.succ - deltaPrimeSeq g i.succ := by rw [betaMap]

/-- Verification of `betaMap` on `011023210` (`122134321`), recovering `01023320` (`12134431`). -/
theorem betaMap_example :
    betaMap ![0, 1, 1, 0, 2, 3, 2, 1, 0] = ![0, 1, 0, 2, 3, 3, 2, 0] := by
  ext i
  simp only [betaMap_def, vSeq_def, deltaPrimeSeq_def, isNonStrictLrMax_iff, lrMax_def,
    weakLrMax_def]
  fin_cases i <;> decide

/-- Genuine-carrier counterexample over `ℤ` showing that evaluating `vSeq` and `deltaPrimeSeq` on
the stripped suffix `g = fun j => h j.succ` rather than on `h = alphaMap f` fails to invert
`alphaMap` at `n = 2`, `f = ![0, 1]` (1-indexed `12`, `alphaMap f = ![0, 0, 0]`). -/
theorem betaMap_tail_counterexample :
    let f : Fin 2 → ℕ := ![0, 1]
    let h : Fin 3 → ℕ := alphaMap f
    let g : Fin 2 → ℕ := fun j => h j.succ
    IsRestrictedGrowth f ∧ IsMergingFreeRGF h ∧
      (fun i : Fin 2 => (g i : ℤ) + (vSeq g i : ℤ) - (deltaPrimeSeq g i : ℤ)) ≠
        (fun i : Fin 2 => (f i : ℤ)) := by
  refine ⟨by simp only [isRestrictedGrowth_iff]; decide,
    by simp only [isMergingFreeRGF_iff, isRestrictedGrowth_iff, alphaMap_def, alphaTail_def,
      uSeq_def, deltaSeq_def, isUniqueLetter_iff, lrMax_def]; decide, fun heq => ?_⟩
  have h0 := congrFun heq 0
  revert h0
  simp only [alphaMap_def, alphaTail_def, uSeq_def, deltaSeq_def, vSeq_def, deltaPrimeSeq_def,
    isNonStrictLrMax_iff, isUniqueLetter_iff, lrMax_def, weakLrMax_def]
  decide

/-! ### Structural Lemmas on Restricted Growth Functions and `α` -/

private lemma mem_lrMax_rgf_iff {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f) (i : Fin n) :
    i ∈ lrMax f ↔ ∀ j < i, f j ≠ f i := by
  rw [mem_lrMax_iff]
  refine ⟨fun hi j hj => ne_of_lt (hi j hj), fun hi j hj => ?_⟩
  by_contra hge; push Not at hge
  rcases rgf_prev hf (lt_of_le_of_ne hge (hi j hj).symm) with ⟨k, hkj, hfk⟩
  exact hi k (lt_trans hkj hj) hfk

private lemma exists_lrMax_le_eq {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f)
    (i : Fin n) : ∃ m ∈ lrMax f, m ≤ i ∧ f m = f i := by
  set S := univ.filter fun j : Fin n => f j = f i
  have hSne : S.Nonempty := ⟨i, by simp [S]⟩
  set m := S.min' hSne
  have hfm : f m = f i := (mem_filter.1 (min'_mem S hSne)).2
  refine ⟨m, (mem_lrMax_rgf_iff hf m).2 fun j hj hfj => ?_, min'_le S i (by simp [S]), hfm⟩
  exact not_lt_of_ge (min'_le S j (by simp [S, hfj, hfm])) hj

private lemma lrMax_injOn {n : ℕ} (f : Fin n → ℕ) : Set.InjOn f (lrMax f) := by
  intro i hi j hj heq
  rw [mem_coe, mem_lrMax_iff] at hi hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (ne_of_lt (hj i hlt) heq).elim
  · rfl
  · exact (ne_of_lt (hi j hgt) heq.symm).elim

private lemma lrMax_lt_iff_apply_lt {n : ℕ} {f : Fin n → ℕ} {i j : Fin n}
    (hi : i ∈ lrMax f) (hj : j ∈ lrMax f) : i < j ↔ f i < f j := by
  refine ⟨fun h => (mem_lrMax_iff.1 hj) i h, fun h => ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hlt
  · exact (lt_irrefl _ h).elim
  · exact (not_lt_of_ge (le_of_lt ((mem_lrMax_iff.1 hi) j hgt)) h).elim

private lemma lt_of_mem_lrMax_of_apply_lt {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f)
    {j i : Fin n} (hj : j ∈ lrMax f) (hlt : f j < f i) : j < i := by
  rcases rgf_prev hf hlt with ⟨k, hki, hfk⟩
  rcases exists_lrMax_le_eq hf k with ⟨m, hm_lr, hmk, hfm⟩
  exact (lrMax_injOn f hm_lr hj (hfm.trans hfk)) ▸ lt_of_le_of_lt hmk hki

private lemma card_lrMax_lt_val {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f)
    (i : Fin n) : #{j ∈ lrMax f | f j < f i} = f i := by
  have himg : {j ∈ lrMax f | f j < f i}.image f = range (f i) := by
    ext v; simp only [mem_image, mem_filter, mem_range]
    refine ⟨fun ⟨_, ⟨_, hlt⟩, heq⟩ => heq ▸ hlt, fun hv => ?_⟩
    rcases rgf_prev hf hv with ⟨k, _, hfk⟩
    rcases exists_lrMax_le_eq hf k with ⟨m, hm_lr, _, hfm⟩
    exact ⟨m, ⟨hm_lr, by omega⟩, hfm.trans hfk⟩
  have hinj : Set.InjOn f ({j ∈ lrMax f | f j < f i} : Finset (Fin n)) :=
    fun _ hx _ hy hxy => lrMax_injOn f (mem_filter.1 hx).1 (mem_filter.1 hy).1 hxy
  rw [← card_image_of_injOn hinj, himg, card_range]

private def nonUniqueCount {n : ℕ} (f : Fin n → ℕ) (v : ℕ) : ℕ :=
  #{j ∈ lrMax f | ¬IsUniqueLetter f j ∧ f j < v}

private lemma nonUniqueCount_mono {n : ℕ} (f : Fin n → ℕ) {u v : ℕ} (h : u ≤ v) :
    nonUniqueCount f u ≤ nonUniqueCount f v :=
  card_le_card fun _ hj => mem_filter.2
    ⟨(mem_filter.1 hj).1, (mem_filter.1 hj).2.1, lt_of_lt_of_le (mem_filter.1 hj).2.2 h⟩

private lemma uSeq_eq_filter_lrMax {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f)
    (i : Fin n) : uSeq f i = #{j ∈ lrMax f | IsUniqueLetter f j ∧ f j < f i} := by
  rw [uSeq_def]; congr 1; ext j; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun ⟨hlr, hu, hlt⟩ => ⟨lt_of_mem_lrMax_of_apply_lt hf hlr hlt, hlr, hu, hlt⟩⟩

private lemma uSeq_le_apply {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f) (i : Fin n) :
    uSeq f i ≤ f i :=
  calc uSeq f i = #{j ∈ lrMax f | IsUniqueLetter f j ∧ f j < f i} := uSeq_eq_filter_lrMax hf i
    _ ≤ #{j ∈ lrMax f | f j < f i} :=
        card_le_card fun _ hj => mem_filter.2 ⟨(mem_filter.1 hj).1, (mem_filter.1 hj).2.2⟩
    _ = f i := card_lrMax_lt_val hf i

private lemma sub_uSeq_eq_nonUniqueCount {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f)
    (i : Fin n) : f i - uSeq f i = nonUniqueCount f (f i) := by
  have hpart : #{j ∈ lrMax f | f j < f i} =
      #{j ∈ lrMax f | IsUniqueLetter f j ∧ f j < f i} + nonUniqueCount f (f i) := by
    rw [nonUniqueCount, ← card_union_of_disjoint]
    · congr 1; ext j; simp only [mem_filter, mem_union]; tauto
    · rw [disjoint_filter]; exact fun _ _ h₁ h₂ => h₂.1 h₁.1
  rw [card_lrMax_lt_val hf i, ← uSeq_eq_filter_lrMax hf i] at hpart; omega

private lemma alphaTail_eq_nonUniqueCount_add_delta {n : ℕ} {f : Fin n → ℕ}
    (hf : IsRestrictedGrowth f) (i : Fin n) :
    alphaTail f i = nonUniqueCount f (f i) + deltaSeq f i := by
  rw [alphaTail_def, sub_uSeq_eq_nonUniqueCount hf]

private lemma alphaTail_of_mem_lrMax {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f)
    {i : Fin n} (hi : i ∈ lrMax f) : alphaTail f i = nonUniqueCount f (f i + 1) := by
  rw [alphaTail_eq_nonUniqueCount_add_delta hf]
  by_cases hu : IsUniqueLetter f i
  · simp only [deltaSeq_def, hu, not_true_eq_false, and_false, ↓reduceIte, add_zero]
    rw [nonUniqueCount, nonUniqueCount]; congr 1; ext j; simp only [mem_filter]
    refine ⟨fun ⟨hlr, hnu, hlt⟩ => ⟨hlr, hnu, Nat.lt_succ_of_lt hlt⟩, fun ⟨hlr, hnu, hlt⟩ => ?_⟩
    exact (Nat.lt_succ_iff_lt_or_eq.1 hlt).elim (fun hlt' => ⟨hlr, hnu, hlt'⟩)
      fun heq => (hnu ((lrMax_injOn f hlr hi heq) ▸ hu)).elim
  · have hd : deltaSeq f i = 1 := by simp [deltaSeq_def, hi, hu]
    have hins : {j ∈ lrMax f | ¬IsUniqueLetter f j ∧ f j < f i + 1} =
        insert i {j ∈ lrMax f | ¬IsUniqueLetter f j ∧ f j < f i} := by
      ext j; simp only [mem_filter, mem_insert]
      refine ⟨fun ⟨hlr, hnu, hlt⟩ => (Nat.lt_succ_iff_lt_or_eq.1 hlt).symm.imp
        (lrMax_injOn f hlr hi) (fun hlt' => ⟨hlr, hnu, hlt'⟩), ?_⟩
      rintro (rfl | ⟨hlr, hnu, hlt⟩)
      · exact ⟨hi, hu, Nat.lt_succ_self _⟩
      · exact ⟨hlr, hnu, Nat.lt_succ_of_lt hlt⟩
    have hnot : i ∉ {j ∈ lrMax f | ¬IsUniqueLetter f j ∧ f j < f i} := by simp
    rw [hd, nonUniqueCount, nonUniqueCount, hins, card_insert_of_notMem hnot, add_comm]

private lemma alphaTail_of_notMem_lrMax {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f)
    {i : Fin n} (hi : i ∉ lrMax f) : alphaTail f i = nonUniqueCount f (f i) := by
  rw [alphaTail_eq_nonUniqueCount_add_delta hf]; simp [deltaSeq_def, hi]

/-- Every strict left-to-right maximum of `f` is a weak left-to-right maximum of `alphaTail f`. -/
lemma lrMax_subset_weakLrMax_alphaTail {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f) :
    lrMax f ⊆ weakLrMax (alphaTail f) := by
  intro i hi; rw [mem_weakLrMax_iff]; intro j hj
  have hfj : f j + 1 ≤ f i := (mem_lrMax_iff.1 hi) j hj
  rw [alphaTail_of_mem_lrMax hf hi]
  by_cases hj_lr : j ∈ lrMax f
  · rw [alphaTail_of_mem_lrMax hf hj_lr]
    exact nonUniqueCount_mono f (le_trans hfj (Nat.le_succ _))
  · rw [alphaTail_of_notMem_lrMax hf hj_lr]
    exact nonUniqueCount_mono f (le_trans (le_of_lt hfj) (Nat.le_succ _))

/-- Strict left-to-right maxima of `f` coincide with weak left-to-right maxima of
`alphaTail f`. -/
theorem lrMax_eq_weakLrMax_alphaTail {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f) :
    lrMax f = weakLrMax (alphaTail f) := by
  apply Subset.antisymm (lrMax_subset_weakLrMax_alphaTail hf)
  intro i hi; by_contra hnot
  rcases exists_lrMax_le_eq hf i with ⟨m, hm_lr, hmi, hfm⟩
  have hne : m ≠ i := fun heq => hnot (heq ▸ hm_lr)
  have hnu : ¬IsUniqueLetter f m := fun hu => hne ((isUniqueLetter_iff.1 hu) i hfm.symm).symm
  have hgm : alphaTail f m = nonUniqueCount f (f i) + 1 := by
    rw [alphaTail_eq_nonUniqueCount_add_delta hf, hfm]; simp [deltaSeq_def, hm_lr, hnu]
  have hgi := alphaTail_of_notMem_lrMax hf hnot
  have hle := (mem_weakLrMax_iff.1 hi) m (lt_of_le_of_ne hmi hne)
  omega

/-- Corollary 20 (component form): for a restricted growth function `f`, `i.succ` is a weak
left-to-right maximum of `alphaMap f` if and only if `i` is a strict left-to-right maximum of
`f`. -/
theorem succ_mem_weakLrMax_alphaMap_iff {n : ℕ} {f : Fin n → ℕ}
    (hf : IsRestrictedGrowth f) (i : Fin n) :
    i.succ ∈ weakLrMax (alphaMap f) ↔ i ∈ lrMax f := by
  rw [lrMax_eq_weakLrMax_alphaTail hf, mem_weakLrMax_iff, mem_weakLrMax_iff]
  refine ⟨fun h j hj => h j.succ (Fin.succ_lt_succ_iff.2 hj), fun h k hk => ?_⟩
  cases k using Fin.cases with
  | zero => simp
  | succ j => exact h j (Fin.succ_lt_succ_iff.1 hk)

/-- Corollary 20: for any restricted growth function `f`, the weak left-to-right maxima of
`alphaMap f` consist of `0` together with the `Fin.succ` images of the strict left-to-right
maxima of `f`. -/
theorem weakLrMax_alphaMap {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f) :
    weakLrMax (alphaMap f) = insert 0 ((lrMax f).image Fin.succ) := by
  ext k
  simp only [mem_insert, mem_image]
  cases k using Fin.cases with
  | zero =>
    simp [mem_weakLrMax_iff]
  | succ i =>
    simp [succ_mem_weakLrMax_alphaMap_iff hf]

private lemma alphaTail_nonUnique_lrMax_eq {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f)
    {A : Finset (Fin n)} (hA : ∀ r, r ∈ A → r ∈ lrMax f ∧ ¬IsUniqueLetter f r)
    {q : Fin n} (hq : q ∈ A) (hdown : ∀ r ∈ lrMax f, ¬IsUniqueLetter f r → r < q → r ∈ A) :
    alphaTail f q = #{r ∈ A | r < q} + 1 := by
  rcases hA q hq with ⟨hq_lr, hq_nu⟩
  rw [alphaTail_eq_nonUniqueCount_add_delta hf]
  have hd : deltaSeq f q = 1 := by simp [deltaSeq_def, hq_lr, hq_nu]
  have heq_set : {r ∈ lrMax f | ¬IsUniqueLetter f r ∧ f r < f q} = {r ∈ A | r < q} := by
    ext r; simp only [mem_filter]
    refine ⟨fun ⟨hlr, hnu, hlt⟩ => ?_, fun ⟨hrA, hlt⟩ => ?_⟩
    · have hrq := (lrMax_lt_iff_apply_lt hlr hq_lr).2 hlt
      exact ⟨hdown r hlr hnu hrq, hrq⟩
    · rcases hA r hrA with ⟨hlr, hnu⟩
      exact ⟨hlr, hnu, (lrMax_lt_iff_apply_lt hlr hq_lr).1 hlt⟩
  rw [hd, nonUniqueCount, heq_set]

private lemma succ_mem_lrMax_alphaMap_iff {n : ℕ} {f : Fin n → ℕ}
    (hf : IsRestrictedGrowth f) (i : Fin n) :
    i.succ ∈ lrMax (alphaMap f) ↔ i ∈ lrMax f ∧ ¬IsUniqueLetter f i := by
  constructor
  · intro hi_lr
    have hi_f := (succ_mem_weakLrMax_alphaMap_iff hf i).1 (lrMax_subset_weakLrMax _ hi_lr)
    refine ⟨hi_f, fun hu => ?_⟩
    have hpos : 0 < alphaTail f i := by simpa using (mem_lrMax_iff.1 hi_lr) 0 (Fin.succ_pos i)
    set C := {q ∈ lrMax f | ¬IsUniqueLetter f q ∧ f q < f i}
    have hgi : alphaTail f i = #C := by
      rw [alphaTail_eq_nonUniqueCount_add_delta hf]; simp [deltaSeq_def, hu, nonUniqueCount, C]
    have hCpos : 0 < #C := hgi ▸ hpos
    have hsub : #C - 1 < #C := Nat.sub_lt hCpos Nat.one_pos
    set q := (C.orderIsoOfFin rfl ⟨#C - 1, hsub⟩).1
    have hqC : q ∈ C := (C.orderIsoOfFin rfl _).2
    have hq_lt : q < i := lt_of_mem_lrMax_of_apply_lt hf (mem_filter.1 hqC).1 (mem_filter.1 hqC).2.2
    have hgq : alphaTail f q = #C := by
      rw [alphaTail_nonUnique_lrMax_eq hf (fun r hr => ⟨(mem_filter.1 hr).1, (mem_filter.1 hr).2.1⟩)
        hqC (fun r hlr hnu hrq => mem_filter.2 ⟨hlr, hnu,
          lt_trans ((lrMax_lt_iff_apply_lt hlr (mem_filter.1 hqC).1).1 hrq)
            (mem_filter.1 hqC).2.2⟩),
        card_filter_lt_orderIso_mk C (#C - 1) hsub]
      omega
    have hlt_map : alphaTail f q < alphaTail f i := by
      simpa using (mem_lrMax_iff.1 hi_lr) q.succ (Fin.succ_lt_succ_iff.2 hq_lt)
    omega
  · rintro ⟨hi_f, hnu⟩
    rw [mem_lrMax_iff]
    have hgi : alphaTail f i = nonUniqueCount f (f i) + 1 := by
      rw [alphaTail_eq_nonUniqueCount_add_delta hf]; simp [deltaSeq_def, hi_f, hnu]
    intro k hk
    cases k using Fin.cases with
    | zero => simp [hgi]
    | succ j =>
      have hfj : f j + 1 ≤ f i := (mem_lrMax_iff.1 hi_f) j (Fin.succ_lt_succ_iff.1 hk)
      simp only [alphaMap_succ, hgi]
      by_cases hj_lr : j ∈ lrMax f
      · rw [alphaTail_of_mem_lrMax hf hj_lr]; exact Nat.lt_succ_of_le (nonUniqueCount_mono f hfj)
      · rw [alphaTail_of_notMem_lrMax hf hj_lr]
        exact Nat.lt_succ_of_le (nonUniqueCount_mono f (le_of_lt hfj))

private lemma isNonStrictLrMax_alphaMap_succ_iff {n : ℕ} {f : Fin n → ℕ}
    (hf : IsRestrictedGrowth f) (i : Fin n) :
    IsNonStrictLrMax (alphaMap f) i.succ ↔ i ∈ lrMax f ∧ IsUniqueLetter f i := by
  rw [isNonStrictLrMax_iff, succ_mem_weakLrMax_alphaMap_iff hf, succ_mem_lrMax_alphaMap_iff hf]
  tauto

/-- For any restricted growth function `f`, `alphaMap f` belongs to `T_{n+1}`. -/
lemma alphaMap_isMergingFreeRGF {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f) :
    IsMergingFreeRGF (alphaMap f) := by
  rw [isMergingFreeRGF_iff, isRestrictedGrowth_iff]
  refine ⟨⟨fun _ => alphaMap_zero f, fun k m hm => ?_⟩, fun k hk hpos => ?_⟩
  · cases k using Fin.cases with
    | zero => rw [alphaMap_zero] at hm; exact (Nat.not_lt_zero m hm).elim
    | succ i =>
      rw [alphaMap_succ] at hm
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact ⟨0, Fin.succ_pos i, alphaMap_zero f⟩
      · set B := {j ∈ lrMax f | ¬IsUniqueLetter f j ∧ j ≤ i}
        have hle_B : alphaTail f i ≤ #B := by
          by_cases hi_lr : i ∈ lrMax f
          · rw [alphaTail_of_mem_lrMax hf hi_lr, nonUniqueCount]
            refine card_le_card fun j hj => mem_filter.2 ⟨(mem_filter.1 hj).1,
              (mem_filter.1 hj).2.1, ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 (mem_filter.1 hj).2.2 with hlt | heq
            · exact le_of_lt (lt_of_mem_lrMax_of_apply_lt hf (mem_filter.1 hj).1 hlt)
            · exact le_of_eq (lrMax_injOn f (mem_filter.1 hj).1 hi_lr heq)
          · rw [alphaTail_of_notMem_lrMax hf hi_lr, nonUniqueCount]
            exact card_le_card fun j hj => mem_filter.2 ⟨(mem_filter.1 hj).1,
              (mem_filter.1 hj).2.1,
              le_of_lt (lt_of_mem_lrMax_of_apply_lt hf (mem_filter.1 hj).1 (mem_filter.1 hj).2.2)⟩
        have hm1 : m - 1 < #B := by omega
        set j₀ := (B.orderIsoOfFin rfl ⟨m - 1, hm1⟩).1
        have hj₀B : j₀ ∈ B := (B.orderIsoOfFin rfl _).2
        have hgj₀ : alphaTail f j₀ = m := by
          rw [alphaTail_nonUnique_lrMax_eq hf
            (fun r hr => ⟨(mem_filter.1 hr).1, (mem_filter.1 hr).2.1⟩) hj₀B
            (fun r hlr hnu hrj => mem_filter.2 ⟨hlr, hnu,
              le_trans (le_of_lt hrj) (mem_filter.1 hj₀B).2.2⟩),
            card_filter_lt_orderIso_mk B (m - 1) hm1]
          omega
        have hj₀_lt : j₀ < i := lt_of_le_of_ne (mem_filter.1 hj₀B).2.2
          fun heq => by rw [heq] at hgj₀; omega
        exact ⟨j₀.succ, Fin.succ_lt_succ_iff.2 hj₀_lt, by simp [hgj₀]⟩
  · cases k using Fin.cases with
    | zero => rw [alphaMap_zero] at hpos; exact (Nat.lt_irrefl 0 hpos).elim
    | succ i =>
      rcases (succ_mem_lrMax_alphaMap_iff hf i).1 hk with ⟨hi_f, hnu⟩
      have hex : ∃ j, f j = f i ∧ j ≠ i := by
        rw [isUniqueLetter_iff] at hnu; push Not at hnu; exact hnu
      rcases hex with ⟨j, hfj, hji⟩
      have hij : i < j := by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact hlt
        · exact (hji rfl).elim
        · exact (ne_of_lt ((mem_lrMax_iff.1 hi_f) j hgt) hfj).elim
      have hj_not : j ∉ lrMax f := fun hj_lr => ne_of_lt ((mem_lrMax_iff.1 hj_lr) i hij) hfj.symm
      have hgi : alphaTail f i = nonUniqueCount f (f i) + 1 := by
        rw [alphaTail_eq_nonUniqueCount_add_delta hf]; simp [deltaSeq_def, hi_f, hnu]
      have hgj : alphaTail f j = nonUniqueCount f (f i) := by
        rw [alphaTail_of_notMem_lrMax hf hj_not, hfj]
      exact ⟨j.succ, Fin.succ_lt_succ_iff.2 hij, by simp [hgi, hgj]⟩

/-! ### Bijectivity of `α` and `β` -/

private lemma not_isNonStrictLrMax_zero {m : ℕ} (h : Fin (m + 1) → ℕ) :
    ¬IsNonStrictLrMax h 0 := by
  rw [isNonStrictLrMax_iff]
  exact fun hh => hh.2 (mem_lrMax_iff.2 fun k hk => (Fin.not_lt_zero k hk).elim)

private lemma betaMap_alphaMap {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f) :
    betaMap (alphaMap f) = f := by
  ext i
  have hd : deltaPrimeSeq (alphaMap f) i.succ = deltaSeq f i := by
    simp only [deltaPrimeSeq_def, deltaSeq_def, succ_mem_lrMax_alphaMap_iff hf]
  have hv : vSeq (alphaMap f) i.succ = uSeq f i := by
    rw [vSeq_def, uSeq_def]
    have himg : (univ.filter fun k : Fin (n + 1) =>
        k < i.succ ∧ IsNonStrictLrMax (alphaMap f) k ∧ alphaMap f k ≤ alphaMap f i.succ) =
      (univ.filter fun j : Fin n =>
        j < i ∧ j ∈ lrMax f ∧ IsUniqueLetter f j ∧ f j < f i).image Fin.succ := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_image]
      cases k using Fin.cases with
      | zero => simp [not_isNonStrictLrMax_zero]
      | succ j =>
        simp only [Fin.succ_inj, exists_eq_right, Fin.succ_lt_succ_iff,
          isNonStrictLrMax_alphaMap_succ_iff hf, alphaMap_succ]
        refine ⟨fun ⟨hj_lt, ⟨hj_lr, hj_u⟩, hle⟩ => ⟨hj_lt, hj_lr, hj_u, ?_⟩,
          fun ⟨hj_lt, hj_lr, hj_u, hlt⟩ => ⟨hj_lt, ⟨hj_lr, hj_u⟩, ?_⟩⟩
        · by_contra hge; push Not at hge
          have hne_val : f i ≠ f j := fun heq =>
            ne_of_lt hj_lt ((isUniqueLetter_iff.1 hj_u) i heq).symm
          have hfi_lt : f i < f j := lt_of_le_of_ne hge hne_val
          have hi_not : i ∉ lrMax f := fun hi_lr =>
            not_lt_of_ge hge ((mem_lrMax_iff.1 hi_lr) j hj_lt)
          rcases exists_lrMax_le_eq hf i with ⟨m, hm_lr, _, hfm⟩
          have hm_nu : ¬IsUniqueLetter f m := fun hu =>
            (fun heq : m = i => hi_not (heq ▸ hm_lr)) ((isUniqueLetter_iff.1 hu) i hfm.symm).symm
          have hstrict : nonUniqueCount f (f i) < nonUniqueCount f (f j) := by
            apply card_lt_card
            rw [ssubset_iff_of_subset (fun r hr => mem_filter.2
              ⟨(mem_filter.1 hr).1, (mem_filter.1 hr).2.1, lt_trans (mem_filter.1 hr).2.2 hfi_lt⟩)]
            exact ⟨m, mem_filter.2 ⟨hm_lr, hm_nu, by omega⟩, by simp [hfm]⟩
          have hgj : alphaTail f j = nonUniqueCount f (f j) := by
            rw [alphaTail_eq_nonUniqueCount_add_delta hf]; simp [deltaSeq_def, hj_u]
          have hgi := alphaTail_of_notMem_lrMax hf hi_not
          omega
        · rw [alphaTail_eq_nonUniqueCount_add_delta hf j,
            alphaTail_eq_nonUniqueCount_add_delta hf i]
          simp only [deltaSeq_def, hj_u, not_true_eq_false, and_false, ↓reduceIte, add_zero]
          exact le_trans (nonUniqueCount_mono f (le_of_lt hlt)) (Nat.le_add_right _ _)
    rw [himg, card_image_of_injective _ (Fin.succ_injective n)]
  have hu_le := uSeq_le_apply hf i
  rw [betaMap_def, alphaMap_succ, alphaTail_def, hv, hd]; omega

private lemma card_lrMax_lt_succ_of_mem_weakLrMax {n : ℕ} {h : Fin (n + 1) → ℕ}
    (hh : IsRestrictedGrowth h) {i : Fin n} (hi : i.succ ∈ weakLrMax h) :
    h i.succ - deltaPrimeSeq h i.succ = #{j : Fin n | j < i ∧ j.succ ∈ lrMax h} := by
  have h0_lr : (0 : Fin (n + 1)) ∈ lrMax h :=
    mem_lrMax_iff.2 fun k hk => (Fin.not_lt_zero k hk).elim
  have hbij : #{q : Fin (n + 1) | q < i.succ ∧ q ∈ lrMax h} =
      #{j : Fin n | j < i ∧ j.succ ∈ lrMax h} + 1 := by
    have hsplit : (univ.filter fun q : Fin (n + 1) => q < i.succ ∧ q ∈ lrMax h) =
        insert 0 ((univ.filter fun j : Fin n => j < i ∧ j.succ ∈ lrMax h).image Fin.succ) := by
      ext q; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
      cases q using Fin.cases with
      | zero => simp [h0_lr]
      | succ _ => simp [Fin.succ_lt_succ_iff]
    rw [hsplit, card_insert_of_notMem (by simp), card_image_of_injective _ (Fin.succ_injective n)]
  by_cases hi_lr : i.succ ∈ lrMax h
  · have hd : deltaPrimeSeq h i.succ = 1 := by simp [deltaPrimeSeq_def, hi_lr]
    have hcard : #{q : Fin (n + 1) | q < i.succ ∧ q ∈ lrMax h} = h i.succ := by
      rw [← card_lrMax_lt_val hh i.succ]; congr 1; ext q
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hq => ⟨hq.2, (lrMax_lt_iff_apply_lt hq.2 hi_lr).1 hq.1⟩,
        fun hq => ⟨(lrMax_lt_iff_apply_lt hq.1 hi_lr).2 hq.2, hq.1⟩⟩
    omega
  · have hd : deltaPrimeSeq h i.succ = 0 := by simp [deltaPrimeSeq_def, hi_lr]
    rcases exists_lrMax_le_eq hh i.succ with ⟨m, hm_lr, hmi, hhm⟩
    have hmlt : m < i.succ := lt_of_le_of_ne hmi fun heq => hi_lr (heq ▸ hm_lr)
    have hsame : (univ.filter fun q : Fin (n + 1) => q < i.succ ∧ q ∈ lrMax h) =
        insert m {q ∈ lrMax h | h q < h m} := by
      ext q; simp only [mem_filter, mem_univ, true_and, mem_insert]
      refine ⟨fun ⟨hq_lt, hq_lr⟩ => ?_, ?_⟩
      · have hle : h q ≤ h m := hhm.symm ▸ (mem_weakLrMax_iff.1 hi) q hq_lt
        exact (eq_or_lt_of_le hle).imp (lrMax_injOn h hq_lr hm_lr) fun hlt => ⟨hq_lr, hlt⟩
      · rintro (rfl | ⟨hq_lr, hlt⟩)
        · exact ⟨hmlt, hm_lr⟩
        · exact ⟨lt_trans ((lrMax_lt_iff_apply_lt hq_lr hm_lr).2 hlt) hmlt, hq_lr⟩
    have hm_not : m ∉ {q ∈ lrMax h | h q < h m} := fun hm' => lt_irrefl _ (mem_filter.1 hm').2
    have hcard : #{q : Fin (n + 1) | q < i.succ ∧ q ∈ lrMax h} = h i.succ + 1 := by
      rw [hsame, card_insert_of_notMem hm_not, card_lrMax_lt_val hh m, hhm]
    omega

private lemma betaMap_of_succ_mem_weakLrMax {n : ℕ} {h : Fin (n + 1) → ℕ}
    (hh : IsRestrictedGrowth h) {i : Fin n} (hi : i.succ ∈ weakLrMax h) :
    betaMap h i = #{j : Fin n | j < i ∧ j.succ ∈ weakLrMax h} := by
  have hv : vSeq h i.succ = #{j : Fin n | j < i ∧ IsNonStrictLrMax h j.succ} := by
    rw [vSeq_def]
    have himg : (univ.filter fun q : Fin (n + 1) =>
        q < i.succ ∧ IsNonStrictLrMax h q ∧ h q ≤ h i.succ) =
      (univ.filter fun j : Fin n => j < i ∧ IsNonStrictLrMax h j.succ).image Fin.succ := by
      ext q; simp only [mem_filter, mem_univ, true_and, mem_image]
      cases q using Fin.cases with
      | zero => simp [not_isNonStrictLrMax_zero]
      | succ j =>
        simp only [Fin.succ_inj, exists_eq_right, Fin.succ_lt_succ_iff]
        exact ⟨fun hq => ⟨hq.1, hq.2.1⟩, fun hq =>
          ⟨hq.1, hq.2, (mem_weakLrMax_iff.1 hi) j.succ (Fin.succ_lt_succ_iff.2 hq.1)⟩⟩
    rw [himg, card_image_of_injective _ (Fin.succ_injective n)]
  have hdp_le : deltaPrimeSeq h i.succ ≤ h i.succ := by
    simp only [deltaPrimeSeq_def]; split_ifs with hlr
    · have h0 := rgf_zero_succ hh; have := (mem_lrMax_iff.1 hlr) 0 (Fin.succ_pos i); omega
    · exact Nat.zero_le _
  have hpart : #{j : Fin n | j < i ∧ j.succ ∈ weakLrMax h} =
      #{j : Fin n | j < i ∧ j.succ ∈ lrMax h} +
        #{j : Fin n | j < i ∧ IsNonStrictLrMax h j.succ} := by
    rw [← card_union_of_disjoint]
    · congr 1; ext j; simp only [mem_filter, mem_univ, true_and, mem_union, isNonStrictLrMax_iff]
      exact ⟨fun hj => if hlr : j.succ ∈ lrMax h then Or.inl ⟨hj.1, hlr⟩
        else Or.inr ⟨hj.1, hj.2, hlr⟩, fun hj =>
        hj.elim (fun h₁ => ⟨h₁.1, lrMax_subset_weakLrMax h h₁.2⟩) fun h₂ => ⟨h₂.1, h₂.2.1⟩⟩
    · rw [disjoint_filter]; exact fun _ _ h₁ h₂ => (isNonStrictLrMax_iff.1 h₂.2).2 h₁.2
  have hsub := card_lrMax_lt_succ_of_mem_weakLrMax hh hi
  rw [betaMap_def, hv, hpart]; omega

private lemma exists_succ_lrMax_of_notMem_weakLrMax {n : ℕ} {h : Fin (n + 1) → ℕ}
    (hh : IsRestrictedGrowth h) {i : Fin n} (hi : i.succ ∉ weakLrMax h) :
    ∃ m : Fin n, m < i ∧ m.succ ∈ lrMax h ∧ h m.succ = h i.succ + 1 ∧
      vSeq h m.succ = vSeq h i.succ ∧ betaMap h i = betaMap h m := by
  have hex : ∃ r < i.succ, h i.succ < h r := by
    rw [mem_weakLrMax_iff] at hi; push Not at hi; exact hi
  rcases hex with ⟨r, hri, hlt⟩
  have hex_succ : ∃ s < i.succ, h s = h i.succ + 1 := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hgt
    · exact ⟨r, hri, heq.symm⟩
    · rcases rgf_prev hh hgt with ⟨s, hsr, hhs⟩
      exact ⟨s, lt_trans hsr hri, hhs⟩
  rcases hex_succ with ⟨s, hsi, hhs⟩
  rcases exists_lrMax_le_eq hh s with ⟨k, hk_lr, hks, hhk⟩
  have hk_lt : k < i.succ := lt_of_le_of_lt hks hsi
  have hk_val : h k = h i.succ + 1 := hhk.trans hhs
  have hk_ne0 : k ≠ 0 := by rintro rfl; have := rgf_zero_succ hh; omega
  obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hk_ne0
  have hv_eq : vSeq h m.succ = vSeq h i.succ := by
    rw [vSeq_def, vSeq_def]; congr 1; ext q; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hq_lt, hq_ns, _⟩ => ?_, fun ⟨_, hq_ns, _⟩ => ?_⟩
    · have := (mem_lrMax_iff.1 hk_lr) q hq_lt; exact ⟨lt_trans hq_lt hk_lt, hq_ns, by omega⟩
    · have hq_lt : q < m.succ := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact (isNonStrictLrMax_iff.1 hq_ns).2 hk_lr
        · have := (mem_weakLrMax_iff.1 (isNonStrictLrMax_iff.1 hq_ns).1) m.succ hgt; omega
      exact ⟨hq_lt, hq_ns, by omega⟩
  refine ⟨m, Fin.succ_lt_succ_iff.1 hk_lt, hk_lr, hk_val, hv_eq, ?_⟩
  have hi_nlr : i.succ ∉ lrMax h := fun hlr => hi (lrMax_subset_weakLrMax h hlr)
  rw [betaMap_def, betaMap_def, hk_val, hv_eq]
  simp only [deltaPrimeSeq_def, hi_nlr, ↓reduceIte, hk_lr]; omega

private lemma betaMap_isRestrictedGrowth {n : ℕ} {h : Fin (n + 1) → ℕ}
    (hh : IsMergingFreeRGF h) : IsRestrictedGrowth (betaMap h) := by
  have hrgf := (isMergingFreeRGF_iff.1 hh).1
  rw [isRestrictedGrowth_iff]
  refine ⟨fun hn => ?_, fun i val hval => ?_⟩
  · have h0w : (⟨0, hn⟩ : Fin n).succ ∈ weakLrMax h := by
      rw [mem_weakLrMax_iff]; intro k hk
      cases k using Fin.cases with
      | zero => rw [rgf_zero_succ hrgf]; exact Nat.zero_le _
      | succ j => exact (Nat.not_lt_zero j.1 (Fin.succ_lt_succ_iff.1 hk)).elim
    rw [betaMap_of_succ_mem_weakLrMax hrgf h0w]
    have hemp : (univ.filter fun j : Fin n => j < ⟨0, hn⟩ ∧ j.succ ∈ weakLrMax h) = ∅ := by
      ext j; simp [Fin.lt_def]
    exact card_eq_zero.2 hemp
  · have hex_w : ∃ m : Fin n, m ≤ i ∧ m.succ ∈ weakLrMax h ∧ betaMap h m = betaMap h i := by
      by_cases hi : i.succ ∈ weakLrMax h
      · exact ⟨i, le_rfl, hi, rfl⟩
      · rcases exists_succ_lrMax_of_notMem_weakLrMax hrgf hi with ⟨m, hm_lt, hm_lr, _, _, hbm⟩
        exact ⟨m, le_of_lt hm_lt, lrMax_subset_weakLrMax h hm_lr, hbm.symm⟩
    rcases hex_w with ⟨m, hmi, hm_w, hbm⟩
    rw [← hbm, betaMap_of_succ_mem_weakLrMax hrgf hm_w] at hval
    set A := univ.filter fun j : Fin n => j < m ∧ j.succ ∈ weakLrMax h
    set j₀ := (A.orderIsoOfFin rfl ⟨val, hval⟩).1
    have hj₀A : j₀ ∈ A := (A.orderIsoOfFin rfl _).2
    have hbj₀ : betaMap h j₀ = val := by
      rw [betaMap_of_succ_mem_weakLrMax hrgf (mem_filter.1 hj₀A).2.2]
      have heq_set : (univ.filter fun j : Fin n => j < j₀ ∧ j.succ ∈ weakLrMax h) =
          {r ∈ A | r < j₀} := by
        ext r; simp only [A, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨hlt, hw⟩ => ⟨⟨lt_trans hlt (mem_filter.1 hj₀A).2.1, hw⟩, hlt⟩,
          fun ⟨⟨_, hw⟩, hlt⟩ => ⟨hlt, hw⟩⟩
      rw [heq_set, card_filter_lt_orderIso_mk A val hval]
    exact ⟨j₀, lt_of_lt_of_le (mem_filter.1 hj₀A).2.1 hmi, hbj₀⟩

private lemma alphaMap_betaMap {n : ℕ} {h : Fin (n + 1) → ℕ} (hh : IsMergingFreeRGF h) :
    alphaMap (betaMap h) = h := by
  rcases isMergingFreeRGF_iff.1 hh with ⟨hrgf, hmf⟩
  set f := betaMap h
  have hf : IsRestrictedGrowth f := betaMap_isRestrictedGrowth hh
  have hW_strict : ∀ {a b : Fin n}, a.succ ∈ weakLrMax h → b.succ ∈ weakLrMax h → a < b →
      f a < f b := by
    intro a b ha hb hab
    rw [show f a = betaMap h a from rfl, show f b = betaMap h b from rfl,
      betaMap_of_succ_mem_weakLrMax hrgf ha, betaMap_of_succ_mem_weakLrMax hrgf hb]
    apply card_lt_card
    rw [ssubset_iff_of_subset (fun j hj => mem_filter.2 ⟨mem_univ _,
      lt_trans (mem_filter.1 hj).2.1 hab, (mem_filter.1 hj).2.2⟩)]
    exact ⟨a, mem_filter.2 ⟨mem_univ _, hab, ha⟩, by simp⟩
  have hlr_f : ∀ i : Fin n, i ∈ lrMax f ↔ i.succ ∈ weakLrMax h := by
    intro i; refine ⟨fun hi_lr => ?_, fun hi_w => mem_lrMax_iff.2 fun j hj => ?_⟩
    · by_contra hi_nw
      rcases exists_succ_lrMax_of_notMem_weakLrMax hrgf hi_nw with ⟨m, hm_lt, _, _, _, hbm⟩
      exact ne_of_lt ((mem_lrMax_iff.1 hi_lr) m hm_lt) hbm.symm
    · by_cases hj_w : j.succ ∈ weakLrMax h
      · exact hW_strict hj_w hi_w hj
      · rcases exists_succ_lrMax_of_notMem_weakLrMax hrgf hj_w with ⟨m, hm_lt, hm_lr, _, _, hbm⟩
        rw [show f j = f m from hbm]
        exact hW_strict (lrMax_subset_weakLrMax h hm_lr) hi_w (lt_trans hm_lt hj)
  have hnu_f : ∀ m : Fin n, m ∈ lrMax f → (¬IsUniqueLetter f m ↔ m.succ ∈ lrMax h) := by
    intro m hm_lr
    have hm_w := (hlr_f m).1 hm_lr
    refine ⟨fun hnu => ?_, fun hm_slr => ?_⟩
    · rw [isUniqueLetter_iff] at hnu; push Not at hnu
      rcases hnu with ⟨j, hfj, hjm⟩
      have hj_nw : j.succ ∉ weakLrMax h := fun hj_w =>
        (lt_or_gt_of_ne hjm).elim (fun hlt => ne_of_lt (hW_strict hj_w hm_w hlt) hfj)
          fun hgt => ne_of_lt (hW_strict hm_w hj_w hgt) hfj.symm
      rcases exists_succ_lrMax_of_notMem_weakLrMax hrgf hj_nw with ⟨m', _, hm'_lr, _, _, hbm'⟩
      have hmm' := lrMax_injOn f ((hlr_f m').2 (lrMax_subset_weakLrMax h hm'_lr)) hm_lr
        (hbm'.symm.trans hfj)
      exact hmm' ▸ hm'_lr
    · have h0 := rgf_zero_succ hrgf
      have hpos : 0 < h m.succ := by have := (mem_lrMax_iff.1 hm_slr) 0 (Fin.succ_pos m); omega
      rcases hmf m.succ hm_slr hpos with ⟨l, hl_gt, hl_eq⟩
      obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (lt_trans (Fin.succ_pos m) hl_gt))
      have hj_nw : j.succ ∉ weakLrMax h := fun hj_w => by
        have := (mem_weakLrMax_iff.1 hj_w) m.succ hl_gt; omega
      rcases exists_succ_lrMax_of_notMem_weakLrMax hrgf hj_nw with
        ⟨m', _, hm'_lr, hm'_val, _, hbm'⟩
      have hm'_eq := Fin.succ_injective _ (lrMax_injOn h hm'_lr hm_slr (by omega))
      subst hm'_eq
      exact fun hu => ne_of_gt (Fin.succ_lt_succ_iff.1 hl_gt) ((isUniqueLetter_iff.1 hu) j hbm')
  have hu_eq : ∀ i : Fin n, i.succ ∈ weakLrMax h → uSeq f i = vSeq h i.succ := by
    intro i hi_w
    rw [uSeq_eq_filter_lrMax hf, vSeq_def]
    have himg : (univ.filter fun q : Fin (n + 1) =>
        q < i.succ ∧ IsNonStrictLrMax h q ∧ h q ≤ h i.succ) =
      ({j ∈ lrMax f | IsUniqueLetter f j ∧ f j < f i}).image Fin.succ := by
      ext q; simp only [mem_filter, mem_univ, true_and, mem_image]
      cases q using Fin.cases with
      | zero => simp [not_isNonStrictLrMax_zero]
      | succ j =>
        simp only [Fin.succ_inj, exists_eq_right, Fin.succ_lt_succ_iff, isNonStrictLrMax_iff]
        refine ⟨fun ⟨hj_lt, ⟨hj_w, hj_nlr⟩, _⟩ => ?_, fun ⟨hj_lr, hj_u, hlt⟩ => ?_⟩
        · have hj_lr := (hlr_f j).2 hj_w
          exact ⟨hj_lr, by_contra fun hnu => hj_nlr ((hnu_f j hj_lr).1 hnu),
            hW_strict hj_w hi_w hj_lt⟩
        · have hj_lt := (lrMax_lt_iff_apply_lt hj_lr ((hlr_f i).2 hi_w)).2 hlt
          exact ⟨hj_lt, ⟨(hlr_f j).1 hj_lr, fun hslr => ((hnu_f j hj_lr).2 hslr) hj_u⟩,
            (mem_weakLrMax_iff.1 hi_w) j.succ (Fin.succ_lt_succ_iff.2 hj_lt)⟩
    rw [himg, card_image_of_injective _ (Fin.succ_injective n)]
  ext k
  cases k using Fin.cases with
  | zero => rw [alphaMap_zero, rgf_zero_succ hrgf]
  | succ i =>
    simp only [alphaMap_succ, alphaTail_def]
    have hd_eq : deltaSeq f i = deltaPrimeSeq h i.succ := by
      by_cases hi_lr : i ∈ lrMax f
      · simp only [deltaSeq_def, deltaPrimeSeq_def, hi_lr, true_and, hnu_f i hi_lr]
      · have hi_nlr : i.succ ∉ lrMax h := fun hslr =>
          hi_lr ((hlr_f i).2 (lrMax_subset_weakLrMax h hslr))
        simp [deltaSeq_def, deltaPrimeSeq_def, hi_lr, hi_nlr]
    have huv_all : uSeq f i = vSeq h i.succ := by
      by_cases hi_w : i.succ ∈ weakLrMax h
      · exact hu_eq i hi_w
      · rcases exists_succ_lrMax_of_notMem_weakLrMax hrgf hi_w with ⟨m, _, hm_lr, _, hv_m, hbm⟩
        have hfm : f i = f m := hbm
        have hu_fm : uSeq f i = uSeq f m := by
          rw [uSeq_eq_filter_lrMax hf, uSeq_eq_filter_lrMax hf, hfm]
        rw [hu_fm, hu_eq m (lrMax_subset_weakLrMax h hm_lr), hv_m]
    have hdp_le : deltaPrimeSeq h i.succ ≤ h i.succ := by
      simp only [deltaPrimeSeq_def]; split_ifs with hslr
      · have h0 := rgf_zero_succ hrgf; have := (mem_lrMax_iff.1 hslr) 0 (Fin.succ_pos i); omega
      · exact Nat.zero_le _
    have hf_def : f i = h i.succ + vSeq h i.succ - deltaPrimeSeq h i.succ := betaMap_def h i
    rw [hf_def, huv_all, hd_eq]; omega

/-- Explicit bijection `α : RGF(n) ≃ T_{n+1}` with inverse `β`. -/
def rgfEquivMergingFreeRGFSucc (n : ℕ) :
    {f : Fin n → ℕ // IsRestrictedGrowth f} ≃ {g : Fin (n + 1) → ℕ // IsMergingFreeRGF g} where
  toFun f := ⟨alphaMap f.1, alphaMap_isMergingFreeRGF f.2⟩
  invFun g := ⟨betaMap g.1, betaMap_isRestrictedGrowth g.2⟩
  left_inv f := Subtype.ext (betaMap_alphaMap f.2)
  right_inv g := Subtype.ext (alphaMap_betaMap g.2)

@[simp]
lemma rgfEquivMergingFreeRGFSucc_apply_coe {n : ℕ}
    (f : {f : Fin n → ℕ // IsRestrictedGrowth f}) :
    (rgfEquivMergingFreeRGFSucc n f).1 = alphaMap f.1 := by
  simp [rgfEquivMergingFreeRGFSucc]

@[simp]
lemma rgfEquivMergingFreeRGFSucc_symm_apply_coe {n : ℕ}
    (g : {g : Fin (n + 1) → ℕ // IsMergingFreeRGF g}) :
    ((rgfEquivMergingFreeRGFSucc n).symm g).1 = betaMap g.1 := by
  simp [rgfEquivMergingFreeRGFSucc]

/-- Explicit bijection between `Combinatorics.RestrictedGrowthSeq n` and merging-free restricted
growth functions `T_{n+1}`, bridging via `rgfEquivMergingFreeRGFSucc`. -/
def restrictedGrowthSeqEquivMergingFreeRGFSucc (n : ℕ) :
    Combinatorics.RestrictedGrowthSeq n ≃ {g : Fin (n + 1) → ℕ // IsMergingFreeRGF g} where
  toFun π := rgfEquivMergingFreeRGFSucc n ⟨π, π.isRestrictedGrowth⟩
  invFun g :=
    let f := (rgfEquivMergingFreeRGFSucc n).symm g
    ⟨f.1, f.2⟩
  left_inv π := by
    apply DFunLike.ext
    intro i
    exact congrFun
      (congrArg Subtype.val ((rgfEquivMergingFreeRGFSucc n).left_inv ⟨π, π.isRestrictedGrowth⟩))
      i
  right_inv g := (rgfEquivMergingFreeRGFSucc n).right_inv g

@[simp]
lemma restrictedGrowthSeqEquivMergingFreeRGFSucc_apply_coe {n : ℕ}
    (π : Combinatorics.RestrictedGrowthSeq n) :
    (restrictedGrowthSeqEquivMergingFreeRGFSucc n π).1 = alphaMap π := by
  simp [restrictedGrowthSeqEquivMergingFreeRGFSucc]

@[simp]
lemma restrictedGrowthSeqEquivMergingFreeRGFSucc_symm_apply_coe {n : ℕ}
    (g : {g : Fin (n + 1) → ℕ // IsMergingFreeRGF g}) :
    ((restrictedGrowthSeqEquivMergingFreeRGFSucc n).symm g : Fin n → ℕ) = betaMap g.1 := by
  simp [restrictedGrowthSeqEquivMergingFreeRGFSucc]

/-- Merging-free set partitions of `Fin (n + 1)` are enumerated by `Nat.bell n`. -/
theorem card_mergingFree_succ (n : ℕ) :
    Fintype.card {P : SetPartition (n + 1) // IsMergingFree P} = Nat.bell n := by
  have heq : {P : SetPartition (n + 1) // IsMergingFree P} ≃ SetPartition n :=
    ((mergingFreeEquivMergingFreeRGF (n + 1)).trans (rgfEquivMergingFreeRGFSucc n).symm).trans
      (setPartitionEquivRGF n).symm
  rw [Fintype.card_congr heq, Finpartition.card_finpartition]; simp

/-! ### Enumeration of Restricted Growth Functions with `u = 0` -/

/-- The number `l_n` of restricted growth functions `f` over `Fin n` with `uSeq f = 0`. -/
def zeroUCount (n : ℕ) : ℕ :=
  Fintype.card {f : {f : Fin n → ℕ // IsRestrictedGrowth f} // ∀ i, uSeq f.1 i = 0}

lemma zeroUCount_def (n : ℕ) :
    zeroUCount n =
      Fintype.card {f : {f : Fin n → ℕ // IsRestrictedGrowth f} // ∀ i, uSeq f.1 i = 0} := by
  rw [zeroUCount]

/-- Base value `l_0 = 1`. -/
theorem zeroUCount_zero : zeroUCount 0 = 1 := by
  rw [zeroUCount_def, Fintype.card_eq_one_iff]
  have hrgf : IsRestrictedGrowth (Fin.elim0 : Fin 0 → ℕ) :=
    isRestrictedGrowth_iff.2 ⟨fun h => (Nat.not_lt_zero 0 h).elim, fun i => i.elim0⟩
  refine ⟨⟨⟨Fin.elim0, hrgf⟩, fun i => i.elim0⟩, fun x => ?_⟩
  apply Subtype.ext; apply Subtype.ext; ext i; exact i.elim0

/-- Base value `l_1 = 1`. -/
theorem zeroUCount_one : zeroUCount 1 = 1 := by
  rw [zeroUCount_def, Fintype.card_eq_one_iff]
  have hrgf : IsRestrictedGrowth (fun _ : Fin 1 => 0) :=
    isRestrictedGrowth_iff.2 ⟨fun _ => rfl, fun _ m hm => (Nat.not_lt_zero m hm).elim⟩
  refine ⟨⟨⟨fun _ => 0, hrgf⟩, fun i => by simp [uSeq_def]⟩, fun x => ?_⟩
  apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i
  exact rgf_zero x.1.2 Nat.one_pos

/-- Boundary witness at `n = 1`: `zeroUCount 1 = 1 ≠ 0` (the empty sum over `Icc 1 0`). -/
theorem zeroUCount_one_ne_sum :
    zeroUCount 1 ≠ ∑ k ∈ Finset.Icc 1 (1 - 1), Nat.choose (1 - 1) k * zeroUCount (1 - k - 1) := by
  rw [zeroUCount_one]; simp

private lemma forall_uSeq_eq_zero_iff {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f) :
    (∀ i, uSeq f i = 0) ↔ ∀ j : Fin n, IsUniqueLetter f j → ∀ i : Fin n, f i ≤ f j := by
  refine ⟨fun hu j hj_u i => ?_, fun h i => ?_⟩
  · have hj_lr : j ∈ lrMax f := (mem_lrMax_rgf_iff hf j).2 fun q hqj hfq =>
      ne_of_lt hqj ((isUniqueLetter_iff.1 hj_u) q hfq)
    by_contra hlt; push Not at hlt
    have hpos : 0 < uSeq f i := by
      rw [uSeq_eq_filter_lrMax hf]
      exact card_pos.2 ⟨j, mem_filter.2 ⟨hj_lr, hj_u, hlt⟩⟩
    exact absurd (hu i) (ne_of_gt hpos)
  · rw [uSeq_eq_filter_lrMax hf, card_eq_zero, filter_eq_empty_iff]
    exact fun j _ hj => not_lt_of_ge (h j hj.1 i) hj.2

/-- A set partition `P` has `uSeq (canonicalForm P) = 0` everywhere if and only if every block
strictly preceding the last block in `sortedBlocks P` has cardinality at least `2`. -/
theorem forall_uSeq_canonicalForm_eq_zero_iff {n : ℕ} (P : SetPartition n) :
    (∀ i, uSeq (canonicalForm P) i = 0) ↔
      ∀ m₁ ∈ blockMins P, ∀ m₂ ∈ blockMins P, m₁ < m₂ → 2 ≤ #(P.part m₁) := by
  rw [forall_uSeq_eq_zero_iff (canonicalForm_isRestrictedGrowth P)]
  refine ⟨fun h m₁ hm₁ m₂ hm₂ hlt => ?_, fun h j hj_u i => ?_⟩
  · by_contra hlt2
    have hcard1 : #(P.part m₁) = 1 := by
      have hpos : 0 < #(P.part m₁) := (P.part_nonempty.2 (mem_univ m₁)).card_pos
      omega
    rcases card_eq_one.1 hcard1 with ⟨a, ha⟩
    have hm₁_eq : m₁ = a := mem_singleton.1 (ha ▸ P.mem_part_self.2 (mem_univ m₁))
    subst hm₁_eq
    have hu : IsUniqueLetter (canonicalForm P) m₁ :=
      (isUniqueLetter_canonicalForm_iff P m₁).2 ha
    have hcf_lt : canonicalForm P m₁ < canonicalForm P m₂ := by
      rw [canonicalForm_lt_iff, (minPart_eq_self_iff P m₁).2 hm₁, (minPart_eq_self_iff P m₂).2 hm₂]
      exact hlt
    exact not_lt_of_ge (h m₁ hu m₂) hcf_lt
  · have hpart_j : P.part j = {j} := (isUniqueLetter_canonicalForm_iff P j).1 hj_u
    have hj_bm : j ∈ blockMins P := mem_blockMins_iff.2 fun y hy => by
      rw [hpart_j, mem_singleton] at hy; exact le_of_eq hy.symm
    by_contra hgt; push Not at hgt
    rw [canonicalForm_lt_iff, (minPart_eq_self_iff P j).2 hj_bm] at hgt
    have hge2 := h j hj_bm _ (partMin_mem_blockMins P i) hgt
    rw [hpart_j, card_singleton] at hge2
    omega

private def expandZeroU {m r : ℕ} (S : Finset (Fin m)) (hr : #(Sᶜ) = r) (g : Fin r → ℕ) :
    Fin (m + 1) → ℕ :=
  Fin.cases 0 fun i => if hi : i ∈ Sᶜ then g (((Sᶜ).orderIsoOfFin hr).symm ⟨i, hi⟩) + 1 else 0

private def shrinkZeroU {m r : ℕ} (S : Finset (Fin m)) (hr : #(Sᶜ) = r) (f : Fin (m + 1) → ℕ) :
    Fin r → ℕ := fun a => f (((Sᶜ).orderIsoOfFin hr a).1).succ - 1

private lemma expandZeroU_succ_of_mem_compl {m r : ℕ} (S : Finset (Fin m)) (hr : #(Sᶜ) = r)
    (g : Fin r → ℕ) {i : Fin m} (hi : i ∈ Sᶜ) :
    expandZeroU S hr g i.succ = g (((Sᶜ).orderIsoOfFin hr).symm ⟨i, hi⟩) + 1 := by
  simp only [expandZeroU, Fin.cases_succ]; split_ifs; rfl

private lemma expandZeroU_succ_of_notMem_compl {m r : ℕ} (S : Finset (Fin m)) (hr : #(Sᶜ) = r)
    (g : Fin r → ℕ) {i : Fin m} (hi : i ∉ Sᶜ) : expandZeroU S hr g i.succ = 0 := by
  simp only [expandZeroU, Fin.cases_succ]; split_ifs; rfl

private lemma expandZeroU_succ_orderIso {m r : ℕ} (S : Finset (Fin m)) (hr : #(Sᶜ) = r)
    (g : Fin r → ℕ) (a : Fin r) :
    expandZeroU S hr g (((Sᶜ).orderIsoOfFin hr a).1).succ = g a + 1 := by
  let φ := (Sᶜ).orderIsoOfFin hr
  rw [expandZeroU_succ_of_mem_compl S hr g (φ a).2]
  have hsub : (⟨(φ a).1, (φ a).2⟩ : ↥(Sᶜ)) = φ a := rfl
  rw [hsub, φ.symm_apply_apply]

private lemma shrinkZeroU_expandZeroU {m r : ℕ} (S : Finset (Fin m)) (hr : #(Sᶜ) = r)
    (g : Fin r → ℕ) : shrinkZeroU S hr (expandZeroU S hr g) = g := by
  ext a; rw [shrinkZeroU, expandZeroU_succ_orderIso]; omega

private lemma filter_expandZeroU_eq {m r : ℕ} (S : Finset (Fin m)) (hr : #(Sᶜ) = r)
    (g : Fin r → ℕ) : (univ.filter fun i : Fin m => expandZeroU S hr g i.succ = 0) = S := by
  ext i; simp only [mem_filter, mem_univ, true_and]
  by_cases hi : i ∈ Sᶜ
  · rw [expandZeroU_succ_of_mem_compl S hr g hi]
    exact ⟨fun h => (Nat.succ_ne_zero _ h).elim, fun hiS => ((mem_compl.1 hi) hiS).elim⟩
  · rw [expandZeroU_succ_of_notMem_compl S hr g hi]
    exact ⟨fun _ => not_not.1 (mt mem_compl.2 hi), fun _ => rfl⟩

private lemma expandZeroU_shrinkZeroU {m r : ℕ} (S : Finset (Fin m)) (hr : #(Sᶜ) = r)
    {f : Fin (m + 1) → ℕ} (hf0 : f 0 = 0)
    (hS : (univ.filter fun i : Fin m => f i.succ = 0) = S) :
    expandZeroU S hr (shrinkZeroU S hr f) = f := by
  ext x; cases x using Fin.cases with
  | zero => exact hf0.symm
  | succ i =>
    by_cases hi : i ∈ Sᶜ
    · rw [expandZeroU_succ_of_mem_compl S hr _ hi, shrinkZeroU]
      have hval : (((Sᶜ).orderIsoOfFin hr) (((Sᶜ).orderIsoOfFin hr).symm ⟨i, hi⟩)).1 = i :=
        congrArg Subtype.val (((Sᶜ).orderIsoOfFin hr).apply_symm_apply ⟨i, hi⟩)
      rw [hval]
      have hne0 : f i.succ ≠ 0 := fun hz => (mem_compl.1 hi) (hS ▸ mem_filter.2 ⟨mem_univ i, hz⟩)
      omega
    · rw [expandZeroU_succ_of_notMem_compl S hr _ hi]
      have hiS : i ∈ S := not_not.1 (mt mem_compl.2 hi)
      rw [← hS, mem_filter] at hiS; exact hiS.2.symm

private lemma expandZeroU_isRestrictedGrowth {m r : ℕ} (S : Finset (Fin m)) (hr : #(Sᶜ) = r)
    {g : Fin r → ℕ} (hg : IsRestrictedGrowth g) :
    IsRestrictedGrowth (expandZeroU S hr g) := by
  let φ := (Sᶜ).orderIsoOfFin hr
  rw [isRestrictedGrowth_iff]; refine ⟨fun _ => rfl, fun y val hval => ?_⟩
  cases y using Fin.cases with
  | zero => exact (Nat.not_lt_zero val hval).elim
  | succ i =>
    rcases Nat.eq_zero_or_pos val with rfl | hpos
    · exact ⟨0, Fin.succ_pos i, rfl⟩
    · by_cases hi : i ∈ Sᶜ
      · rw [expandZeroU_succ_of_mem_compl S hr g hi] at hval
        have hlt_g : val - 1 < g (φ.symm ⟨i, hi⟩) := by dsimp only [φ]; omega
        rcases rgf_prev hg hlt_g with ⟨a, ha_lt, hga⟩
        have ha_lt_i : (φ a).1 < i := by
          have : φ a < ⟨i, hi⟩ := by simpa using φ.lt_iff_lt.2 ha_lt
          exact this
        refine ⟨(φ a).1.succ, Fin.succ_lt_succ_iff.2 ha_lt_i, ?_⟩
        dsimp only [φ]; rw [expandZeroU_succ_orderIso, hga]; omega
      · rw [expandZeroU_succ_of_notMem_compl S hr g hi] at hval
        exact (Nat.not_lt_zero val hval).elim

private lemma shrinkZeroU_isRestrictedGrowth {m r : ℕ} (S : Finset (Fin m)) (hr : #(Sᶜ) = r)
    {f : Fin (m + 1) → ℕ} (hf : IsRestrictedGrowth f)
    (hS : (univ.filter fun i : Fin m => f i.succ = 0) = S) :
    IsRestrictedGrowth (shrinkZeroU S hr f) := by
  let φ := (Sᶜ).orderIsoOfFin hr
  have hf0 : f 0 = 0 := rgf_zero_succ hf
  rw [isRestrictedGrowth_iff]; refine ⟨fun hr0 => ?_, fun b val hval => ?_⟩
  · simp only [shrinkZeroU]; by_contra hne0
    have hgt1 : 1 < f (φ ⟨0, hr0⟩).1.succ := by dsimp only [φ]; omega
    rcases rgf_prev hf hgt1 with ⟨x, hx_lt, hfx⟩
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (by rintro rfl; omega : x ≠ 0)
    have hj_sc : j ∈ Sᶜ := mem_compl.2 fun hjS => by rw [← hS, mem_filter] at hjS; omega
    have hlt_fin : φ.symm ⟨j, hj_sc⟩ < ⟨0, hr0⟩ := by
      rw [← φ.lt_iff_lt, φ.apply_symm_apply]; exact Fin.succ_lt_succ_iff.1 hx_lt
    exact Nat.not_lt_zero _ hlt_fin
  · simp only [shrinkZeroU] at hval
    have hlt_f : val + 1 < f (φ b).1.succ := by dsimp only [φ]; omega
    rcases rgf_prev hf hlt_f with ⟨x, hx_lt, hfx⟩
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (by rintro rfl; omega : x ≠ 0)
    have hj_sc : j ∈ Sᶜ := mem_compl.2 fun hjS => by rw [← hS, mem_filter] at hjS; omega
    refine ⟨φ.symm ⟨j, hj_sc⟩, ?_, ?_⟩
    · rw [← φ.lt_iff_lt, φ.apply_symm_apply]; exact Fin.succ_lt_succ_iff.1 hx_lt
    · simp only [shrinkZeroU]
      have hap : (φ (φ.symm ⟨j, hj_sc⟩)).1 = j := congrArg Subtype.val (φ.apply_symm_apply _)
      dsimp only [φ] at hap ⊢; rw [hap, hfx]; omega

private lemma expandZeroU_zeroU_iff {m r : ℕ} {S : Finset (Fin m)} (hSne : S.Nonempty)
    (hr : #(Sᶜ) = r) {g : Fin r → ℕ} (hg : IsRestrictedGrowth g) :
    (∀ i, uSeq (expandZeroU S hr g) i = 0) ↔ ∀ a, uSeq g a = 0 := by
  let f := expandZeroU S hr g
  have hf : IsRestrictedGrowth f := expandZeroU_isRestrictedGrowth S hr hg
  let φ := (Sᶜ).orderIsoOfFin hr
  rw [forall_uSeq_eq_zero_iff hf, forall_uSeq_eq_zero_iff hg]
  rcases hSne with ⟨s₀, hs₀⟩
  have hfs₀ : f s₀.succ = 0 :=
    expandZeroU_succ_of_notMem_compl S hr g (fun hc => (mem_compl.1 hc) hs₀)
  have hf0 : f 0 = 0 := rfl
  have hnot_u0 : ∀ x : Fin (m + 1), f x = 0 → ¬IsUniqueLetter f x := fun x hx hu => by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Fin.succ_ne_zero s₀ ((isUniqueLetter_iff.1 hu) s₀.succ (hfs₀.trans hf0.symm))
    · exact hx0 ((isUniqueLetter_iff.1 hu) 0 (hf0.trans hx.symm)).symm
  have hu_iff : ∀ a : Fin r, IsUniqueLetter f (φ a).1.succ ↔ IsUniqueLetter g a := by
    intro a; rw [isUniqueLetter_iff, isUniqueLetter_iff]
    refine ⟨fun hu b hgb => ?_, fun hu y hfy => ?_⟩
    · have hfb : f (φ b).1.succ = f (φ a).1.succ := by
        rw [show f (φ b).1.succ = g b + 1 from expandZeroU_succ_orderIso S hr g b,
          show f (φ a).1.succ = g a + 1 from expandZeroU_succ_orderIso S hr g a, hgb]
      exact φ.injective (Subtype.ext (Fin.succ_injective _ (hu (φ b).1.succ hfb)))
    · have hfa : f (φ a).1.succ = g a + 1 := expandZeroU_succ_orderIso S hr g a
      obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (by rintro rfl; omega : y ≠ 0)
      have hj_sc : j ∈ Sᶜ := by
        by_contra hj_nsc
        have hfj0 : f j.succ = 0 := expandZeroU_succ_of_notMem_compl S hr g hj_nsc
        omega
      let b := φ.symm ⟨j, hj_sc⟩
      have hjb : (φ b).1 = j := congrArg Subtype.val (φ.apply_symm_apply ⟨j, hj_sc⟩)
      have hfb : f j.succ = g b + 1 := by
        rw [← hjb]; exact expandZeroU_succ_orderIso S hr g b
      have hba : b = a := hu b (by omega)
      subst hba; rw [hjb]
  refine ⟨fun h a ha b => ?_, fun h x hx y => ?_⟩
  · have hle := h (φ a).1.succ ((hu_iff a).2 ha) (φ b).1.succ
    rw [show f (φ b).1.succ = g b + 1 from expandZeroU_succ_orderIso S hr g b,
      show f (φ a).1.succ = g a + 1 from expandZeroU_succ_orderIso S hr g a] at hle
    omega
  · have hx_pos : f x ≠ 0 := fun hz => hnot_u0 x hz hx
    have hx_ne0 : x ≠ 0 := by rintro rfl; exact hx_pos hf0
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hx_ne0
    have hi_sc : i ∈ Sᶜ := by
      by_contra hi_nsc; exact hx_pos (expandZeroU_succ_of_notMem_compl S hr g hi_nsc)
    let a := φ.symm ⟨i, hi_sc⟩
    have hia : (φ a).1 = i := congrArg Subtype.val (φ.apply_symm_apply ⟨i, hi_sc⟩)
    rw [← hia] at hx ⊢
    have ha := (hu_iff a).1 hx
    rw [show f (φ a).1.succ = g a + 1 from expandZeroU_succ_orderIso S hr g a]
    cases y using Fin.cases with
    | zero => exact Nat.zero_le _
    | succ j =>
      by_cases hj_sc : j ∈ Sᶜ
      · let b := φ.symm ⟨j, hj_sc⟩
        have hjb : (φ b).1 = j := congrArg Subtype.val (φ.apply_symm_apply ⟨j, hj_sc⟩)
        rw [← hjb, show f (φ b).1.succ = g b + 1 from expandZeroU_succ_orderIso S hr g b]
        exact Nat.succ_le_succ (h a ha b)
      · rw [show f j.succ = 0 from expandZeroU_succ_of_notMem_compl S hr g hj_sc]
        exact Nat.zero_le _

/-- Recurrence relation for `zeroUCount n` (`l_n`) for `2 ≤ n`. -/
theorem zeroUCount_recurrence (n : ℕ) (hn : 2 ≤ n) :
    zeroUCount n =
      ∑ k ∈ Finset.Icc 1 (n - 1), Nat.choose (n - 1) k * zeroUCount (n - k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let Z (t : ℕ) := {f : {f : Fin t → ℕ // IsRestrictedGrowth f} // ∀ i, uSeq f.1 i = 0}
  let NSet : Finset (Finset (Fin m)) := univ.filter Finset.Nonempty
  have hnonempty_zero : ∀ F : Z (m + 1),
      (univ.filter fun i : Fin m => F.1.1 i.succ = 0) ∈ NSet := by
    intro F; simp only [NSet, mem_filter, mem_univ, true_and]
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hf0 : F.1.1 0 = 0 := rgf_zero_succ F.1.2
    have hu0 : IsUniqueLetter F.1.1 0 := isUniqueLetter_iff.2 fun y hy => by
      cases y using Fin.cases with
      | zero => rfl
      | succ i =>
        have hi_mem : i ∈ univ.filter fun j : Fin m => F.1.1 j.succ = 0 :=
          mem_filter.2 ⟨mem_univ i, hy.trans hf0⟩
        rw [hemp] at hi_mem; exact (notMem_empty i hi_mem).elim
    let i₀ : Fin m := ⟨0, hm⟩
    have hle0 := (forall_uSeq_eq_zero_iff F.1.2).1 F.2 0 hu0 i₀.succ
    have hi₀_mem : i₀ ∈ univ.filter fun j : Fin m => F.1.1 j.succ = 0 :=
      mem_filter.2 ⟨mem_univ i₀, by omega⟩
    rw [hemp] at hi₀_mem; exact notMem_empty i₀ hi₀_mem
  let zeroPos (F : Z (m + 1)) : ↥NSet :=
    ⟨univ.filter fun i : Fin m => F.1.1 i.succ = 0, hnonempty_zero F⟩
  have hfiber_card : ∀ S : ↥NSet,
      Fintype.card {F : Z (m + 1) // zeroPos F = S} = zeroUCount (m - #S.1) := fun S => by
    have hSne : S.1.Nonempty := (mem_filter.1 S.2).2
    have hr : #(S.1ᶜ) = m - #S.1 := by rw [card_compl, Fintype.card_fin]
    let eqv : {F : Z (m + 1) // zeroPos F = S} ≃ Z (m - #S.1) :=
      { toFun := fun ⟨F, hFS⟩ =>
          let hS := congrArg Subtype.val hFS
          let g := shrinkZeroU S.1 hr F.1.1
          have hg := shrinkZeroU_isRestrictedGrowth S.1 hr F.1.2 hS
          have hexp := expandZeroU_shrinkZeroU S.1 hr (rgf_zero_succ F.1.2) hS
          ⟨⟨g, hg⟩, (expandZeroU_zeroU_iff hSne hr hg).1 (hexp.symm ▸ F.2)⟩
        invFun := fun G =>
          let f := expandZeroU S.1 hr G.1.1
          ⟨⟨⟨f, expandZeroU_isRestrictedGrowth S.1 hr G.1.2⟩,
            (expandZeroU_zeroU_iff hSne hr G.1.2).2 G.2⟩,
            Subtype.ext (filter_expandZeroU_eq S.1 hr G.1.1)⟩
        left_inv := fun ⟨F, hFS⟩ => by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
          exact expandZeroU_shrinkZeroU S.1 hr (rgf_zero_succ F.1.2) (congrArg Subtype.val hFS)
        right_inv := fun G => by
          apply Subtype.ext; apply Subtype.ext
          exact shrinkZeroU_expandZeroU S.1 hr G.1.1 }
    rw [zeroUCount_def]; exact Fintype.card_congr eqv
  have hsum_NSet : zeroUCount (m + 1) = ∑ S ∈ NSet, zeroUCount (m - #S) := by
    rw [zeroUCount_def, Fintype.card_congr (Equiv.sigmaFiberEquiv zeroPos).symm, Fintype.card_sigma]
    simp_rw [hfiber_card]
    exact Finset.sum_coe_sort NSet (fun S => zeroUCount (m - #S))
  have hbiU : NSet = (Finset.Icc 1 m).biUnion (fun k => powersetCard k univ) := by
    ext S; simp only [NSet, mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc,
      mem_powersetCard, subset_univ]
    refine ⟨fun hne => ⟨#S, ⟨card_pos.2 hne, ?_⟩, rfl⟩, fun ⟨k, ⟨hk1, _⟩, hSk⟩ =>
      card_pos.1 (hSk ▸ hk1)⟩
    simpa using card_le_univ S
  have hdisj : (Finset.Icc 1 m : Set ℕ).PairwiseDisjoint
      (fun k => powersetCard k (univ : Finset (Fin m))) := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, disjoint_left]; intro S h₁ h₂
    exact hne ((mem_powersetCard.1 h₁).2.symm.trans (mem_powersetCard.1 h₂).2)
  rw [hsum_NSet, hbiU, sum_biUnion hdisj]; simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun k _ => ?_
  have hconst : ∑ S ∈ powersetCard k (univ : Finset (Fin m)), zeroUCount (m - #S) =
      ∑ _S ∈ powersetCard k (univ : Finset (Fin m)), zeroUCount (m - k) :=
    sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2]
  rw [hconst, sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  have hsub : m - k = m + 1 - k - 1 := by omega
  rw [hsub]

/-- Non-trivial `Fin 4` restricted growth function `0101` (1-indexed `1212`, partition
`13/24`) with identically zero `u`-sequence. -/
def exampleZeroU4 : Fin 4 → ℕ := ![0, 1, 0, 1]

lemma exampleZeroU4_def : exampleZeroU4 = ![0, 1, 0, 1] := by rw [exampleZeroU4]

/-- Witness specification for `exampleZeroU4`: it is a restricted growth function whose `u`-sequence
vanishes identically on `Fin 4`. -/
theorem exampleZeroU4_spec :
    IsRestrictedGrowth exampleZeroU4 ∧ ∀ i : Fin 4, uSeq exampleZeroU4 i = 0 := by
  refine ⟨?_, fun i => ?_⟩
  · rw [exampleZeroU4_def, isRestrictedGrowth_iff]
    decide
  · rw [exampleZeroU4_def]
    simp only [uSeq_def, isUniqueLetter_iff, lrMax_def]
    fin_cases i <;> decide

/-- Explicit `u`-sequence values `uSeq exampleZeroU4 = ![0, 0, 0, 0]`. -/
theorem uSeq_exampleZeroU4 : uSeq exampleZeroU4 = ![0, 0, 0, 0] := by
  ext i
  rw [exampleZeroU4_spec.2 i]
  fin_cases i <;> rfl

/-- `exampleZeroU4` is the canonical form of `partitionOfWord exampleZeroU4`, whose blocks
`{0, 2}` and `{1, 3}` each have cardinality `2`, and `alphaMap exampleZeroU4 = ![0, 1, 2, 0, 1]`. -/
theorem exampleZeroU4_canonical :
    canonicalForm (partitionOfWord exampleZeroU4) = exampleZeroU4 ∧
      (partitionOfWord exampleZeroU4).parts = {{0, 2}, {1, 3}} ∧
      alphaMap exampleZeroU4 = ![0, 1, 2, 0, 1] := by
  refine ⟨canonicalForm_partitionOfWord exampleZeroU4_spec.1, ?_, ?_⟩
  · ext B
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hB
      obtain ⟨a, ha⟩ := (partitionOfWord exampleZeroU4).nonempty_of_mem_parts hB
      have hpart := ((partitionOfWord exampleZeroU4).part_eq_of_mem hB ha).symm
      rw [part_partitionOfWord, exampleZeroU4_def] at hpart
      subst hpart
      fin_cases a <;> decide
    · rintro (rfl | rfl)
      · have h0 : (partitionOfWord exampleZeroU4).part 0 = {0, 2} := by
          rw [part_partitionOfWord, exampleZeroU4_def]
          decide
        exact h0 ▸ (partitionOfWord exampleZeroU4).part_mem.2 (mem_univ 0)
      · have h1 : (partitionOfWord exampleZeroU4).part 1 = {1, 3} := by
          rw [part_partitionOfWord, exampleZeroU4_def]
          decide
        exact h1 ▸ (partitionOfWord exampleZeroU4).part_mem.2 (mem_univ 1)
  · ext i
    simp only [exampleZeroU4_def, alphaMap_def, alphaTail_def, uSeq_def, deltaSeq_def,
      isUniqueLetter_iff, lrMax_def]
    fin_cases i <;> decide

end

end Papers.arxiv_2101_07081
