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

public import Papers.arxiv_2101_07081.Basic
public import Papers.arxiv_2101_07081.CanonicalForms
public import Papers.arxiv_2101_07081.RunDistribution
import Mathlib.Data.Fin.Tuple.Basic
import Papers.arxiv_2101_07081.Flattening

/-!
# Second Bijective Proof of the Run Distribution Recurrence on Canonical Forms

Formalizes the second bijective proof of `r_{n,k} = k * r_{n-1,k} + (n - 2) * r_{n-2,k-1}` directly
on merging-free canonical forms `T_{n,k}` (`IsMergingFreeRGFBlocks`), via `rgfAppendBlock` and
`rgfInsertSplit`, from Fufa Beyene and Roberto Mantaci, *Merging-Free Partitions and Run-Sorted
Permutations* (`arXiv:2101.07081v2`).

## Main declarations

* `Papers.arxiv_2101_07081.IsMergingFreeRGFBlocks` and
  `Papers.arxiv_2101_07081.card_mergingFreeRGFBlocks_eq_runSortedCount`: merging-free restricted
  growth functions with `k` blocks and their equinumerosity with `runSortedCount n k`.
* `Papers.arxiv_2101_07081.rgfAppendBlock`, `Papers.arxiv_2101_07081.prefixMax`,
  `Papers.arxiv_2101_07081.rgfInsertSplit`,
  `Papers.arxiv_2101_07081.mergingFreeRGFBlocksRecEquiv`, and
  `Papers.arxiv_2101_07081.card_mergingFreeRGFBlocks_recurrence`: the two block-preserving/
  splitting constructions, the explicit bijection
  `T_{m+2,k} ≃ (Fin k × T_{m+1,k}) ⊕ (Fin m × T_{m,k-1})`, and the resulting recurrence.

## Source correspondence

* Section 3 (`MFPRSP.tex`, lines 302–310, `arXiv:2101.07081v2`): second bijective proof of
  Theorem 23 (``) on canonical forms `T_{n,k}`, Constructions 1 and 2, and
  Example 27 (`12132 ∈ T_{5,3}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2101_07081

open Finset

public section

private lemma val_succAbove {n : ℕ} (p : Fin (n + 1)) (j : Fin n) :
    (p.succAbove j).1 = if j.1 < p.1 then j.1 else j.1 + 1 := by
  by_cases hj : j.castSucc < p
  · rw [p.succAbove_of_castSucc_lt j hj]; simp [show j.1 < p.1 from hj]
  · rw [p.succAbove_of_le_castSucc j (le_of_not_gt hj), Fin.val_succ, eq_comm, ite_eq_right_iff]
    exact fun h => absurd (Fin.lt_def.2 h) hj
private lemma strictMono_succAbove {n : ℕ} (p : Fin (n + 1)) : StrictMono p.succAbove :=
  fun _ _ h => by
    rw [Fin.lt_def, val_succAbove, val_succAbove]; have : _ < _ := h; split_ifs <;> omega

/-! ### Section 3: Second Bijective Proof on Canonical Forms `T_{n,k}` -/
/-- Canonical forms of merging-free set partitions of `Fin n` having `k` blocks (`T_{n,k}`). -/
def IsMergingFreeRGFBlocks {n : ℕ} (k : ℕ) (f : Fin n → ℕ) : Prop :=
  IsMergingFreeRGF f ∧ lrMaxCount f = k
@[simp] lemma isMergingFreeRGFBlocks_iff {n k : ℕ} {f : Fin n → ℕ} :
    IsMergingFreeRGFBlocks k f ↔ IsMergingFreeRGF f ∧ lrMaxCount f = k := by
  rw [IsMergingFreeRGFBlocks]
instance instDecidableIsMergingFreeRGFBlocks {n k : ℕ} :
    DecidablePred (@IsMergingFreeRGFBlocks n k) :=
  fun _ => decidable_of_iff' _ isMergingFreeRGFBlocks_iff
/-- Finite type instance for `{f : Fin n → ℕ // IsMergingFreeRGF f ∧ lrMaxCount f = k}`. -/
instance instFintypeMergingFreeRGFConj (n k : ℕ) :
    Fintype {f : Fin n → ℕ // IsMergingFreeRGF f ∧ lrMaxCount f = k} :=
  Fintype.ofEquiv {f : {f : Fin n → ℕ // IsMergingFreeRGF f} // lrMaxCount f.1 = k}
    { toFun := fun f => ⟨f.1.1, f.1.2, f.2⟩, invFun := fun f => ⟨⟨f.1, f.2.1⟩, f.2.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
/-- `T_{n,k}` has cardinality `runSortedCount n k`. -/
theorem card_mergingFreeRGFBlocks_eq_runSortedCount (n k : ℕ) :
    Fintype.card {f : Fin n → ℕ // IsMergingFreeRGF f ∧ lrMaxCount f = k} =
      runSortedCount n k := by
  let e1 := mergingFreeEquivMergingFreeRGF n; let e2 := mergingFreeEquivRunSorted n
  have hcnt : ∀ P : SetPartition n, lrMaxCount (canonicalForm P) = #P.parts := fun P => by
    rw [lrMaxCount_def, ← card_blockMins]; congr 1; ext i; exact mem_lrMax_canonicalForm_iff P i
  rw [runSortedCount_def]; exact Fintype.card_congr
    { toFun := fun f => ⟨(e2 (e1.symm ⟨f.1, f.2.1⟩)).1, (e2 (e1.symm ⟨f.1, f.2.1⟩)).2, by
        rw [mergingFreeEquivRunSorted_apply, runCount_flattenPartition_of_isMergingFree
          (e1.symm ⟨f.1, f.2.1⟩).2, ← hcnt, ← mergingFreeEquivMergingFreeRGF_apply_coe,
          congrArg Subtype.val (e1.apply_symm_apply _), f.2.2]⟩
      invFun := fun π => ⟨(e1 (e2.symm ⟨π.1, π.2.1⟩)).1, (e1 (e2.symm ⟨π.1, π.2.1⟩)).2, by
        rw [mergingFreeEquivMergingFreeRGF_apply_coe, hcnt,
          ← runCount_flattenPartition_of_isMergingFree (e2.symm ⟨π.1, π.2.1⟩).2,
          ← mergingFreeEquivRunSorted_apply,
          congrArg Subtype.val (e2.apply_symm_apply _), π.2.2]⟩
      left_inv := fun f => Subtype.ext <| (congrArg (fun P => (e1 P).1) (e2.left_inv _)).trans
        (congrArg Subtype.val (e1.apply_symm_apply _))
      right_inv := fun π => Subtype.ext <| (congrArg (fun P => (e2 P).1) (e1.left_inv _)).trans
        (congrArg Subtype.val (e2.apply_symm_apply _)) }
private lemma lrMax_injOn {n : ℕ} (f : Fin n → ℕ) : Set.InjOn f (lrMax f) :=
  fun i hi j hj h => by
  rw [mem_coe, mem_lrMax_iff] at hi hj; rcases lt_trichotomy i j with hij | rfl | hij <;>
    first | rfl | exact (ne_of_lt (hj i hij) h).elim | exact (ne_of_lt (hi j hij) h.symm).elim
private lemma image_eq_range_lrMaxCount {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f) :
    univ.image f = range (lrMaxCount f) := by
  have himg : univ.image f = (lrMax f).image f := by
    ext v; simp only [mem_image, mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨m, _, h⟩ => ⟨m, h⟩⟩
    set S := univ.filter fun j : Fin n => f j = f i; set m := S.min' ⟨i, by simp [S]⟩
    have hfm : f m = f i := (mem_filter.1 (min'_mem S _)).2
    refine ⟨m, (mem_lrMax_iff).2 fun j hj => lt_of_le_of_ne (not_lt.1 fun hgt => ?_) fun h =>
      not_lt_of_ge (min'_le S j (by simp [S, h, hfm])) hj, hfm.trans hi⟩
    obtain ⟨k, hkj, hfk⟩ := (isRestrictedGrowth_iff.1 hf).2 j (f m) hgt
    exact not_lt_of_ge (min'_le S k (by simp [S, hfk, hfm])) (lt_trans hkj hj)
  have hcard : #(univ.image f) = lrMaxCount f := by
    rw [himg, card_image_of_injOn (lrMax_injOn f), lrMaxCount_def]
  have hdown : ∀ v ∈ univ.image f, ∀ u < v, u ∈ univ.image f := fun v hv u huv => by
    rcases mem_image.1 hv with ⟨i, _, rfl⟩
    obtain ⟨j, _, hfj⟩ := (isRestrictedGrowth_iff.1 hf).2 i u huv
    exact mem_image.2 ⟨j, mem_univ _, hfj⟩
  refine eq_of_subset_of_card_le
    (fun v hv => mem_range.2 (by_contra fun hge => ?_)) (by rw [card_range, hcard])
  have hsub : range (lrMaxCount f + 1) ⊆ univ.image f := fun u hu => by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (mem_range.1 hu)) with heq | hlt
    · rcases eq_or_lt_of_le (not_lt.1 hge) with hge' | hlt' <;>
        [exact (heq.trans hge').symm ▸ hv; exact hdown v hv u (heq ▸ hlt')]
    · exact hdown v hv u (lt_of_lt_of_le hlt (not_lt.1 hge))
  have := card_le_card hsub; rw [card_range, hcard] at this; omega
private lemma lt_lrMaxCount_of_rgf {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f)
    (i : Fin n) : f i < lrMaxCount f := by
  rw [← mem_range, ← image_eq_range_lrMaxCount hf]; exact mem_image_of_mem f (mem_univ i)
private lemma exists_eq_of_lt_lrMaxCount {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f)
    {c : ℕ} (hc : c < lrMaxCount f) : ∃ j : Fin n, f j = c := by
  obtain ⟨j, _, hj⟩ := mem_image.1 (by rwa [image_eq_range_lrMaxCount hf, mem_range])
  exact ⟨j, hj⟩
/-- Construction 1 on canonical forms: append block label `c : Fin k` at the end of `f`. -/
def rgfAppendBlock {m k : ℕ} (f : Fin (m + 1) → ℕ) (c : Fin k) : Fin (m + 2) → ℕ :=
  Fin.snoc f c.1
lemma rgfAppendBlock_def {m k : ℕ} (f : Fin (m + 1) → ℕ) (c : Fin k) :
    rgfAppendBlock f c = Fin.snoc f c.1 := by rw [rgfAppendBlock]
@[simp] lemma rgfAppendBlock_castSucc {m k : ℕ} (f : Fin (m + 1) → ℕ) (c : Fin k)
    (j : Fin (m + 1)) : rgfAppendBlock f c j.castSucc = f j := by
  rw [rgfAppendBlock_def, Fin.snoc_castSucc]
@[simp] lemma rgfAppendBlock_last {m k : ℕ} (f : Fin (m + 1) → ℕ) (c : Fin k) :
    rgfAppendBlock f c (Fin.last (m + 1)) = c.1 := by rw [rgfAppendBlock_def, Fin.snoc_last]
@[simp] lemma init_rgfAppendBlock {m k : ℕ} (f : Fin (m + 1) → ℕ) (c : Fin k) :
    Fin.init (rgfAppendBlock f c) = f := by rw [rgfAppendBlock_def, Fin.init_snoc]
private lemma last_notMem_lrMax_of_isMergingFreeRGF {m : ℕ} {f' : Fin (m + 2) → ℕ}
    (hf' : IsMergingFreeRGF f') : Fin.last (m + 1) ∉ lrMax f' := fun hmem => by
  have h0 := (isRestrictedGrowth_iff.1 (isMergingFreeRGF_iff.1 hf').1).1 (Nat.succ_pos _)
  have := (mem_lrMax_iff.1 hmem) 0 (Fin.castSucc_lt_last (0 : Fin (m + 1)))
  obtain ⟨t, ht, _⟩ := (isMergingFreeRGF_iff.1 hf').2 (Fin.last (m + 1)) hmem (by omega)
  exact not_lt_of_ge (Fin.le_last t) ht
private lemma lrMax_init_eq_of_last_notMem {m : ℕ} {f' : Fin (m + 2) → ℕ}
    (hnot : Fin.last (m + 1) ∉ lrMax f') :
    lrMax f' = (lrMax (Fin.init f')).image Fin.castSucc := by
  ext x; simp only [mem_image]; cases x using Fin.lastCases with
  | last => exact ⟨fun h => (hnot h).elim, fun ⟨j, _, hj⟩ => (Fin.castSucc_ne_last j hj).elim⟩
  | cast j =>
    simp only [Fin.castSucc_inj, exists_eq_right, mem_lrMax_iff, Fin.init_def]
    refine ⟨fun h q hq => h q.castSucc (Fin.castSucc_lt_castSucc_iff.2 hq), fun h q hq => ?_⟩
    cases q using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last j.castSucc) hq).elim
    | cast r => exact h r (Fin.castSucc_lt_castSucc_iff.1 hq)
/-- `rgfAppendBlock f c` belongs to `T_{m+2, k}` whenever `f ∈ T_{m+1, k}` and `c : Fin k`. -/
theorem rgfAppendBlock_mem_blocks {m k : ℕ} {f : Fin (m + 1) → ℕ} (hf : IsMergingFreeRGF f)
    (hcnt : lrMaxCount f = k) (c : Fin k) :
    IsMergingFreeRGF (rgfAppendBlock f c) ∧ lrMaxCount (rgfAppendBlock f c) = k := by
  obtain ⟨hrgf, hmf⟩ := isMergingFreeRGF_iff.1 hf; have hc : c.1 < lrMaxCount f := hcnt ▸ c.2
  have hrgf' : IsRestrictedGrowth (rgfAppendBlock f c) := by
    rw [isRestrictedGrowth_iff]
    refine ⟨fun _ => (isRestrictedGrowth_iff.1 hrgf).1 (Nat.succ_pos _), fun x v hv => ?_⟩
    cases x using Fin.lastCases with
    | last => rw [rgfAppendBlock_last] at hv
              obtain ⟨j, hfj⟩ := exists_eq_of_lt_lrMaxCount hrgf (lt_trans hv hc)
              exact ⟨j.castSucc, Fin.castSucc_lt_last j, by simp [hfj]⟩
    | cast i => rw [rgfAppendBlock_castSucc] at hv
                obtain ⟨j, hj, hfj⟩ := (isRestrictedGrowth_iff.1 hrgf).2 i v hv
                exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.2 hj, by simp [hfj]⟩
  have hnot : Fin.last (m + 1) ∉ lrMax (rgfAppendBlock f c) := fun hmem => by
    obtain ⟨j, hfj⟩ := exists_eq_of_lt_lrMaxCount hrgf hc
    have := (mem_lrMax_iff.1 hmem) j.castSucc (Fin.castSucc_lt_last j); simp [hfj] at this
  have hlr : lrMax (rgfAppendBlock f c) = (lrMax f).image Fin.castSucc := by
    rw [lrMax_init_eq_of_last_notMem hnot, init_rgfAppendBlock]
  refine ⟨isMergingFreeRGF_iff.2 ⟨hrgf', fun s hs hpos => ?_⟩, ?_⟩
  · rcases mem_image.1 (hlr ▸ hs) with ⟨i, hi, rfl⟩
    rw [rgfAppendBlock_castSucc] at hpos ⊢; obtain ⟨j, hj, hfj⟩ := hmf i hi hpos
    exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.2 hj, by simp [hfj]⟩
  · rw [lrMaxCount_def, hlr, card_image_of_injective _ (Fin.castSucc_injective _),
      ← lrMaxCount_def, hcnt]
/-- Erasing the last entry of `f' ∈ T_{m+2, k}` yields a function in `T_{m+1, k}` if and only
if `f'` arises from Construction 1 (`rgfAppendBlock`). -/
theorem init_mem_blocks_iff_exists_rgfAppendBlock {m k : ℕ} {f' : Fin (m + 2) → ℕ}
    (hf' : IsMergingFreeRGF f') (hcnt : lrMaxCount f' = k) :
    (IsMergingFreeRGF (Fin.init f') ∧ lrMaxCount (Fin.init f') = k) ↔
      ∃ (c : Fin k) (f : {f : Fin (m + 1) → ℕ // IsMergingFreeRGF f ∧ lrMaxCount f = k}),
        f' = rgfAppendBlock f.1 c :=
  ⟨fun h => ⟨⟨f' (Fin.last (m + 1)), hcnt ▸ lt_lrMaxCount_of_rgf (isMergingFreeRGF_iff.1 hf').1
      _⟩, ⟨Fin.init f', h⟩, by rw [rgfAppendBlock_def, Fin.snoc_init_self]⟩,
    fun ⟨c, f, h⟩ => by rw [h, init_rgfAppendBlock]; exact f.2⟩
/-- Prefix maximum `max_{j ≤ i} f j` for `i : Fin m`. -/
def prefixMax {m : ℕ} (f : Fin m → ℕ) (i : Fin m) : ℕ :=
  (univ.filter fun j : Fin m => j ≤ i).sup f
lemma prefixMax_def {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    prefixMax f i = (univ.filter fun j : Fin m => j ≤ i).sup f := by rw [prefixMax]
lemma le_prefixMax_of_le {m : ℕ} (f : Fin m → ℕ) {i j : Fin m} (hj : j ≤ i) :
    f j ≤ prefixMax f i := by rw [prefixMax_def]; exact le_sup (mem_filter.2 ⟨mem_univ j, hj⟩)
lemma exists_le_eq_prefixMax {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    ∃ j ≤ i, f j = prefixMax f i :=
  let ⟨j, hj, heq⟩ := exists_mem_eq_sup (univ.filter fun j : Fin m => j ≤ i)
    ⟨i, mem_filter.2 ⟨mem_univ i, le_rfl⟩⟩ f; ⟨j, (mem_filter.1 hj).2, heq.symm⟩
/-- Construction 2 on canonical forms: shift entries `f j ≥ M` (`j > i`) by `+1`, insert
`M + 1` at position `i + 1`, and append `M = prefixMax f i` at the end. -/
def rgfInsertSplit {m : ℕ} (i : Fin m) (f : Fin m → ℕ) : Fin (m + 2) → ℕ :=
  let M := prefixMax f i
  Fin.snoc (i.succ.insertNth (M + 1) fun j => if i < j ∧ M ≤ f j then f j + 1 else f j) M
lemma rgfInsertSplit_def {m : ℕ} (i : Fin m) (f : Fin m → ℕ) :
    rgfInsertSplit i f = Fin.snoc (i.succ.insertNth (prefixMax f i + 1) fun j =>
      if i < j ∧ prefixMax f i ≤ f j then f j + 1 else f j) (prefixMax f i) := by
  rw [rgfInsertSplit]
@[simp] lemma rgfInsertSplit_last {m : ℕ} (i : Fin m) (f : Fin m → ℕ) :
    rgfInsertSplit i f (Fin.last (m + 1)) = prefixMax f i := by
  rw [rgfInsertSplit_def, Fin.snoc_last]
lemma rgfInsertSplit_insert {m : ℕ} (i : Fin m) (f : Fin m → ℕ) :
    rgfInsertSplit i f i.succ.castSucc = prefixMax f i + 1 := by
  rw [rgfInsertSplit_def, Fin.snoc_castSucc, Fin.insertNth_apply_same]
@[simp] lemma rgfInsertSplit_emb {m : ℕ} (i : Fin m) (f : Fin m → ℕ) (j : Fin m) :
    rgfInsertSplit i f (i.succ.succAbove j).castSucc =
      if i < j ∧ prefixMax f i ≤ f j then f j + 1 else f j := by
  rw [rgfInsertSplit_def, Fin.snoc_castSucc, Fin.insertNth_apply_succAbove]
lemma rgfInsertSplit_of_le {m : ℕ} {i j : Fin m} (f : Fin m → ℕ) (hj : j ≤ i) :
    rgfInsertSplit i f j.castSucc.castSucc = f j := by
  rw [← congrArg Fin.castSucc (i.succ.succAbove_of_castSucc_lt j
    (Fin.castSucc_lt_succ_iff.2 hj)), rgfInsertSplit_emb]; simp [not_lt_of_ge hj]
lemma rgfInsertSplit_of_gt {m : ℕ} {i j : Fin m} (f : Fin m → ℕ) (hj : i < j) :
    rgfInsertSplit i f j.succ.castSucc = if prefixMax f i ≤ f j then f j + 1 else f j := by
  rw [← congrArg Fin.castSucc (i.succ.succAbove_of_le_castSucc j
    (Fin.succ_le_castSucc_iff.2 hj)), rgfInsertSplit_emb]; simp [hj]
private lemma succAbove_lt_succ_iff {m : ℕ} {i j : Fin m} :
    i.succ.succAbove j < i.succ ↔ j ≤ i := by
  rw [Fin.lt_def, val_succAbove]; simp only [Fin.val_succ]; split_ifs <;> omega
private lemma succ_lt_succAbove_iff {m : ℕ} {i j : Fin m} :
    i.succ < i.succ.succAbove j ↔ i < j := by
  rw [Fin.lt_def, val_succAbove]; simp only [Fin.val_succ]; split_ifs <;> omega
private lemma eq_splitEmb_of_ne {m : ℕ} (i : Fin m) {q : Fin (m + 2)}
    (hlast : q ≠ Fin.last (m + 1)) (hins : q ≠ i.succ.castSucc) :
    ∃ r : Fin m, (i.succ.succAbove r).castSucc = q := by
  obtain ⟨q', rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
  exact (Fin.exists_succAbove_eq fun h => hins (congrArg Fin.castSucc h)).imp
    fun _ => congrArg Fin.castSucc
private lemma splitEmb_strictMono {m : ℕ} (i : Fin m) :
    StrictMono fun j : Fin m => (i.succ.succAbove j).castSucc :=
  fun _ _ h => Fin.castSucc_lt_castSucc_iff.2 (strictMono_succAbove _ h)
private lemma eq_splitEmb_of_lt {m : ℕ} {i j : Fin m} {q : Fin (m + 2)}
    (hq : q < (i.succ.succAbove j).castSucc) (hji : j ≤ i) :
    ∃ r < j, (i.succ.succAbove r).castSucc = q := by
  have h1 := lt_trans hq (Fin.castSucc_lt_castSucc_iff.2 (succAbove_lt_succ_iff.2 hji))
  obtain ⟨r, rfl⟩ := eq_splitEmb_of_ne i (ne_of_lt (lt_trans hq (Fin.castSucc_lt_last _)))
    (Fin.ne_of_lt h1); exact ⟨r, (splitEmb_strictMono i).lt_iff_lt.1 hq, rfl⟩
private lemma rgfInsertSplit_emb_of_le {m : ℕ} {i j : Fin m} (f : Fin m → ℕ) (hj : j ≤ i) :
    rgfInsertSplit i f (i.succ.succAbove j).castSucc = f j := by
  rw [rgfInsertSplit_emb, ite_eq_right fun h => (not_lt_of_ge hj h.1).elim]
private lemma succ_castSucc_notMem_splitImg {m : ℕ} (i : Fin m) (S : Finset (Fin m)) :
    i.succ.castSucc ∉ S.image fun j : Fin m => (i.succ.succAbove j).castSucc := by
  rintro h; obtain ⟨j, _, hj⟩ := mem_image.1 h
  exact Fin.succAbove_ne i.succ j (Fin.castSucc_injective _ hj)
private lemma rgfInsertSplit_lrMax {m : ℕ} {i : Fin m} {f : Fin m → ℕ} :
    lrMax (rgfInsertSplit i f) =
      insert i.succ.castSucc ((lrMax f).image fun j => (i.succ.succAbove j).castSucc) := by
  have hlast : Fin.last (m + 1) ∉ lrMax (rgfInsertSplit i f) := fun h => by
    have := (mem_lrMax_iff.1 h) i.succ.castSucc (Fin.castSucc_lt_last _)
    rw [rgfInsertSplit_last, rgfInsertSplit_insert] at this; omega
  have hsucc : i.succ.castSucc ∈ lrMax (rgfInsertSplit i f) := by
    rw [mem_lrMax_iff]; intro q hq; cases q using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) hq).elim
    | cast q' =>
      rcases Fin.eq_self_or_eq_succAbove i.succ q' with rfl | ⟨j, rfl⟩
      · exact (lt_irrefl _ hq).elim
      · have hji := succAbove_lt_succ_iff.1 (Fin.castSucc_lt_castSucc_iff.1 hq)
        rw [rgfInsertSplit_emb_of_le f hji, rgfInsertSplit_insert]
        exact Nat.lt_succ_of_le (le_prefixMax_of_le f hji)
  ext x; simp only [mem_insert, mem_image]; cases x using Fin.lastCases with
  | last => exact ⟨fun h => (hlast h).elim, by rintro (h | ⟨_, _, hj⟩) <;>
      [exact (Fin.castSucc_ne_last _ h.symm).elim; exact (Fin.castSucc_ne_last _ hj).elim]⟩
  | cast x' =>
    rcases Fin.eq_self_or_eq_succAbove i.succ x' with rfl | ⟨j, rfl⟩
    · simp only [true_or, iff_true]; exact hsucc
    · have hne : (i.succ.succAbove j).castSucc ≠ i.succ.castSucc :=
        fun h => Fin.succAbove_ne i.succ j (Fin.castSucc_injective _ h)
      simp only [hne, false_or, (splitEmb_strictMono i).injective.eq_iff, exists_eq_right,
        mem_lrMax_iff]; rcases le_or_gt j i with hji | hij
      · refine ⟨fun h q hqj => ?_, fun h q hqx => ?_⟩
        · simpa [rgfInsertSplit_emb_of_le f hji, rgfInsertSplit_emb_of_le f
            (le_trans (le_of_lt hqj) hji)] using h _ (splitEmb_strictMono i hqj)
        · obtain ⟨r, hrj, rfl⟩ := eq_splitEmb_of_lt hqx hji
          simpa [rgfInsertSplit_emb_of_le f hji, rgfInsertSplit_emb_of_le f
            (le_trans (le_of_lt hrj) hji)] using h r hrj
      · by_cases hfm : f j ≤ prefixMax f i
        · refine ⟨fun h => ?_, fun h => ?_⟩
          · have hlt := h i.succ.castSucc
              (Fin.castSucc_lt_castSucc_iff.2 (succ_lt_succAbove_iff.2 hij))
            rw [rgfInsertSplit_insert, rgfInsertSplit_emb] at hlt; split_ifs at hlt <;> omega
          · obtain ⟨r, hri, _⟩ := exists_le_eq_prefixMax f i
            have := h r (lt_of_le_of_lt hri hij); omega
        · have hgtM : prefixMax f i < f j := lt_of_not_ge hfm
          refine ⟨fun h q hqj => ?_, fun h q hqx => ?_⟩
          · have hlt := h _ (splitEmb_strictMono i hqj)
            rw [rgfInsertSplit_emb, rgfInsertSplit_emb] at hlt
            split_ifs at hlt with hq _ <;> try omega
            by_cases hqm : f q < prefixMax f i; · omega
            · exact lt_of_le_of_lt (le_prefixMax_of_le f
                (not_lt.1 fun hqgt => hq ⟨hqgt, le_of_not_gt hqm⟩)) hgtM
          · cases q using Fin.lastCases with
            | last => exact (not_lt_of_ge (Fin.le_last _) hqx).elim
            | cast q' =>
              rcases Fin.eq_self_or_eq_succAbove i.succ q' with rfl | ⟨r, rfl⟩
              · rw [rgfInsertSplit_insert, rgfInsertSplit_emb]; split_ifs <;> omega
              · have := h r ((splitEmb_strictMono i).lt_iff_lt.1 hqx)
                rw [rgfInsertSplit_emb, rgfInsertSplit_emb]; split_ifs <;> omega
/-- `rgfInsertSplit i f` belongs to `T_{m+2, k}` whenever `f ∈ T_{m, k-1}` (`1 ≤ k`). -/
theorem rgfInsertSplit_mem_blocks {m k : ℕ} (hk : 1 ≤ k) (i : Fin m) {f : Fin m → ℕ}
    (hf : IsMergingFreeRGF f) (hcnt : lrMaxCount f = k - 1) :
    IsMergingFreeRGF (rgfInsertSplit i f) ∧ lrMaxCount (rgfInsertSplit i f) = k := by
  obtain ⟨hrgf, hmf⟩ := isMergingFreeRGF_iff.1 hf
  have hstep := (isRestrictedGrowth_iff.1 hrgf).2
  obtain ⟨r, hri, hfr⟩ := exists_le_eq_prefixMax f i
  have hrgf' : IsRestrictedGrowth (rgfInsertSplit i f) := by
    rw [isRestrictedGrowth_iff]; refine ⟨fun hn0 => ?_, fun x v hv => ?_⟩
    · rw [show (⟨0, hn0⟩ : Fin (m + 2)) = (⟨0, i.pos⟩ : Fin m).castSucc.castSucc from rfl,
        rgfInsertSplit_of_le f (Nat.zero_le _)]; exact (isRestrictedGrowth_iff.1 hrgf).1 i.pos
    · cases x using Fin.lastCases with
      | last => rw [rgfInsertSplit_last] at hv; obtain ⟨q, hqr, hfq⟩ := hstep r v (hfr ▸ hv)
                exact ⟨_, Fin.castSucc_lt_last _,
                  by rw [rgfInsertSplit_of_le f (le_trans (le_of_lt hqr) hri), hfq]⟩
      | cast x' =>
        rcases Fin.eq_self_or_eq_succAbove i.succ x' with rfl | ⟨j, rfl⟩
        · rw [rgfInsertSplit_insert] at hv
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hv) with rfl | hlt
          · exact ⟨_, Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_succ_iff.2 hri),
              by rw [rgfInsertSplit_of_le f hri, hfr]⟩
          · obtain ⟨q, hqr, hfq⟩ := hstep r v (hfr ▸ hlt)
            exact ⟨_, Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_succ_iff.2
              (le_trans (le_of_lt hqr) hri)),
              by rw [rgfInsertSplit_of_le f (le_trans (le_of_lt hqr) hri), hfq]⟩
        · rw [rgfInsertSplit_emb] at hv; split_ifs at hv with hcond
          · rcases lt_trichotomy v (prefixMax f i) with hv_lt | rfl | hv_gt
            · obtain ⟨q, hqr, hfq⟩ := hstep r v (hfr ▸ hv_lt)
              have hqi := le_trans (le_of_lt hqr) hri
              exact ⟨_, splitEmb_strictMono i (lt_of_le_of_lt hqi hcond.1),
                by rw [rgfInsertSplit_emb_of_le f hqi, hfq]⟩
            · exact ⟨_, splitEmb_strictMono i (lt_of_le_of_lt hri hcond.1),
                by rw [rgfInsertSplit_emb_of_le f hri, hfr]⟩
            · by_cases hv_eq : v = prefixMax f i + 1
              · subst hv_eq; exact ⟨i.succ.castSucc, Fin.castSucc_lt_castSucc_iff.2
                  (succ_lt_succAbove_iff.2 hcond.1), rgfInsertSplit_insert i f⟩
              · obtain ⟨q, hqj, hfq⟩ := hstep j (v - 1) (by omega)
                have hqi : i < q := not_le.1 fun h => by have := le_prefixMax_of_le f h; omega
                refine ⟨_, splitEmb_strictMono i hqj, ?_⟩; rw [rgfInsertSplit_emb]
                split_ifs with h1 <;> [omega; exact absurd ⟨hqi, by omega⟩ h1]
          · obtain ⟨q, hqj, hfq⟩ := hstep j v hv; have hlt_M : v < prefixMax f i := by
              by_cases hij : i < j
              · have : ¬ prefixMax f i ≤ f j := fun h => hcond ⟨hij, h⟩; omega
              · exact lt_of_lt_of_le hv (le_prefixMax_of_le f (not_lt.1 hij))
            refine ⟨_, splitEmb_strictMono i hqj, ?_⟩
            rw [rgfInsertSplit_emb]; split_ifs <;> omega
  have hcnt' : lrMaxCount (rgfInsertSplit i f) = k := by
    rw [lrMaxCount_def, rgfInsertSplit_lrMax, card_insert_of_notMem
      (succ_castSucc_notMem_splitImg i _), card_image_of_injective _
      (splitEmb_strictMono i).injective, ← lrMaxCount_def, hcnt]; omega
  refine ⟨isMergingFreeRGF_iff.2 ⟨hrgf', fun s hs hpos => ?_⟩, hcnt'⟩
  rw [rgfInsertSplit_lrMax, mem_insert, mem_image] at hs; rcases hs with rfl | ⟨j, hj, rfl⟩
  · exact ⟨Fin.last (m + 1), Fin.castSucc_lt_last _,
      by rw [rgfInsertSplit_last, rgfInsertSplit_insert]; omega⟩
  · rw [rgfInsertSplit_emb] at hpos ⊢; split_ifs at hpos with hcond
    · have : prefixMax f i < f j := not_le.1 fun hle => by
        have := (mem_lrMax_iff.1 hj) r (lt_of_le_of_lt hri hcond.1); omega
      obtain ⟨q, hqj, hfq⟩ := hmf j hj (by omega)
      refine ⟨_, splitEmb_strictMono i hqj, ?_⟩; rw [rgfInsertSplit_emb]; split_ifs <;> omega
    · have hji : j ≤ i := not_lt.1 fun hgt =>
        hcond ⟨hgt, le_of_lt (hfr ▸ (mem_lrMax_iff.1 hj) r (lt_of_le_of_lt hri hgt))⟩
      obtain ⟨q, hqj, hfq⟩ := hmf j hj hpos
      have : f q < prefixMax f i := lt_of_lt_of_le (by omega) (le_prefixMax_of_le f hji)
      refine ⟨_, splitEmb_strictMono i hqj, ?_⟩; rw [rgfInsertSplit_emb]; split_ifs <;> omega
/-- Deleting the last entry of `rgfInsertSplit i f` never lies in `T_{m+1}`: `i.succ` is a
strict left-to-right maximum of value `prefixMax f i + 1`, with no `prefixMax f i` on its right.
-/
theorem not_isMergingFreeRGF_init_rgfInsertSplit {m : ℕ} (i : Fin m) (f : Fin m → ℕ) :
    ¬ IsMergingFreeRGF (Fin.init (rgfInsertSplit i f)) := fun hmf => by
  have hi_lr : i.succ ∈ lrMax (Fin.init (rgfInsertSplit i f)) := by
    rw [mem_lrMax_iff]; intro q hq; simp only [Fin.init_def]
    rcases Fin.eq_self_or_eq_succAbove i.succ q with rfl | ⟨j, rfl⟩
    · exact (lt_irrefl _ hq).elim
    · have hji := succAbove_lt_succ_iff.1 hq; rw [rgfInsertSplit_emb_of_le f hji,
        rgfInsertSplit_insert]; exact Nat.lt_succ_of_le (le_prefixMax_of_le f hji)
  obtain ⟨q, hqi, hfq⟩ := (isMergingFreeRGF_iff.1 hmf).2 i.succ hi_lr
    (by simp only [Fin.init_def, rgfInsertSplit_insert]; exact Nat.succ_pos _)
  simp only [Fin.init_def, rgfInsertSplit_insert] at hfq
  rcases Fin.eq_self_or_eq_succAbove i.succ q with rfl | ⟨j, rfl⟩
  · exact (lt_irrefl _ hqi).elim
  · rw [rgfInsertSplit_emb] at hfq; split_ifs at hfq with hcond <;>
      [omega; exact hcond ⟨succ_lt_succAbove_iff.1 hqi, le_of_eq (by omega)⟩]
private def isSplitIdx {m : ℕ} (f' : Fin (m + 2) → ℕ) (i : Fin m) : Prop :=
  let M := f' (Fin.last (m + 1)); i.succ.castSucc ∈ lrMax f' ∧
    f' i.succ.castSucc = M + 1 ∧ ∀ j : Fin m, i < j → f' j.succ.castSucc ≠ M
private lemma exists_split_of_not_init {m : ℕ} {f' : Fin (m + 2) → ℕ}
    (hf' : IsMergingFreeRGF f') (hnot : ¬ IsMergingFreeRGF (Fin.init f')) :
    ∃ i : Fin m, isSplitIdx f' i := by
  obtain ⟨hrgf', hmf'⟩ := isMergingFreeRGF_iff.1 hf'
  have hrgf_i : IsRestrictedGrowth (Fin.init f') := by
    rw [isRestrictedGrowth_iff] at hrgf' ⊢
    refine ⟨fun _ => hrgf'.1 (Nat.succ_pos _), fun i v hv => ?_⟩
    obtain ⟨q, hq, hfq⟩ := hrgf'.2 i.castSucc v hv
    obtain ⟨r, rfl⟩ := Fin.eq_castSucc_of_ne_last fun h =>
      not_lt_of_ge (Fin.le_last i.castSucc) (h ▸ hq)
    exact ⟨r, Fin.castSucc_lt_castSucc_iff.1 hq, hfq⟩
  rw [isMergingFreeRGF_iff] at hnot; push Not at hnot
  obtain ⟨s, hs_lr, hs_pos, hno⟩ := hnot hrgf_i
  have hs_lr' : s.castSucc ∈ lrMax f' := (lrMax_init_eq_of_last_notMem
    (last_notMem_lrMax_of_isMergingFreeRGF hf')).symm ▸ mem_image_of_mem _ hs_lr
  obtain ⟨t, hst, hft⟩ := hmf' s.castSucc hs_lr' hs_pos
  have ht_last : t = Fin.last (m + 1) := by_contra fun hne => by
    obtain ⟨q, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
    exact hno q (Fin.castSucc_lt_castSucc_iff.1 hst) hft
  subst ht_last; obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (i := s) fun h => by
    have h0 : Fin.init f' 0 = 0 := (isRestrictedGrowth_iff.1 hrgf_i).1 (Nat.succ_pos _)
    rw [h] at hs_pos; omega
  exact ⟨i, hs_lr', by have : 0 < f' i.succ.castSucc := hs_pos; omega, fun j hij hfj =>
    hno j.succ (Fin.succ_lt_succ_iff.2 hij) (by simp only [Fin.init_def]; omega)⟩
private def splitIndex {m : ℕ} {f' : Fin (m + 2) → ℕ} (hf' : IsMergingFreeRGF f')
    (hnot : ¬ IsMergingFreeRGF (Fin.init f')) : Fin m :=
  let _ : DecidablePred (isSplitIdx f') :=
    fun _ => by dsimp only [isSplitIdx]; exact inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  Fin.find (isSplitIdx f') (exists_split_of_not_init hf' hnot)
private lemma splitIndex_spec {m : ℕ} {f' : Fin (m + 2) → ℕ} (hf' : IsMergingFreeRGF f')
    (hnot : ¬ IsMergingFreeRGF (Fin.init f')) : isSplitIdx f' (splitIndex hf' hnot) := by
  let _ : DecidablePred (isSplitIdx f') :=
    fun _ => by dsimp only [isSplitIdx]; exact inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  exact Fin.find_spec (exists_split_of_not_init hf' hnot)
private lemma rgfEraseSplit_props {m k : ℕ} {f' : Fin (m + 2) → ℕ}
    (hf' : IsMergingFreeRGF f') (hcnt : lrMaxCount f' = k)
    (hnot : ¬ IsMergingFreeRGF (Fin.init f')) :
    let i := splitIndex hf' hnot; let M := f' (Fin.last (m + 1))
    let f : Fin m → ℕ := fun j =>
      let v := f' (i.succ.succAbove j).castSucc; if i < j ∧ M < v then v - 1 else v
    IsMergingFreeRGF f ∧ lrMaxCount f = k - 1 ∧ rgfInsertSplit i f = f' := by
  set i := splitIndex hf' hnot; set M := f' (Fin.last (m + 1))
  let f : Fin m → ℕ := fun j =>
    let v := f' (i.succ.succAbove j).castSucc; if i < j ∧ M < v then v - 1 else v
  obtain ⟨hi_lr, hi_val, hno_M⟩ := splitIndex_spec hf' hnot
  obtain ⟨hrgf', hmf'⟩ := isMergingFreeRGF_iff.1 hf'
  have hstep := (isRestrictedGrowth_iff.1 hrgf').2
  have hf_le : ∀ j ≤ i, f j = f' (i.succ.succAbove j).castSucc :=
    fun j hj => ite_eq_right fun h => (not_lt_of_ge hj h.1).elim
  have hf_gt : ∀ j, i < j → f j = if M < f' (i.succ.succAbove j).castSucc then
      f' (i.succ.succAbove j).castSucc - 1 else f' (i.succ.succAbove j).castSucc :=
    fun j hj => by dsimp only [f]; rw [if_congr (and_iff_right hj) rfl rfl]
  have hne_M : ∀ {j : Fin m}, i < j → f' (i.succ.succAbove j).castSucc ≠ M := fun {j} hij =>
    (congrArg Fin.castSucc (i.succ.succAbove_of_le_castSucc j
      (Fin.succ_le_castSucc_iff.2 hij))) ▸ hno_M j hij
  have hle_M : ∀ j ≤ i, f j ≤ M := fun j hj => by
    have := (mem_lrMax_iff.1 hi_lr) (i.succ.succAbove j).castSucc
      (Fin.castSucc_lt_castSucc_iff.2 (succAbove_lt_succ_iff.2 hj)); rw [hf_le j hj]; omega
  obtain ⟨r, hri, hfr⟩ : ∃ r ≤ i, f r = M := by
    obtain ⟨q, hq, hfq⟩ := hstep i.succ.castSucc M (by rw [hi_val]; exact Nat.lt_succ_self M)
    obtain ⟨r, rfl⟩ := eq_splitEmb_of_ne i
      (ne_of_lt (lt_trans hq (Fin.castSucc_lt_last _))) (Fin.ne_of_lt hq)
    have hr_le := succAbove_lt_succ_iff.1 (Fin.castSucc_lt_castSucc_iff.1 hq)
    exact ⟨r, hr_le, by rw [hf_le r hr_le, hfq]⟩
  have hpref : prefixMax f i = M := le_antisymm
    (by rw [prefixMax_def]; exact Finset.sup_le fun j hj => hle_M j (mem_filter.1 hj).2)
    (hfr ▸ le_prefixMax_of_le f hri)
  have hins_eq : rgfInsertSplit i f = f' := by
    ext x; cases x using Fin.lastCases with
    | last => rw [rgfInsertSplit_last, hpref]
    | cast x' =>
      rcases Fin.eq_self_or_eq_succAbove i.succ x' with rfl | ⟨j, rfl⟩
      · rw [rgfInsertSplit_insert, hpref, hi_val]
      · rw [rgfInsertSplit_emb, hpref]; rcases le_or_gt j i with hji | hij
        · rw [ite_eq_right fun h => (not_lt_of_ge hji h.1).elim, hf_le j hji]
        · have := hne_M hij; rw [hf_gt j hij]; split_ifs <;> omega
  have hrgf : IsRestrictedGrowth f := by
    rw [isRestrictedGrowth_iff]; refine ⟨fun _ => ?_, fun j v hv => ?_⟩
    · have h0 : (⟨0, i.pos⟩ : Fin m) ≤ i := Nat.zero_le _
      rw [hf_le ⟨0, i.pos⟩ h0, show (i.succ.succAbove ⟨0, i.pos⟩).castSucc = (0 : Fin (m + 2))
        by rw [i.succ.succAbove_of_castSucc_lt _ (Fin.castSucc_lt_succ_iff.2 h0)]; rfl]
      exact (isRestrictedGrowth_iff.1 hrgf').1 (Nat.succ_pos _)
    · rcases le_or_gt j i with hji | hij
      · rw [hf_le j hji] at hv; obtain ⟨q, hqj, hfq⟩ := hstep (i.succ.succAbove j).castSucc v hv
        obtain ⟨s, hsj, rfl⟩ := eq_splitEmb_of_lt hqj hji
        exact ⟨s, hsj, by rw [hf_le s (le_trans (le_of_lt hsj) hji), hfq]⟩
      · rcases lt_or_ge v M with hv_lt | _
        · have hlt' : v < f' (i.succ.succAbove r).castSucc := by rwa [← hf_le r hri, hfr]
          obtain ⟨q, hqr, hfq⟩ := hstep (i.succ.succAbove r).castSucc v hlt'
          obtain ⟨s, hsr, rfl⟩ := eq_splitEmb_of_lt hqr hri
          exact ⟨s, lt_trans hsr (lt_of_le_of_lt hri hij),
            by rw [hf_le s (le_trans (le_of_lt hsr) hri), hfq]⟩
        · have := hne_M hij; rw [hf_gt j hij] at hv; split_ifs at hv <;> try omega
          obtain ⟨q, hqj, hfq⟩ := hstep (i.succ.succAbove j).castSucc (v + 1) (by omega)
          rcases lt_trichotomy q i.succ.castSucc with hq_lt | rfl | hq_gt
          · have := (mem_lrMax_iff.1 hi_lr) q hq_lt; omega
          · rw [hi_val] at hfq; exact ⟨r, lt_of_le_of_lt hri hij, hfr.trans (by omega)⟩
          · obtain ⟨s, rfl⟩ := eq_splitEmb_of_ne i
              (ne_of_lt (lt_trans hqj (Fin.castSucc_lt_last _))) (Fin.ne_of_lt hq_gt).symm
            have his := succ_lt_succAbove_iff.1 (Fin.castSucc_lt_castSucc_iff.1 hq_gt)
            refine ⟨s, (splitEmb_strictMono i).lt_iff_lt.1 hqj, ?_⟩
            rw [hf_gt s his]; split_ifs <;> omega
  have hlr_eq := hins_eq ▸ (rgfInsertSplit_lrMax (i := i) (f := f))
  have hcnt_f : lrMaxCount f = k - 1 := by
    have hc := congrArg Finset.card hlr_eq
    rw [card_insert_of_notMem (succ_castSucc_notMem_splitImg i _), card_image_of_injective _
      (splitEmb_strictMono i).injective, ← lrMaxCount_def, ← lrMaxCount_def, hcnt] at hc; omega
  refine ⟨isMergingFreeRGF_iff.2 ⟨hrgf, fun s hs hpos => ?_⟩, hcnt_f, hins_eq⟩
  have hs_lr' := hlr_eq ▸ mem_insert_of_mem (mem_image_of_mem _ hs)
  rcases le_or_gt s i with hsi | his
  · have hfs' : f' (i.succ.succAbove s).castSucc = f s := (hf_le s hsi).symm
    have hpos' : 0 < f' (i.succ.succAbove s).castSucc := hfs'.symm ▸ hpos
    obtain ⟨t', hst', hft'⟩ := hmf' _ hs_lr' hpos'
    have ht'_lt_M : f' t' < M := by have := hle_M s hsi; omega
    obtain ⟨t, rfl⟩ := eq_splitEmb_of_ne i (q := t')
      (fun h => by rw [h] at ht'_lt_M; exact lt_irrefl M ht'_lt_M)
      (fun h => by rw [h, hi_val] at ht'_lt_M; dsimp [M] at ht'_lt_M; omega)
    refine ⟨t, (splitEmb_strictMono i).lt_iff_lt.1 hst', ?_⟩
    rcases le_or_gt t i with hti | hit
    · change f t = f s - 1; rw [hf_le t hti, hft', hfs']
    · change f t = f s - 1; rw [hf_gt t hit,
        ite_eq_right fun h => (not_lt_of_ge (le_of_lt ht'_lt_M) h).elim, hft', hfs']
  · have hM_lt : M < f s := hfr ▸ (mem_lrMax_iff.1 hs) r (lt_of_le_of_lt hri his)
    have hfs' : f' (i.succ.succAbove s).castSucc = f s + 1 := by
      rw [← hins_eq, rgfInsertSplit_emb, hpref]; simp [his, le_of_lt hM_lt]
    obtain ⟨t', hst', hft'⟩ := hmf' _ hs_lr' (by omega); have hgt_M' : M < f' t' := by omega
    have hsucc_lt :=
      lt_trans (Fin.castSucc_lt_castSucc_iff.2 (succ_lt_succAbove_iff.2 his)) hst'
    obtain ⟨t, rfl⟩ := eq_splitEmb_of_ne i (q := t')
      (fun h => by rw [h] at hgt_M'; exact lt_irrefl M hgt_M') (Fin.ne_of_lt hsucc_lt).symm
    refine ⟨t, (splitEmb_strictMono i).lt_iff_lt.1 hst', ?_⟩
    change f t = f s - 1; rw [hf_gt t (lt_trans his ((splitEmb_strictMono i).lt_iff_lt.1 hst'))]
    split_ifs; rw [hft', hfs']; omega
/-- Explicit bijection `T_{m+2, k} ≃ (Fin k × T_{m+1, k}) ⊕ (Fin m × T_{m, k-1})` for
`1 ≤ k`. -/
def mergingFreeRGFBlocksRecEquiv (m k : ℕ) (hk : 1 ≤ k) :
    (Fin k × {f : Fin (m + 1) → ℕ // IsMergingFreeRGF f ∧ lrMaxCount f = k}) ⊕
      (Fin m × {f : Fin m → ℕ // IsMergingFreeRGF f ∧ lrMaxCount f = k - 1}) ≃
      {f' : Fin (m + 2) → ℕ // IsMergingFreeRGF f' ∧ lrMaxCount f' = k} where
  toFun := Sum.elim
    (fun ⟨c, f⟩ => ⟨rgfAppendBlock f.1 c, rgfAppendBlock_mem_blocks f.2.1 f.2.2 c⟩)
    (fun ⟨i, f⟩ => ⟨rgfInsertSplit i f.1, rgfInsertSplit_mem_blocks hk i f.2.1 f.2.2⟩)
  invFun f' := if hinit : IsMergingFreeRGF (Fin.init f'.1) then
      Sum.inl (⟨f'.1 (Fin.last (m + 1)), lt_of_lt_of_eq
        (lt_lrMaxCount_of_rgf (isMergingFreeRGF_iff.1 f'.2.1).1 (Fin.last (m + 1))) f'.2.2⟩,
        ⟨Fin.init f'.1, hinit, Eq.trans (by rw [lrMaxCount_def, lrMaxCount_def,
          lrMax_init_eq_of_last_notMem (last_notMem_lrMax_of_isMergingFreeRGF f'.2.1),
          card_image_of_injective _ (Fin.castSucc_injective _)]) f'.2.2⟩)
    else have hp := rgfEraseSplit_props f'.2.1 f'.2.2 hinit
      Sum.inr (splitIndex f'.2.1 hinit, ⟨_, hp.1, hp.2.1⟩)
  left_inv := by
    rintro (⟨c, f⟩ | ⟨i, f⟩) <;> dsimp only [Sum.elim]
    · have hinit : IsMergingFreeRGF (Fin.init (rgfAppendBlock f.1 c)) := by
        rw [init_rgfAppendBlock]; exact f.2.1
      rw [dite_eq_left hinit]; congr 1; exact Prod.ext (by ext; simp) (Subtype.ext (by simp))
    · have hnot := not_isMergingFreeRGF_init_rgfInsertSplit i f.1; rw [dite_eq_right hnot]
      set f' : {f' : Fin (m + 2) → ℕ // IsMergingFreeRGF f' ∧ lrMaxCount f' = k} :=
        ⟨rgfInsertSplit i f.1, rgfInsertSplit_mem_blocks hk i f.2.1 f.2.2⟩
      set i' := splitIndex f'.2.1 hnot
      obtain ⟨hi'_lr, hi'_val, _⟩ := splitIndex_spec f'.2.1 hnot
      have hi_lr : i.succ.castSucc ∈ lrMax f'.1 := by
        change i.succ.castSucc ∈ lrMax (rgfInsertSplit i f.1)
        rw [rgfInsertSplit_lrMax]; exact mem_insert_self _ _
      have hi_eq_val : f'.1 i'.succ.castSucc = f'.1 i.succ.castSucc := by
        dsimp only [i']; rw [hi'_val, show f'.1 (Fin.last (m + 1)) = prefixMax f.1 i from
          rgfInsertSplit_last i f.1, ← rgfInsertSplit_insert i f.1]
      have hi_eq : i' = i := Fin.succ_injective _
        (Fin.castSucc_injective _ (lrMax_injOn f'.1 hi'_lr hi_lr hi_eq_val))
      congr 1; refine Prod.ext hi_eq (Subtype.ext (funext fun j => ?_))
      have hsub := congrArg (·.succ.succAbove j) hi_eq
      change (let v := rgfInsertSplit i f.1 (i'.succ.succAbove j).castSucc
          if i' < j ∧ rgfInsertSplit i f.1 (Fin.last (m + 1)) < v then v - 1 else v) = f.1 j
      dsimp only; rw [hsub, rgfInsertSplit_emb, rgfInsertSplit_last, hi_eq]; split_ifs <;> omega
  right_inv f' := Subtype.ext <| by
    dsimp only; split_ifs with hinit
    · exact Fin.snoc_init_self f'.1
    · exact (rgfEraseSplit_props f'.2.1 f'.2.2 hinit).2.2

/-- Canonical-form recurrence for merging-free restricted growth functions with `k` blocks
(`2 ≤ n`, `1 ≤ k`), deduced from `mergingFreeRGFBlocksRecEquiv`. -/
theorem card_mergingFreeRGFBlocks_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    Fintype.card {f : Fin n → ℕ // IsMergingFreeRGF f ∧ lrMaxCount f = k} =
      k * Fintype.card {f : Fin (n - 1) → ℕ // IsMergingFreeRGF f ∧ lrMaxCount f = k} +
        (n - 2) * Fintype.card
          {f : Fin (n - 2) → ℕ // IsMergingFreeRGF f ∧ lrMaxCount f = k - 1} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : m + 2 - 1 = m + 1 := rfl
  have h2 : m + 2 - 2 = m := rfl
  rw [h1, h2, ← Fintype.card_congr (mergingFreeRGFBlocksRecEquiv m k hk),
    Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Verification of `rgfInsertSplit` on `f = 12132 ∈ T_{5,3}` and `i = 2` (1-indexed `3`),
yielding `f' = 1213432 ∈ T_{7,4}`. -/
theorem rgfInsertSplit_example :
    rgfInsertSplit (2 : Fin 5) ![0, 1, 0, 2, 1] = ![0, 1, 0, 2, 3, 2, 1] ∧
      IsMergingFreeRGF ![0, 1, 0, 2, 1] ∧ lrMaxCount ![0, 1, 0, 2, 1] = 3 ∧
      IsMergingFreeRGF ![0, 1, 0, 2, 3, 2, 1] ∧ lrMaxCount ![0, 1, 0, 2, 3, 2, 1] = 4 := by
  refine ⟨by ext k; fin_cases k <;>
    simp only [rgfInsertSplit_def, prefixMax_def] <;> decide, ?_⟩
  simp only [isMergingFreeRGF_iff, isRestrictedGrowth_iff, lrMaxCount_def, lrMax_def]; decide

end

end Papers.arxiv_2101_07081
