module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On Taylor series of zeros with general base function", arXiv:2103.07831 (v1),
https://arxiv.org/abs/2103.07831. Original paper copyright (c) 2021 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2103_07831.LogSurface
public import Papers.arxiv_2103_07831.Partitions

import Mathlib.Analysis.Analytic.Binomial

/-!
# Multivariate Set-Partition Faà di Bruno Formula and Implicit Root Derivatives

Formalization of the multivariate set-partition Faà di Bruno formula and its specializations to the
perturbed base-function implicit equation from Mario DeFranco, *On Taylor series of zeros with
general base function* (`arXiv:2103.07831v1`):

* **Multivariate set-partition Faà di Bruno formula (`partialDerivMultiset_comp`)**: for
  $h : \mathbb{C} \to \mathbb{C}$, $\psi : \mathbb{C}^d \to \mathbb{C}$, and a nonempty
  ordered multiset $I \in \mathrm{List}(\mathrm{Fin}\, d)$, expresses $\partial_I (h \circ \psi)$
  at $\mathbf{a}$ as a sum over $k \in [1, |I|]$ and set partitions $s \in S(|I|, k)$.
* **Base-function and complex-power composition formulas**: derives analyticity of the base
  projection and complex powers of a `LogSurface`-valued map $\phi$ from analyticity of
  `logVal ∘ φ` (`analyticAt_proj_of_analyticAt_logVal`, `analyticAt_cpow_of_analyticAt_logVal`),
  and specializes `partialDerivMultiset_comp` to `g (φ a).proj` (`partialDerivMultiset_base_comp`)
  and `(φ a).cpow γ₀` (`partialDerivMultiset_cpow_comp`).
* **Coordinate-multiplication and implicit-equation differentiation**: proves
  `partialDerivMultiset_coord_mul_cpow` (and its $|I| \ge 2$ form
  `partialDerivMultiset_coord_mul_cpow_of_two_le`), the perturbed base-function composition
  identities `partialDerivMultiset_perturbedBaseFun_comp_singleton` and
  `partialDerivMultiset_perturbedBaseFun_comp`, and the implicit-equation derivative relations
  `implicit_zero_deriv_one`, `implicit_zero_deriv_one_eq_neg_div`, `implicit_zero_deriv_eq`, and
  the concrete sheet-$1$ witness `implicit_zero_deriv_one_witness`.

## Main declarations

* `Papers.arxiv_2103_07831.partialDerivMultiset_comp`
* `Papers.arxiv_2103_07831.sum_setPartitionsFin_one`
* `Papers.arxiv_2103_07831.analyticAt_proj_of_analyticAt_logVal`
* `Papers.arxiv_2103_07831.analyticAt_cpow_of_analyticAt_logVal`
* `Papers.arxiv_2103_07831.partialDerivMultiset_base_comp`
* `Papers.arxiv_2103_07831.partialDerivMultiset_cpow_comp`
* `Papers.arxiv_2103_07831.partialDerivMultiset_coord_mul_cpow`
* `Papers.arxiv_2103_07831.partialDerivMultiset_coord_mul_cpow_of_two_le`
* `Papers.arxiv_2103_07831.partialDerivMultiset_perturbedBaseFun_comp_singleton`
* `Papers.arxiv_2103_07831.partialDerivMultiset_perturbedBaseFun_comp`
* `Papers.arxiv_2103_07831.implicit_zero_deriv_one`, `implicit_zero_deriv_one_eq_neg_div`
* `Papers.arxiv_2103_07831.implicit_zero_deriv_eq`, `implicit_zero_deriv_one_witness`

## Source correspondence

* `main.tex` (`arXiv:2103.07831v1`):
  * Proof of Theorem `\ref{t phi F}` (lines 431–435): `implicit_zero_deriv_one`,
    `implicit_zero_deriv_one_eq_neg_div`.
  * Equations `\eqref{psi f}`–`\eqref{psi g}` (lines 439–442): `partialDerivMultiset_comp`,
    `partialDerivMultiset_base_comp`, `partialDerivMultiset_cpow_comp`,
    `partialDerivMultiset_perturbedBaseFun_comp`.
  * Equations `\eqref{phi f}`, `\eqref{k c}`, `\eqref{phi I}` (lines 446–450):
    `implicit_zero_deriv_eq`.
  * Proof of Theorem `\ref{t Taylor int}`, equation `\eqref{after 0}` (lines 657–664):
    `partialDerivMultiset_coord_mul_cpow`, `partialDerivMultiset_coord_mul_cpow_of_two_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_07831

open Filter Topology

/-! ### 1. Partition combinatorics and block sublist helpers -/

private def blockList {d : ℕ} (I : List (Fin d)) (B : Finset ℕ) : List (Fin d) :=
  (B.sort (· ≤ ·)).filterMap (fun j ↦ I[j]?)

private lemma list_attach_map_getElem_eq_filterMap {d : ℕ} (I : List (Fin d)) :
    ∀ (L : List ℕ) (hL : ∀ j ∈ L, j < I.length),
      (L.attach.map fun ⟨j, hj⟩ ↦ I[j]'(hL j hj)) = L.filterMap (fun j ↦ I[j]?)
  | [], _ => rfl
  | a :: L, hL => by
    have ha : a < I.length := hL a (by simp)
    simp only [List.attach_cons, List.map_cons, List.map_map, List.filterMap_cons,
      List.getElem?_eq_getElem ha]
    congr 1
    exact list_attach_map_getElem_eq_filterMap I L fun j hj ↦ hL j (by simp [hj])

private lemma blockList_eq_multisetPartOfSetPart {d k : ℕ} (I : List (Fin d))
    (s : OrderedSetPartition (Finset.range I.length) k) (i : Fin k) :
    blockList I (s.parts i) = multisetPartOfSetPart I s i := by
  rw [blockList, multisetPartOfSetPart_def]
  symm
  exact list_attach_map_getElem_eq_filterMap I ((s.parts i).sort (· ≤ ·))
    fun j hj ↦ Finset.mem_range.mp (s.subset i ((Finset.mem_sort (· ≤ ·)).mp hj))

private lemma list_perm_filterMap {α β : Type*} (f : α → Option β) {L₁ L₂ : List α}
    (h : L₁.Perm L₂) : (L₁.filterMap f).Perm (L₂.filterMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih =>
    simp only [List.filterMap_cons]
    cases f x with
    | none => exact ih
    | some b => exact ih.cons b
  | swap x y L =>
    simp only [List.filterMap_cons]
    cases f x <;> cases f y
    · exact .refl _
    · exact .refl _
    · exact .refl _
    · exact .swap _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma blockList_singleton_zero {d : ℕ} (j₀ : Fin d) (I' : List (Fin d)) :
    blockList (j₀ :: I') {0} = [j₀] := by
  simp [blockList]

private lemma blockList_insert_zero_perm {d : ℕ} (j₀ : Fin d) (I' : List (Fin d)) {B : Finset ℕ}
    (h0 : 0 ∉ B) :
    (blockList (j₀ :: I') (insert 0 B)).Perm (j₀ :: blockList (j₀ :: I') B) := by
  have hsort : ((insert 0 B).sort (· ≤ ·)).Perm (0 :: B.sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe, Finset.sort_eq, Finset.insert_val_of_notMem h0]
    change _ = 0 ::ₘ ((B.sort (· ≤ ·) : List ℕ) : Multiset ℕ)
    rw [Finset.sort_eq]
  simpa [blockList] using list_perm_filterMap (fun j ↦ (j₀ :: I')[j]?) hsort

private lemma blockList_map_succ_perm {d : ℕ} (j₀ : Fin d) (I' : List (Fin d)) (B : Finset ℕ) :
    (blockList (j₀ :: I') (B.map ⟨Nat.succ, Nat.succ_injective⟩)).Perm (blockList I' B) := by
  have hsort : ((B.map ⟨Nat.succ, Nat.succ_injective⟩).sort (· ≤ ·)).Perm
      ((B.sort (· ≤ ·)).map Nat.succ) := by
    rw [← Multiset.coe_eq_coe, Finset.sort_eq, Finset.map_val]
    change _ = ((B.sort (· ≤ ·) : List ℕ) : Multiset ℕ).map Nat.succ
    rw [Finset.sort_eq]
    rfl
  have hf := list_perm_filterMap (fun j ↦ (j₀ :: I')[j]?) hsort
  rwa [List.filterMap_map] at hf

private noncomputable def finpartitionMapEmb {H : Finset ℕ} (e : ℕ ↪ ℕ) (P : Finpartition H) :
    Finpartition (H.map e) where
  parts := P.parts.image (Finset.map e)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
    rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
    rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
    exact (Finset.disjoint_map e).mpr (P.disjoint hA' hB' fun h ↦ hAB (congrArg _ h))
  sup_parts := by
    rw [Finset.sup_image, Function.id_comp]
    have hsup : P.parts.sup (fun A ↦ A.map e) = (P.parts.sup id).map e := by
      refine Finset.induction_on P.parts (by simp) fun A s _ ih ↦ ?_
      rw [Finset.sup_insert, Finset.sup_insert, ih, id_eq, Finset.map_union]
    rw [hsup, P.sup_parts]
  bot_notMem h := by
    rcases Finset.mem_image.mp h with ⟨A', hA', h0⟩
    rw [Finset.bot_eq_empty, Finset.map_eq_empty] at h0
    exact P.ne_empty hA' h0

@[simp]
private lemma finpartitionMapEmb_parts {H : Finset ℕ} (e : ℕ ↪ ℕ) (P : Finpartition H) :
    (finpartitionMapEmb e P).parts = P.parts.image (Finset.map e) :=
  rfl

private noncomputable def finpartitionPreimageEmb {H : Finset ℕ} (e : ℕ ↪ ℕ)
    (Q : Finpartition (H.map e)) : Finpartition H where
  parts := Q.parts.image (fun A ↦ A.preimage e e.injective.injOn)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
    rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
    rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact Finset.disjoint_left.mp (Q.disjoint hA' hB' fun h ↦ hAB (by subst h; rfl))
      (Finset.mem_preimage.mp hxA) (Finset.mem_preimage.mp hxB)
  sup_parts := by
    rw [Finset.sup_image, Finset.sup_eq_biUnion]
    ext x
    simp only [Function.comp_apply, id_eq, Finset.mem_biUnion, Finset.mem_preimage]
    constructor
    · rintro ⟨A', hA', hx⟩
      rcases Finset.mem_map.mp (Q.le hA' hx) with ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy
    · intro hx
      obtain ⟨A', hA', hxA'⟩ := Q.exists_mem (Finset.mem_map_of_mem e hx)
      exact ⟨A', hA', hxA'⟩
  bot_notMem h := by
    rcases Finset.mem_image.mp h with ⟨A', hA', h0⟩
    obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts hA'
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (Q.le hA' hy)
    have hx0 : x ∈ A'.preimage e e.injective.injOn := Finset.mem_preimage.mpr hy
    rw [Finset.bot_eq_empty] at h0
    rw [h0] at hx0
    exact Finset.notMem_empty x hx0

private noncomputable def finpartitionMapEmbEquiv {H : Finset ℕ} (e : ℕ ↪ ℕ) (k : ℕ) :
    { P : Finpartition H // P.parts.card = k } ≃
      { Q : Finpartition (H.map e) // Q.parts.card = k } where
  toFun P := ⟨finpartitionMapEmb e P.1, by
    rw [finpartitionMapEmb_parts, Finset.card_image_of_injective _ (Finset.map_injective e), P.2]⟩
  invFun Q := ⟨finpartitionPreimageEmb e Q.1, by
    change (Q.1.parts.image (fun A ↦ A.preimage e e.injective.injOn)).card = k
    rw [Finset.card_image_of_injOn, Q.2]
    intro A hA B hB hAB
    ext y
    constructor <;> intro hy
    · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (Q.1.le hA hy)
      exact Finset.mem_preimage.mp ((Finset.ext_iff.mp hAB x).mp (Finset.mem_preimage.mpr hy))
    · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (Q.1.le hB hy)
      exact Finset.mem_preimage.mp ((Finset.ext_iff.mp hAB x).mpr (Finset.mem_preimage.mpr hy))⟩
  left_inv P := by
    apply Subtype.ext
    ext B
    change B ∈ (P.1.parts.image (Finset.map e)).image
        (fun A ↦ A.preimage e e.injective.injOn) ↔ B ∈ P.1.parts
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, hAB⟩
      have hpre : (A.map e).preimage e e.injective.injOn = A := by ext x; simp
      rwa [← hAB, hpre]
    · intro hB
      exact ⟨B.map e, ⟨B, hB, rfl⟩, by ext x; simp⟩
  right_inv Q := by
    apply Subtype.ext
    ext B
    change B ∈ (Q.1.parts.image (fun A ↦ A.preimage e e.injective.injOn)).image (Finset.map e) ↔
      B ∈ Q.1.parts
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, hAB⟩
      have hmap : (A.preimage e e.injective.injOn).map e = A := by
        ext y
        simp only [Finset.mem_map, Finset.mem_preimage]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ by
          obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (Q.1.le hA hy)
          exact ⟨x, hy, rfl⟩⟩
      rwa [← hAB, hmap]
    · intro hB
      refine ⟨B.preimage e e.injective.injOn, ⟨B, hB, rfl⟩, ?_⟩
      ext y
      simp only [Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (Q.1.le hB hy)
        exact ⟨x, hy, rfl⟩⟩

private lemma finpartition_range_one_parts (P : Finpartition (Finset.range 1)) :
    P.parts = {{0}} := by
  have hmem : P.part 0 ∈ P.parts := P.part_mem.mpr (by simp)
  have hpart : P.part 0 = {0} := by
    apply Finset.Subset.antisymm
    · intro x hx
      simpa [Finset.range_one] using P.part_subset 0 hx
    · exact Finset.singleton_subset_iff.mpr (P.mem_part (by simp))
  rw [hpart] at hmem
  exact (Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun B hB ↦ by
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    have hx0 : x = 0 := by simpa [Finset.range_one] using P.le hB hx
    subst hx0
    exact P.eq_of_mem_parts hB hmem hx (Finset.mem_singleton_self 0)⟩)

private lemma finpartition_insert_sup_erase_singleton {H : Finset ℕ} {a : ℕ} (ha : a ∉ H)
    {P : Finpartition (insert a H)} (hsing : {a} ∈ P.parts) :
    (P.parts.erase {a}).sup id = H := by
  ext x
  simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_erase, id_eq]
  constructor
  · rintro ⟨B, ⟨hne, hBP⟩, hxB⟩
    rcases Finset.mem_insert.mp (P.le hBP hxB) with rfl | hxH
    · exact absurd (P.eq_of_mem_parts hBP hsing hxB (Finset.mem_singleton_self x)) hne
    · exact hxH
  · intro hxH
    have hxa : x ≠ a := fun h ↦ ha (h ▸ hxH)
    refine ⟨P.part x, ⟨fun hpa ↦ hxa ?_, P.part_mem.mpr (Finset.mem_insert_of_mem hxH)⟩,
      P.mem_part (Finset.mem_insert_of_mem hxH)⟩
    have hmem : x ∈ ({a} : Finset ℕ) := hpa ▸ P.mem_part (Finset.mem_insert_of_mem hxH)
    exact Finset.mem_singleton.mp hmem

private def singletonZeroPartitionEquiv {H : Finset ℕ} (h0 : 0 ∉ H) (k : ℕ) :
    { P : Finpartition H // P.parts.card = k } ≃
      { Q : { Q : Finpartition (insert 0 H) // Q.parts.card = k + 1 } //
        ({0} : Finset ℕ) ∈ Q.1.parts } where
  toFun P :=
    ⟨⟨P.1.extend (Finset.singleton_ne_empty 0) (Finset.disjoint_singleton_right.mpr h0)
        ((Finset.union_comm H {0}).trans (Finset.insert_eq 0 H).symm),
      by rw [Finpartition.card_extend, P.2]⟩,
      by simp⟩
  invFun Q :=
    ⟨Q.1.1.ofSubset (Finset.erase_subset {0} Q.1.1.parts)
        (finpartition_insert_sup_erase_singleton h0 Q.2),
      by simp [Finset.card_erase_of_mem Q.2, Q.1.2]⟩
  left_inv P := by
    apply Subtype.ext
    ext B
    simp only [Finpartition.ofSubset_parts, Finpartition.extend_parts, Finset.mem_erase,
      Finset.mem_insert]
    have h0P : ({0} : Finset ℕ) ∉ P.1.parts := fun h ↦
      h0 (P.1.le h (Finset.mem_singleton_self 0))
    exact ⟨by rintro ⟨hne, rfl | hB⟩; exacts [absurd rfl hne, hB],
      fun hB ↦ ⟨fun h ↦ h0P (h ▸ hB), Or.inr hB⟩⟩
  right_inv Q := by
    apply Subtype.ext
    apply Subtype.ext
    ext B
    simp only [Finpartition.extend_parts, Finpartition.ofSubset_parts, Finset.mem_insert,
      Finset.mem_erase]
    exact ⟨by rintro (rfl | ⟨_, hB⟩); exacts [Q.2, hB],
      fun hB ↦ by
        rcases eq_or_ne B {0} with rfl | hne
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hB⟩⟩

private def adjoinZeroPart {H : Finset ℕ} (h0 : 0 ∉ H) (P : Finpartition H) {B : Finset ℕ}
    (hB : B ∈ P.parts) : Finpartition (insert 0 H) where
  parts := insert (insert 0 B) (P.parts.erase B)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun X hX Y hY hXY ↦ by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hX hY
    have h0C : ∀ C ∈ P.parts, 0 ∉ C := fun C hC hc ↦ h0 (P.le hC hc)
    rcases hX with rfl | ⟨hXB, hXP⟩ <;> rcases hY with rfl | ⟨hYB, hYP⟩
    · exact absurd rfl hXY
    · exact Finset.disjoint_insert_left.mpr ⟨h0C Y hYP, P.disjoint hB hYP hYB.symm⟩
    · exact Finset.disjoint_insert_right.mpr ⟨h0C X hXP, P.disjoint hXP hB hXB⟩
    · exact P.disjoint hXP hYP hXY
  sup_parts := by
    rw [Finset.sup_insert, id_eq, Finset.sup_eq_biUnion]
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, id_eq]
    constructor
    · rintro (hx0B | ⟨C, ⟨_, hCP⟩, hxC⟩)
      · rcases Finset.mem_insert.mp hx0B with rfl | hxB
        · exact Finset.mem_insert_self 0 H
        · exact Finset.mem_insert_of_mem (P.le hB hxB)
      · exact Finset.mem_insert_of_mem (P.le hCP hxC)
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hxH
      · exact Or.inl (Finset.mem_insert_self 0 B)
      · obtain ⟨C, hCP, hxC⟩ := P.exists_mem hxH
        rcases eq_or_ne C B with rfl | hCB
        · exact Or.inl (Finset.mem_insert_of_mem hxC)
        · exact Or.inr ⟨C, ⟨hCB, hCP⟩, hxC⟩
  bot_notMem h := by
    rcases Finset.mem_insert.mp h with h0B | hE
    · exact Finset.insert_ne_empty 0 B h0B.symm
    · exact P.bot_notMem (Finset.mem_of_mem_erase hE)

@[simp]
private lemma adjoinZeroPart_parts {H : Finset ℕ} (h0 : 0 ∉ H) (P : Finpartition H) {B : Finset ℕ}
    (hB : B ∈ P.parts) :
    (adjoinZeroPart h0 P hB).parts = insert (insert 0 B) (P.parts.erase B) :=
  rfl

private lemma adjoinZeroPart_card {H : Finset ℕ} (h0 : 0 ∉ H) (P : Finpartition H) {B : Finset ℕ}
    (hB : B ∈ P.parts) :
    (adjoinZeroPart h0 P hB).parts.card = P.parts.card := by
  have hnot : insert 0 B ∉ P.parts.erase B := fun h ↦
    h0 (P.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self 0 B))
  rw [adjoinZeroPart_parts, Finset.card_insert_of_notMem hnot, Finset.card_erase_add_one hB]

private lemma adjoinZeroPart_notMem_singleton {H : Finset ℕ} (h0 : 0 ∉ H) (P : Finpartition H)
    {B : Finset ℕ} (hB : B ∈ P.parts) :
    ({0} : Finset ℕ) ∉ (adjoinZeroPart h0 P hB).parts := by
  intro h0mem
  rw [adjoinZeroPart_parts] at h0mem
  rcases Finset.mem_insert.mp h0mem with h0B | h0E
  · obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hB
    have hy0 : y = 0 := Finset.mem_singleton.mp (h0B ▸ Finset.mem_insert_of_mem hy)
    exact h0 (hy0 ▸ P.le hB hy)
  · exact h0 (P.le (Finset.mem_of_mem_erase h0E) (Finset.mem_singleton_self 0))

private def stripZeroFromPart {H : Finset ℕ} (h0 : 0 ∉ H) (Q : Finpartition (insert 0 H))
    (hnot : ({0} : Finset ℕ) ∉ Q.parts) : Finpartition H where
  parts := insert ((Q.part 0).erase 0) (Q.parts.erase (Q.part 0))
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun X hX Y hY hXY ↦ by
    have hA : Q.part 0 ∈ Q.parts := Q.part_mem.mpr (Finset.mem_insert_self 0 H)
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hX hY
    rcases hX with rfl | ⟨hXA, hXQ⟩ <;> rcases hY with rfl | ⟨hYA, hYQ⟩
    · exact absurd rfl hXY
    · exact Finset.disjoint_of_subset_left (Finset.erase_subset 0 _) (Q.disjoint hA hYQ hYA.symm)
    · exact Finset.disjoint_of_subset_right (Finset.erase_subset 0 _) (Q.disjoint hXQ hA hXA)
    · exact Q.disjoint hXQ hYQ hXY
  sup_parts := by
    rw [Finset.sup_insert, id_eq, Finset.sup_eq_biUnion]
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_biUnion, id_eq]
    constructor
    · rintro (⟨hx0, hxA⟩ | ⟨C, ⟨_, hCQ⟩, hxC⟩)
      · exact (Finset.mem_insert.mp (Q.part_subset 0 hxA)).resolve_left hx0
      · rcases Finset.mem_insert.mp (Q.le hCQ hxC) with rfl | hxH
        · exact absurd (Q.part_eq_of_mem hCQ hxC).symm (by tauto)
        · exact hxH
    · intro hxH
      have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hxH)
      obtain ⟨C, hCQ, hxC⟩ := Q.exists_mem (Finset.mem_insert_of_mem hxH)
      rcases eq_or_ne C (Q.part 0) with rfl | hCA
      · exact Or.inl ⟨hx0, hxC⟩
      · exact Or.inr ⟨C, ⟨hCA, hCQ⟩, hxC⟩
  bot_notMem h := by
    have hA : Q.part 0 ∈ Q.parts := Q.part_mem.mpr (Finset.mem_insert_self 0 H)
    rcases Finset.mem_insert.mp h with h0E | hE
    · have hsub : Q.part 0 ⊆ {0} := fun x hx ↦ Finset.mem_singleton.mpr (by
        by_contra hx0
        have hmem : x ∈ (Q.part 0).erase 0 := Finset.mem_erase.mpr ⟨hx0, hx⟩
        rw [Finset.bot_eq_empty] at h0E
        rw [← h0E] at hmem
        exact Finset.notMem_empty x hmem)
      have heq : Q.part 0 = {0} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (Q.mem_part (by simp)))
      exact hnot (heq ▸ hA)
    · exact Q.bot_notMem (Finset.mem_of_mem_erase hE)

private lemma stripZeroFromPart_mem {H : Finset ℕ} (h0 : 0 ∉ H) (Q : Finpartition (insert 0 H))
    (hnot : ({0} : Finset ℕ) ∉ Q.parts) :
    (Q.part 0).erase 0 ∈ (stripZeroFromPart h0 Q hnot).parts :=
  Finset.mem_insert_self _ _

private lemma stripZeroFromPart_card {H : Finset ℕ} (h0 : 0 ∉ H) (Q : Finpartition (insert 0 H))
    (hnot : ({0} : Finset ℕ) ∉ Q.parts) :
    (stripZeroFromPart h0 Q hnot).parts.card = Q.parts.card := by
  have hA : Q.part 0 ∈ Q.parts := Q.part_mem.mpr (Finset.mem_insert_self 0 H)
  have hne : ((Q.part 0).erase 0).Nonempty :=
    (stripZeroFromPart h0 Q hnot).nonempty_of_mem_parts (stripZeroFromPart_mem h0 Q hnot)
  have hnot_mem : (Q.part 0).erase 0 ∉ Q.parts.erase (Q.part 0) := fun h ↦ by
    obtain ⟨x, hx⟩ := hne
    have hdisj := Q.disjoint hA (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h).symm
    exact Finset.disjoint_left.mp hdisj (Finset.erase_subset 0 _ hx) hx
  change (insert ((Q.part 0).erase 0) (Q.parts.erase (Q.part 0))).card = Q.parts.card
  rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_erase_add_one hA]

private def adjoinZeroPartitionEquiv {H : Finset ℕ} (h0 : 0 ∉ H) (k : ℕ) :
    (Σ P : { P : Finpartition H // P.parts.card = k }, P.1.parts) ≃
      { Q : { Q : Finpartition (insert 0 H) // Q.parts.card = k } //
        ({0} : Finset ℕ) ∉ Q.1.parts } where
  toFun x :=
    ⟨⟨adjoinZeroPart h0 x.1.1 x.2.2, (adjoinZeroPart_card h0 x.1.1 x.2.2).trans x.1.2⟩,
      adjoinZeroPart_notMem_singleton h0 x.1.1 x.2.2⟩
  invFun Q :=
    ⟨⟨stripZeroFromPart h0 Q.1.1 Q.2, (stripZeroFromPart_card h0 Q.1.1 Q.2).trans Q.1.2⟩,
      ⟨(Q.1.1.part 0).erase 0, stripZeroFromPart_mem h0 Q.1.1 Q.2⟩⟩
  left_inv x := by
    obtain ⟨⟨P, hP⟩, ⟨B, hB⟩⟩ := x
    let Q := adjoinZeroPart h0 P hB
    have hnot0 : ({0} : Finset ℕ) ∉ Q.parts := adjoinZeroPart_notMem_singleton h0 P hB
    have h0B : 0 ∉ B := fun hc ↦ h0 (P.le hB hc)
    have hQA : Q.part 0 = insert 0 B :=
      Q.part_eq_of_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_self 0 B)
    have hBeq : (Q.part 0).erase 0 = B := by rw [hQA, Finset.erase_insert h0B]
    have hPeq : stripZeroFromPart h0 Q hnot0 = P := by
      ext C
      change C ∈ insert ((Q.part 0).erase 0) (Q.parts.erase (Q.part 0)) ↔ C ∈ P.parts
      rw [hBeq, hQA, adjoinZeroPart_parts]
      have hnot : insert 0 B ∉ P.parts.erase B := fun h ↦
        h0 (P.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self 0 B))
      rw [Finset.erase_insert hnot, Finset.insert_erase hB]
    refine Sigma.ext (Subtype.ext hPeq) ?_
    have hsub : ∀ {P₁ P₂ : { P : Finpartition H // P.parts.card = k }} (hp : P₁ = P₂)
        {b₁ : P₁.1.parts} {b₂ : P₂.1.parts}, b₁.1 = b₂.1 → HEq b₁ b₂ := by
      intro P₁ P₂ hp b₁ b₂ hb
      subst hp
      exact heq_of_eq (Subtype.ext hb)
    exact hsub (Subtype.ext hPeq) hBeq
  right_inv Q := by
    obtain ⟨⟨Q, hQ⟩, hnot⟩ := Q
    apply Subtype.ext
    apply Subtype.ext
    ext C
    change C ∈ insert (insert 0 ((Q.part 0).erase 0))
        ((stripZeroFromPart h0 Q hnot).parts.erase ((Q.part 0).erase 0)) ↔ C ∈ Q.parts
    have hA : Q.part 0 ∈ Q.parts := Q.part_mem.mpr (Finset.mem_insert_self 0 H)
    have hins : insert 0 ((Q.part 0).erase 0) = Q.part 0 :=
      Finset.insert_erase (Q.mem_part (Finset.mem_insert_self 0 H))
    have hnot_mem : (Q.part 0).erase 0 ∉ Q.parts.erase (Q.part 0) := fun h ↦ by
      have hne : ((Q.part 0).erase 0).Nonempty :=
        (stripZeroFromPart h0 Q hnot).nonempty_of_mem_parts (stripZeroFromPart_mem h0 Q hnot)
      obtain ⟨x, hx⟩ := hne
      have hdisj := Q.disjoint hA (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h).symm
      exact Finset.disjoint_left.mp hdisj (Finset.erase_subset 0 _ hx) hx
    change C ∈ insert (insert 0 ((Q.part 0).erase 0))
        ((insert ((Q.part 0).erase 0) (Q.parts.erase (Q.part 0))).erase ((Q.part 0).erase 0)) ↔
      C ∈ Q.parts
    rw [Finset.erase_insert hnot_mem, hins, Finset.insert_erase hA]

private lemma singleton_zero_notMem_one_part {H : Finset ℕ} (hH : H.Nonempty) (h0 : 0 ∉ H)
    {Q : Finpartition (insert 0 H)} (hcard : Q.parts.card = 1) :
    ({0} : Finset ℕ) ∉ Q.parts := by
  intro hmem
  have hQ : Q.parts = {{0}} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hmem, fun B hB ↦ by
      by_contra hne
      have h1 : ({0} : Finset ℕ) ∈ Q.parts.erase B := Finset.mem_erase.mpr ⟨Ne.symm hne, hmem⟩
      have h2 : 2 ≤ Q.parts.card := by
        rw [← Finset.card_erase_add_one hB]
        exact Nat.succ_le_succ (Finset.card_pos.mpr ⟨{0}, h1⟩)
      omega⟩
  have hsup := Q.sup_parts
  rw [hQ, Finset.sup_singleton, id_eq] at hsup
  obtain ⟨x, hxH⟩ := hH
  have hx0 : x ∈ ({0} : Finset ℕ) := hsup ▸ Finset.mem_insert_of_mem hxH
  exact h0 (Finset.mem_singleton.mp hx0 ▸ hxH)

private lemma singleton_zero_mem_full_part {H : Finset ℕ} (h0 : 0 ∉ H)
    {Q : Finpartition (insert 0 H)} (hcard : Q.parts.card = H.card + 1) :
    ({0} : Finset ℕ) ∈ Q.parts := by
  have hsum : ∑ B ∈ Q.parts, B.card = (insert 0 H).card := Q.sum_card_parts
  rw [Finset.card_insert_of_notMem h0, ← hcard] at hsum
  have hall : ∀ B ∈ Q.parts, B.card = 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨B₀, hB₀, hne1⟩ := hnot
    have h2 : 2 ≤ B₀.card := by
      have hpos : 0 < B₀.card := (Q.nonempty_of_mem_parts hB₀).card_pos
      omega
    have hlt : Q.parts.card < ∑ B ∈ Q.parts, B.card := by
      calc Q.parts.card = ∑ _B ∈ Q.parts, 1 := by simp
        _ = 1 + ∑ _B ∈ Q.parts.erase B₀, 1 := (Finset.add_sum_erase Q.parts _ hB₀).symm
        _ < B₀.card + ∑ B ∈ Q.parts.erase B₀, B.card := by
          refine add_lt_add_of_lt_of_le h2 ?_
          exact Finset.sum_le_sum fun B hB ↦
            (Q.nonempty_of_mem_parts (Finset.mem_of_mem_erase hB)).card_pos
        _ = ∑ B ∈ Q.parts, B.card := Finset.add_sum_erase Q.parts Finset.card hB₀
    omega
  have hA : Q.part 0 ∈ Q.parts := Q.part_mem.mpr (Finset.mem_insert_self 0 H)
  have hA1 : (Q.part 0).card = 1 := hall _ hA
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hA1
  have h0x : 0 ∈ ({x} : Finset ℕ) := hx ▸ Q.mem_part (Finset.mem_insert_self 0 H)
  obtain rfl : 0 = x := Finset.mem_singleton.mp h0x
  rwa [← hx]

/-! ### 2. Analytic calculus helpers and multivariate Faà di Bruno formula -/

private lemma analyticAt_iteratedDeriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k f) z := by
  induction k generalizing f with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ']
    exact ih hf.deriv

private lemma partialDerivMultiset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {ψ : ι → (Fin d → ℂ) → ℂ} {a : Fin d → ℂ} (hψ : ∀ i ∈ s, AnalyticAt ℂ (ψ i) a)
    (I : List (Fin d)) :
    partialDerivMultiset (fun b ↦ ∑ i ∈ s, ψ i b) I a =
      ∑ i ∈ s, partialDerivMultiset (ψ i) I a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : (fun _ : Fin d → ℂ ↦ (0 : ℂ)) = (0 : ℂ) • (fun _ : Fin d → ℂ ↦ (0 : ℂ)) := by
      ext b; simp
    rw [hz, partialDerivMultiset_smul 0 analyticAt_const I, zero_mul]
  | @insert x s hxs ih =>
    have h1 : AnalyticAt ℂ (ψ x) a := hψ x (Finset.mem_insert_self x s)
    have h2 : AnalyticAt ℂ (fun b ↦ ∑ i ∈ s, ψ i b) a :=
      Finset.analyticAt_fun_sum s fun i hi ↦ hψ i (Finset.mem_insert_of_mem hi)
    have hsum : (fun b ↦ ∑ i ∈ insert x s, ψ i b) = ψ x + fun b ↦ ∑ i ∈ s, ψ i b := by
      ext b; simp [Finset.sum_insert hxs]
    rw [hsum, partialDerivMultiset_add h1 h2 I, ih fun i hi ↦ hψ i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert hxs]

private lemma finpartition_succ_sum_singleton {d : ℕ} {h : ℂ → ℂ} {ψ : (Fin d → ℂ) → ℂ}
    {a : Fin d → ℂ} {I : List (Fin d)} {H' : Finset ℕ} (hH'_ne : H'.Nonempty) (h0H' : 0 ∉ H')
    (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N,
      iteratedDeriv (k + 1) h (ψ a) *
        ∑ P : { P : Finpartition H' // P.parts.card = k },
          partialDerivMultiset ψ (blockList I {0}) a *
            ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList I B) a) =
      ∑ m ∈ Finset.Icc 1 (N + 1),
        iteratedDeriv m h (ψ a) *
          ∑ Q : { Q : Finpartition (insert 0 H') // Q.parts.card = m }
            with ({0} : Finset ℕ) ∈ Q.1.parts,
            ∏ C ∈ Q.1.parts, partialDerivMultiset ψ (blockList I C) a := by
  let W : Finpartition (insert 0 H') → ℂ :=
    fun Q ↦ ∏ C ∈ Q.parts, partialDerivMultiset ψ (blockList I C) a
  have hm1 : iteratedDeriv 1 h (ψ a) *
      ∑ Q : { Q : Finpartition (insert 0 H') // Q.parts.card = 1 }
        with ({0} : Finset ℕ) ∈ Q.1.parts, W Q.1 = 0 := by
    have hemp : (Finset.univ.filter fun Q : { Q : Finpartition (insert 0 H') //
        Q.parts.card = 1 } ↦ ({0} : Finset ℕ) ∈ Q.1.parts) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro Q _
      exact singleton_zero_notMem_one_part hH'_ne h0H' Q.2
    simp [hemp]
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ N + 1),
    Finset.sum_insert (by simp), hm1, zero_add]
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
       by have := (Finset.mem_Icc.mp hk).2; omega⟩)
    (fun _ _ _ _ heq ↦ by omega)
    (fun m hm ↦ ⟨m - 1, Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
       by have := (Finset.mem_Icc.mp hm).2; omega⟩,
      Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp hm).1; omega)⟩)
    (fun k _ ↦ ?_)
  refine congrArg (iteratedDeriv (k + 1) h (ψ a) * ·) ?_
  have hbi : (∑ P : { P : Finpartition H' // P.parts.card = k },
        partialDerivMultiset ψ (blockList I {0}) a *
          ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList I B) a) =
      ∑ Q : { Q : { Q : Finpartition (insert 0 H') // Q.parts.card = k + 1 } //
        ({0} : Finset ℕ) ∈ Q.1.parts }, W Q.1.1 := by
    refine Fintype.sum_equiv (singletonZeroPartitionEquiv h0H' k) _ _ fun P ↦ ?_
    have hnot0 : ({0} : Finset ℕ) ∉ P.1.parts := fun hmem ↦
      h0H' (P.1.le hmem (Finset.mem_singleton_self 0))
    simp [W, singletonZeroPartitionEquiv, Finpartition.extend_parts, Finset.prod_insert hnot0]
  rw [hbi]
  exact Finset.sum_bij (fun Q _ ↦ Q.1)
    (fun Q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q.2⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext heq)
    (fun Q hQ ↦ ⟨⟨Q, (Finset.mem_filter.mp hQ).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma finpartition_succ_sum_adjoin {d : ℕ} {h : ℂ → ℂ} {ψ : (Fin d → ℂ) → ℂ}
    {a : Fin d → ℂ} {I : List (Fin d)} {H' : Finset ℕ} (h0H' : 0 ∉ H') (N : ℕ)
    (hH'_card : H'.card = N) :
    (∑ k ∈ Finset.Icc 1 N,
      iteratedDeriv k h (ψ a) *
        ∑ P : { P : Finpartition H' // P.parts.card = k },
          ∑ B ∈ P.1.parts,
            partialDerivMultiset ψ (blockList I (insert 0 B)) a *
              ∏ C ∈ P.1.parts.erase B, partialDerivMultiset ψ (blockList I C) a) =
      ∑ k ∈ Finset.Icc 1 (N + 1),
        iteratedDeriv k h (ψ a) *
          ∑ Q : { Q : Finpartition (insert 0 H') // Q.parts.card = k }
            with ({0} : Finset ℕ) ∉ Q.1.parts,
            ∏ C ∈ Q.1.parts, partialDerivMultiset ψ (blockList I C) a := by
  let W : Finpartition (insert 0 H') → ℂ :=
    fun Q ↦ ∏ C ∈ Q.parts, partialDerivMultiset ψ (blockList I C) a
  have hmN : iteratedDeriv (N + 1) h (ψ a) *
      ∑ Q : { Q : Finpartition (insert 0 H') // Q.parts.card = N + 1 }
        with ({0} : Finset ℕ) ∉ Q.1.parts, W Q.1 = 0 := by
    have hemp : (Finset.univ.filter fun Q : { Q : Finpartition (insert 0 H') //
        Q.parts.card = N + 1 } ↦ ({0} : Finset ℕ) ∉ Q.1.parts) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro Q _ hnot
      exact hnot (singleton_zero_mem_full_part h0H' (Q.2.trans (congrArg (· + 1) hH'_card.symm)))
    simp [hemp]
  rw [← Finset.insert_Icc_sub_one_right_eq_Icc (by omega : 1 ≤ N + 1),
    Finset.sum_insert (by simp), Nat.add_sub_cancel, hmN, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine congrArg (iteratedDeriv k h (ψ a) * ·) ?_
  have hbi : (∑ P : { P : Finpartition H' // P.parts.card = k },
        ∑ B ∈ P.1.parts,
          partialDerivMultiset ψ (blockList I (insert 0 B)) a *
            ∏ C ∈ P.1.parts.erase B, partialDerivMultiset ψ (blockList I C) a) =
      ∑ Q : { Q : { Q : Finpartition (insert 0 H') // Q.parts.card = k } //
        ({0} : Finset ℕ) ∉ Q.1.parts }, W Q.1.1 := by
    have hsig :
        (∑ P : { P : Finpartition H' // P.parts.card = k },
          ∑ B ∈ P.1.parts,
            partialDerivMultiset ψ (blockList I (insert 0 B)) a *
              ∏ C ∈ P.1.parts.erase B, partialDerivMultiset ψ (blockList I C) a) =
        ∑ x : (Σ P : { P : Finpartition H' // P.parts.card = k }, P.1.parts),
          partialDerivMultiset ψ (blockList I (insert 0 x.2.1)) a *
            ∏ C ∈ x.1.1.parts.erase x.2.1, partialDerivMultiset ψ (blockList I C) a := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      exact (Finset.sum_coe_sort P.1.parts _).symm
    rw [hsig]
    refine Fintype.sum_equiv (adjoinZeroPartitionEquiv h0H' k) _ _ fun x ↦ ?_
    have hnot : insert 0 x.2.1 ∉ x.1.1.parts.erase x.2.1 := fun hmem ↦
      h0H' (x.1.1.le (Finset.mem_of_mem_erase hmem) (Finset.mem_insert_self 0 x.2.1))
    simp [W, adjoinZeroPartitionEquiv, adjoinZeroPart_parts, Finset.prod_insert hnot]
  rw [hbi]
  exact Finset.sum_bij (fun Q _ ↦ Q.1)
    (fun Q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q.2⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext heq)
    (fun Q hQ ↦ ⟨⟨Q, (Finset.mem_filter.mp hQ).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma finpartition_sum_congr_set {H₁ H₂ : Finset ℕ} (h : H₁ = H₂) (k : ℕ)
    (f : Finset (Finset ℕ) → ℂ) :
    (∑ P : { P : Finpartition H₁ // P.parts.card = k }, f P.1.parts) =
      ∑ P : { P : Finpartition H₂ // P.parts.card = k }, f P.1.parts := by
  subst h
  rfl

private lemma finpartition_fderiv_step {d : ℕ} {h : ℂ → ℂ} {ψ : (Fin d → ℂ) → ℂ}
    {a : Fin d → ℂ} (hh : AnalyticAt ℂ h (ψ a)) (hψ : AnalyticAt ℂ ψ a)
    (j₀ : Fin d) (I₁ : List (Fin d)) {H' : Finset ℕ} (h0H' : 0 ∉ H') (N : ℕ) :
    fderiv ℂ (fun b ↦ ∑ k ∈ Finset.Icc 1 N,
        iteratedDeriv k h (ψ b) *
          ∑ P : { P : Finpartition H' // P.parts.card = k },
            ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList (j₀ :: I₁) B) b) a
      (Pi.single j₀ 1) =
      (∑ k ∈ Finset.Icc 1 N,
        iteratedDeriv (k + 1) h (ψ a) *
          ∑ P : { P : Finpartition H' // P.parts.card = k },
            (partialDerivMultiset ψ (blockList (j₀ :: I₁) {0}) a *
              ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList (j₀ :: I₁) B) a)) +
      ∑ k ∈ Finset.Icc 1 N,
        iteratedDeriv k h (ψ a) *
          ∑ P : { P : Finpartition H' // P.parts.card = k },
            ∑ B ∈ P.1.parts,
              partialDerivMultiset ψ (blockList (j₀ :: I₁) (insert 0 B)) a *
                ∏ C ∈ P.1.parts.erase B, partialDerivMultiset ψ (blockList (j₀ :: I₁) C) a := by
  let I := j₀ :: I₁
  let v : Fin d → ℂ := Pi.single j₀ 1
  have hψ_single : partialDerivMultiset ψ [j₀] a = fderiv ℂ ψ a v := by
    have hnil : partialDerivMultiset ψ [] = ψ := funext (partialDerivMultiset_nil ψ)
    rw [partialDerivMultiset_cons hψ j₀ [], hnil]
  have hdiff_h : ∀ k, DifferentiableAt ℂ (fun b ↦ iteratedDeriv k h (ψ b)) a := fun k ↦
    ((analyticAt_iteratedDeriv hh k).differentiableAt.comp a hψ.differentiableAt)
  have hdiff_B : ∀ B : Finset ℕ,
      DifferentiableAt ℂ (fun b ↦ partialDerivMultiset ψ (blockList I B) b) a :=
    fun B ↦ (analyticAt_partialDerivMultiset hψ (blockList I B)).differentiableAt
  have hdiff_prod : ∀ (P : Finpartition H'),
      DifferentiableAt ℂ (fun b ↦ ∏ B ∈ P.parts, partialDerivMultiset ψ (blockList I B) b) a :=
    fun P ↦ (HasFDerivAt.finsetProd fun B _ ↦ (hdiff_B B).hasFDerivAt).differentiableAt
  have hdiff_sum : ∀ k, DifferentiableAt ℂ (fun b ↦
      ∑ P : { P : Finpartition H' // P.parts.card = k },
        ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList I B) b) a :=
    fun k ↦ DifferentiableAt.fun_sum fun P _ ↦ hdiff_prod P.1
  have hfd_sum_all : fderiv ℂ (fun b ↦ ∑ k ∈ Finset.Icc 1 N,
        iteratedDeriv k h (ψ b) *
          ∑ P : { P : Finpartition H' // P.parts.card = k },
            ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList I B) b) a =
      ∑ k ∈ Finset.Icc 1 N, fderiv ℂ (fun b ↦ iteratedDeriv k h (ψ b) *
        ∑ P : { P : Finpartition H' // P.parts.card = k },
          ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList I B) b) a :=
    fderiv_fun_sum (fun k _ ↦ (hdiff_h k).mul (hdiff_sum k))
  rw [hfd_sum_all, FunLike.coe_sum, Finset.sum_apply]
  have hstep : ∀ k ∈ Finset.Icc 1 N,
      fderiv ℂ (fun b ↦ iteratedDeriv k h (ψ b) *
        ∑ P : { P : Finpartition H' // P.parts.card = k },
          ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList I B) b) a v =
      iteratedDeriv (k + 1) h (ψ a) *
        ∑ P : { P : Finpartition H' // P.parts.card = k },
          (partialDerivMultiset ψ (blockList I {0}) a *
            ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList I B) a) +
      iteratedDeriv k h (ψ a) *
        ∑ P : { P : Finpartition H' // P.parts.card = k },
          ∑ B ∈ P.1.parts,
            partialDerivMultiset ψ (blockList I (insert 0 B)) a *
              ∏ C ∈ P.1.parts.erase B, partialDerivMultiset ψ (blockList I C) a := by
    intro k _
    rw [fderiv_fun_mul (hdiff_h k) (hdiff_sum k), add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hfd_h : fderiv ℂ (fun b ↦ iteratedDeriv k h (ψ b)) a v =
        iteratedDeriv (k + 1) h (ψ a) * partialDerivMultiset ψ (blockList I {0}) a := by
      have hcomp := (analyticAt_iteratedDeriv hh k).differentiableAt.hasDerivAt.comp_hasFDerivAt
        a hψ.differentiableAt.hasFDerivAt
      change (fderiv ℂ (iteratedDeriv k h ∘ ψ) a) v = _
      rw [hcomp.fderiv, smul_apply, smul_eq_mul,
        ← iteratedDeriv_succ, ← hψ_single, blockList_singleton_zero]
    have hfd_sum : fderiv ℂ (fun b ↦ ∑ P : { P : Finpartition H' // P.parts.card = k },
          ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList I B) b) a v =
        ∑ P : { P : Finpartition H' // P.parts.card = k },
          ∑ B ∈ P.1.parts,
            partialDerivMultiset ψ (blockList I (insert 0 B)) a *
              ∏ C ∈ P.1.parts.erase B, partialDerivMultiset ψ (blockList I C) a := by
      have hfd1 : fderiv ℂ (fun b ↦ ∑ P : { P : Finpartition H' // P.parts.card = k },
            ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList I B) b) a =
          ∑ P : { P : Finpartition H' // P.parts.card = k },
            fderiv ℂ (fun b ↦ ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList I B) b) a :=
        fderiv_fun_sum fun P _ ↦ hdiff_prod P.1
      rw [hfd1, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [fderiv_finsetProd fun B _ ↦ hdiff_B B, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [smul_apply, smul_eq_mul, mul_comm _ (fderiv ℂ _ a v)]
      congr 1
      have h0B : 0 ∉ B := fun hc ↦ h0H' (P.1.le hB hc)
      rw [← partialDerivMultiset_cons hψ j₀ (blockList I B)]
      exact (partialDerivMultiset_perm ψ (blockList_insert_zero_perm j₀ I₁ h0B) a).symm
    rw [hfd_h, hfd_sum, add_comm]
    congr 1
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ by ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]

private lemma partialDerivMultiset_comp_finpartition_step {d : ℕ} {h : ℂ → ℂ} {ψ : (Fin d → ℂ) → ℂ}
    {a : Fin d → ℂ} (hh : AnalyticAt ℂ h (ψ a)) (hψ : AnalyticAt ℂ ψ a)
    (j₀ : Fin d) (I₁ : List (Fin d)) (hI₁ : I₁ ≠ [])
    (hih : ∀ {b : Fin d → ℂ}, AnalyticAt ℂ h (ψ b) → AnalyticAt ℂ ψ b →
      partialDerivMultiset (fun c ↦ h (ψ c)) I₁ b =
        ∑ k ∈ Finset.Icc 1 I₁.length,
          iteratedDeriv k h (ψ b) *
            ∑ P : { P : Finpartition (Finset.range I₁.length) // P.parts.card = k },
              ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList I₁ B) b) :
    partialDerivMultiset (fun b ↦ h (ψ b)) (j₀ :: I₁) a =
      ∑ k ∈ Finset.Icc 1 (j₀ :: I₁).length,
        iteratedDeriv k h (ψ a) *
          ∑ P : { P : Finpartition (Finset.range (j₀ :: I₁).length) // P.parts.card = k },
            ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList (j₀ :: I₁) B) a := by
  let N := I₁.length
  have hN : 1 ≤ N := List.length_pos_iff_ne_nil.mpr hI₁
  let eSucc : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  let H' : Finset ℕ := (Finset.range N).map eSucc
  have h0H' : 0 ∉ H' := by simp [H', eSucc]
  have hH'_ne : H'.Nonempty := ⟨1, Finset.mem_map.mpr ⟨0, Finset.mem_range.mpr hN, rfl⟩⟩
  have hH'_card : H'.card = N := by simp [H']
  have hrange : insert 0 H' = Finset.range (j₀ :: I₁).length := by
    rw [List.length_cons]
    ext m
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_range, H', eSucc,
      Function.Embedding.coeFn_mk, N]
    rcases m with _ | m <;> simp
  have hev_nhd : ∀ᶠ b in 𝓝 a, AnalyticAt ℂ h (ψ b) ∧ AnalyticAt ℂ ψ b :=
    (hψ.continuousAt.eventually hh.eventually_analyticAt).and hψ.eventually_analyticAt
  have hev_ih : partialDerivMultiset (fun c ↦ h (ψ c)) I₁ =ᶠ[𝓝 a]
      fun b ↦ ∑ k ∈ Finset.Icc 1 N,
        iteratedDeriv k h (ψ b) *
          ∑ P : { P : Finpartition H' // P.parts.card = k },
            ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList (j₀ :: I₁) B) b := by
    filter_upwards [hev_nhd] with b ⟨hhb, hψb⟩
    rw [hih hhb hψb]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine congrArg (iteratedDeriv k h (ψ b) * ·) ?_
    refine Fintype.sum_equiv (finpartitionMapEmbEquiv eSucc k) _ _ fun P ↦ ?_
    simp only [finpartitionMapEmbEquiv, Equiv.coe_fn_mk, finpartitionMapEmb_parts,
      Finset.prod_image (Finset.map_injective eSucc).injOn]
    refine Finset.prod_congr rfl fun B _ ↦ ?_
    exact (partialDerivMultiset_perm ψ (blockList_map_succ_perm j₀ I₁ B) b).symm
  rw [partialDerivMultiset_cons (hh.fun_comp hψ) j₀ I₁, hev_ih.fderiv_eq,
    finpartition_fderiv_step hh hψ j₀ I₁ h0H' N,
    finpartition_succ_sum_singleton hH'_ne h0H' N,
    finpartition_succ_sum_adjoin h0H' N hH'_card, ← Finset.sum_add_distrib,
    List.length_cons]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
  refine congrArg (iteratedDeriv k h (ψ a) * ·) ?_
  exact finpartition_sum_congr_set hrange k
    (fun ps ↦ ∏ B ∈ ps, partialDerivMultiset ψ (blockList (j₀ :: I₁) B) a)

private lemma partialDerivMultiset_comp_finpartition {d : ℕ} {h : ℂ → ℂ} {ψ : (Fin d → ℂ) → ℂ} :
    ∀ {I : List (Fin d)}, I ≠ [] → ∀ {a : Fin d → ℂ},
      AnalyticAt ℂ h (ψ a) → AnalyticAt ℂ ψ a →
      partialDerivMultiset (fun b ↦ h (ψ b)) I a =
        ∑ k ∈ Finset.Icc 1 I.length,
          iteratedDeriv k h (ψ a) *
            ∑ P : { P : Finpartition (Finset.range I.length) // P.parts.card = k },
              ∏ B ∈ P.1.parts, partialDerivMultiset ψ (blockList I B) a
  | [], hI, _, _, _ => absurd rfl hI
  | [j₀], _, a, hh, hψ => by
    have hcomp_an : AnalyticAt ℂ (fun b ↦ h (ψ b)) a := hh.fun_comp hψ
    have hnil_comp : partialDerivMultiset (fun b ↦ h (ψ b)) [] = fun b ↦ h (ψ b) :=
      funext (partialDerivMultiset_nil _)
    have hψ_single : partialDerivMultiset ψ [j₀] a = fderiv ℂ ψ a (Pi.single j₀ 1) := by
      have hnil : partialDerivMultiset ψ [] = ψ := funext (partialDerivMultiset_nil ψ)
      rw [partialDerivMultiset_cons hψ j₀ [], hnil]
    have hfd : fderiv ℂ (fun b ↦ h (ψ b)) a (Pi.single j₀ 1) =
        deriv h (ψ a) * fderiv ℂ ψ a (Pi.single j₀ 1) := by
      have hcomp :=
        hh.differentiableAt.hasDerivAt.comp_hasFDerivAt a hψ.differentiableAt.hasFDerivAt
      change (fderiv ℂ (h ∘ ψ) a) (Pi.single j₀ 1) = _
      rw [hcomp.fderiv]
      simp [smul_eq_mul]
    rw [partialDerivMultiset_cons hcomp_an j₀ [], hnil_comp, hfd, ← hψ_single]
    simp only [List.length_singleton, Finset.Icc_self, Finset.sum_singleton, iteratedDeriv_one]
    refine congrArg (deriv h (ψ a) * ·) ?_
    have hex : ∃ P₀ : { P : Finpartition (Finset.range 1) // P.parts.card = 1 },
        P₀.1.parts = {{0}} :=
      ⟨⟨Finpartition.indiscrete (by simp), by simp⟩, by simp⟩
    obtain ⟨P₀, hP₀⟩ := hex
    rw [Finset.sum_eq_single P₀]
    · rw [hP₀, Finset.prod_singleton, blockList_singleton_zero]
    · intro P _ hne
      exfalso
      apply hne
      apply Subtype.ext
      exact Finpartition.ext ((finpartition_range_one_parts P.1).trans hP₀.symm)
    · intro hmem; exact absurd (Finset.mem_univ P₀) hmem
  | j₀ :: i₁ :: I', _, a, hh, hψ =>
    partialDerivMultiset_comp_finpartition_step hh hψ j₀ (i₁ :: I') (List.cons_ne_nil i₁ I')
      (fun hhb hψb ↦ partialDerivMultiset_comp_finpartition (List.cons_ne_nil i₁ I') hhb hψb)

/-- **Multivariate set-partition Faà di Bruno formula.** For complex-analytic functions
`h : ℂ → ℂ` at `ψ a` and `ψ : (Fin d → ℂ) → ℂ` at `a`, and any nonempty ordered multiset
`I : List (Fin d)`, the mixed partial derivative `partialDerivMultiset (fun b ↦ h (ψ b)) I a`
equals the set-partition sum over $1 \le k \le |I|$ and $s \in S(|I|, k)$. -/
theorem partialDerivMultiset_comp {d : ℕ} {h : ℂ → ℂ} {ψ : (Fin d → ℂ) → ℂ} {a : Fin d → ℂ}
    (hh : AnalyticAt ℂ h (ψ a)) (hψ : AnalyticAt ℂ ψ a) {I : List (Fin d)} (hI : I ≠ []) :
    partialDerivMultiset (fun b ↦ h (ψ b)) I a =
      ∑ k ∈ Finset.Icc 1 I.length,
        iteratedDeriv k h (ψ a) *
          ∑ s : setPartitionsFin I.length k,
            ∏ i : Fin k, partialDerivMultiset ψ (multisetPartOfSetPart I s i) a := by
  rw [partialDerivMultiset_comp_finpartition hI hh hψ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine congrArg (iteratedDeriv k h (ψ a) * ·) ?_
  symm
  refine Fintype.sum_equiv (orderedSetPartitionEquivFinpartition (Finset.range I.length) k) _ _
    fun s ↦ ?_
  have hblk : (∏ i : Fin k, partialDerivMultiset ψ (multisetPartOfSetPart I s i) a) =
      ∏ i : Fin k, partialDerivMultiset ψ (blockList I (s.parts i)) a := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [blockList_eq_multisetPartOfSetPart]
  rw [hblk, prod_parts_orderedSetPartitionEquivFinpartition s
    (fun B ↦ partialDerivMultiset ψ (blockList I B) a)]

/-- Summing a function over the unique 1-part ordered set partition of `Finset.range I.length`
evaluates it at `I`. -/
theorem sum_setPartitionsFin_one {d : ℕ} {I : List (Fin d)} (hI : I ≠ [])
    (f : List (Fin d) → ℂ) :
    ∑ s : setPartitionsFin I.length 1, ∏ i : Fin 1, f (multisetPartOfSetPart I s i) = f I := by
  have hpos : 0 < I.length := List.length_pos_iff_ne_nil.mpr hI
  let s₀ : setPartitionsFin I.length 1 :=
    { parts := fun _ ↦ Finset.range I.length
      nonempty := fun _ ↦ ⟨0, Finset.mem_range.mpr hpos⟩
      pairwiseDisjoint := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
      biUnion_eq := by simp
      min_strictMono := fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne }
  have huniq : ∀ s : setPartitionsFin I.length 1, s = s₀ := fun s ↦ by
    ext i x
    have hbi := Finset.ext_iff.mp s.biUnion_eq x
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    simpa [s₀] using hbi
  have hsum : (∑ s : setPartitionsFin I.length 1, ∏ i : Fin 1, f (multisetPartOfSetPart I s i)) =
      f (multisetPartOfSetPart I s₀ 0) := by
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro s _ hs; exact absurd (huniq s) hs
    · intro hs; exact absurd (Finset.mem_univ s₀) hs
  have hsort : (Finset.range I.length).sort (· ≤ ·) = List.range I.length := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂) ?_ ?_ ?_
    · exact Finset.pairwise_sort _ _
    · exact List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by simp [hij.le]
    · rw [← Multiset.coe_eq_coe, Finset.sort_eq, Finset.range_val]
      rfl
  have hpart : multisetPartOfSetPart I s₀ 0 = I := by
    rw [multisetPartOfSetPart_def]
    change ((Finset.range I.length).sort (· ≤ ·)).attach.map _ = I
    have hmap : (((Finset.range I.length).sort (· ≤ ·)).attach.map fun ⟨j, hj⟩ ↦
          I[j]'(Finset.mem_range.mp ((Finset.mem_sort (· ≤ ·)).mp hj))) =
        ((Finset.range I.length).sort (· ≤ ·)).filterMap (fun j ↦ I[j]?) :=
      list_attach_map_getElem_eq_filterMap I ((Finset.range I.length).sort (· ≤ ·))
        fun j hj ↦ Finset.mem_range.mp ((Finset.mem_sort (· ≤ ·)).mp hj)
    have hfm : (List.range I.length).filterMap (fun j ↦ I[j]?) =
        (List.range I.length).map fun j ↦ I[j]?.getD (I[0]'hpos) := by
      rw [List.filterMap_eq_map_iff_forall_eq_some]
      intro j hj
      rw [List.mem_range] at hj
      simp [List.getElem?_eq_getElem hj]
    rw [hmap, hsort, hfm]
    refine List.ext_getElem (by simp) fun k _ hk2 ↦ ?_
    simp [List.getElem?_eq_getElem hk2]
  rw [hsum, hpart]

/-! ### 3. Base-function and complex-power composition identities -/

/-- Analyticity of the logarithmic coordinate `fun a ↦ (φ a).logVal` at `a₀` implies analyticity
of the base projection `fun a ↦ (φ a).proj` at `a₀`. -/
theorem analyticAt_proj_of_analyticAt_logVal {d : ℕ} {φ : (Fin d → ℂ) → LogSurface}
    {a₀ : Fin d → ℂ} (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) a₀) :
    AnalyticAt ℂ (fun a ↦ (φ a).proj) a₀ := by
  have hfun : (fun a ↦ (φ a).proj) = fun a ↦ Complex.exp ((φ a).logVal) :=
    funext fun a ↦ (φ a).proj_eq_exp_logVal
  rw [hfun]
  exact analyticAt_cexp.comp hφ

/-- Analyticity of the logarithmic coordinate `fun a ↦ (φ a).logVal` at `a₀` implies analyticity
of every complex power `fun a ↦ (φ a).cpow γ₀` at `a₀`. -/
theorem analyticAt_cpow_of_analyticAt_logVal {d : ℕ} {φ : (Fin d → ℂ) → LogSurface}
    {a₀ : Fin d → ℂ} (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) a₀) (γ₀ : ℂ) :
    AnalyticAt ℂ (fun a ↦ (φ a).cpow γ₀) a₀ := by
  have hfun : (fun a ↦ (φ a).cpow γ₀) = fun a ↦ Complex.exp (γ₀ * (φ a).logVal) :=
    funext fun a ↦ (φ a).cpow_def γ₀
  rw [hfun]
  exact analyticAt_cexp.comp (analyticAt_const.mul hφ)

/-- Multivariate set-partition Faà di Bruno formula for composing a base function `g : ℂ → ℂ`
with the base projection `(φ a).proj` at `0`. -/
theorem partialDerivMultiset_base_comp {d : ℕ} {g : ℂ → ℂ} {φ : (Fin d → ℂ) → LogSurface}
    {α : LogSurface} (hg : AnalyticAt ℂ g α.proj)
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    {I : List (Fin d)} (hI : I ≠ []) :
    partialDerivMultiset (fun a ↦ g (φ a).proj) I 0 =
      ∑ k ∈ Finset.Icc 1 I.length,
        (k.factorial : ℂ) * baseTaylorCoeff g α k *
          ∑ s : setPartitionsFin I.length k,
            ∏ i : Fin k,
              partialDerivMultiset (fun a ↦ (φ a).proj) (multisetPartOfSetPart I s i) 0 := by
  have hproj : AnalyticAt ℂ (fun a ↦ (φ a).proj) 0 := analyticAt_proj_of_analyticAt_logVal hφ
  have h0 : (φ 0).proj = α.proj := congrArg LogSurface.proj hφ0
  have hg0 : AnalyticAt ℂ g ((φ 0).proj) := h0 ▸ hg
  rw [partialDerivMultiset_comp hg0 hproj hI, h0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [baseTaylorCoeff_def, mul_div_cancel₀ _ hk0]

private lemma iteratedDeriv_comp_affine {f : ℂ → ℂ} (u v : ℂ) :
    ∀ (k : ℕ) {c : ℂ}, AnalyticAt ℂ f (u * c + v) →
      iteratedDeriv k (fun z ↦ f (u * z + v)) c = u ^ k * iteratedDeriv k f (u * c + v)
  | 0, c, _ => by simp
  | k + 1, c, hf => by
    have hcont : ContinuousAt (fun z : ℂ ↦ u * z + v) c :=
      (continuous_const.mul continuous_id).add continuous_const |>.continuousAt
    have hev : iteratedDeriv k (fun w ↦ f (u * w + v)) =ᶠ[𝓝 c]
        fun z ↦ u ^ k * iteratedDeriv k f (u * z + v) := by
      filter_upwards [hcont.eventually hf.eventually_analyticAt] with z hz
      exact iteratedDeriv_comp_affine u v k hz
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd_aff : HasDerivAt (fun z : ℂ ↦ u * z + v) u c := by
      simpa using ((hasDerivAt_id c).const_mul u).add_const v
    have hd_f : HasDerivAt (iteratedDeriv k f)
        (iteratedDeriv (k + 1) f (u * c + v)) (u * c + v) := by
      rw [iteratedDeriv_succ]
      exact (analyticAt_iteratedDeriv hf k).differentiableAt.hasDerivAt
    have hcomp := (hd_f.comp c hd_aff).const_mul (u ^ k)
    change deriv (fun y ↦ u ^ k * (iteratedDeriv k f ∘ fun z ↦ u * z + v) y) c = _
    rw [hcomp.deriv]
    ring

private lemma smeval_descPochhammer_eq_eval {k : ℕ} (γ₀ : ℂ) :
    (descPochhammer ℤ k).smeval γ₀ = (descPochhammer ℂ k).eval γ₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]
    simp

private lemma cpow_sub_nat_eq_mul_inv_pow (α : LogSurface) (γ₀ : ℂ) (k : ℕ) :
    α.cpow γ₀ * (α.proj)⁻¹ ^ k = α.cpow (γ₀ - k) := by
  rw [sub_eq_add_neg, α.cpow_add]
  congr 1
  rw [α.proj_eq_exp_logVal, ← Complex.exp_neg, ← Complex.exp_nat_mul, α.cpow_def]
  congr 1
  ring

/-- Multivariate set-partition Faà di Bruno formula for composing the complex power `(φ a).cpow γ₀`
at `0`. -/
theorem partialDerivMultiset_cpow_comp {d : ℕ} {φ : (Fin d → ℂ) → LogSurface}
    {α : LogSurface} (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (γ₀ : ℂ) {I : List (Fin d)} (hI : I ≠ []) :
    partialDerivMultiset (fun a ↦ (φ a).cpow γ₀) I 0 =
      ∑ k ∈ Finset.Icc 1 I.length,
        (descPochhammer ℂ k).eval γ₀ * α.cpow (γ₀ - k) *
          ∑ s : setPartitionsFin I.length k,
            ∏ i : Fin k,
              partialDerivMultiset (fun a ↦ (φ a).proj) (multisetPartOfSetPart I s i) 0 := by
  let f₀ : ℂ → ℂ := fun x ↦ (1 + x) ^ γ₀
  let h_pow : ℂ → ℂ := fun z ↦ α.cpow γ₀ * f₀ ((α.proj)⁻¹ * z + (-1))
  have hf₀_ps : HasFPowerSeriesAt f₀ (binomialSeries ℂ γ₀) 0 :=
    Complex.one_add_cpow_hasFPowerSeriesAt_zero
  have hf₀_an : AnalyticAt ℂ f₀ 0 := hf₀_ps.analyticAt
  have haff_an : AnalyticAt ℂ (fun z : ℂ ↦ (α.proj)⁻¹ * z + (-1)) α.proj :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have haff_0 : (α.proj)⁻¹ * α.proj + (-1) = 0 := by
    rw [inv_mul_cancel₀ α.proj_ne_zero, add_neg_cancel]
  have hh_an : AnalyticAt ℂ h_pow α.proj :=
    analyticAt_const.mul (hf₀_an.comp_of_eq haff_an haff_0)
  have hproj_an : AnalyticAt ℂ (fun a ↦ (φ a).proj) 0 :=
    analyticAt_proj_of_analyticAt_logVal hφ
  have hproj0 : (φ 0).proj = α.proj := by simp [hφ0]
  have hev_eq : (fun a ↦ (φ a).cpow γ₀) =ᶠ[𝓝 0] (fun a ↦ h_pow ((φ a).proj)) := by
    have hcont : ContinuousAt (fun a ↦ (φ a).logVal - α.logVal) 0 :=
      hφ.continuousAt.sub continuousAt_const
    have h0 : (φ 0).logVal - α.logVal = 0 := by simp [hφ0]
    have hlt : ∀ᶠ a in 𝓝 (0 : Fin d → ℂ), ‖(φ a).logVal - α.logVal‖ < Real.pi := by
      have hball : Metric.ball (0 : ℂ) Real.pi ∈ 𝓝 (0 : ℂ) :=
        Metric.ball_mem_nhds 0 Real.pi_pos
      rw [ContinuousAt, h0] at hcont
      simpa only [dist_zero_right] using hcont.eventually hball
    filter_upwards [hlt] with a ha
    have him : |(φ a).logVal.im - α.logVal.im| < Real.pi :=
      (Complex.abs_im_le_norm ((φ a).logVal - α.logVal)).trans_lt ha
    have him1 : -Real.pi < ((φ a).logVal - α.logVal).im := by
      rw [Complex.sub_im]; linarith [(abs_lt.mp him).1]
    have him2 : ((φ a).logVal - α.logVal).im ≤ Real.pi := by
      rw [Complex.sub_im]; linarith [(abs_lt.mp him).2]
    have hexp : 1 + ((α.proj)⁻¹ * (φ a).proj + (-1)) = Complex.exp ((φ a).logVal - α.logVal) := by
      rw [Complex.exp_sub, ← (φ a).proj_eq_exp_logVal, ← α.proj_eq_exp_logVal]
      field_simp [α.proj_ne_zero]
      ring
    have hne : 1 + ((α.proj)⁻¹ * (φ a).proj + (-1)) ≠ 0 :=
      hexp ▸ Complex.exp_ne_zero _
    simp only [h_pow, f₀]
    rw [Complex.cpow_def_of_ne_zero hne, hexp, Complex.log_exp him1 him2,
      α.cpow_def, (φ a).cpow_def, ← Complex.exp_add]
    congr 1
    ring
  have hcomp := partialDerivMultiset_comp (hproj0 ▸ hh_an : AnalyticAt ℂ h_pow ((φ 0).proj))
    hproj_an hI
  rw [partialDerivMultiset_congr hev_eq I, hcomp, hproj0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine congrArg (· * _) ?_
  have hderiv_f₀ : iteratedDeriv k f₀ 0 = (descPochhammer ℂ k).eval γ₀ := by
    obtain ⟨r, hr⟩ := hf₀_ps
    have hsmul := hr.factorial_smul 1 k
    simp only [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate,
      one_pow, mul_one, nsmul_eq_mul] at hsmul
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hsmul, ← nsmul_eq_mul,
      ← Ring.descPochhammer_eq_factorial_smul_choose, smeval_descPochhammer_eq_eval]
  have hderiv_h : iteratedDeriv k h_pow α.proj =
      (descPochhammer ℂ k).eval γ₀ * α.cpow (γ₀ - k) := by
    have heq_f : h_pow = fun z ↦ α.cpow γ₀ * f₀ ((α.proj)⁻¹ * z + (-1)) := rfl
    rw [heq_f, iteratedDeriv_const_mul_field]
    have haff : iteratedDeriv k (fun z ↦ f₀ ((α.proj)⁻¹ * z + (-1))) α.proj =
        (α.proj)⁻¹ ^ k * iteratedDeriv k f₀ ((α.proj)⁻¹ * α.proj + (-1)) :=
      iteratedDeriv_comp_affine (α.proj)⁻¹ (-1) k (haff_0.symm ▸ hf₀_an)
    rw [haff, haff_0, hderiv_f₀]
    calc α.cpow γ₀ * ((α.proj)⁻¹ ^ k * (descPochhammer ℂ k).eval γ₀)
        = (descPochhammer ℂ k).eval γ₀ * (α.cpow γ₀ * (α.proj)⁻¹ ^ k) := by ring
      _ = (descPochhammer ℂ k).eval γ₀ * α.cpow (γ₀ - k) := by rw [cpow_sub_nat_eq_mul_inv_pow]
  exact hderiv_h

/-! ### 4. Coordinate-multiplication and implicit-equation derivatives -/

/-- Coordinate-multiplication complex-power derivative formula at the origin: differentiates
`a r * (φ a).cpow γ₀` along an ordered multiset `I` at `0`. -/
theorem partialDerivMultiset_coord_mul_cpow {d : ℕ} {φ : (Fin d → ℂ) → LogSurface}
    {α : LogSurface} (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (r : Fin d) (γ₀ : ℂ) (I : List (Fin d)) :
    partialDerivMultiset (fun a ↦ a r * (φ a).cpow γ₀) I 0 =
      ∑ p : Fin I.length,
        if I[p] = r then
          if I.eraseIdx p = [] then α.cpow γ₀
          else
            ∑ k ∈ Finset.Icc 1 (I.eraseIdx p).length,
              (descPochhammer ℂ k).eval γ₀ * α.cpow (γ₀ - k) *
                ∑ s : setPartitionsFin (I.eraseIdx p).length k,
                  ∏ i : Fin k,
                    partialDerivMultiset (fun a ↦ (φ a).proj)
                      (multisetPartOfSetPart (I.eraseIdx p) s i) 0
        else 0 := by
  have hcp : AnalyticAt ℂ (fun a ↦ (φ a).cpow γ₀) 0 :=
    analyticAt_cpow_of_analyticAt_logVal hφ γ₀
  rw [partialDerivMultiset_coord_mul hcp r I]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp hE
  · rw [hE, partialDerivMultiset_nil, hφ0]
  · exact partialDerivMultiset_cpow_comp hφ hφ0 γ₀ hE
  · rfl

/-- Clean `2 ≤ I.length` form of `partialDerivMultiset_coord_mul_cpow` without empty-list
branches. -/
theorem partialDerivMultiset_coord_mul_cpow_of_two_le {d : ℕ} {φ : (Fin d → ℂ) → LogSurface}
    {α : LogSurface} (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (r : Fin d) (γ₀ : ℂ) {I : List (Fin d)} (hI : 2 ≤ I.length) :
    partialDerivMultiset (fun a ↦ a r * (φ a).cpow γ₀) I 0 =
      ∑ p : Fin I.length,
        if I[p] = r then
          ∑ k ∈ Finset.Icc 1 (I.length - 1),
            (descPochhammer ℂ k).eval γ₀ * α.cpow (γ₀ - k) *
              ∑ s : setPartitionsFin (I.eraseIdx p).length k,
                ∏ i : Fin k,
                  partialDerivMultiset (fun a ↦ (φ a).proj)
                    (multisetPartOfSetPart (I.eraseIdx p) s i) 0
        else 0 := by
  rw [partialDerivMultiset_coord_mul_cpow hφ hφ0 r γ₀ I]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hlen : (I.eraseIdx p).length = I.length - 1 := List.length_eraseIdx_of_lt p.isLt
  have hne : I.eraseIdx p ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  simp [hne, hlen]

private lemma partialDerivMultiset_perturbedBaseFun_split {d : ℕ} {g : ℂ → ℂ}
    {α : LogSurface} (γ : Fin d → ℂ) {ψ : (Fin d → ℂ) → LogSurface}
    (hg : AnalyticAt ℂ g α.proj) (hψ : AnalyticAt ℂ (fun a ↦ (ψ a).logVal) 0)
    (hψ0 : ψ 0 = α) (I : List (Fin d)) :
    partialDerivMultiset (fun a ↦ perturbedBaseFun g a γ (ψ a)) I 0 =
      partialDerivMultiset (fun a ↦ g (ψ a).proj) I 0 +
        ∑ r : Fin d, partialDerivMultiset (fun a ↦ a r * (ψ a).cpow (γ r)) I 0 := by
  have hfun : (fun a ↦ perturbedBaseFun g a γ (ψ a)) =
      (fun a ↦ g (ψ a).proj) + fun a ↦ ∑ r : Fin d, a r * (ψ a).cpow (γ r) := by
    ext a
    simp [perturbedBaseFun_def, complexExponentPoly_def]
  have hproj_an : AnalyticAt ℂ (fun a ↦ (ψ a).proj) 0 :=
    analyticAt_proj_of_analyticAt_logVal hψ
  have hg_an : AnalyticAt ℂ (fun a ↦ g (ψ a).proj) 0 :=
    hg.comp_of_eq hproj_an (by simp [hψ0])
  have hterm_an : ∀ r ∈ (Finset.univ : Finset (Fin d)),
      AnalyticAt ℂ (fun a ↦ a r * (ψ a).cpow (γ r)) 0 := fun r _ ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) r).analyticAt 0).mul
      (analyticAt_cpow_of_analyticAt_logVal hψ (γ r))
  have hpoly_an : AnalyticAt ℂ (fun a ↦ ∑ r : Fin d, a r * (ψ a).cpow (γ r)) 0 :=
    Finset.analyticAt_fun_sum Finset.univ hterm_an
  rw [hfun, partialDerivMultiset_add hg_an hpoly_an I,
    partialDerivMultiset_sum Finset.univ hterm_an I]

/-- Singleton composition formula for `perturbedBaseFun g a γ (ψ a)` differentiated wrt `a_i`
at `0`. -/
theorem partialDerivMultiset_perturbedBaseFun_comp_singleton {d : ℕ} {g : ℂ → ℂ} {α : LogSurface}
    {γ : Fin d → ℂ} {ψ : (Fin d → ℂ) → LogSurface}
    (hg : AnalyticAt ℂ g α.proj) (hψ : AnalyticAt ℂ (fun a ↦ (ψ a).logVal) 0)
    (hψ0 : ψ 0 = α) (i : Fin d) :
    partialDerivMultiset (fun a ↦ perturbedBaseFun g a γ (ψ a)) [i] 0 =
      α.cpow (γ i) + baseTaylorCoeff g α 1 * partialDerivMultiset (fun a ↦ (ψ a).proj) [i] 0 := by
  rw [partialDerivMultiset_perturbedBaseFun_split γ hg hψ hψ0 [i]]
  have h1 : partialDerivMultiset (fun a ↦ g (ψ a).proj) [i] 0 =
      baseTaylorCoeff g α 1 * partialDerivMultiset (fun a ↦ (ψ a).proj) [i] 0 := by
    rw [partialDerivMultiset_base_comp hg hψ hψ0 (by simp)]
    rw [show Finset.Icc 1 ([i] : List (Fin d)).length = {1} by simp, Finset.sum_singleton]
    rw [sum_setPartitionsFin_one (I := [i]) (by simp)
      (fun L ↦ partialDerivMultiset (fun a ↦ (ψ a).proj) L 0)]
    simp
  have h2 : (∑ r : Fin d, partialDerivMultiset (fun a ↦ a r * (ψ a).cpow (γ r)) [i] 0) =
      α.cpow (γ i) := by
    have hterm : ∀ r : Fin d,
        partialDerivMultiset (fun a ↦ a r * (ψ a).cpow (γ r)) [i] 0 =
          if i = r then α.cpow (γ r) else 0 := fun r ↦ by
      rw [partialDerivMultiset_coord_mul_cpow hψ hψ0 r (γ r) [i]]
      simp
    simp_rw [hterm]
    simp
  rw [h1, h2, add_comm]

/-- General multivariate set-partition composition formula for `perturbedBaseFun g a γ (ψ a)`
along any ordered multiset `I` of length `2 ≤ I.length`. -/
theorem partialDerivMultiset_perturbedBaseFun_comp {d : ℕ} {g : ℂ → ℂ} {α : LogSurface}
    {γ : Fin d → ℂ} {ψ : (Fin d → ℂ) → LogSurface}
    (hg : AnalyticAt ℂ g α.proj) (hψ : AnalyticAt ℂ (fun a ↦ (ψ a).logVal) 0)
    (hψ0 : ψ 0 = α) {I : List (Fin d)} (hI : 2 ≤ I.length) :
    partialDerivMultiset (fun a ↦ perturbedBaseFun g a γ (ψ a)) I 0 =
      (∑ p : Fin I.length,
        ∑ k ∈ Finset.Icc 1 (I.length - 1),
          (descPochhammer ℂ k).eval (γ I[p]) * α.cpow (γ I[p] - k) *
            ∑ s : setPartitionsFin (I.eraseIdx p).length k,
              ∏ i : Fin k,
                partialDerivMultiset (fun a ↦ (ψ a).proj)
                  (multisetPartOfSetPart (I.eraseIdx p) s i) 0) +
      ∑ k ∈ Finset.Icc 1 I.length,
        iteratedDeriv k g α.proj *
          ∑ s : setPartitionsFin I.length k,
            ∏ i : Fin k,
              partialDerivMultiset (fun a ↦ (ψ a).proj) (multisetPartOfSetPart I s i) 0 := by
  have hI_ne : I ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  rw [partialDerivMultiset_perturbedBaseFun_split γ hg hψ hψ0 I]
  have h1 : partialDerivMultiset (fun a ↦ g (ψ a).proj) I 0 =
      ∑ k ∈ Finset.Icc 1 I.length,
        iteratedDeriv k g α.proj *
          ∑ s : setPartitionsFin I.length k,
            ∏ i : Fin k,
              partialDerivMultiset (fun a ↦ (ψ a).proj) (multisetPartOfSetPart I s i) 0 := by
    rw [partialDerivMultiset_base_comp hg hψ hψ0 hI_ne]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [baseTaylorCoeff_def, mul_div_cancel₀ _ hk0]
  have h2 : (∑ r : Fin d, partialDerivMultiset (fun a ↦ a r * (ψ a).cpow (γ r)) I 0) =
      ∑ p : Fin I.length,
        ∑ k ∈ Finset.Icc 1 (I.length - 1),
          (descPochhammer ℂ k).eval (γ I[p]) * α.cpow (γ I[p] - k) *
            ∑ s : setPartitionsFin (I.eraseIdx p).length k,
              ∏ i : Fin k,
                partialDerivMultiset (fun a ↦ (ψ a).proj)
                  (multisetPartOfSetPart (I.eraseIdx p) s i) 0 := by
    simp_rw [partialDerivMultiset_coord_mul_cpow_of_two_le hψ hψ0 _ _ hI]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp
  rw [h1, h2, add_comm]

/-- First-order implicit derivative relation for a zero `φ` of `perturbedBaseFun g a γ`:
$\alpha^{\gamma_i} + c_1 \partial(\phi, [i]) = 0$. -/
theorem implicit_zero_deriv_one {d : ℕ} {g : ℂ → ℂ} {α : LogSurface} {γ : Fin d → ℂ}
    {φ : (Fin d → ℂ) → LogSurface} (hg : AnalyticAt ℂ g α.proj)
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a γ (φ a) = 0) (i : Fin d) :
    α.cpow (γ i) + baseTaylorCoeff g α 1 * partialDerivMultiset (fun a ↦ (φ a).proj) [i] 0 = 0 := by
  have hz : partialDerivMultiset (fun a ↦ perturbedBaseFun g a γ (φ a)) [i] 0 = 0 := by
    rw [partialDerivMultiset_congr hzero [i]]
    have h0 : (fun _ : Fin d → ℂ ↦ (0 : ℂ)) = (0 : ℂ) • (fun _ : Fin d → ℂ ↦ (0 : ℂ)) := by
      ext b; simp
    rw [h0, partialDerivMultiset_smul 0 analyticAt_const [i], zero_mul]
  rw [← hz]
  exact (partialDerivMultiset_perturbedBaseFun_comp_singleton hg hφ hφ0 i).symm

/-- Solved first-order implicit derivative formula:
$\partial(\phi, [i]) = -\alpha^{\gamma_i} / c_1$ when $g'(\alpha^1) \neq 0$. -/
theorem implicit_zero_deriv_one_eq_neg_div {d : ℕ} {g : ℂ → ℂ} {α : LogSurface} {γ : Fin d → ℂ}
    {φ : (Fin d → ℂ) → LogSurface} (hg : AnalyticAt ℂ g α.proj) (hg' : deriv g α.proj ≠ 0)
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a γ (φ a) = 0) (i : Fin d) :
    partialDerivMultiset (fun a ↦ (φ a).proj) [i] 0 = -α.cpow (γ i) / baseTaylorCoeff g α 1 := by
  have h1 := implicit_zero_deriv_one hg hφ hφ0 hzero i
  have hc1 : baseTaylorCoeff g α 1 ≠ 0 := by simpa [baseTaylorCoeff_one] using hg'
  rw [eq_div_iff hc1]
  linear_combination h1

/-- Higher-order implicit derivative relation for a zero `φ` of `perturbedBaseFun g a γ` along
any ordered multiset `I` with `2 ≤ I.length`. -/
theorem implicit_zero_deriv_eq {d : ℕ} {g : ℂ → ℂ} {α : LogSurface} {γ : Fin d → ℂ}
    {φ : (Fin d → ℂ) → LogSurface} (hg : AnalyticAt ℂ g α.proj)
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a γ (φ a) = 0)
    {I : List (Fin d)} (hI : 2 ≤ I.length) :
    0 =
      (∑ p : Fin I.length,
        ∑ k ∈ Finset.Icc 1 (I.length - 1),
          (descPochhammer ℂ k).eval (γ I[p]) * α.cpow (γ I[p] - k) *
            ∑ s : setPartitionsFin (I.eraseIdx p).length k,
              ∏ i : Fin k,
                partialDerivMultiset (fun a ↦ (φ a).proj)
                  (multisetPartOfSetPart (I.eraseIdx p) s i) 0) +
      (∑ k ∈ Finset.Icc 2 I.length,
        (k.factorial : ℂ) * baseTaylorCoeff g α k *
          ∑ s : setPartitionsFin I.length k,
            ∏ i : Fin k,
              partialDerivMultiset (fun a ↦ (φ a).proj) (multisetPartOfSetPart I s i) 0) +
      baseTaylorCoeff g α 1 * partialDerivMultiset (fun a ↦ (φ a).proj) I 0 := by
  have hz : partialDerivMultiset (fun a ↦ perturbedBaseFun g a γ (φ a)) I 0 = 0 := by
    rw [partialDerivMultiset_congr hzero I]
    have h0 : (fun _ : Fin d → ℂ ↦ (0 : ℂ)) = (0 : ℂ) • (fun _ : Fin d → ℂ ↦ (0 : ℂ)) := by
      ext b; simp
    rw [h0, partialDerivMultiset_smul 0 analyticAt_const I, zero_mul]
  have hcomp := partialDerivMultiset_perturbedBaseFun_comp (γ := γ) hg hφ hφ0 hI
  rw [hz] at hcomp
  have hI_ne : I ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  have hsplit :
      (∑ k ∈ Finset.Icc 1 I.length,
        iteratedDeriv k g α.proj *
          ∑ s : setPartitionsFin I.length k,
            ∏ i : Fin k,
              partialDerivMultiset (fun a ↦ (φ a).proj) (multisetPartOfSetPart I s i) 0) =
      (∑ k ∈ Finset.Icc 2 I.length,
        (k.factorial : ℂ) * baseTaylorCoeff g α k *
          ∑ s : setPartitionsFin I.length k,
            ∏ i : Fin k,
              partialDerivMultiset (fun a ↦ (φ a).proj) (multisetPartOfSetPart I s i) 0) +
      baseTaylorCoeff g α 1 * partialDerivMultiset (fun a ↦ (φ a).proj) I 0 := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ I.length),
      Finset.sum_insert (by simp)]
    have hk1 : iteratedDeriv 1 g α.proj *
        ∑ s : setPartitionsFin I.length 1,
          ∏ i : Fin 1,
            partialDerivMultiset (fun a ↦ (φ a).proj) (multisetPartOfSetPart I s i) 0 =
        baseTaylorCoeff g α 1 * partialDerivMultiset (fun a ↦ (φ a).proj) I 0 := by
      rw [sum_setPartitionsFin_one hI_ne (fun L ↦ partialDerivMultiset (fun a ↦ (φ a).proj) L 0),
        iteratedDeriv_one, baseTaylorCoeff_one]
    rw [hk1, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [baseTaylorCoeff_def, mul_div_cancel₀ _ hk0]
  rw [hsplit, ← add_assoc] at hcomp
  exact hcomp

/-- Concrete non-vacuity check on the sheet-$1$ implicit zero witness of
`exists_holomorphic_implicit_zero_witness` for $g(z) = z - 1$ at $\alpha = (1, 0, 1)$. -/
theorem implicit_zero_deriv_one_witness :
    let α : LogSurface := ⟨1, 0, 1, one_pos, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
    ∃ φ : (Fin 1 → ℂ) → LogSurface,
      φ 0 = α ∧ partialDerivMultiset (fun a ↦ (φ a).proj) [0] 0 = 1 := by
  obtain ⟨U, φ, hU, h0U, hφ_an, hφ0, hzero⟩ := exists_holomorphic_implicit_zero_witness
  refine ⟨φ, hφ0, ?_⟩
  let α : LogSurface := ⟨1, 0, 1, one_pos, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) α.proj := analyticAt_id.sub analyticAt_const
  have hg' : deriv (fun z : ℂ ↦ z - 1) α.proj ≠ 0 := by simp
  have hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0 := hφ_an 0 h0U
  have hev : ∀ᶠ a in 𝓝 0, perturbedBaseFun (fun z ↦ z - 1) a (fun _ ↦ 1 / 2) (φ a) = 0 :=
    Filter.eventually_of_mem (hU.mem_nhds h0U) hzero
  have hsol := implicit_zero_deriv_one_eq_neg_div hg hg' hφ hφ0 hev 0
  have hcpow : α.cpow (1 / 2 : ℂ) = -1 := by
    rw [α.cpow_def, α.logVal_def]
    dsimp only [α]
    simp only [Int.cast_one, Complex.ofReal_zero, zero_add]
    rw [show (1 / 2 : ℂ) * ((Real.log 1 : ℂ) + Complex.I * (2 * Real.pi * 1)) =
        Real.pi * Complex.I by simp [Real.log_one]; ring, Complex.exp_pi_mul_I]
  have hc1 : baseTaylorCoeff (fun z : ℂ ↦ z - 1) α 1 = 1 := by
    simp [baseTaylorCoeff_one]
  rw [hsol, hcpow, hc1]
  norm_num

end Papers.arxiv_2103_07831
