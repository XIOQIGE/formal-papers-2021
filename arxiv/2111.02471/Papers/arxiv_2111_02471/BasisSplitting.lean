module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren L. Rose, Jeff Suzuki, "Generalized
   integer splines on arbitrary graphs", arXiv:2111.02471, https://arxiv.org/abs/2111.02471,
   DOI: https://doi.org/10.1016/j.disc.2022.113139. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_2111_02471.IteratedReduction

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Flow-Up Class Preservation and Spline Module Splitting

Formalizes reverse-tail vertex removal lists, induced prefix vertex orderings, flow-up class and
minimality preservation under iterated collapse restriction, glued flow-up bases, and the
direct-product splitting `S_G ≃ₗ[ℤ] S_{G'} × ker ϕ` (Section 4 of Lauren L. Rose and Jeff Suzuki,
*Generalized Integer Splines on Arbitrary Graphs*, `arXiv:2111.02471`,
`journal.tex`).

## Main declarations

* `Papers.arxiv_2111_02471.reverseTailVertexList`,
  `Papers.arxiv_2111_02471.reverseTailVertexList_def`,
  `Papers.arxiv_2111_02471.mem_reverseTailVertexList_iff`,
  `Papers.arxiv_2111_02471.val_mem_reverseTailVertexList_iff`,
  `Papers.arxiv_2111_02471.reverseTailVertexList_eq_nil_of_le`,
  `Papers.arxiv_2111_02471.reverseTailVertexList_eq_append_singleton`,
  `Papers.arxiv_2111_02471.nodup_reverseTailVertexList`,
  `Papers.arxiv_2111_02471.prefixOrdering`,
  `Papers.arxiv_2111_02471.prefixOrdering_apply_val`,
  `Papers.arxiv_2111_02471.prefixOrdering_symm_apply_val`: reverse-tail vertex removal lists and
  induced prefix vertex bijections.
* `Papers.arxiv_2111_02471.mem_flowUpClass_collapseVertexListRestrict_iff`,
  `Papers.arxiv_2111_02471.image_flowUpClass_collapseVertexListRestrict`,
  `Papers.arxiv_2111_02471.leadingTerm_collapseVertexListRestrict`,
  `Papers.arxiv_2111_02471.isMinimalFlowUp_collapseVertexListRestrict_iff`,
  `Papers.arxiv_2111_02471.splitFlowUpFamily`,
  `Papers.arxiv_2111_02471.splitFlowUpFamily_lt`,
  `Papers.arxiv_2111_02471.splitFlowUpFamily_ge`,
  `Papers.arxiv_2111_02471.flowUpBasis_of_split`,
  `Papers.arxiv_2111_02471.nonempty_equiv_prod_ker_of_surjective`,
  `Papers.arxiv_2111_02471.splineSubmodule_equiv_prod_ker`: flow-up class preservation, glued
  flow-up bases, and spline module splitting `S_G ≃ₗ[ℤ] S_{G'} × ker ϕ`.

## Source correspondence

Anchored strictly to `journal.tex` (Section 4, lines 493–523):

* Theorem `\label{theorem:phitheorem}` (lines 497–521):
  `image_flowUpClass_collapseVertexListRestrict`, `leadingTerm_collapseVertexListRestrict`,
  `isMinimalFlowUp_collapseVertexListRestrict_iff`, `flowUpBasis_of_split`,
  `splineSubmodule_equiv_prod_ker`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_02471

open scoped Graph Sym2
open Graph

section PrefixOrdering

variable {α β : Type*}

/-- The tail vertices `v (n - 1), …, v r` listed in reverse order so that collapsing along
`reverseTailVertexList v r` removes vertices from last to `r`. Returns `[]` when `n ≤ r`. -/
@[expose]
def reverseTailVertexList {G : Graph α β} {n : ℕ} (v : Fin n ≃ V(G)) (r : ℕ) : List α :=
  (List.finRange (n - r)).reverse.map fun k ↦ (v ⟨r + k.1, by have := k.isLt; omega⟩).1

/-- Definitional expansion of `reverseTailVertexList`. -/
theorem reverseTailVertexList_def {G : Graph α β} {n : ℕ} (v : Fin n ≃ V(G)) (r : ℕ) :
    reverseTailVertexList v r =
      (List.finRange (n - r)).reverse.map fun k ↦ (v ⟨r + k.1, by have := k.isLt; omega⟩).1 :=
  rfl

/-- Membership characterization for `reverseTailVertexList`. -/
theorem mem_reverseTailVertexList_iff {G : Graph α β} {n : ℕ} (v : Fin n ≃ V(G)) (r : ℕ)
    (a : α) :
    a ∈ reverseTailVertexList v r ↔ ∃ hx : a ∈ V(G), r ≤ (v.symm ⟨a, hx⟩ : ℕ) := by
  rw [reverseTailVertexList_def, List.mem_map]
  constructor
  · rintro ⟨k, _, rfl⟩
    refine ⟨(v ⟨r + k.1, by have := k.isLt; omega⟩).2, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact Nat.le_add_right r k.1
  · rintro ⟨hx, hle⟩
    have hlt : (v.symm ⟨a, hx⟩ : ℕ) - r < n - r := by
      have := (v.symm ⟨a, hx⟩).isLt
      omega
    refine ⟨⟨(v.symm ⟨a, hx⟩ : ℕ) - r, hlt⟩,
      List.mem_reverse.mpr (List.mem_finRange _), ?_⟩
    have hfin : (⟨r + ((v.symm ⟨a, hx⟩ : ℕ) - r), by omega⟩ : Fin n) = v.symm ⟨a, hx⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hfin, Equiv.apply_symm_apply]

@[simp]
theorem val_mem_reverseTailVertexList_iff {G : Graph α β} {n : ℕ} (v : Fin n ≃ V(G)) (r : ℕ)
    (x : V(G)) :
    x.1 ∈ reverseTailVertexList v r ↔ r ≤ (v.symm x : ℕ) := by
  rw [mem_reverseTailVertexList_iff]
  exact ⟨fun ⟨hx, hle⟩ ↦ hle, fun hle ↦ ⟨x.2, hle⟩⟩

@[simp]
theorem reverseTailVertexList_eq_nil_of_le {G : Graph α β} {n : ℕ} (v : Fin n ≃ V(G)) {r : ℕ}
    (hr : n ≤ r) :
    reverseTailVertexList v r = [] := by
  have hsub : n - r = 0 := Nat.sub_eq_zero_of_le hr
  rw [reverseTailVertexList_def]
  simp [hsub]

/-- Removing one fewer vertex extends `reverseTailVertexList v (r + 1)` by `(v ⟨r, hr⟩).1` at the
end. -/
theorem reverseTailVertexList_eq_append_singleton {G : Graph α β} {n : ℕ} (v : Fin n ≃ V(G))
    {r : ℕ} (hr : r < n) :
    reverseTailVertexList v r = reverseTailVertexList v (r + 1) ++ [(v ⟨r, hr⟩).1] := by
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · simp only [reverseTailVertexList_def, List.length_map, List.length_reverse,
      List.length_finRange, List.length_append, List.length_singleton]
    omega
  · have hi_lt : i < n - r := by
      simpa only [reverseTailVertexList_def, List.length_map, List.length_reverse,
        List.length_finRange] using hi₁
    have hL : (reverseTailVertexList v r)[i] =
        (v ⟨r + (n - r - 1 - i), by omega⟩).1 := by
      simp only [reverseTailVertexList_def, List.getElem_map, List.getElem_reverse,
        List.getElem_finRange, List.length_finRange, Fin.cast_mk, Fin.val_mk]
    rw [hL, List.getElem_append]
    split_ifs with hlt
    · have hi_lt2 : i < n - (r + 1) := by
        simpa only [reverseTailVertexList_def, List.length_map, List.length_reverse,
          List.length_finRange] using hlt
      have hR : (reverseTailVertexList v (r + 1))[i] =
          (v ⟨r + 1 + (n - (r + 1) - 1 - i), by omega⟩).1 := by
        simp only [reverseTailVertexList_def, List.getElem_map, List.getElem_reverse,
          List.getElem_finRange, List.length_finRange, Fin.cast_mk, Fin.val_mk]
      rw [hR]
      congr 1
      refine congrArg v (Fin.ext ?_)
      dsimp only
      omega
    · have hi_not : ¬ i < n - (r + 1) := by
        simpa only [reverseTailVertexList_def, List.length_map, List.length_reverse,
          List.length_finRange] using hlt
      simp only [List.getElem_singleton]
      congr 1
      refine congrArg v (Fin.ext ?_)
      dsimp only
      omega

/-- Every `reverseTailVertexList` is duplicate-free. -/
theorem nodup_reverseTailVertexList {G : Graph α β} {n : ℕ} (v : Fin n ≃ V(G)) (r : ℕ) :
    (reverseTailVertexList v r).Nodup := by
  rw [reverseTailVertexList_def]
  refine List.Nodup.map (fun k₁ k₂ h ↦ ?_) (List.nodup_reverse.mpr (List.nodup_finRange (n - r)))
  have h1 : (v ⟨r + k₁.1, by have := k₁.isLt; omega⟩) =
      (v ⟨r + k₂.1, by have := k₂.isLt; omega⟩) := Subtype.ext h
  have h2 := v.injective h1
  exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega)

/-- The canonical prefix vertex ordering
`Fin r ≃ V((collapseVertexList G A (reverseTailVertexList v r)).1)` induced by `v : Fin n ≃ V(G)`
for any `r ≤ n`. -/
@[expose]
noncomputable def prefixOrdering (G : Graph α β) (A : β → ℕ) {n r : ℕ}
    (v : Fin n ≃ V(G)) (hr : r ≤ n) :
    Fin r ≃ V((collapseVertexList G A (reverseTailVertexList v r)).1) where
  toFun i := ⟨(v (Fin.castLE hr i)).1, by
    rw [vertexSet_collapseVertexList]
    refine ⟨(v (Fin.castLE hr i)).2, ?_⟩
    simp only [Set.mem_ofPred_eq, val_mem_reverseTailVertexList_iff, Equiv.symm_apply_apply,
      Fin.val_castLE]
    exact Nat.not_le_of_gt i.isLt⟩
  invFun x :=
    have hxV : x.1 ∈ V(G) := vertexSet_collapseVertexList_subset G A _ x.2
    have hx_lt : (v.symm ⟨x.1, hxV⟩ : ℕ) < r := by
      have hx_mem : x.1 ∈ V(G) \ {z | z ∈ reverseTailVertexList v r} := by
        simpa only [vertexSet_collapseVertexList] using x.2
      have hx_not : x.1 ∉ reverseTailVertexList v r := hx_mem.2
      rw [mem_reverseTailVertexList_iff] at hx_not
      exact Nat.lt_of_not_le fun hle ↦ hx_not ⟨hxV, hle⟩
    ⟨(v.symm ⟨x.1, hxV⟩ : ℕ), hx_lt⟩
  left_inv i := by
    ext
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply, Fin.val_castLE]
  right_inv x := by
    ext
    dsimp only
    have hfin : (⟨(v.symm ⟨x.1, vertexSet_collapseVertexList_subset G A _ x.2⟩ : ℕ),
        by have := (v.symm ⟨x.1, vertexSet_collapseVertexList_subset G A _ x.2⟩).isLt; omega⟩ :
        Fin n) = v.symm ⟨x.1, vertexSet_collapseVertexList_subset G A _ x.2⟩ :=
      Fin.ext rfl
    change (v _).1 = x.1
    rw [Fin.castLE_mk, hfin, Equiv.apply_symm_apply]

@[simp]
theorem prefixOrdering_apply_val (G : Graph α β) (A : β → ℕ) {n r : ℕ}
    (v : Fin n ≃ V(G)) (hr : r ≤ n) (i : Fin r) :
    (prefixOrdering G A v hr i).1 = (v (Fin.castLE hr i)).1 :=
  rfl

@[simp]
theorem prefixOrdering_symm_apply_val (G : Graph α β) (A : β → ℕ) {n r : ℕ}
    (v : Fin n ≃ V(G)) (hr : r ≤ n)
    (x : V((collapseVertexList G A (reverseTailVertexList v r)).1)) :
    ((prefixOrdering G A v hr).symm x : ℕ) =
      (v.symm ⟨x.1, vertexSet_collapseVertexList_subset G A _ x.2⟩ : ℕ) :=
  rfl

end PrefixOrdering

section PhiTheorem

variable {α β : Type*}

/-- For `i < r`, `collapseVertexListRestrict` preserves and reflects membership in the `i`-th
flow-up class. -/
theorem mem_flowUpClass_collapseVertexListRestrict_iff (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) {r : ℕ} (hr : r ≤ n) {i : ℕ} (hi : i < r) (F : splineSubmodule G A) :
    @collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
        (reverseTailVertexList v r) F ∈
      flowUpClass (collapseVertexList G A (reverseTailVertexList v r)).1
        (collapseVertexList G A (reverseTailVertexList v r)).2
        (prefixOrdering G A v hr) i ↔
      F ∈ flowUpClass G A v i := by
  have hV : Finite V(G) := Finite.of_equiv _ v
  have hi_n : i < n := lt_of_lt_of_le hi hr
  rw [mem_flowUpClass_lt_iff hi, mem_flowUpClass_lt_iff hi_n]
  constructor
  · rintro ⟨hzero, hne⟩
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hj_r : (j : ℕ) < r := lt_trans hj hi
      have hj_eq : v j = ⟨(prefixOrdering G A v hr ⟨j.1, hj_r⟩).1,
          vertexSet_collapseVertexList_subset G A _ (prefixOrdering G A v hr ⟨j.1, hj_r⟩).2⟩ :=
        Subtype.ext (by simp)
      rw [hj_eq, ← collapseVertexListRestrict_apply (G := G)]
      exact hzero ⟨j.1, hj_r⟩ hj
    · have hi_eq : v ⟨i, hi_n⟩ = ⟨(prefixOrdering G A v hr ⟨i, hi⟩).1,
          vertexSet_collapseVertexList_subset G A _ (prefixOrdering G A v hr ⟨i, hi⟩).2⟩ :=
        Subtype.ext (by simp)
      rw [hi_eq, ← collapseVertexListRestrict_apply (G := G)]
      exact hne
  · rintro ⟨hzero, hne⟩
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [collapseVertexListRestrict_apply]
      have hj_eq : ⟨(prefixOrdering G A v hr j).1,
          vertexSet_collapseVertexList_subset G A _ (prefixOrdering G A v hr j).2⟩ =
          v (Fin.castLE hr j) :=
        Subtype.ext (by simp)
      rw [hj_eq]
      exact hzero (Fin.castLE hr j) hj
    · rw [collapseVertexListRestrict_apply]
      have hi_eq : ⟨(prefixOrdering G A v hr ⟨i, hi⟩).1,
          vertexSet_collapseVertexList_subset G A _ (prefixOrdering G A v hr ⟨i, hi⟩).2⟩ =
          v ⟨i, hi_n⟩ :=
        Subtype.ext (by simp)
      rw [hi_eq]
      exact hne

/-- The image of the `i`-th flow-up class (`i < r`) under `collapseVertexListRestrict` is the
`i`-th flow-up class of the collapsed graph. -/
theorem image_flowUpClass_collapseVertexListRestrict (G : Graph α β) [G.Simple] (A : β → ℕ)
    {n : ℕ} (v : Fin n ≃ V(G)) {r : ℕ} (hr : r ≤ n) {i : ℕ} (hi : i < r) :
    (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
        (reverseTailVertexList v r)) '' flowUpClass G A v i =
      flowUpClass (collapseVertexList G A (reverseTailVertexList v r)).1
        (collapseVertexList G A (reverseTailVertexList v r)).2
        (prefixOrdering G A v hr) i := by
  ext F'
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact (mem_flowUpClass_collapseVertexListRestrict_iff G A v hr hi F).mpr hF
  · intro hF'
    have hsurj := @collapseVertexListRestrict_surjective_of_simple _ _ G _
      (Finite.of_equiv _ v) A (reverseTailVertexList v r)
    obtain ⟨F, rfl⟩ := hsurj F'
    exact ⟨F, (mem_flowUpClass_collapseVertexListRestrict_iff G A v hr hi F).mp hF', rfl⟩

/-- `collapseVertexListRestrict` preserves the leading term at every index `i : Fin r`. -/
theorem leadingTerm_collapseVertexListRestrict (G : Graph α β) (A : β → ℕ)
    {n : ℕ} (v : Fin n ≃ V(G)) {r : ℕ} (hr : r ≤ n) (i : Fin r) (F : splineSubmodule G A) :
    leadingTerm (prefixOrdering G A v hr) i
        (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
          (reverseTailVertexList v r) F) =
      leadingTerm v (Fin.castLE hr i) F := by
  simp only [leadingTerm_apply, collapseVertexListRestrict_apply]
  rfl

private theorem isMinimalFlowUp_of_collapseVertexListRestrict (G : Graph α β) (A : β → ℕ)
    {n : ℕ} (v : Fin n ≃ V(G)) {r : ℕ} (hr : r ≤ n) (i : Fin r) {F : splineSubmodule G A}
    (hF : F ∈ flowUpClass G A v (i : ℕ))
    (hF' : IsMinimalFlowUp (collapseVertexList G A (reverseTailVertexList v r)).1
      (collapseVertexList G A (reverseTailVertexList v r)).2
      (prefixOrdering G A v hr) i
      (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
        (reverseTailVertexList v r) F)) :
    IsMinimalFlowUp G A v (Fin.castLE hr i) F := by
  rw [isMinimalFlowUp_iff] at hF' ⊢
  refine ⟨?_, ?_, fun M hM ↦ ?_⟩
  · simpa using hF
  · rw [← leadingTerm_collapseVertexListRestrict G A v hr i F]
    exact hF'.2.1
  · have hM' : @collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
        (reverseTailVertexList v r) M ∈
        flowUpClass (collapseVertexList G A (reverseTailVertexList v r)).1
          (collapseVertexList G A (reverseTailVertexList v r)).2
          (prefixOrdering G A v hr) (i : ℕ) :=
      (mem_flowUpClass_collapseVertexListRestrict_iff G A v hr i.isLt M).mpr
        (by simpa using hM)
    have hle := hF'.2.2 _ hM'
    rwa [leadingTerm_collapseVertexListRestrict G A v hr i F,
      leadingTerm_collapseVertexListRestrict G A v hr i M] at hle

/-- For `i : Fin r` and `F ∈ ℱ_i`, `F` is minimal in `ℱ_i` if and only if its restriction
`collapseVertexListRestrict ... F` is minimal in `ℱ'_i`. -/
theorem isMinimalFlowUp_collapseVertexListRestrict_iff (G : Graph α β) [G.Simple] (A : β → ℕ)
    {n : ℕ} (v : Fin n ≃ V(G)) {r : ℕ} (hr : r ≤ n) (i : Fin r) {F : splineSubmodule G A}
    (hF : F ∈ flowUpClass G A v (i : ℕ)) :
    IsMinimalFlowUp G A v (Fin.castLE hr i) F ↔
      IsMinimalFlowUp (collapseVertexList G A (reverseTailVertexList v r)).1
        (collapseVertexList G A (reverseTailVertexList v r)).2
        (prefixOrdering G A v hr) i
        (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
          (reverseTailVertexList v r) F) := by
  constructor
  · intro hmin
    rw [isMinimalFlowUp_iff] at hmin ⊢
    refine ⟨(mem_flowUpClass_collapseVertexListRestrict_iff G A v hr i.isLt F).mpr hF, ?_,
      fun M' hM' ↦ ?_⟩
    · rw [leadingTerm_collapseVertexListRestrict G A v hr i F]
      exact hmin.2.1
    · have him := image_flowUpClass_collapseVertexListRestrict G A v hr i.isLt
      have hM'_im : M' ∈ (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
          (reverseTailVertexList v r)) '' flowUpClass G A v (i : ℕ) :=
        him ▸ hM'
      obtain ⟨M, hM, rfl⟩ := hM'_im
      have hle := hmin.2.2 M (by simpa using hM)
      rwa [← leadingTerm_collapseVertexListRestrict G A v hr i F,
        ← leadingTerm_collapseVertexListRestrict G A v hr i M] at hle
  · exact isMinimalFlowUp_of_collapseVertexListRestrict G A v hr i hF

/-- Glues a prefix family `B_pre : Fin r → splineSubmodule G A` and a suffix family
`B_ker : Fin (n - r) → splineSubmodule G A` into a single `Fin n`-indexed family. -/
@[expose]
def splitFlowUpFamily {G : Graph α β} {A : β → ℕ} {n r : ℕ} (hr : r ≤ n)
    (B_pre : Fin r → splineSubmodule G A) (B_ker : Fin (n - r) → splineSubmodule G A)
    (i : Fin n) : splineSubmodule G A :=
  if hi : (i : ℕ) < r then B_pre ⟨i.1, hi⟩
  else B_ker ⟨i.1 - r, by omega⟩

@[simp]
theorem splitFlowUpFamily_lt {G : Graph α β} {A : β → ℕ} {n r : ℕ} (hr : r ≤ n)
    (B_pre : Fin r → splineSubmodule G A) (B_ker : Fin (n - r) → splineSubmodule G A)
    {i : Fin n} (hi : (i : ℕ) < r) :
    splitFlowUpFamily hr B_pre B_ker i = B_pre ⟨i.1, hi⟩ := by
  simp [splitFlowUpFamily, hi]

@[simp]
theorem splitFlowUpFamily_ge {G : Graph α β} {A : β → ℕ} {n r : ℕ} (hr : r ≤ n)
    (B_pre : Fin r → splineSubmodule G A) (B_ker : Fin (n - r) → splineSubmodule G A)
    {i : Fin n} (hi : r ≤ (i : ℕ)) :
    splitFlowUpFamily hr B_pre B_ker i = B_ker ⟨i.1 - r, by omega⟩ := by
  simp [splitFlowUpFamily, Nat.not_lt_of_ge hi]

/-- Gluing preimages of a minimal flow-up family on the collapsed prefix graph with a minimal
flow-up family in the kernel yields a minimal flow-up family on `G` and a `ℤ`-module basis for
`splineSubmodule G A`. -/
theorem flowUpBasis_of_split (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G)) {r : ℕ}
    (hr : r ≤ n)
    (B' : Fin r →
      splineSubmodule (collapseVertexList G A (reverseTailVertexList v r)).1
        (collapseVertexList G A (reverseTailVertexList v r)).2)
    (hB' : ∀ i : Fin r,
      IsMinimalFlowUp (collapseVertexList G A (reverseTailVertexList v r)).1
        (collapseVertexList G A (reverseTailVertexList v r)).2
        (prefixOrdering G A v hr) i (B' i))
    (B_pre : Fin r → splineSubmodule G A)
    (hpre : ∀ i : Fin r,
      @collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
        (reverseTailVertexList v r) (B_pre i) = B' i)
    (B_ker : Fin (n - r) →
      LinearMap.ker (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
        (reverseTailVertexList v r)))
    (hker : ∀ j : Fin (n - r),
      IsMinimalFlowUp G A v ⟨r + j.1, by have := j.isLt; omega⟩ (B_ker j).1) :
    let B := splitFlowUpFamily hr B_pre fun j ↦ (B_ker j).1
    (∀ i : Fin n, IsMinimalFlowUp G A v i (B i)) ∧
      ∃ b : Module.Basis (Fin n) ℤ (splineSubmodule G A), ∀ i : Fin n, b i = B i := by
  intro B
  have hmin : ∀ i : Fin n, IsMinimalFlowUp G A v i (B i) := by
    intro i
    by_cases hi : (i : ℕ) < r
    · rw [show B i = B_pre ⟨i.1, hi⟩ from splitFlowUpFamily_lt hr B_pre _ hi]
      have hB'_mem : @collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
          (reverseTailVertexList v r) (B_pre ⟨i.1, hi⟩) ∈
          flowUpClass (collapseVertexList G A (reverseTailVertexList v r)).1
            (collapseVertexList G A (reverseTailVertexList v r)).2
            (prefixOrdering G A v hr) (⟨i.1, hi⟩ : Fin r).1 := by
        rw [hpre ⟨i.1, hi⟩]
        exact (hB' ⟨i.1, hi⟩).1
      have hmem := (mem_flowUpClass_collapseVertexListRestrict_iff G A v hr hi
        (B_pre ⟨i.1, hi⟩)).mp hB'_mem
      have hmin' : IsMinimalFlowUp (collapseVertexList G A (reverseTailVertexList v r)).1
          (collapseVertexList G A (reverseTailVertexList v r)).2
          (prefixOrdering G A v hr) ⟨i.1, hi⟩
          (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
            (reverseTailVertexList v r) (B_pre ⟨i.1, hi⟩)) := by
        rw [hpre ⟨i.1, hi⟩]
        exact hB' ⟨i.1, hi⟩
      have hres := isMinimalFlowUp_of_collapseVertexListRestrict G A v hr ⟨i.1, hi⟩ hmem hmin'
      simpa [Fin.castLE] using hres
    · have hle : r ≤ (i : ℕ) := Nat.le_of_not_lt hi
      rw [show B i = (B_ker ⟨i.1 - r, by omega⟩).1 from splitFlowUpFamily_ge hr B_pre _ hle]
      have hidx : (⟨r + (i.1 - r), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
      have hkj := hker ⟨i.1 - r, by omega⟩
      rwa [hidx] at hkj
  exact ⟨hmin, flowUpBasisOfMinimal G A v B hmin, flowUpBasisOfMinimal_apply G A v B hmin⟩

/-- Any surjective `R`-linear map onto a submodule `N` of finite rank over a principal ideal domain
`R` splits as a direct product `M ≃ₗ[R] N × LinearMap.ker f`. -/
theorem nonempty_equiv_prod_ker_of_surjective {R M V' : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Finite V'] [AddCommGroup M] [Module R M] {N : Submodule R (V' → R)}
    (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Nonempty (M ≃ₗ[R] N × LinearMap.ker f) := by
  obtain ⟨m, ⟨b⟩⟩ := N.nonempty_basis_of_pid (Pi.basisFun R V')
  choose s hs using fun i ↦ hf (b i)
  let σ : N →ₗ[R] M := b.constr R s
  have hsec : ∀ y : N, f (σ y) = y := by
    have hcomp : f.comp σ = LinearMap.id := b.ext fun i ↦ by
      rw [LinearMap.comp_apply, Module.Basis.constr_basis, hs i, LinearMap.id_apply]
    exact fun y ↦ DFunLike.congr_fun hcomp y
  refine ⟨{
    toFun := fun x ↦ (f x, ⟨x - σ (f x), by simp [LinearMap.mem_ker, hsec]⟩)
    invFun := fun p ↦ σ p.1 + p.2.1
    left_inv := fun x ↦ by simp
    right_inv := fun p ↦ by
      refine Prod.ext ?_ (Subtype.ext ?_)
      · simp [hsec, LinearMap.mem_ker.mp p.2.2]
      · simp [hsec, LinearMap.mem_ker.mp p.2.2]
    map_add' := fun x y ↦ by
      refine Prod.ext (f.map_add x y) (Subtype.ext ?_)
      simp [map_add, sub_add_sub_comm]
    map_smul' := fun c x ↦ by
      refine Prod.ext (f.map_smul c x) (Subtype.ext ?_)
      simp [f.map_smul, σ.map_smul, smul_sub]
  }⟩

/-- Over `ℤ`, the spline submodule splits as a direct product of the collapsed spline submodule and
the kernel of `collapseVertexListRestrict`. -/
theorem splineSubmodule_equiv_prod_ker (G : Graph α β) [G.Simple] (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) {r : ℕ} (hr : r ≤ n) :
    Nonempty (splineSubmodule G A ≃ₗ[ℤ]
      splineSubmodule (collapseVertexList G A (reverseTailVertexList v r)).1
        (collapseVertexList G A (reverseTailVertexList v r)).2 ×
      LinearMap.ker (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
        (reverseTailVertexList v r))) := by
  have hV' : Finite V((collapseVertexList G A (reverseTailVertexList v r)).1) :=
    Finite.of_equiv _ (prefixOrdering G A v hr)
  exact nonempty_equiv_prod_ker_of_surjective
    (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A (reverseTailVertexList v r))
    (@collapseVertexListRestrict_surjective_of_simple _ _ G _ (Finite.of_equiv _ v) A
      (reverseTailVertexList v r))

end PhiTheorem

end Papers.arxiv_2111_02471

end
